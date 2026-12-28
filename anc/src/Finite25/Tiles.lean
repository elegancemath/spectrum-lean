module
public import Finite25.Assemble

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Finite25.Tile
open Drive Matrix MatrixApprox
set_option maxHeartbeats 1000000
variable {n T D B : ℕ}

def endPt (n T x : ℕ) := min n (T*(x/T)+T)
def Bad (n T D x : ℕ) := x%T < D ∨ endPt n T x ≤ x+D
instance (n T D x : ℕ) : Decidable (Bad n T D x) := by unfold Bad; infer_instance

lemma range (hT : 0 < T) {x : ℕ} (hx : x < n) :
    T*(x/T) ≤ x ∧ x < endPt n T x := by
  have := Nat.mod_add_div x T
  have := Nat.mod_lt x hT
  unfold endPt
  omega

lemma count {R : Type} [Fintype R] [NeZero n] (hT : 0 < T) (ht : T ≤ n)
    (hb : 16*B*D ≤ T) :
    4*B*Fintype.card {h : R × ZMod n // Bad n T D h.2.val} ≤
       Fintype.card (R × ZMod n) := by
  let enc (x : ℕ) := if x%T < D then x%T else D+(endPt n T x-1-x)
  have small (x : ℕ) (hx : x < n) (e : Bad n T D x) : enc x < 2*D := by
    obtain ⟨_,u⟩ := range hT hx
    unfold enc
    unfold Bad at e
    split <;> omega
  let f : {h : R × ZMod n // Bad n T D h.2.val} → R × Fin (n/T+1) × Fin (2*D) :=
    fun s => (s.val.1,⟨s.val.2.val/T,
      Nat.lt_succ_of_le (Nat.div_le_div_right (ZMod.val_lt s.val.2).le)⟩,
      ⟨enc s.val.2.val,small _ (ZMod.val_lt _) s.property⟩)
  have hin : Function.Injective f := by
    intro x y e
    have eq : x.val.2.val / T = y.val.2.val / T := congrArg (fun t => t.2.1.val) e
    have ec : enc x.val.2.val = enc y.val.2.val := congrArg (fun t => t.2.2.val) e
    have := Nat.mod_add_div x.val.2.val T
    have := Nat.mod_add_div y.val.2.val T
    have h₁ := (range hT (ZMod.val_lt x.val.2)).2
    have h₂ := (range hT (ZMod.val_lt y.val.2)).2
    have he : endPt n T x.val.2.val = endPt n T y.val.2.val := by unfold endPt; rw [eq]
    have ef := congrArg Prod.fst e
    refine Subtype.ext (Prod.ext ef (ZMod.val_injective n ?_))
    have et := congrArg (T * ·) eq
    unfold enc at ec
    split_ifs at ec <;> omega
  have hc := Fintype.card_le_of_injective f hin
  simp only [Fintype.card_prod,Fintype.card_fin,ZMod.card] at hc ⊢
  refine (Nat.mul_le_mul_left (4*B) hc).trans ?_
  have bound : 8*B*D*(n/T+1) ≤ n := by
    have h := Nat.mul_le_mul_right (n/T+1) hb
    have e := Nat.mul_div_le n T
    rw [mul_add T, mul_one] at h
    rw [show 16*B*D = 2*(8*B*D) by ring, mul_assoc] at h
    omega
  convert Nat.mul_le_mul_left (Fintype.card R) bound using 1; ring

theorem same (hT : 0 < T) {x : ℕ} (hx : x < n) (good : ¬ Bad n T D x)
    {a : ℤ} (ha : a.natAbs ≤ D) :
    ∃ y : ℕ, y < n ∧ (y:ℤ) = (x:ℤ)+a ∧ (y%T:ℕ) = (x%T:ℤ)+a := by
  have he := Nat.mod_add_div x T
  unfold Bad endPt at good
  let y := ((x:ℤ)+a).toNat
  have h0 : (y:ℤ) = (x:ℤ)+a := by unfold y; omega
  have hlow : T*(x/T) ≤ y := by omega
  have hhigh : y < T*(x/T)+T := by omega
  have eq : y/T = x/T := by
    rw [Nat.mul_comm] at hlow
    apply Nat.div_eq_of_lt_le hlow
    simpa [Nat.succ_mul, Nat.mul_comm] using hhigh
  have eh := Nat.mod_add_div y T
  rw [eq] at eh
  refine ⟨y,by omega,h0,by omega⟩
end OAI.NumberTheory.Transcendence.Finite25.Tile

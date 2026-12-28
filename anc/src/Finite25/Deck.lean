module
public import Finite25.Tiles

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Finite25.Tile
open Drive Matrix MatrixApprox
set_option maxHeartbeats 1000000
variable {n T D B : ℕ}

variable {K : IntermediateField ℚ ℂ} (V : Vertex K Unit) (n : ℕ) [NeZero n]
abbrev Sheet := GL Unit (ZMod n) × ZMod n

def toFrame (h : Sheet n) : AGL Unit (ZMod n) := ⟨h.1,fun _ => h.2⟩
def asFrame : Sheet n ≃ AGL Unit (ZMod n) where
  toFun := toFrame n
  invFun g := (g.lin,g.offset ())
  left_inv h := rfl
  right_inv g := by exact AGL.ext rfl (funext (fun i => by cases i; rfl))

def perm : AGL Unit (ZMod n) →* Equiv.Perm (Sheet n) where
  toFun g := ((asFrame n).trans (Equiv.mulLeft g)).trans (asFrame n).symm
  map_one' := by ext h <;> simp
  map_mul' g h := by
    apply Equiv.ext
    intro s
    simp

def deck (T : ℕ → ℕ) : Deck K Unit n where
  H := Sheet n
  decEq := inferInstanceAs (DecidableEq (Sheet n))
  fin := by
    classical
    exact inferInstanceAs (Fintype (Sheet n))
  frame := toFrame n
  move a := perm n (AGL.shift fun i => (a i:ZMod n))
  gal := (perm n).comp (AGL.linear.comp (V.galMod n))
  tile B h := AGL.shift fun _ => ((h.2.val % T B:ℕ):ℤ)
  threshold := 0

omit [NeZero n] in
theorem perm_frame (g : AGL Unit (ZMod n)) (h : Sheet n) :
    toFrame n (perm n g h) = g * toFrame n h :=
  (asFrame n).apply_symm_apply _

theorem good {c A : ℕ} {T : ℕ → ℕ} (hA : 2 ≤ A) (hc : 2 ≤ c)
    (bounds : ∀ B, 2 ≤ B → B ≤ A → 0 < T B ∧ T B ≤ B^c) :
    (deck V n T).Good V c A := by
  classical
  constructor
  · let f (h : Sheet n) := (h.1.val () (),h.2)
    have inj : Function.Injective f := by
      intro x y e
      have h := congrArg Prod.fst e
      have hh := congrArg Prod.snd e
      exact Prod.ext (Units.ext (Matrix.ext fun i j => by cases i; cases j; exact h))
        hh
    have size := Fintype.card_le_of_injective f inj
    rw [Fintype.card_prod (α := ZMod n),ZMod.card] at size
    refine size.trans ?_
    rw [← pow_two]
    exact (Nat.pow_le_pow_left (by nlinarith : n ≤ n*A) 2).trans
      (Nat.pow_le_pow_right (Nat.mul_pos (NeZero.pos n) (by omega)) hc)
  · intro B hB hBA h i
    obtain ⟨t0,t1⟩ := bounds B hB hBA
    change Sheet n at h
    have hle := (Nat.mod_lt h.2.val t0).le.trans t1
    have one : 1 ≤ B^c := Nat.one_le_pow _ _ (by omega)
    change ((AGL.shift (fun _ : Unit => ((h.2.val % T B:ℕ):ℤ))).coord i).natAbs ≤ B^c
    have hz : (↑(h.2.val % T B) : ℤ).natAbs ≤ B^c := by rw [Int.natAbs_natCast]; exact hle
    cases i <;> simp [AGL.offset_inv,one] <;> simpa using hz
  · intro σ h
    exact perm_frame n _ h
  · intro a h
    exact perm_frame n _ h
  · intro a b
    change perm n _ = perm n _ * perm n _
    rw [← map_mul, ← AGL.shift_add]
    simp [Pi.add_def]

theorem landing {T : ℕ → ℕ} {c A : ℕ} (good : (deck V n T).Good V c A)
    (t0 : 0 < T B) (a : Unit → ℤ) (ha : (a ()).natAbs ≤ D) :
    inside (deck V n T) B (fun h : Sheet n => Bad n (T B) D h.2.val) a := by
  intro h hh
  change Sheet n at h
  obtain ⟨y,hy,ey,em⟩ := same t0 (ZMod.val_lt h.2) hh ha
  let g : Sheet n := (deck V n T).move a h
  have eq : g.2 = (y:ZMod n) := by
    have e : g.2 = h.2+(a ():ZMod n) := by
      change ((AGL.shift _ * toFrame n h).offset ()) = _
      simp [toFrame]
    have e' := congrArg (Int.castRingHom (ZMod n)) ey
    simpa [e] using e'.symm
  have et : (deck V n T).tile B g * ((deck V n T).tile B h)⁻¹ = AGL.shift a := by
    change AGL.shift (fun _ : Unit => ((g.2.val % T B:ℕ):ℤ)) *
      (AGL.shift (fun _ : Unit => ((h.2.val % T B:ℕ):ℤ)))⁻¹ = _
    rw [← AGL.shift_neg, ← AGL.shift_add,eq,ZMod.val_natCast_of_lt hy]
    apply congrArg AGL.shift
    funext i
    cases i
    simp only [Pi.add_apply,Pi.neg_apply]
    rw [Int.natCast_emod,Int.natCast_emod]
    push_cast at em
    exact (add_neg_eq_iff_eq_add.mpr (by simpa [add_comm] using em))
  refine ⟨?_,et⟩
  unfold Deck.center
  erw [good.frame_move a h]
  have hmap := congrArg (AGL.map (Int.castRingHom (ZMod n))) et
  rw [map_mul,map_inv,AGL.map_shift] at hmap
  change _ * (AGL.shift (⇑(Int.castRingHom (ZMod n)) ∘ a) * _) = _
  rw [← hmap]
  simp [g,mul_assoc]
end OAI.NumberTheory.Transcendence.Finite25.Tile

module
public import Finite25.Carry
public import Finite25.FrameBound
public import Finite25.Budget
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Finite25.Fourier
open Drive Curves Curves.Kernel Curves.Continuation MatrixApprox Matrix Finite25.One
open scoped Kronecker
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 2048
variable {n : ℕ} [NeZero n]

open Arith PadicLogarithms.Torus
variable {K : IntermediateField ℚ ℂ} [NumberField K] {M u m q t d : ℕ}

theorem bge (m : ℕ) (h : m ≤ M) : (m:ℝ) ≤ B M := by
  unfold B
  exact_mod_cast h.trans (show M < 2^M from Nat.lt_two_pow_self).le

theorem car_nat (K : IntermediateField ℚ ℂ) [NumberField K] (k : ℕ) {R : ℝ}
    (h : (k:ℝ) ≤ R) : Car K 1 R k :=
  Car.rat one_pos (Cleared.of_mem (natCast_mem _ _)) (by simpa using h)

theorem car_step {x : ℂ} (hx : Car K u 1 x) {v : ℕ} (hv : v ≤ M)
    (i : Fin q) (j : Fin v) :
    Car K (u^M) (B M) (translateMat q v x i j) := by
  rw [translateMat_apply]
  have he : (j.val.choose i.val : ℝ) ≤ B M := by
    unfold B
    exact_mod_cast (Nat.choose_le_two_pow j.val i.val).trans
      (Nat.pow_le_pow_right (by decide : 0 < 2) (j.isLt.le.trans hv))
  refine ((car_nat K _ he).mul (hx.pow (j.val-i.val))).enlarge ?_ (by simp)
  rw [one_mul]
  exact pow_dvd_pow _ (by omega)

theorem car_tau (z : ℕ → ℂ) (hz : ∀ i < t, Car K u 1 (z (i+1) - z i))
    (hM : len m t ≤ M) (i : Fin m) (j : Fin (len m t)) :
    Car K ((u^M)^t) (B M^(2*t)) (tau m t z i j) := by
  induction t generalizing z i with
  | zero =>
    change Fin m at j
    change Car K _ _ ((1 : Matrix (Fin m) (Fin m) ℂ) i j)
    rw [pow_zero, Nat.mul_zero,pow_zero,Matrix.one_apply]
    split
    · simpa using car_nat K 1 (show ((1:ℕ):ℝ) ≤ 1 by simp)
    · exact Car.zero K _ zero_le_one
  | succ t ih =>
    have ht : len m t ≤ M := by rw [len] at hM; omega
    have hδ : Car K u 1 (z 1 - z 0) := hz 0 (by omega)
    have a := Car.mulMat (ih (fun k => z (k+1)) (fun k hk => hz (k+1) (by omega)) ht)
      (fun i j => car_step hδ hM (q:=len m t) i j) i j
    rw [pow_succ]
    refine a.enlarge dvd_rfl ?_
    simp only [Fintype.card_fin]
    have := bp M
    exact (mul_le_mul_of_nonneg_right (bge _ ht) (by positivity : 0 ≤ (B M)^(2*t) * B M)).trans
      (by rw [Nat.mul_succ,pow_add]; exact le_of_eq (by ring))

variable {J : Type} [Fintype J] [DecidableEq J] (ρ : AGL Unit ℂ →* Matrix J J ℂ)
    (rep : SmallRep d ρ)

omit [Fintype J] in
theorem car_mid (z : ℕ → ℂ) (hz : ∀ i < t, Car K u 1 (z (i+1) - z i))
    (hM : len m t ≤ M) (i : J × Fin m) (j : J × Fin (len m t)) :
    Car K ((u^M)^t) (B M^(2*t)) (((1 : Matrix J J ℂ) ⊗ₖ tau m t z) i j) := by
  rw [kroneckerMap_apply,Matrix.one_apply]
  split
  · rw [one_mul];exact car_tau z hz hM i.2 j.2
  · rw [zero_mul]; exact Car.zero K _ (pow_nonneg (bp M).le _)

variable {A : ℕ} {R : ℝ}
def Box (n : ℕ) [NeZero n] (A : ℕ) (R : ℝ) : Prop :=
  ∀ a : Cube Unit A, ∀ r : ZMod n, ∀ i j k,
    ‖PowerSeries.coeff k (frame ρ a.val r i j)‖ ≤ R * 2^k

include rep in
theorem car_jet (h : Box ρ n A R) (hr : R ≤ B M) (a : Cube Unit A)
    (r : ZMod n) (hq : q ≤ M) (i j : J × Fin q) :
    Car K (side n M d) (B M^2) (jetMat q (frame ρ a.val r) i j) := by
  rw [jetMat_apply]
  split
  · have hi : i.2.val-j.2.val ≤ M := (Nat.sub_le _ _).trans (i.2.isLt.le.trans hq)
    have hn : 0 < n := NeZero.pos _
    have hd := denom.pos M d
    refine Car.rat (by unfold side; positivity) (frame_clear ρ rep _ _ _ _ hi)
      ((h _ _ _ _ _).trans ?_)
    rw [sq]
    exact mul_le_mul hr (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi)
      (by positivity) (bp _).le
  · exact Car.zero _ _ (sq_nonneg _)

theorem delta_eq (u t M n d : ℕ) :
    side n M d * (u^M)^t * side n M d * n = delta u t M n d := by
  unfold side delta
  rw [Nat.mul_comm t M,pow_mul u,show 4*M+1 = 2*M+2*M+1 by omega,pow_succ,pow_add]
  ring

theorem m_le_len (m t : ℕ) : m ≤ len m t := by
  rw [len_eq]
  exact Nat.le_mul_of_pos_left _ (by positivity)

variable {G : LogData} (C : G.ChainData t)
include rep in
theorem product_cost (h : Box ρ n A R) (hr : R ≤ B (len m t)) (a : Cube Unit A)
    (r : ZMod n) (hJ : Fintype.card J ≤ len m t)
    (hz : ∀ i < t, Car K u 1 ((C.z (i+1):ℂ) - (C.z i:ℂ)))
    (i : J × Fin m) (j : J × Fin (len m t)) :
    Car K (delta u t (len m t) n d) (B (len m t)^(2*t+8)/n)
      (product ρ C a.val m r i j / n) := by
  let neg : Cube Unit A := ⟨-a.val,fun k => by simp only [Pi.neg_apply,Int.natAbs_neg]; exact a.property k⟩
  have e := (Car.mulMat
    (Car.mulMat (car_jet (K:=K) ρ rep h hr neg r (m_le_len m t))
      (car_mid (J:=J) (fun i => (C.z i:ℂ)) hz (le_refl (len m t))))
    (car_jet (K:=K) ρ rep h hr a r le_rfl) i j).div_nat n
  rw [delta_eq] at e
  refine e.enlarge dvd_rfl (div_le_div_of_nonneg_right ?_ (by positivity))
  have hx := bp (len m t)
  have hq (q) (hq : q ≤ len m t) :
      (Fintype.card (J × Fin q):ℝ) ≤ B (len m t)^2 := by
    rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,sq]
    exact mul_le_mul (bge _ hJ) (bge _ hq) (by positivity) hx.le
  rw [pow_add]
  calc
    _ ≤ B (len m t)^2 *
      ((B (len m t)^2 * (B (len m t)^2 * B (len m t)^(2*t))) * B (len m t)^2) := by
        gcongr
        · exact hq _ le_rfl
        · exact hq _ (m_le_len _ _)
    _ = _ := by ring

end OAI.NumberTheory.Transcendence.Finite25.Fourier

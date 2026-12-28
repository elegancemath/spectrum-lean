module
public import Finite25.Spectrum
public import Finite25.Denom

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Finite25.Fourier
open Drive Curves Curves.Kernel Curves.Continuation MatrixApprox Matrix Finite25.One
open scoped Kronecker
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 2048
variable {n : ℕ} [NeZero n]

open PadicLogarithms.Torus Arith
variable {K : IntermediateField ℚ ℂ} [NumberField K]
/-- There is a fixed algebraic lift with the stated common denominator and a bound at
every embedding. The bound is unscaled, the denominator is kept separately. -/
def Car (K : IntermediateField ℚ ℂ) [NumberField K] (D : ℕ) (R : ℝ) (x : ℂ) : Prop :=
  ∃ y : qbar, qbar.val y = x ∧ (∀ σ : GK K, (σ:GQ) y = y) ∧
    IsIntegral ℤ ((D:qbar)*y) ∧ ∀ σ : qbar →+* ℂ, ‖σ y‖ ≤ R
namespace Car
variable {D E k : ℕ} {R S : ℝ} {x y : ℂ}

lemma rat (hD : 0 < D) (h : Cleared (⊥ : Subring ℂ) D x) (hx : ‖x‖ ≤ R) :
    Car K D R x := by
  obtain ⟨v,e⟩ := h.mem_bot
  have nz : (D : ℂ) ≠ 0 := by exact_mod_cast hD.ne'
  have nz' : (D : qbar) ≠ 0 := by exact_mod_cast hD.ne'
  have hq (σ : qbar →+* ℂ) : σ ((v:qbar) / D) = x := by
    rw [map_div₀,map_intCast,map_natCast,div_eq_iff nz,mul_comm,←e]
  refine ⟨v / (D:qbar), hq _,fun σ => ?_,?_,fun σ => by rw [hq σ]; exact hx⟩
  · rw [map_div₀,map_intCast,map_natCast]
  · rw [mul_div_cancel₀ _ nz']
    exact isIntegral_intCast _

lemma zero (K : IntermediateField ℚ ℂ) [NumberField K] (D : ℕ) (h : 0 ≤ R) :
    Car K D R 0 :=
  ⟨0,map_zero _,fun σ => map_zero _,by rw [mul_zero]; exact isIntegral_zero,fun σ => by simpa using h⟩

lemma nonneg (h : Car K D R x) : 0 ≤ R := by
  obtain ⟨v,_,_,_,hv⟩ := h
  exact le_trans (norm_nonneg _) (hv qbar.val)

lemma enlarge (hx : Car K D R x) (hd : D ∣ E) (he : R ≤ S) : Car K E S x := by
  obtain ⟨v,e,f,h,b⟩ := hx
  refine ⟨v,e,f,?_,fun σ => (b σ).trans he⟩
  obtain ⟨m,rfl⟩ := hd
  rw [Nat.mul_comm,Nat.cast_mul,mul_assoc]
  exact (isIntegral_natCast (R:=ℤ) m).mul h

lemma mul (hx : Car K D R x) (hy : Car K E S y) : Car K (D*E) (R*S) (x*y) := by
  have hp := hx.nonneg
  obtain ⟨v,e,f,h,b⟩ := hx
  obtain ⟨w,a,g,k,c⟩ := hy
  refine ⟨v*w,by rw [map_mul,e,a],fun σ => by rw [map_mul,f,g],?_,fun σ => ?_⟩
  · rw [Nat.cast_mul,mul_mul_mul_comm]
    exact h.mul k
  · rw [map_mul,norm_mul]
    exact mul_le_mul (b σ) (c σ) (norm_nonneg _) hp

lemma pow (hx : Car K D R x) (k : ℕ) : Car K (D^k) (R^k) (x^k) := by
  obtain ⟨v,e,f,h,b⟩ := hx
  refine ⟨v^k,by rw [map_pow,e],fun σ => by rw [map_pow,f],?_,fun σ => ?_⟩
  · rw [Nat.cast_pow,← mul_pow]
    exact h.pow k
  · rw [map_pow,norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (b σ) _

lemma sum {ι : Type} [Fintype ι] {z : ι → ℂ} (h : ∀ i, Car K D R (z i)) :
    Car K D (Fintype.card ι * R) (∑ i, z i) := by
  unfold Car at h
  choose v hv using h
  refine ⟨∑ i, v i,?_,fun σ => ?_,?_,fun σ => ?_⟩
  · rw [map_sum]; exact Finset.sum_congr rfl fun i _ => (hv i).1
  · rw [map_sum]; exact Finset.sum_congr rfl fun i _ => (hv i).2.1 σ
  · rw [Finset.mul_sum]; exact IsIntegral.sum _ fun i _ => (hv i).2.2.1
  · rw [map_sum]
    refine (norm_sum_le _ _).trans ?_
    exact (Finset.sum_le_sum (s:=Finset.univ) (fun i _ => (hv i).2.2.2 σ)).trans
      (by simp)

lemma mulMat {I J L : Type} [Fintype J]
    {P : Matrix I J ℂ} {Q : Matrix J L ℂ} (hP : ∀ i j, Car K D R (P i j))
    (hQ : ∀ j k, Car K E S (Q j k)) (i : I) (l : L) :
    Car K (D*E) (Fintype.card J * (R*S)) ((P*Q) i l) := by
  rw [Matrix.mul_apply]
  exact sum fun j => (hP i j).mul (hQ j l)

lemma div_nat (hx : Car K D R x) (n : ℕ) [NeZero n] : Car K (D*n) (R/n) (x/n) := by
  obtain ⟨v,e,f,h,b⟩ := hx
  have hn : (n:qbar) ≠ 0 := by exact_mod_cast NeZero.ne n
  refine ⟨v/n,by rw [map_div₀,map_natCast,e],fun σ => by rw [map_div₀,map_natCast,f],?_,
    fun σ => ?_⟩
  · rw [Nat.cast_mul,mul_assoc,mul_div_cancel₀ _ hn]
    exact h
  · rw [map_div₀,map_natCast,norm_div,Complex.norm_natCast]
    exact div_le_div_of_nonneg_right (b σ) (by positivity)
end Car

end OAI.NumberTheory.Transcendence.Finite25.Fourier

-- ELEGANCE J28, 26 December 2026. Revised geometry, precision and quantitative parameters.
-- ELEGANCE J22. 2026-12-26. Tightened Braid width, rank, mesh and board scale.
module
-- ELEGANCE 2026-12-25. Adaptation for a two-scale proof. See NOTICE.md.
public import Finite25.NaturalLog

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Finite25.Fourier
open Drive Curves Curves.Kernel Curves.Continuation MatrixApprox Matrix Finite25.One
open scoped Kronecker
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 2048
variable {n : ℕ} [NeZero n]

namespace Walk
open Filter
variable {K : IntermediateField ℚ ℂ} [NumberField K] {u t l : ℕ} {a b c P Q : ℂ}

lemma imag (θ : qbar) (ht : qbar.val θ * (2*Complex.I) = 1) (hk : qbar.val θ ∈ K) :
    Car K 1 1 Complex.I := by
  let i : qbar := -2*θ
  have e : qbar.val i = Complex.I := by
    unfold i
    rw [map_mul,map_neg,map_ofNat]
    have q := congrArg (fun z => z*Complex.I) ht
    simp only [mul_assoc,Complex.I_mul_I,mul_neg,mul_one,one_mul] at q
    linear_combination q
  have h : i^2 = -1 := by
    apply qbar.val.injective
    change qbar.val (i^2) = qbar.val (-1)
    rw [map_pow,e,Complex.I_sq,map_neg,map_one]
  refine ⟨i,e,fun σ => (mem_GK K).mp σ.property i ?_,?_,?_⟩
  · change qbar.val i ∈ K
    unfold i
    rw [map_mul,map_neg,map_ofNat]
    exact K.mul_mem (K.neg_mem (by norm_num)) hk
  · rw [Nat.cast_one,one_mul]
    exact IsIntegral.of_pow (by decide : 0 < 2) (by rw [h]; exact isIntegral_one.neg)
  · intro σ
    apply le_of_eq
    apply (pow_left_inj₀ (norm_nonneg _) zero_le_one (by decide : (2:ℕ) ≠ 0)).mp
    rw [← norm_pow,← map_pow,h,map_neg,map_one,norm_neg,norm_one,one_pow]

lemma unit_side (x : ℂ) (hx : Car K 1 1 x) (hI : Car K 1 1 Complex.I)
    (hu : 2 ≤ u) : Car K u 1 (x*((Complex.I-1)/u)) := by
  have w : Car K 1 2 (Complex.I-1) := by
    obtain ⟨i,e,f,h,g⟩ := hI
    rw [Nat.cast_one,one_mul] at h
    refine ⟨i-1,by rw [map_sub,e,map_one],fun σ => by rw [map_sub,f,map_one],?_,?_⟩
    · simpa only [Nat.cast_one,one_mul] using h.sub isIntegral_one
    · intro σ
      rw [map_sub,map_one]
      exact (norm_sub_le _ _).trans (by rw [norm_one];linarith [g σ])
  let : NeZero u := ⟨by omega⟩
  have h := hx.mul (w.div_nat u)
  refine h.enlarge (by simp) ?_
  rw [one_mul,div_le_iff₀ (by positivity : (0:ℝ) < u),one_mul]
  exact_mod_cast hu

def motion (z : ℕ → X) (k : ℕ) := inc (direct (z k) (z (k+1)))

lemma path_sum (z : ℕ → X) (t : ℕ) :
    inc (path t z) = ∑ i ∈ Finset.range t, motion z i := by
  induction t generalizing z with
  | zero => rw [path,inc_nil];simp
  | succ t ih =>
    rw [path, inc_add, ih, Finset.sum_range_succ',add_comm]
    rfl

structure Route (K : IntermediateField ℚ ℂ) [NumberField K] (u t : ℕ) (a b P : ℂ) where
  z : ℕ → X
  start : (z 0:ℂ) = a
  finish : (z t:ℂ) = b
  core : ∀ i ≤ t, InCore 2 (z i)
  short : ∀ i < t, dist (z i) (z (i+1)) ≤ Real.exp (-(137/8))
  good : ∀ i < t, Car K u 1 ((z (i+1):ℂ) - (z i:ℂ))
  changeLog : ∑ i ∈ Finset.range t, motion z i = P

def join (r : Route K u t a b P) (s : Route K u l b c Q) :
    Route K u (t+l) a c (P+Q) := by
  let z : ℕ → X := fun i => if i ≤ t then r.z i else s.z (i-t)
  have left (i) (hi : i ≤ t) : z i = r.z i := ite_eq_left hi
  have right (i) : z (t+i) = s.z i := by
    by_cases hi : i = 0
    · subst i
      rw [Nat.add_zero,left _ le_rfl]
      exact Subtype.ext (r.finish.trans s.start.symm)
    · simp [z,show ¬ t+i ≤ t by omega]
  refine ⟨z,by rw [left _ (by omega),r.start],by rw [right,s.finish],?_,?_,?_,?_⟩
  · intro i hi
    by_cases h : i ≤ t
    · rw [left _ h];exact r.core _ h
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show t ≤ i by omega)
    rw [right];exact s.core _ (by omega)
  · intro i hi
    by_cases h : i < t
    · rw [left _ h.le,left _ h];exact r.short _ h
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show t ≤ i by omega)
    rw [right,add_assoc,right];exact s.short _ (by omega)
  · intro i hi
    by_cases h : i < t
    · rw [left _ h.le,left _ h];exact r.good _ h
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show t ≤ i by omega)
    rw [right,add_assoc,right];exact s.good _ (by omega)
  · rw [Finset.sum_range_add,←r.changeLog,←s.changeLog]
    congr 1
    · refine Finset.sum_congr rfl fun i hi => ?_
      have h := Finset.mem_range.mp hi
      rw [motion,left _ h.le,left _ h]; rfl
    · refine Finset.sum_congr rfl fun i hi => ?_
      rw [motion,right,add_assoc,right]; rfl
end Walk

end OAI.NumberTheory.Transcendence.Finite25.Fourier

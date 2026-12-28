module
public import OAI.NumberTheory.Transcendence.Basic
public import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations
public import OAI.NumberTheory.Transcendence.MatrixApprox.Height
public import Mathlib.Algebra.Polynomial.Inductions
public import Finite25.Threshold

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Finite25
open Arith Polynomial Filter
set_option maxHeartbeats 600000

/-- Joint height. The constant can depend on the fixed family, but the slope
is its maximum degree, with no cardinality factor. -/
theorem horner {ι : Type} [Finite ι] (d : ℕ) (f : ι → Polynomial qbar)
    (h : ∀ i, (f i).natDegree ≤ d) :
    ∃ K : ℝ, ∀ z : qbar, affineHeight (fun i => (f i).eval z) ≤ d * height z + K := by
  induction d generalizing f with
  | zero =>
    refine ⟨affineHeight (fun i => (f i).coeff 0), fun z => ?_⟩
    have e : (fun i => (f i).eval z) = fun i => (f i).coeff 0 := by
      funext i
      simpa only [eval_C] using congrArg (eval z) (eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero (h i)))
    simp [e]
  | succ d ih =>
    let g := fun i => (f i).divX
    have hg : ∀ i, (g i).natDegree ≤ d := by
      intro i
      dsimp [g]
      rw [natDegree_divX_eq_natDegree_tsub_one]
      exact Nat.sub_le_iff_le_add.mpr (h i)
    obtain ⟨K,hK⟩ := ih g hg
    refine ⟨Real.log 2 + K + affineHeight (fun i => (f i).coeff 0), fun z => ?_⟩
    have e : (fun i => (f i).eval z) = fun i => (g i).eval z * z + (f i).coeff 0 := by
      funext i
      simpa only [eval_add,eval_mul,eval_X,eval_C,g] using
        (congrArg (eval z) (divX_mul_X_add (f i))).symm
    rw [e]
    refine (affineHeight_add_le (Set.finite_range _) (Set.finite_range _)).trans ?_
    have hm := affineHeight_mul_le (Set.finite_range (fun i => (g i).eval z))
      (Set.finite_range (fun _ : ι => z))
    have hc : affineHeight (fun _ : ι => z) ≤ height z := affineHeight_const_le z
    push_cast
    linarith [hK z]

theorem height_ratio {q : ℕ} {p : ℤ} (hq : 0 < q) (hp : 0 < p)
    (h : (p : ℝ) ≤ 6*q) : height ((q : qbar) / p) ≤ Real.log q + Real.log 6 := by
  have pp : (p : qbar) ≠ 0 := by exact_mod_cast hp.ne'
  have e : (p : qbar) * ((q : qbar)/p) = q := by field_simp
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp
  rw [← Real.log_mul (by positivity) (by positivity)]
  apply affineHeight_le_of_denom (Set.finite_range _) (Real.log_nonneg (by linarith)) pp
    (isIntegral_intCast p)
  · intro σ
    rw [Real.exp_log (by positivity),map_intCast,Complex.norm_intCast,abs_of_pos hp0]
    linarith
  · intro i
    rw [e]
    exact isIntegral_natCast q
  · intro σ i
    rw [e,Real.exp_log (by positivity),map_natCast,Complex.norm_natCast]
    linarith

theorem lip (f : Polynomial ℂ) (u : ℂ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ z : ℂ, ‖z‖ ≤ 1 →
      ‖f.eval z - f.eval u‖ ≤ L * ‖z-u‖ := by
  induction f using Polynomial.induction_on with
  | C a => exact ⟨0,le_rfl,fun z _ => by simp⟩
  | add f g hf hg =>
    obtain ⟨L,hL,lf⟩ := hf
    obtain ⟨M,hM,lg⟩ := hg
    refine ⟨L+M,by positivity,fun z hz => ?_⟩
    rw [eval_add, eval_add, add_sub_add_comm,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (lf z hz) (lg z hz))
  | monomial n a h =>
    obtain ⟨L,hL,lf⟩ := h
    let p : Polynomial ℂ := C a * X^n
    refine ⟨L+‖p.eval u‖,by positivity,fun z hz => ?_⟩
    rw [pow_succ, ← mul_assoc,eval_mul,eval_mul (x := u),eval_X,eval_X]
    change ‖p.eval z * z - p.eval u * u‖ ≤ _
    rw [show p.eval z * z - p.eval u * u =
        (p.eval z - p.eval u) * z + p.eval u * (z-u) by ring, add_mul]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul]
    exact add_le_add (le_trans (mul_le_of_le_one_right (norm_nonneg _) hz) (lf z hz)) le_rfl

end OAI.NumberTheory.Transcendence.Finite25

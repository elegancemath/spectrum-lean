module
public import Finite25.Horner
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Finite25
open Filter Real
set_option maxHeartbeats 500000

def X0 : ℝ := exp 1 + π

theorem span_X0 : 5 < X0 ∧ X0 < 6 := by
  unfold X0
  constructor
  · linarith [exp_one_gt_two,pi_gt_three]
  · linarith [exp_one_lt_d9,pi_lt_d2]

theorem input {μ : ℝ} (hc : 0 < μ) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ, |X0 - (p:ℝ)/q| < (q:ℝ)^(-μ) →
    0 < p ∧ (p:ℝ) ≤ 6*q ∧ ‖qbar.val ((q:qbar)/p)‖ ≤ 1 ∧
    ‖qbar.val ((q:qbar)/p) - (↑X0 : ℂ)⁻¹‖ ≤ (q:ℝ)^(-μ) := by
  obtain ⟨h1,h2⟩ := span_X0
  have h : Tendsto (fun q : ℕ => (q:ℝ)^(-μ)) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hc).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0:ℕ),h.eventually (gt_mem_nhds (sub_pos.mpr h1)),
    h.eventually (gt_mem_nhds (sub_pos.mpr h2))] with q hq hlo hhi
  intro p he
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have h5 : 5 < (p:ℝ)/q := by linarith [(abs_lt.mp he).2]
  have h6 : (p:ℝ)/q < 6 := by linarith [(abs_lt.mp he).1]
  have hp : (0:ℝ) < p := by linarith [(lt_div_iff₀ hq0).mp h5]
  refine ⟨by exact_mod_cast hp, ((div_lt_iff₀ hq0).mp h6).le, ?_⟩
  have heq : qbar.val ((q:qbar)/p) = (↑(((p:ℝ)/q)⁻¹) : ℂ) := by
    simp [inv_div]
  rw [heq, Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_inv,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]
  have hx : 0 < X0 := by linarith
  have hr : 0 < (p:ℝ)/q := by linarith
  constructor
  · rw [abs_of_pos (inv_pos.mpr hr)]
    exact inv_le_one_of_one_le₀ (by linarith)
  · rw [show ((p:ℝ)/q)⁻¹-X0⁻¹ = (X0-(p:ℝ)/q)/(X0*((p:ℝ)/q)) by field_simp,
      abs_div,abs_of_pos (mul_pos hx hr)]
    exact le_trans (div_le_self (abs_nonneg _) (one_le_mul_of_one_le_of_one_le
      (by linarith) (by linarith))) he.le
end OAI.NumberTheory.Transcendence.Finite25

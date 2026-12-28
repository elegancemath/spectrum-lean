-- Spectrum. Article I, 27 December 2026. Revised for the calibrated J29 proof.
module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.EReal.Basic

/- Companion to the 27 December release. This module depends on Mathlib alone.
   The extended-real convention uses arbitrary integer numerators and excludes
   exact equalities, as in the CurvePeriodApproximation challenge, lines 37-39.
   It does not assume that the number is a period. -/
@[expose] public noncomputable section
namespace ExternalCheck
open Filter

def rate (x : ℝ) : EReal :=
  ⨆ w : ℝ, ⨆ (_ : ∃ᶠ n : ℕ in atTop, ∃ m : ℤ,
    x ≠ m / n ∧ |x - m / n| < n ^ (-w)), (w : EReal)

def magnitude (e : ℕ) : ℕ := 2^e

def Statement (x : ℝ) (N : ℕ) : Prop :=
  (∃ Q : ℕ, 2 ≤ Q ∧ ∀ q : ℕ, Q ≤ q → ∀ p : ℤ,
    1 ≤ (q : ℝ)^N * |x - (p:ℝ)/q|) ∧
  rate x ≤ ((N:ℝ) : EReal) ∧ rate x < ⊤

theorem test (x : ℝ) (N : ℕ)
    (h : ∃ Q : ℕ, 2 ≤ Q ∧ ∀ q : ℕ, Q ≤ q → ∀ p : ℤ,
          (q:ℝ)^(-(N:ℝ)) ≤ |x - (p:ℝ)/q|) :
    Statement x N := by
  obtain ⟨Q,hQ,lo⟩ := h
  have bound : rate x ≤ ((N:ℝ) : EReal) := by
    refine iSup_le fun w => iSup_le fun hw => EReal.coe_le_coe ?_
    by_contra! hgt
    obtain ⟨q, ⟨p,_,hp⟩, hq⟩ := (hw.and_eventually (eventually_ge_atTop Q)).exists
    have h1 : 1 < (q:ℝ) := by exact_mod_cast (show 1 < q from hQ.trans hq)
    have hx := Real.rpow_lt_rpow_of_exponent_lt h1 (neg_lt_neg hgt)
    exact (lo q hq p).not_gt (hp.trans hx)
  refine ⟨⟨Q,hQ,?_⟩,bound,bound.trans_lt (EReal.coe_lt_top _)⟩
  intro q hq p
  have pos : 0 < (q:ℝ) := by
    exact_mod_cast (show 0 < q from lt_of_lt_of_le (by decide : 0 < 2) (hQ.trans hq))
  have u := lo q hq p
  rw [Real.rpow_neg pos.le,Real.rpow_natCast] at u
  have v := mul_le_mul_of_nonneg_left u (pow_nonneg pos.le N)
  rwa [mul_inv_cancel₀ (pow_pos pos N).ne'] at v

theorem interpret (x : ℝ) (e : ℕ)
    (h : ∃ Q : ℕ, 2 ≤ Q ∧ ∀ q : ℕ, Q ≤ q → ∀ p : ℤ,
        (q:ℝ)^(-((2:ℝ)^e)) ≤ |x - (p:ℝ)/q|) :
    Statement x (magnitude e) := by
  apply test
  unfold magnitude
  rw [Nat.cast_pow,Nat.cast_ofNat]
  exact h

end ExternalCheck
def ExternalCheck.required : Prop :=
    ExternalCheck.Statement (Real.exp 1 + Real.pi) (ExternalCheck.magnitude (3*2^38*10^2782))

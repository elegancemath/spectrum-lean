-- Spectrum. Article I, 27 December 2026. Revised for the calibrated J29 proof.
module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.NumberTheory.Real.Irrational

/- The statement of Theorem 1. The only dependencies of this file are Mathlib imports. -/
@[expose] public noncomputable section
namespace Paper
open Filter

def exponent (x : ℝ) : EReal :=
  ⨆ w : ℝ, ⨆ (_ : ∃ᶠ q : ℕ in atTop, ∃ p : ℤ,
     Nat.Coprime p.natAbs q ∧ |x - (p:ℝ)/q| < q ^ (-w)), (w : EReal)

def TheoremOne : Prop :=
  let x : ℝ := Real.exp 1 + Real.pi
  let C : ℝ := 2^(3*2^38*10^2782 : ℕ)
  (∃ Q : ℕ, 2 ≤ Q ∧ ∀ q : ℕ, Q ≤ q → ∀ p : ℤ, |x - (p:ℝ)/q| ≥ (q:ℝ)^(-C)) ∧
    Irrational x ∧ ((2:ℝ):EReal) ≤ exponent x ∧ exponent x ≤ (C:EReal) ∧
    (2:ℝ)^(2^9281:ℕ) < C ∧ C < (2:ℝ)^(2^9282:ℕ)
end Paper

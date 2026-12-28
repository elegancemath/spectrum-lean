module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.EReal.Basic
public import Mathlib.NumberTheory.Real.Irrational
public import Paper

/-!
# Spectrum: Theorem 1 of Hexagon 2612.10603v1
The endpoint covers all integer numerators (including unreduced fractions) and
sufficiently large natural denominators. The exponent definition separately
requires coprime fractions, and uses the extended-real supremum.
The huge constant is explicit; the denominator threshold is existential.
The strict inequalities bracket the constant, not the irrationality exponent.
-/
@[expose] public noncomputable section
namespace SpectrumPalomar
open Filter

/-- Supremum of the real approximation exponents occurring at arbitrarily large
positive denominators in reduced rational approximations to x. -/
def irrationalityExponent (x : ℝ) : EReal :=
  ⨆ w : ℝ, ⨆ (_ : ∃ᶠ q : ℕ in atTop, ∃ p : ℤ,
    Nat.Coprime p.natAbs q ∧ |x - (p : ℝ) / q| < (q : ℝ) ^ (-w)), (w : EReal)

/-- Explicit endpoint estimate, irrationality, and both bounds on the
irrationality exponent, with the exact bracket on the constant. -/
theorem theoremOne :
    let X : ℝ := Real.exp 1 + Real.pi
    let C : ℝ := (2 : ℝ) ^ (3 * 2^38 * 10^2782 : ℕ)
    (∃ Q : ℕ, 2 ≤ Q ∧ ∀ q : ℕ, Q ≤ q → ∀ p : ℤ,
      |X - (p : ℝ) / q| ≥ (q : ℝ) ^ (-C)) ∧
    Irrational X ∧ ((2 : ℝ) : EReal) ≤ irrationalityExponent X ∧
    irrationalityExponent X ≤ (C : EReal) ∧
    (2 : ℝ) ^ (2^9281 : ℕ) < C ∧ C < (2 : ℝ) ^ (2^9282 : ℕ) := by
  exact Paper.theoremOne

end SpectrumPalomar

#print axioms SpectrumPalomar.theoremOne

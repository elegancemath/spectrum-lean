-- Article I, 27 December 2026. Retain only the unconditional quantitative conclusion.
-- Modified by ELEGANCE J29, 2026-12-27. Reduced log scale and recalibrated bounds.
-- ELEGANCE J28, 26 December 2026. Revised geometry, precision and quantitative parameters.
-- ELEGANCE J22. 2026-12-26. Tightened Braid width, rank, mesh and board scale.
-- ELEGANCE J21. Modified quantitative scales and constants, 2026-12-26.
module
-- ELEGANCE J20. Revised prime batches and quantitative bounds, 2026-12-26.
-- ELEGANCE J19. Modified quantitative bounds, 2026-12-26.
public import Finite25.Statement
/- The exponent bounds for Article I. -/
@[expose] public noncomputable section
namespace ELEGANCEMu
open Filter

def Hit (x w : ℝ) : Prop := ∃ᶠ q : ℕ in atTop, ∃ p : ℤ,
    Nat.Coprime p.natAbs q ∧ |x - (p:ℝ)/q| < q ^ (-w)

def Conclusion : Prop :=
  let x : ℝ := Real.exp 1 + Real.pi
  let C : ℝ := 2^(3*2^38*10^2782 : ℕ)
  Irrational x ∧
  (∃ Q : ℕ, 2 ≤ Q ∧ ∀ q : ℕ, Q ≤ q → ∀ p : ℤ, |x - (p:ℝ)/q| ≥ (q:ℝ)^(-C)) ∧
  ((2:ℝ):EReal) ≤ exponent x ∧ exponent x ≤ (C : EReal)

end ELEGANCEMu

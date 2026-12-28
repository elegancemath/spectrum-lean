-- Modified by ELEGANCE J29, 2026-12-27. Reduced log scale and recalibrated bounds.
-- ELEGANCE J28, 26 December 2026. Revised geometry, precision and quantitative parameters.
-- ELEGANCE J22. 2026-12-26. Tightened Braid width, rank, mesh and board scale.
-- ELEGANCE J21. Modified quantitative scales and constants, 2026-12-26.
module
-- ELEGANCE J20. Revised prime batches and quantitative bounds, 2026-12-26.
-- ELEGANCE J19. Modified quantitative bounds, 2026-12-26.
-- J3. Independent board scale, prime scale and local admission constant.
-- ELEGANCE 2026-12-25. Adaptation for a two-scale proof. See NOTICE.md.
public import Finite25.Statement
public import Finite25.Result

public noncomputable section
namespace ELEGANCEMu
open Filter
theorem reduced (x C : ℝ)
    (h : ∃ Q : ℕ, 2 ≤ Q ∧ ∀ q : ℕ, Q ≤ q → ∀ p : ℤ,
        (q:ℝ)^(-C) ≤ |x - (p:ℝ)/q|) : exponent x ≤ (C : EReal) := by
  obtain ⟨Q,hQ,lo⟩ := h
  refine iSup_le fun w => iSup_le fun hw => EReal.coe_le_coe ?_
  by_contra! hgt
  obtain ⟨q, ⟨p,_,hp⟩, hq⟩ := (hw.and_eventually (eventually_ge_atTop Q)).exists
  have h1 : 1 < (q:ℝ) := by exact_mod_cast (show 1 < q from hQ.trans hq)
  have hx := Real.rpow_lt_rpow_of_exponent_lt h1 (neg_lt_neg hgt)
  exact (lo q hq p).not_gt (hp.trans hx)


private theorem finish (x C : ℝ)
    (h0 : ∀ᶠ q : ℕ in atTop, ∀ p : ℤ, (q:ℝ)^(-C) ≤ |x - (p:ℝ)/q|)
    (irr : Irrational x) :
    (∃ Q : ℕ, 2 ≤ Q ∧ ∀ q : ℕ, Q ≤ q → ∀ p : ℤ, |x - (p:ℝ)/q| ≥ (q:ℝ)^(-C)) ∧
      Irrational x ∧ exponent x ≤ (C : EReal) := by
  obtain ⟨q,hq⟩ := eventually_atTop.mp h0
  have h : ∃ Q : ℕ, 2 ≤ Q ∧ ∀ m : ℕ, Q ≤ m → ∀ p : ℤ,
      (m:ℝ)^(-C) ≤ |x - (p:ℝ)/m| :=
    ⟨max 2 q, le_max_left .., fun m hm => hq m ((le_max_right 2 q).trans hm)⟩
  exact ⟨h,irr,reduced _ _ h⟩

open OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Finite25
open OAI.NumberTheory.Transcendence.Finite25.One
private theorem reveal (s : ℕ)
    (h : let b := amplify s
         let x := Real.exp 1 + Real.pi
         let C := Exponential.Lift.Config.cNew b
         (∀ᶠ q : ℕ in atTop, ∀ p : ℤ, (q:ℝ)^(-C) ≤ |x - (p:ℝ)/q|) ∧
         Irrational x ∧ Finite25.μ x ≤ C ∧ C < Exponential.Lift.Config.cOld b) :
    let b : ℕ := 10*s^124
    let C : ℝ := 2^(3*2^38*(b^2*10^300))
    let x : ℝ := Real.exp 1 + Real.pi
    (∃ Q : ℕ, 2 ≤ Q ∧ ∀ q : ℕ, Q ≤ q → ∀ p : ℤ, |x - (p:ℝ)/q| ≥ (q:ℝ)^(-C)) ∧
      Irrational x ∧ exponent x ≤ (C : EReal) := by
  exact finish _ _ h.1 h.2.1

theorem verified : Goal := reveal (10^10) Fourier.Axis.estimate
#print axioms verified
end ELEGANCEMu

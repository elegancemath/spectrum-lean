-- Article I, 27 December 2026. Project from the shorter conjunction. Claim unchanged.
-- Modified by ELEGANCE J29, 2026-12-27. Reduced log scale and recalibrated bounds.
-- ELEGANCE J28, 26 December 2026. Revised geometry, precision and quantitative parameters.
-- ELEGANCE J22. 2026-12-26. Tightened Braid width, rank, mesh and board scale.
-- ELEGANCE J21. Modified quantitative scales and constants, 2026-12-26.
module
-- ELEGANCE J20. Revised prime batches and quantitative bounds, 2026-12-26.
public import MuAdd.Advance

/- ELEGANCE J20. The constants and the quantifiers of the final claim are visible here. -/
@[expose] public noncomputable section
namespace Compact29
open ELEGANCEMu

def Claim : Prop :=
  let x := Real.exp 1 + Real.pi
  let c : ℝ := 2^(3*2^38*10^2782 : ℕ)
  Irrational x ∧
  (∃ Q : ℕ, 2 ≤ Q ∧ ∀ q : ℕ, Q ≤ q → ∀ p : ℤ, |x - (p:ℝ)/q| ≥ (q:ℝ)^(-c)) ∧
  ((2:ℝ):EReal) ≤ exponent x ∧ exponent x ≤ (c:EReal) ∧
  (2:ℝ)^(2^9281:ℕ) < c ∧ c < (2:ℝ)^(2^9282:ℕ)

set_option exponentiation.threshold 200000 in
private theorem bounds : (2:ℕ)^9243 < (3*10^2782) ∧ (3:ℕ)*10^2782 < 2^9244 := by decide

private theorem sandwich {F : ℕ} (h : (2:ℕ)^9243 < F ∧ F < 2^9244) :
    (2:ℝ)^(2^9281:ℕ) < 2^(2^38*F:ℕ) ∧ (2:ℝ)^(2^38*F:ℕ) < 2^(2^9282:ℕ) := by
  constructor
  · apply pow_lt_pow_right₀ (by norm_num)
    rw [show 9281 = 38+9243 by rfl,pow_add]
    exact Nat.mul_lt_mul_of_pos_left h.1 (by positivity)
  · apply pow_lt_pow_right₀ (by norm_num)
    rw [show 9282 = 38+9244 by rfl,pow_add]
    exact Nat.mul_lt_mul_of_pos_left h.2 (by positivity)

theorem checked : Claim := by
  have H := ELEGANCEMu.closed
  have v := sandwich bounds
  rw [show (2:ℕ)^38*(3*10^2782)=3*2^38*10^2782 by rw [← mul_assoc,mul_comm ((2:ℕ)^38) 3]] at v
  exact ⟨H.1,H.2.1,H.2.2.1,H.2.2.2,v⟩
#print axioms checked
end Compact29

import Paper
open Filter
noncomputable section
namespace IndependentStatement

def irrationalityExponent (x : ℝ) : EReal :=
  ⨆ w : ℝ, ⨆ (_ : ∃ᶠ q : ℕ in atTop, ∃ p : ℤ,
    Nat.Coprime p.natAbs q ∧ |x - (p:ℝ)/q| < (q:ℝ)^(-w)), (w:EReal)

theorem exactStatement :
    let X : ℝ := Real.exp 1 + Real.pi
    let C : ℝ := (2:ℝ)^(3*2^38*10^2782:ℕ)
    (∃ Q : ℕ, 2 ≤ Q ∧ ∀ q : ℕ, Q ≤ q → ∀ p : ℤ,
       |X - (p:ℝ)/q| ≥ (q:ℝ)^(-C)) ∧
      Irrational X ∧ ((2:ℝ):EReal) ≤ irrationalityExponent X ∧
      irrationalityExponent X ≤ (C:EReal) ∧
      (2:ℝ)^(2^9281:ℕ) < C ∧ C < (2:ℝ)^(2^9282:ℕ) := by
  exact Paper.theoremOne
#print axioms exactStatement
#check exactStatement
end IndependentStatement

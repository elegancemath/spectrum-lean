module
public import OAI.NumberTheory.Transcendence.Exponential.Lift.Build
public import OAI.NumberTheory.Transcendence.MatrixApprox.Height
public import Finite25.Degree
public import Finite25.Uniform
public import Finite25.Ratio
public import Finite25.Assemble
public import OAI.MinimalColumn
public import OAI.NumberTheory.Transcendence.Exponential.Lift.Close

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Lift.Config
open Finite25 Probe Drive PolyAction Arith MatrixApprox Layout
open Matrix Filter Real
open scoped Kronecker
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000
variable (P : Config)

theorem rational_mem (f : P.T → Polynomial qbar)
    (hc : ∀ t k, qbar.val ((f t).coeff k) ∈ P.s.K) (q : ℕ) (p : ℤ) (t) :
    qbar.val (P.evalAt f ((q:qbar)/p) t) ∈ P.s.K := by
  rw [evalAt, Polynomial.eval_eq_sum_range,map_sum]
  apply P.s.K.sum_mem
  intro k _
  rw [map_mul,map_pow,map_div₀,map_natCast,map_intCast]
  refine P.s.K.mul_mem (hc t k) ?_
  exact pow_mem (P.s.K.div_mem (natCast_mem _ _) (intCast_mem _ _)) _

def Offered : Prop := ∀ᶠ m : ℕ in atTop, ∃ l : ℕ,
    Nonempty (ContinuationInput P.deck P.s.V P.rep P.cost P.A P.repCost m l)

theorem instruments (hg : P.Offered) :
    ∀ᶠ m : ℕ in atTop, Nonempty (P.Instrument m) := by
  filter_upwards [hg] with m h
  obtain ⟨l,⟨input⟩⟩ := h
  exact ⟨makeGate P.deck P.s.V P.rep input⟩

/-- Conditional bound, with the actual strengthened NoColumn already discharged.
    All hypotheses are fixed before q. This is NOT a proof of existence of P or hg. -/
theorem concluded {D : ℕ} {H μ : ℝ} (hs : 10^10 ≤ P.B.s)
    (f : P.T → Polynomial qbar) (E : P.B.W → ℂ)
    (sep : P.Sep E) (law : P.exactLaw (P.evalAt (P.complexify f) (↑X0 : ℂ)⁻¹) E)
    (field : ∀ t k, qbar.val ((f t).coeff k) ∈ P.s.K)
    (deg : ∀ t, (f t).natDegree ≤ D)
    (hg : ∀ᶠ m : ℕ in atTop, Nonempty (P.Instrument m))
    (hh : 1000*((D*P.degree:ℕ):ℝ) < H) (hc : (P.A:ℝ)*H < μ) :
    Finite25.Bound X0 μ := by
  have hp : 0 < H := by linarith [Nat.cast_nonneg (α:=ℝ) (D*P.degree)]
  have hm : 0 < μ := lt_of_le_of_lt (by positivity) hc
  have ht := length_top hp
  have hstop := finiteStop Instructions.NoColumn.assembled P hs
  filter_upwards [Finite25.input hm,
    P.tuned_uniform f _ sep law hp hc, P.familyX f (P.degree_entries f deg) hh,
    ht.eventually P.familyY, ht.eventually hg, ht.eventually hstop] with q hi hu hx hy hgate no
  intro p
  apply le_of_not_gt
  intro he
  obtain ⟨p0,p6,lo,er⟩ := hi p he
  exact no _ _ (hu _ lo er (P.rational_mem f field q p)) hgate (hx p p0 p6) hy
#print axioms concluded

end OAI.NumberTheory.Transcendence.Exponential.Lift.Config

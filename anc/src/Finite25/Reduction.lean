module
-- ELEGANCE J19. Modified quantitative bounds, 2026-12-26.
public import Finite25.Endpoint
public import Finite25.Spectrum
import all OAI.NumberTheory.Transcendence.Exponential.Lift.Close

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Finite25.One
open Filter Matrix Drive Arith Exponential.Lift Fourier
set_option maxHeartbeats 2500000
set_option synthInstance.maxSize 2048

theorem repSmall (P : Config) : SmallRep P.repCost P.rep := P.complexity

theorem coordinate_ne : x0 ≠ 0 ∧ 1-x0 ≠ 0 := by
  have hx : X0 ≠ 0 := by linarith [span_X0.1]
  have h : (↑X0:ℂ) ≠ 0 := by exact_mod_cast hx
  have hr : r0 ≠ 0 := inv_ne_zero h
  exact ⟨mul_ne_zero (by exact_mod_cast Real.pi_ne_zero) hr,
    by rw [← y0]; exact mul_ne_zero (Complex.exp_ne_zero _) hr⟩

structure Origin where
  independent : AlgebraicIndependent ℚ (point x0)
  D : Derivation ℚ ℂ ℂ
  derivative : D x0 = x0

def Origin.Wit (o : Origin) : W :=
  witness x0 coordinate_ne.1 coordinate_ne.2 o.independent o.D o.derivative

/-- Interface of the first reduction. It is inhabited by Axis.inputs_constructed.
    All fields are fixed before q. No bound on the approximation of X0 is a field. -/
structure Inputs where
  origin : Origin
  S : origin.Wit.Schedule
  hb : S.b = bReport
  K : IntermediateField ℚ ℂ
  [nf : NumberField K]
  V : Vertex K Unit
  hv : V.P.val = Matrix.diagonal (fun _ => ω0)
  θ : qbar
  hθ : qbar.val θ * (2*Complex.I) = 1
  mem : qbar.val θ ∈ K
  Y : ℕ → ℕ
  c : ℕ
  localData : Local S V Y c
  cyclo : Cyclo V localData.pick.I.n
  t : ℕ
  size : LogData.Sizes localData.pick.I.n (S.b^50000) c t Y
  logData : LogData
  chain : logData.ChainData t
  spec : ∀ᶠ m : ℕ in atTop,
    Nonempty (Spectrum
      (logData.loop V localData.pick.config.rep size chain (repSmall localData.pick.config) hv)
      localData.pick.config.repCost m)

attribute [instance] Inputs.nf
theorem conditional (h : Inputs) :
    Bound (Real.exp 1 + Real.pi) Cprime ∧
    Irrational (Real.exp 1 + Real.pi) ∧
    μ (Real.exp 1 + Real.pi) ≤ Cprime ∧ Cprime < Creport := by
  refine if_constructed h.localData h.hb h.hv h.origin.derivative h.θ h.hθ h.mem ?_
  refine ⟨h.t,h.logData.loop h.V h.localData.pick.config.rep h.size h.chain
    (repSmall h.localData.pick.config) h.hv,?_⟩
  filter_upwards [h.spec] with m hm
  exact hm.map (arithmetic _ h.cyclo)

#print axioms conditional
end OAI.NumberTheory.Transcendence.Finite25.One

-- Modified by ELEGANCE J29, 2026-12-27. Reduced log scale and recalibrated bounds.
module
-- ELEGANCE J19. Modified quantitative bounds, 2026-12-26.
-- J3. Independent board scale, prime scale and local admission constant.
-- ELEGANCE 2026-12-25. Adaptation for a two-scale proof. See NOTICE.md.
public import Finite25.Sizes
public import Finite25.Coordinate
import all OAI.NumberTheory.Transcendence.Exponential.Lift.Close
@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Finite25.Fourier
open Drive Curves Curves.Kernel Curves.Continuation MatrixApprox Matrix Finite25.One
open scoped Kronecker
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 2048
variable {n : ℕ} [NeZero n]

namespace Axis
open Fourier.Grid Exponential Exponential.Lift Filter

abbrev H := origin.Wit
def pathChain := Walk.circuit partsU ((show 2 ≤ 800 by decide).trans large)
    (by convert tiny using 1 <;> norm_num) (Walk.imag θ theta member)
theorem mesh_ok : Nonempty (Mesh K pathChain (charge (4*partsU))) :=
  ⟨Walk.mesh _ _ _ _ (bill positive)⟩

theorem concrete {J : Type} [Fintype J] [DecidableEq J]
    (ρ : AGL Unit ℂ →* Matrix J J ℂ) {d b : ℕ} (rep : SmallRep d ρ)
    (hd : 2 ≤ d) (hb : b = bReport) (big : Real.exp 1000 ≤ b)
    (ha : 2 ≤ b^50000) (hn : (b:ℝ)*2^35 ≤ Real.log n) :
    ∀ᶠ m : ℕ in atTop, Nonempty (Spectrum
      (Walk.natural.loop V ρ (sizes hb big ha hn) pathChain rep period) d m) :=
  eventually_spectrum V ρ rep pathChain (Classical.choice mesh_ok) hd
    (sizes hb big ha hn) period

theorem gate_ready {S : H.Schedule}
    (D : Data S V (steps (4*partsU)) (charge (4*partsU))) (hb : S.b = bReport) :
    GateInput D := by
  have hn : (S.b:ℝ)*2^35 ≤ Real.log D.I.n := D.valid.n_low
  let sz := sizes hb D.big D.A2 hn
  refine ⟨4*partsU,Walk.natural.loop V D.config.rep sz pathChain (repSmall _) period,?_⟩
  filter_upwards [concrete D.config.rep (repSmall D.config) D.config.rep_nat hb D.big
    D.A2 hn] with m hm
  exact hm.map (arithmetic _ cyclo)

def Claim : Prop :=
    Bound (Real.exp 1 + Real.pi) Cprime ∧
    Irrational (Real.exp 1 + Real.pi) ∧
    μ (Real.exp 1 + Real.pi) ≤ Cprime ∧ Cprime < Creport

theorem from_local {S : H.Schedule} (hb : S.b = bReport)
    (R : Local S V (steps (4*partsU)) (charge (4*partsU))) : Claim :=
  if_constructed R hb period origin.derivative θ theta member (gate_ready R.pick hb)
end Axis

end OAI.NumberTheory.Transcendence.Finite25.Fourier

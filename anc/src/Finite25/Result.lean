-- Modified by ELEGANCE J29, 2026-12-27. Reduced log scale and recalibrated bounds.
module
-- ELEGANCE J20. Revised prime batches and quantitative bounds, 2026-12-26.
-- ELEGANCE J19. Modified quantitative bounds, 2026-12-26.
-- J3. Independent board scale, prime scale and local admission constant.
-- ELEGANCE 2026-12-25. Adaptation for a two-scale proof. See NOTICE.md.
public import Finite25.Board
public import Finite25.HeightOne
import all OAI.NumberTheory.Transcendence.Exponential.Lift.Close

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Finite25.Fourier
open Drive Curves Curves.Kernel Curves.Continuation MatrixApprox Matrix Finite25.One
open scoped Kronecker
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 2048
variable {n : ℕ} [NeZero n]

namespace Axis
open Exponential Exponential.Displacement Exponential.Displacement.Witness
open Exponential.Probe Arith PolyAction
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 100000000

open Filter
theorem estimate : Claim := by
  have hp : 0 < sReport := Nat.cast_pos (α:=ℝ) |>.mp ((Real.exp_pos 22).trans_le bigS)
  let : NeZero sReport := ⟨hp.ne'⟩
  exact complete rfl rfl mat_limit

open Fourier.Grid

/-- Explicitly discharge all input fields of the earlier conditional result. -/
theorem inputs_constructed : Nonempty One.Inputs := by
  have hp : 0 < sReport := Nat.cast_pos (α:=ℝ) |>.mp ((Real.exp_pos 22).trans_le bigS)
  let : NeZero sReport := ⟨hp.ne'⟩
  obtain ⟨R⟩ := buildLocal rfl rfl mat_limit
  have hb : (chart sReport).b = bReport := rfl
  have hn : ((chart sReport).b:ℝ)*2^35 ≤ Real.log R.pick.I.n := R.pick.valid.n_low
  refine ⟨{ origin := origin, S := chart sReport, hb := hb,
            K := K, V := V, hv := period, θ := θ, hθ := theta, mem := member,
            Y := steps (4*partsU), c := charge (4*partsU), localData := R,
            cyclo := cyclo, t := 4*partsU, size := sizes hb R.big R.A2 hn,
            logData := Walk.natural, chain := pathChain, spec := ?_ }⟩
  exact concrete R.pick.config.rep (repSmall _) R.pick.config.rep_nat hb R.big R.A2 hn

theorem irrational_sum : Irrational (Real.exp 1 + Real.pi) := estimate.2.1

theorem lower_bound :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q:ℝ)^(-Cprime) ≤ |Real.exp 1 + Real.pi - (p:ℝ)/q| := estimate.1

theorem exponent_bound : μ (Real.exp 1 + Real.pi) ≤ Cprime := estimate.2.2.1
theorem improvement : Cprime < Creport := estimate.2.2.2

theorem plain :
    sSup {ν : ℝ | ∃ᶠ q : ℕ in atTop, ∃ p : ℤ, Nat.Coprime p.natAbs q ∧
      |Real.exp 1 + Real.pi - (p:ℝ)/q| < (q:ℝ)^(-ν)} ≤
    (2:ℝ)^(3*2^38*(bReport^2*10^300)) := exponent_bound

#print axioms estimate
#print axioms lower_bound
#print axioms plain

end Axis

end OAI.NumberTheory.Transcendence.Finite25.Fourier

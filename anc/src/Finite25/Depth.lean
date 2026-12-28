module
public import Finite25.Installed
public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Norm
import all OAI.NumberTheory.Transcendence.Exponential.Displacement.Schedule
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
set_option maxHeartbeats 500000
set_option exponentiation.threshold 100000000

open MvPolynomial
open scoped MvPolynomialNorm

lemma depth : H.dBase ≤ 2 := by
  have hd : H.d.totalDegree ≤ 1 := by
    change (1-X key : MvPolynomial Ix ℤ).totalDegree ≤ 1
    exact (totalDegree_sub _ _).trans (by simp)
  have hu (j : Fin H.e) : (H.u j).totalDegree ≤ 1 := by
    change (-X key : MvPolynomial Ix ℤ).totalDegree ≤ 1
    simp
  unfold Witness.dBase
  refine max_le (hd.trans (by decide)) (max_le ?_ ?_)
  · refine Finset.sup_le fun i _ => Finset.sup_le fun j _ => ?_
    induction i using Fin.lastCases with
    | last => rw [seed_top];exact (hu j).trans (by decide)
    | cast i =>
      rw [seed_low,Pi.single_apply]
      split
      · exact hd.trans (by decide)
      · simp
  · refine Finset.sup_le fun i _ => Finset.sup_le fun j _ => ?_
    change (H.d^2).totalDegree ≤ 2
    exact (totalDegree_pow _ _).trans (by omega)


end Axis
end OAI.NumberTheory.Transcendence.Finite25.Fourier

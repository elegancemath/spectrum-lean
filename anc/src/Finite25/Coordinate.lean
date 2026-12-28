module
public import Finite25.BasePoint
public import OAI.NumberTheory.Transcendence.Exponential.ME.Estimates
public import OAI.NumberTheory.Transcendence.Exponential.ME.Lindemann
public import OAI.NumberTheory.Transcendence.Exponential.ME.RankProof

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Finite25.Fourier
open Drive Curves Curves.Kernel Curves.Continuation MatrixApprox Matrix Finite25.One
open scoped Kronecker
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 2048
variable {n : ℕ} [NeZero n]

namespace Axis
open Exponential.ME

theorem tate : TateSeparation :=
  TateSeparation.assemblyStep Rank.assemblyStep ArcEstimates.assemblyStep
    (Auxiliary.assemblyStep HeightInput.assemblyStep AuxEstimates.assemblyStep)

theorem ratio_trans : Transcendental ℚ (2 * (Real.pi:ℂ) * Complex.I * Complex.exp (-1)) := by
  let z := 2 * (Real.pi:ℂ) * Complex.I * Complex.exp (-1)
  have h : Separated z := by simpa [z] using tate (-1)
  intro alg
  let a : qbar := ⟨z, alg.isIntegral⟩
  obtain ⟨C,_,bound⟩ := h (minpoly ℚ a).natDegree
  have q := bound a le_rfl
  change Real.exp _ ≤ ‖z - z‖ at q
  rw [sub_self,norm_zero] at q
  exact (Real.exp_pos _).not_ge q

theorem coordinate : Transcendental ℚ x0 := by
  intro hx
  have he : 2 * (Real.pi:ℂ) * Complex.I * Complex.exp (-1) =
      2 * Complex.I * x0 / (1-x0) := by
    rw [← y0,Complex.exp_neg]
    have hz : r0 ≠ 0 := right_ne_zero_of_mul coordinate_ne.1
    unfold x0
    field_simp
  apply ratio_trans
  rw [he]
  have hm : x0 ∈ qbar := hx.isIntegral
  have hi : Complex.I ∈ qbar := iIntegral
  have hf := qbar.div_mem (qbar.mul_mem (qbar.mul_mem (by norm_num : (2:ℂ) ∈ qbar) hi) hm) (qbar.sub_mem qbar.one_mem hm)
  exact (show IsIntegral ℚ _ from hf).isAlgebraic

def origin : Origin := basis coordinate
end Axis

end OAI.NumberTheory.Transcendence.Finite25.Fourier

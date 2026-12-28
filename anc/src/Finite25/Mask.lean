module
public import Finite25.Samples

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

variable (S : H.Schedule) (sj : S.J + 1 ≤ S.b)
include sj
lemma activate (p : Nat.Primes) : (One.seed V S sj).Activates (1 : (ZMod p)ˣ) := by
  intro i j
  funext a
  by_cases e : a = j
  · subst a
    simp [One.seed,mulVec,dotProduct,evalVec_prod]
    exact Finset.mem_univ _
  · simp [One.seed,mulVec,dotProduct,e]

lemma select (p : Nat.Primes) (r : S.board.I none → ZMod p) (j : S.board.I none) :
    r ᵥ* ((One.seed V S sj).M none j).map (Int.castRingHom (ZMod p)) =
       Pi.single (register S none j) (r j) := by
  funext m
  change Mon Unit S.J at m
  simp [One.seed,vecMul,dotProduct,Pi.single_apply,Matrix.map_apply,Matrix.of_apply]

variable (p : Nat.Primes)
omit sj in
lemma diagonal (σ : GK K) :
    (V.galMod p.val σ)⁻¹.val = Matrix.diagonal (fun _ => (modCyc p.val σ.val)⁻¹.val) := by
  rw [← map_inv,←map_inv]
  ext a b
  cases a;cases b
  rw [Matrix.diagonal_apply_eq]
  exact (cyclo σ⁻¹)

lemma transport (σ : GK K) (v : H.Lane none → ZMod p) (z : Ix → ZMod p) :
    (One.seed V S sj).Rel σ 1 none (pointRow S.J z v)
      (pointRow S.J ((modCyc p.val σ.val)⁻¹.val • z) v) := by
  intro j
  rw [select S sj p,select S sj p]
  change _ ᵥ* affMat S.J (V.galMod p.val σ)⁻¹.val 0 = (↑(1 : (ZMod p)ˣ) : ZMod p) • _
  rw [diagonal, affMat_diagonal, Units.val_one,one_smul]
  funext m
  rw [vecMul_diagonal,Pi.single_apply,Pi.single_apply]
  split
  · subst m
    rcases j with ⟨j,k⟩
    rw [pointRow_apply,pointRow_apply,evalVec_smul,evalVec_prod (σ:=Unit)]
    rw [Fintype.prod_unique]
    simp only [register,Finsupp.single_eq_same]
    ring
  · exact zero_mul _

end Axis

end OAI.NumberTheory.Transcendence.Finite25.Fourier

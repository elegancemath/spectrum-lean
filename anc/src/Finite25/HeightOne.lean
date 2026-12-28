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
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 100000000

open MvPolynomial
open scoped MvPolynomialNorm

lemma baseNorm : ‖H.d‖ ≤ 2 := by
  change ‖(1-X key : MvPolynomial Ix ℤ)‖ ≤ 2
  exact (norm_sub_le ..).trans (by rw [norm_one, MvPolynomial.norm_X];norm_num)

lemma sum_square {A : Type} [NormedCommRing A] [NormOneClass A] (a : A) (h : ‖a‖ ≤ 2) :
    ∑ _ : Fin 1, ‖a ^ 2‖ ≤ 4 := by
  rw [Fin.sum_univ_one]
  have h2 : ‖a‖ ^ 2 ≤ (2:ℝ)^2 := pow_le_pow_left₀ (norm_nonneg _) h _
  exact (norm_pow_le a 2).trans (h2.trans (by norm_num))

lemma base_matrix (i : Fin H.e) : ∑ j, ‖H.c i j‖ ≤ 4 :=
  sum_square H.d baseNorm

lemma base_seed (i : Fin (H.e+1)) (j : Fin H.e) : ‖H.seed i j‖ ≤ 4 := by
  induction i using Fin.lastCases with
  | last =>
    rw [seed_top]
    change ‖(-X key : MvPolynomial Ix ℤ)‖ ≤ 4
    rw [norm_neg,MvPolynomial.norm_X];norm_num
  | cast i =>
    rw [seed_low,Pi.single_apply]
    split
    · exact baseNorm.trans (by norm_num)
    · simp

lemma mat_limit (J N l b : ℕ) (hl : l ≤ N) (hb : (N+1)*5 ≤ b)
    (i : H.Island) (w : H.Space J N) (j : H.Arg J i) :
    |(H.mat J N l i w j : ℝ)| ≤ Real.exp b := by
  have h4 : 4 ≤ Real.exp 4 := by linarith [Real.add_one_le_exp 4]
  rw [← Int.norm_eq_abs]
  refine (H.mat_bound_of_column (B:=Real.exp 4 ^ (N+1)) (by positivity) l
    (H.column_bound (Real.exp_pos 4).le (baseNorm.trans (by linarith))
      (fun i => (base_matrix i).trans h4)
      (fun i j => (base_seed i j).trans h4) hl) i w j).trans ?_
  rw [← Real.exp_nat_mul]
  refine (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _) (by positivity)).trans ?_
  rw [← Real.exp_add,Real.exp_le_exp]
  push_cast
  have h1 : (l:ℝ) ≤ N := by exact_mod_cast hl
  have h2 : ((N:ℝ)+1)*5 ≤ b := by exact_mod_cast hb
  linarith

end Axis

end OAI.NumberTheory.Transcendence.Finite25.Fourier

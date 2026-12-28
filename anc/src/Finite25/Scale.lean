-- ELEGANCE J28, 26 December 2026. Revised geometry, precision and quantitative parameters.
-- ELEGANCE J22. 2026-12-26. Tightened Braid width, rank, mesh and board scale.
-- ELEGANCE J21. Modified quantitative scales and constants, 2026-12-26.
module
-- ELEGANCE J19. Modified quantitative bounds, 2026-12-26.
-- J3. Independent board scale, prime scale and local admission constant.
-- ELEGANCE 2026-12-25. Adaptation for a two-scale proof. See NOTICE.md.
public import Finite25.Installed
import OAI.NumberTheory.Transcendence.Arith.Scl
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

open Real

def cost : ℕ := 125
lemma bigS : exp 22 ≤ sReport := by
  have hh : exp 22 ≤ (2:ℝ)^33 := by
    rw [← le_log_iff_exp_le (by positivity),log_pow]
    push_cast
    linarith [Real.log_two_gt_d9]
  exact hh.trans (by norm_num [sReport])

lemma upperS : log (sReport : ℝ) ≤ 24 := by
  have hp : 0 < (sReport : ℝ) := (exp_pos _).trans_le bigS
  refine (Real.log_le_log hp (show (sReport:ℝ) ≤ (2:ℝ)^34 by norm_num [sReport])).trans ?_
  rw [log_pow]
  push_cast
  linarith [Real.log_two_lt_d9]

lemma ample {s : ℕ} (hs : s=sReport) : Board.Narrow cost s H.e := by
  rw [hs]
  change Board.Narrow 125 sReport 1
  constructor
  · norm_num [sReport]
  · decide
  · norm_num [Board.width, Board.tauPrime, sReport]
    linarith [Real.log_two_gt_d9]
  · have hp : 0 < (sReport : ℝ) := (exp_pos _).trans_le bigS
    rw [← log_le_iff_le_exp (by positivity),log_pow,log_pow,Board.tauPrime]
    push_cast
    linarith only [upperS]

structure Plan (s : ℕ) : Prop where
  big : exp 1000 ≤ amplify s
  high : 10^10 ≤ s
  stride : 10^10 ≤ s^1
  limit : amplify s ≤ s^125
  size : s^92*s^1+2+3*s^124 ≤ amplify s
  sj : 3*s^124+1 ≤ amplify s
  gap : 1*((s^92*s^1+2+1)*2)*(s^31+1) ≤ 3*s^124
  ticks : 3*(3*s^124+(s^92*s^1+2+1)*2 + 1) ≤ amplify s
  exp_ok : (s^92*s^1+2+1)*5 ≤ amplify s
  small : ((amplify s:ℝ)^102) ≤ exp Board.tauPrime

lemma margins (a z : ℕ) (h1 : 100 ≤ z) (h2 : z ≤ a) :
    (a+2+3*(a*z) ≤ 10*(a*z)) ∧ (3*(a*z)+1 ≤ 10*(a*z)) ∧
    (1*((a+2+1)*2)*(z+1) ≤ 3*(a*z)) ∧
    (3*(3*(a*z)+(a+2+1)*2+1) ≤ 10*(a*z)) ∧ (a+2+1)*5 ≤ 10*(a*z) := by
  have h : 100*a ≤ a*z := by rw [mul_comm]; exact Nat.mul_le_mul_left a h1
  refine ⟨?_,?_,?_,?_,?_⟩ <;> linarith

lemma setup {s : ℕ} (hs : s=sReport) : Plan s := by
  have ht : exp 22 ≤ s := hs.symm ▸ bigS
  have hp : 0 < (s:ℝ) := (exp_pos _).trans_le ht
  have hx : 10^10 ≤ s := by rw [hs];decide
  have hz : 100 ≤ s^31 := le_trans (by omega : 100 ≤ s) (Nat.le_self_pow (by decide) _)
  have hv : s^31 ≤ s^92*s^1 := (Nat.pow_le_pow_right (by omega : 0<s) (by decide :31≤92)).trans (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _))
  have hh := margins _ _ hz hv
  have hu : s^92*s^1*s^31 = s^124 := by rw [←pow_add,←pow_add]
  rw [hu] at hh
  have hl : amplify s ≤ s^125 := by
    rw [show 125=124+1 by decide,pow_succ',amplify]
    exact Nat.mul_le_mul_right _ (by omega)
  have home : 1 ≤ (amplify s:ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt (show 0 < amplify s by unfold amplify; have : 0 < s := (by omega); positivity))
  refine ⟨?_,hx,?_,hl,hh.1,hh.2.1,hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2,?_⟩
  · have hpow : exp 1000 ≤ (s:ℝ)^124 := by
      rw [← le_log_iff_exp_le (by positivity),log_pow]
      push_cast
      linarith only [(le_log_iff_exp_le hp).mpr ht]
    refine hpow.trans ?_
    rw [amplify,Nat.cast_mul,Nat.cast_pow]
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  · simpa only [pow_one] using hx
  · have hr := (ample hs).room
    refine le_trans ?_ hr
    exact (pow_le_pow_right₀ home (show 102 ≤ 10610 by decide)).trans
      (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hl : (amplify s:ℝ) ≤ (s:ℝ)^125) _)
end Axis
end OAI.NumberTheory.Transcendence.Finite25.Fourier

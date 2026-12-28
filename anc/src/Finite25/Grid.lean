-- Modified by ELEGANCE J29, 2026-12-27. Reduced log scale and recalibrated bounds.
-- ELEGANCE J28, 26 December 2026. Revised geometry, precision and quantitative parameters.
-- ELEGANCE J22. 2026-12-26. Tightened Braid width, rank, mesh and board scale.
-- ELEGANCE J21. Modified quantitative scales and constants, 2026-12-26.
module
-- ELEGANCE J19. Modified quantitative bounds, 2026-12-26.
-- J3. Independent board scale, prime scale and local admission constant.
-- ELEGANCE 2026-12-25. Adaptation for a two-scale proof. See NOTICE.md.
public import Finite25.Diamond
public import Finite25.Reduction
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Finite25.Fourier
open Drive Curves Curves.Kernel Curves.Continuation MatrixApprox Matrix Finite25.One
open scoped Kronecker
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 2048
variable {n : ℕ} [NeZero n]

namespace Grid
set_option exponentiation.threshold 100000177
open Real

scoped notation "partsU" => (42000000:ℕ)
def charge (t : ℕ) := 2^(t+100)
def steps (t B : ℕ) := 2^(2*t)*B

lemma large : 800 ≤ partsU := by decide
lemma priceStep (s t e a : ℕ) (hh : 2^a ≤ s) (hu : t+100 ≤ a*e) :
    charge t ≤ 10*s^e := by
  have lo : (2:ℕ)^(a*e) ≤ s^e := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hh _
  exact (Nat.pow_le_pow_right (by decide : 0 < 2) hu).trans
      (lo.trans (Nat.le_mul_of_pos_left _ (by decide)))
lemma primeBase (s : ℕ) (hh : 2^33 ≤ s) : (2:ℕ)^(33*124) ≤ amplify s := by
  rw [pow_mul,amplify]
  exact (Nat.pow_le_pow_left hh 124).trans (Nat.le_mul_of_pos_left _ (by decide))
lemma primeHigh (s : ℕ) (hs : 0 < s) (h : log s ≤ 24) : log (amplify s) ≤ 3000 := by
  rw [amplify,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow,log_mul (by positivity) (by positivity),log_pow]
  push_cast
  linarith only [h,log_le_self (by norm_num : (0:ℝ) ≤ 10)]

lemma lowB : (2:ℕ)^(33*124) ≤ bReport := primeBase sReport (by decide)

lemma highB : log bReport ≤ 3000 := by
  apply primeHigh sReport (by decide)
  apply (log_le_log (by norm_num [sReport]) (by norm_num [sReport] : (sReport:ℝ) ≤ 2^34)).trans
  rw [log_pow]
  push_cast
  linarith only [log_two_lt_d9]

lemma bigB : 2^41 ≤ bReport := (Nat.pow_le_pow_right (by decide : 0<2) (by decide : 41 ≤ 33*124)).trans lowB
lemma twoB : 2 ≤ bReport := le_trans (by decide : 2 ≤ 2^41) bigB

lemma stepPow {b l n t : ℕ} (h : 2^l ≤ b) (hn : n ≤ l*t) : 2^n ≤ b^t := by
  refine (Nat.pow_le_pow_right (by decide : 0<2) hn).trans ?_
  rw [pow_mul]
  exact Nat.pow_le_pow_left h _

lemma stepCharge {b l t e : ℕ} (h : 2^l ≤ b) (hn : t+100 ≤ l*e) : charge t ≤ b^e :=
  stepPow h hn
lemma cheap : charge (4*partsU) ≤ bReport^42000 :=
  stepCharge lowB (by decide)

lemma tiny : (3/2:ℝ)/(partsU:ℝ) ≤ exp (-(137/8)) := by
  have h : exp 17 ≤ (2.72:ℝ)^17 := by
    rw [show (17:ℝ) = ↑(17:ℕ) * 1 by norm_num,Real.exp_nat_mul]
    exact pow_le_pow_left₀ (exp_pos _).le (by linarith only [exp_one_lt_d9]) _
  have u : exp (1/8) ≤ 8/7 := by
    have lo := Real.add_one_le_exp (-(1/8))
    rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)] at lo
    linarith
  have w : exp (137/8) ≤ (2.72:ℝ)^17 * (8/7) := by
    rw [show (137/8:ℝ) = 17+1/8 by norm_num,exp_add]
    exact mul_le_mul h u (exp_pos _).le (by positivity)
  rw [exp_neg, ← one_div, le_div_iff₀ (exp_pos _)]
  refine le_trans (mul_le_mul_of_nonneg_left w (by positivity)) ?_
  norm_num
lemma bill_param (t : ℕ) (h : 100*(t+1)^2 ≤ 2^100) :
    100*(t+1)^2*2^t ≤ charge t := by
  unfold charge
  rw [add_comm t 100, pow_add]
  exact Nat.mul_le_mul_right _ h
lemma bill (_h : 1 ≤ 4*partsU) :
    100*(4*partsU+1)^2*2^(4*partsU) ≤ charge (4*partsU) :=
  bill_param (4*partsU) (by decide)

lemma two {t : ℕ} (_h : 1 ≤ t) : 2 ≤ charge t := by
  have H : t+100 < 2^(t+100) := Nat.lt_two_pow_self
  unfold charge
  omega

lemma tiles {t B : ℕ} (h : 1 ≤ t) (hb : 2 ≤ B) :
    0 < width (steps t) B ∧ width (steps t) B ≤ B^(charge t) := by
  unfold width stepCap steps
  obtain ⟨l,r⟩ : 0 < B ∧ 1 ≤ B := by omega
  refine ⟨by positivity,?_⟩
  calc
    _ = 2^(4+(2*t)*20)*B^22 := by rw [pow_add,pow_mul (2:ℕ) (2*t) 20,mul_pow];ring
    _ ≤ B^(4+(2*t)*20)*B^22 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb _)
    _ ≤ _ := by
      rw [← pow_add]
      apply Nat.pow_le_pow_right l
      unfold charge
      rw [pow_add]
      have H : t < 2^t := Nat.lt_two_pow_self
      norm_num
      omega
lemma exactWidth (B t : ℕ) :
    width (steps t) B = 2^(4+(2*t)*20)*B^22 := by
  unfold width stepCap steps
  rw [pow_add,pow_mul (2:ℕ) (2*t) 20,mul_pow];ring

lemma boundedWidth {t B : ℕ} (h : 4+(2*t)*20+22 ≤ bReport) (hb : 2 ≤ B) :
    0 < width (steps t) B ∧ width (steps t) B ≤ B^bReport := by
  rw [exactWidth]
  have hh : 0 < B := by omega
  refine ⟨by positivity,?_⟩
  refine (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hb _)).trans ?_
  rw [←pow_add]
  exact Nat.pow_le_pow_right hh h

lemma widthAt {B t A : ℕ} (h : 4+(2*t)*20 ≤ 33*124*50000*38)
    (hl : 2^(33*124*50000) ≤ A) (hu : B ≤ A) : width (steps t) B ≤ A^60 := by
  have h1 := stepPow hl h
  rw [exactWidth,show 60=38+22 by rfl,pow_add A]
  exact Nat.mul_le_mul h1 (Nat.pow_le_pow_left hu 22)

lemma smallWidth {b B : ℕ} (hb : b = bReport) (hu : B ≤ b^50000) :
    width (steps (4*partsU)) B ≤ (b^50000)^60 := by
  rw [hb] at hu ⊢
  exact widthAt (by decide) (stepPow lowB le_rfl) hu

lemma useWidth {b B : ℕ} (hb : b = bReport) (hu : 2 ≤ B) :
    0 < width (steps (4*partsU)) B ∧ width (steps (4*partsU)) B ≤ B^b := by
  rw [hb]
  exact boundedWidth (le_trans (by decide : 4+(2*(4*partsU))*20+22 ≤ 2^41) bigB) hu

end Grid

end OAI.NumberTheory.Transcendence.Finite25.Fourier

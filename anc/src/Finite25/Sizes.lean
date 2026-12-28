-- Modified by ELEGANCE J29, 2026-12-27. Reduced log scale and recalibrated bounds.
module
-- ELEGANCE J19. Modified quantitative bounds, 2026-12-26.
-- ELEGANCE 2026-12-25. Adaptation for a two-scale proof. See NOTICE.md.
public import Finite25.Grid
import OAI.NumberTheory.Transcendence.Arith.Scl
@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Finite25.Fourier
open Drive Curves Curves.Kernel Curves.Continuation MatrixApprox Matrix Finite25.One
open scoped Kronecker
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 2048
variable {n : ℕ} [NeZero n]

namespace Grid
open Real
lemma scale {t B : ℕ} (ht : 1 ≤ t) (hb : 2 ≤ B) (hr : 1000*radiusK ≤ 2^t) :
    2*(B:ℝ) ≤ steps t B ∧ 1000*overhead (4*100)*((t:ℝ)+1) ≤ steps t B ∧
    1000*radiusK*2^t ≤ steps t B := by
  have htn : t+1 ≤ (2:ℕ)^t := Nat.lt_two_pow_self
  have ht' : (t:ℝ)+1 ≤ 2^t := by exact_mod_cast htn
  have hr' : 1000*radiusK ≤ 2^t := hr
  have hb' : 1 ≤ (B:ℝ) := by exact_mod_cast (by omega : 1 ≤ B)
  have hm : 2 ≤ (2:ℝ)^(2*t) := le_self_pow₀ (by norm_num) (by omega)
  unfold steps
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  refine ⟨mul_le_mul_of_nonneg_right hm (by positivity),?_⟩
  rw [two_mul,pow_add]
  have y := le_mul_of_one_le_right (by positivity : 0 ≤ (2:ℝ)^t*2^t) hb'
  have aux : 0 ≤ 1000*overhead (4*100) := by unfold overhead;positivity
  have hcmp : overhead (4*100) ≤ radiusK := le_max_right _ _
  exact ⟨(mul_le_mul (by linarith : 1000*overhead (4*100) ≤ 2^t) ht' (by positivity)
    (by positivity)).trans y,(mul_le_mul_of_nonneg_right hr' (by positivity)).trans y⟩

lemma room {b : ℕ} (hb : b = bReport) (he : Real.exp 1000 ≤ b)
    (hn : (b:ℝ)*2^35 ≤ log n) : (b^50000)^60 ≤ n := by
  have hp := NeZero.pos n
  have hb1 : (1:ℝ) ≤ b := (one_le_exp (by norm_num)).trans he
  have bp : 0 < (b:ℝ) := by linarith only [hb1]
  have hl : log b ≤ 3000 := by rw [hb]; exact highB
  apply (Nat.cast_le (α:=ℝ)).mp
  rw [Nat.cast_pow,Nat.cast_pow,← Real.log_le_log_iff (pow_pos (pow_pos bp 50000) 60) (Nat.cast_pos.mpr hp),log_pow,log_pow]
  push_cast
  linarith only [hl,hb1,hn]

lemma positive : 1 ≤ 4*partsU := by
  have h := large
  exact (show 1 ≤ 4*800 by decide).trans (Nat.mul_le_mul_left _ h)


set_option exponentiation.threshold 2100 in
lemma radius_time : 1000*radiusK ≤ (2:ℝ)^(4*partsU) := by
  refine le_trans (b := (2:ℝ)^2000) ?_ (pow_le_pow_right₀ (by norm_num) (by decide))
  rw [radiusK,overhead,max_eq_right (by norm_num : (2:ℝ) ≤ (4*100:ℝ)^200)]
  norm_num

theorem sizes {b : ℕ} (hb : b = bReport) (h : exp 1000 ≤ b)
    (twoA : 2 ≤ b^50000) (hn : (b:ℝ)*2^35 ≤ log n) :
    LogData.Sizes n (b^50000) (charge (4*partsU)) (4*partsU) (steps (4*partsU)) where
  two := twoA
  cost := two positive
  tiles B hB hB' := by
    have H := tiles positive hB
    exact ⟨H.1,(smallWidth hb hB').trans (room hb h hn),H.2⟩
  scale _ hB _ := scale positive hB radius_time
end Grid

end OAI.NumberTheory.Transcendence.Finite25.Fourier

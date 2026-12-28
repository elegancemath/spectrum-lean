-- Modified by ELEGANCE J29, 2026-12-27. Reduced log scale and recalibrated bounds.
module
-- ELEGANCE J19. Modified quantitative bounds, 2026-12-26.
-- J3. Independent board scale, prime scale and local admission constant.
-- ELEGANCE 2026-12-25. Adaptation for a two-scale proof. See NOTICE.md.
public import Finite25.Scale
public import Mathlib.NumberTheory.Chebyshev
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

open Real Finset
def logSize : ℕ := 2^35
lemma counts {s : ℕ} (hs : s=logSize) :
    3 * exp s ≤ Nat.primeCounting ⌊exp (2*s)⌋₊ := by
  have h : (100:ℝ) ≤ s := by rw [hs,logSize];norm_num
  have h1 : 1 < exp (2*s) := one_lt_exp_iff.mpr (by linarith)
  have h2 : 100 * (s:ℝ) ≤ exp s := by
    rw [hs,logSize,← log_le_iff_le_exp (by positivity),log_mul (by norm_num) (by positivity),Nat.cast_pow,Nat.cast_ofNat,log_pow]
    push_cast
    linarith [Real.log_le_self (by norm_num : (0:ℝ) ≤ 100),Real.log_two_lt_d9]
  have he : exp (2*s) = exp s * exp s := by rw [two_mul,exp_add]
  refine le_trans ?_ (Chebyshev.pi_ge' h1)
  rw [log_exp,le_div_iff₀ (by linarith)]
  have lg : log (exp (2*s)+2) ≤ 2*s+2 := by
    rw [log_le_iff_le_exp (by positivity),exp_add]
    nlinarith [add_one_le_exp 2]
  have hb := mul_le_mul_of_nonneg_left (by linarith [log_two_gt_d9] : (1:ℝ)/2 ≤ log 2)
    (sub_nonneg.mpr h1.le)
  rw [he] at lg hb ⊢
  nlinarith [mul_le_mul_of_nonneg_right h2 (exp_pos s).le]

lemma slots {s : ℕ} (hs : s=sReport) :
    (Fintype.card (Board.LeanIndex (amplify s) s) : ℝ) ≤ exp Board.tauPrime := by
  rw [← Nat.card_eq_fintype_card]
  have z := setup hs
  refine le_trans ?_ z.small
  have h := z.big
  have h3 : 3 ≤ (amplify s : ℝ) := by scl only [h]
  have h31 : (s:ℝ)^31 ≤ amplify s := by
    have hi : 1 ≤ (s:ℝ) := by rw [hs]; norm_num [sReport]
    rw [amplify,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow]
    exact (pow_le_pow_right₀ hi (by decide)).trans (le_mul_of_one_le_left (by positivity) (by norm_num))
  exact (Board.card_index_le h3 h31).trans (pow_le_pow_right₀ (by linarith only [h3]) (by decide))

def pool (s : ℕ) :=
  Nat.primesLE ⌊exp (2*s)⌋₊ \ Finset.range (⌊exp s⌋₊+1)

lemma supply {s : ℕ} (hs : s=sReport) :
    ∃ p : Board.LeanIndex (amplify s) s → Nat.Primes, Function.Injective p ∧
      ∀ i, Real.log (p i : ℕ) ∈ Set.Icc Board.tauPrime (2*Board.tauPrime) := by
  have hc : Fintype.card (Board.LeanIndex (amplify s) s) ≤ Fintype.card (pool logSize) := by
    rw [Fintype.card_coe]
    refine le_trans ?_ (Finset.le_card_sdiff _ _)
    apply Nat.le_sub_of_add_le
    rw [Finset.card_range,Nat.primesLE_card_eq_primeCounting]
    apply Nat.cast_le (α:=ℝ) |>.mp
    rw [Nat.cast_add,Nat.cast_add,Nat.cast_one]
    have he : (logSize:ℝ) = Board.tauPrime := by norm_num [logSize,Board.tauPrime]
    have hv := slots hs
    rw [← he] at hv
    linarith [counts (s:=logSize) rfl,hv,Nat.floor_le (exp_pos logSize).le,Real.one_le_exp_iff.mpr
      (Nat.cast_nonneg (α:=ℝ) logSize)]
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le hc
  have good (i) := Finset.mem_sdiff.mp (f i).property
  let p (i) : Nat.Primes := ⟨(f i).val,Nat.prime_of_mem_primesLE (good i).1⟩
  refine ⟨p, fun i j e => f.injective (Subtype.ext (congrArg (fun a : Nat.Primes => a.val) e)), fun i => ?_⟩
  have h1 := Nat.le_of_mem_primesLE (good i).1
  have h2 := Nat.le_of_not_lt (mt Finset.mem_range.mpr (good i).2)
  have hp : 0 < ((p i).val:ℝ) := Nat.cast_pos.mpr (p i).2.pos
  rw [← show (logSize:ℝ) = Board.tauPrime by norm_num [logSize,Board.tauPrime]]
  rw [Set.mem_Icc,le_log_iff_exp_le hp,log_le_iff_le_exp hp]
  exact ⟨(Nat.lt_of_floor_lt h2).le,(Nat.le_floor_iff (exp_pos _).le).mp h1⟩

end Axis

end OAI.NumberTheory.Transcendence.Finite25.Fourier

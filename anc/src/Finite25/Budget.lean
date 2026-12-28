module
public import Finite25.Spectrum
public import Finite25.Denom
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Finite25.Fourier
open Drive Curves Curves.Kernel Curves.Continuation MatrixApprox Matrix Finite25.One
open scoped Kronecker
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 2048
variable {n : ℕ} [NeZero n]

open Arith Real
def B (M : ℕ) : ℝ := 2^M
theorem bp (M : ℕ) : 0 < B M := by unfold B; positivity
theorem b1 (M : ℕ) : 1 ≤ B M := one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)
def delta (u t M n d : ℕ) := u^(t*M) * n^(4*M+1) * (denom M d)^2

theorem dp {u : ℕ} (hu : 0 < u) (t M d : ℕ) : 0 < delta u t M n d := by
  have hn := NeZero.pos n
  have he := denom.pos M d
  unfold delta
  positivity

def price (n d A c m : ℕ) := (c:ℝ)*m*log ((n:ℝ)*d*A)

private lemma aux {n d A : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) (ha : 2 ≤ A) :
    1 ≤ log ((n:ℝ)*d*A) ∧ log (n:ℝ) ≤ log ((n:ℝ)*d*A) ∧
    log (d:ℝ) ≤ log ((n:ℝ)*d*A) := by
  have n1 : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have d1 : 2 ≤ (d:ℝ) := by exact_mod_cast hd
  have a1 : 2 ≤ (A:ℝ) := by exact_mod_cast ha
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity)]
  have h1 := Real.log_nonneg n1
  have h2 := Real.log_le_log (by norm_num) d1
  have h3 := Real.log_le_log (by norm_num) a1
  refine ⟨?_,?_,?_⟩ <;> linarith [log_two_gt_d9]

private lemma scalar_budget {m t L z x y w : ℝ} (ht : 0 ≤ t) (hm : 1 ≤ m)
    (hl : 1 ≤ L) (hu : z ≤ t) (hn : x ≤ L) (hd : y ≤ 7*m*(1+L))
    (hw : w ≤ 1) :
    t*m*z+(4*m+1)*x+2*y+(2*t+8)*(m*w) ≤ 100*(t+1)^2*m*L := by
  have h₁ : t*m*z ≤ t*m*(t*L) := by
    exact mul_le_mul_of_nonneg_left (hu.trans (le_mul_of_one_le_right ht hl)) (by positivity)
  have h₂ : (4*m+1)*x ≤ 5*m*L := by
    exact (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 4*m+1)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have h₃ : y ≤ 7*m*(2*L) := hd.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))
  have h₄ : (2*t+8)*(m*w) ≤ (2*t+8)*(m*L) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hw.trans hl) (by positivity))
      (by positivity)
  linarith only [h₁,h₂,h₃,h₄,show 0 ≤ m*L by positivity,
    show 0 ≤ t^2*m*L by positivity,show 0 ≤ t*m*L by positivity]

theorem price_bound {m u t d A c : ℕ} (hu : 0 < u) (hs : log u ≤ t)
    (hd : 2 ≤ d) (ha : 2 ≤ A) (hm : 1 ≤ m) (hc : 100*(t+1)^2*2^t ≤ c) :
    (delta u t (len m t) n d : ℝ)*B (len m t)^(2*t+8) ≤ exp (price n d A c m) := by
  let M := len m t
  have hn := NeZero.pos n
  have hl : 1 ≤ M := by
    unfold M
    rw [len_eq]
    exact Nat.mul_pos (by positivity) hm
  have hm' : 1 ≤ (M:ℝ) := by exact_mod_cast hl
  have hD := denom.pos M d
  obtain ⟨l1,l2,l3⟩ := aux hn hd ha
  have hden := (denom.log_bound M d).trans
    (mul_le_mul_of_nonneg_left (add_le_add_right l3 (1:ℝ)) (by positivity))
  change (delta u t M n d : ℝ) * (2^M:ℝ)^(2*t+8) ≤ _
  apply (Real.log_le_iff_le_exp (by unfold delta; positivity)).mp
  unfold delta
  simp only [Nat.cast_mul, Nat.cast_pow]
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  simp only [Real.log_pow]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  refine (scalar_budget (Nat.cast_nonneg t) hm' l1 hs l2 hden
    (show log 2 ≤ 1 by linarith [log_two_lt_d9])).trans ?_
  unfold price M
  rw [len_eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  have hc' : (100:ℝ)*((t:ℝ)+1)^2*2^t ≤ c := by exact_mod_cast hc
  rw [← mul_assoc _ _ (m:ℝ)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc' (by positivity))
    (zero_le_one.trans l1)

end OAI.NumberTheory.Transcendence.Finite25.Fourier

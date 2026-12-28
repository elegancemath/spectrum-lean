module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/- Numerical calibration of the seven versions. All comparisons are internal to Lean.
   Here F is the exponent of 2, not the irrationality exponent. -/
@[expose] public noncomputable section
namespace Paper
def Bracket (F k : ℕ) : Prop :=
    (2:ℝ)^(2^(k-1):ℕ) < 2^F ∧ (2:ℝ)^F < 2^(2^k:ℕ)

def History : Prop :=
  Bracket (2^49*10^101000202101) 335515408998 ∧
  Bracket (2^49*10^48472) 161070 ∧
  Bracket (3*2^48*10^48462) 161037 ∧
  Bracket (3*2^48*10^45102) 149876 ∧
  Bracket (3*2^48*10^16622) 55267 ∧
  Bracket (3*2^48*10^2782) 9292 ∧
  Bracket (3*2^38*10^2782) 9282 ∧
  ((2:ℝ)^(3*2^38*10^2782:ℕ))^1024 = (2:ℝ)^(3*2^48*10^2782:ℕ)

private theorem bracket {F k : ℕ} (h : 2^(k-1) < F ∧ F < 2^k) : Bracket F k :=
  ⟨pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) h.1, pow_lt_pow_right₀ (by norm_num : (1:ℝ) < 2) h.2⟩

set_option exponentiation.threshold 6500000 in
private theorem cert : (2:ℕ)^6107016 < 10^1838395 ∧ (10:ℕ)^1936274 < 2^6432163 := by decide

private theorem compare (D E a b u v : ℕ) (h : D^a < E^b) (_ha : 0 < a) (_hb : 0 < b)
    (hd : 1 < D) (hu : u*b < a*v) : D^u < E^v := by
  by_contra! w
  have q := Nat.pow_le_pow_left w b
  have p := Nat.pow_le_pow_left h.le v
  rw [← pow_mul, ← pow_mul, mul_comm v b] at q
  rw [← pow_mul, ← pow_mul] at p
  exact (Nat.pow_lt_pow_right hd hu).not_ge (p.trans q)

private theorem bounds (e k : ℕ) (hl : k*1838395 < 6107016*e)
    (hr : e*6432163 < 1936274*(k+1)) :
    (2:ℕ)^k < 10^e ∧ (10:ℕ)^e < 2^(k+1) :=
  ⟨compare 2 10 _ _ _ _ cert.1 (by decide) (by decide) (by decide) hl,
   compare 10 2 _ _ _ _ cert.2 (by decide) (by decide) (by decide) hr⟩

private theorem shift (F a k : ℕ) (h : 2^k < F ∧ F < 2^(k+1)) :
    Bracket (2^a*F) (a+k+1) := by
  apply bracket
  rw [Nat.add_sub_cancel,pow_add 2 a k,Nat.add_assoc a k 1,pow_add 2 a (k+1)]
  exact ⟨Nat.mul_lt_mul_of_pos_left h.1 (by positivity), Nat.mul_lt_mul_of_pos_left h.2 (by positivity)⟩

private theorem calibration (z t x : ℕ) (h : z=t+10) :
    ((2:ℝ)^(3*2^t*x:ℕ))^1024 = (2:ℝ)^(3*2^z*x:ℕ) := by
  rw [← pow_mul,h,pow_add,show (1024:ℕ)=2^10 by decide]
  congr 1
  ac_rfl

set_option exponentiation.threshold 210000 in
theorem timeline : History := by
  refine ⟨shift _ 49 335515408948 (bounds 101000202101 _ (by decide) (by decide)),
    bracket (by decide), bracket (by decide), bracket (by decide), bracket (by decide),
    bracket (by decide), bracket (by decide), calibration 48 38 (10^2782) (by decide)⟩
end Paper

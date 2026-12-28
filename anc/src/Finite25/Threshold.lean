module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Finite25
open Filter Topology Real

def length (H : ℝ) (q : ℕ) := ⌈H * log q⌉₊

theorem length_top {H : ℝ} (h : 0 < H) : Tendsto (length H) atTop atTop :=
  tendsto_nat_ceil_atTop.comp
    ((tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop h)

theorem budget {A H C D : ℝ} (hA : 0 < A) (hH : 0 < H)
    (hh : 1000*D < H) (hc : A*H < C) (L K : ℝ) :
    ∀ᶠ q : ℕ in atTop, D * log q + K ≤ (length H q : ℝ)/1000 ∧
      L * (q : ℝ)^(-C) ≤ exp (-(A * (length H q : ℝ))) := by
  have ht : Tendsto (fun q : ℕ => log (q : ℝ)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h₁ := (ht.const_mul_atTop (show 0 < H-1000*D by linarith)).eventually
    (eventually_ge_atTop (1000*K))
  have h₂ := (ht.const_mul_atTop (sub_pos.mpr hc)).eventually (eventually_ge_atTop (L+A))
  filter_upwards [h₁,h₂,eventually_ge_atTop (1:ℕ)] with q h1 h2 hq
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  have h0 := log_nonneg hq1
  have hlo : H * log q ≤ (length H q : ℝ) := Nat.le_ceil _
  have hhi : (length H q : ℝ) < H * log q + 1 :=
    Nat.ceil_lt_add_one (mul_nonneg hH.le h0)
  constructor
  · linarith
  · have hp : (0:ℝ) < q := by linarith
    rw [Real.rpow_def_of_pos hp]
    calc
      _ ≤ exp L * exp (log q * -C) :=
        mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp L]) (Real.exp_pos _).le
      _ ≤ _ := by
        rw [← Real.exp_add,Real.exp_le_exp]
        linarith [mul_lt_mul_of_pos_left hhi hA]

def Bound (x C : ℝ) := ∀ᶠ q : ℕ in atTop, ∀ p : ℤ, (q : ℝ)^(-C) ≤ |x - (p : ℝ)/q|

theorem transfer {x C H : ℝ} (hH : 0 < H) (P : ℕ → Prop)
    (stop : ∀ᶠ m : ℕ in atTop, ¬ P m)
    (give : ∀ᶠ q : ℕ in atTop, ∀ p : ℤ, |x - (p : ℝ)/q| < (q : ℝ)^(-C) → P (length H q)) :
    Bound x C := by
  filter_upwards [(length_top hH).eventually stop,give] with q hn hg
  exact fun p => le_of_not_gt (fun h => hn (hg p h))

/-- No exponent above C gives good rational approximations for arbitrarily large q.
    No restriction on the numerator and no coprimality assumption. -/
theorem exponent {x C : ℝ} (h : Bound x C) {ν : ℝ}
    (approx : ∃ᶠ q : ℕ in atTop, ∃ p : ℤ, |x - (p : ℝ)/q| < (q : ℝ)^(-ν)) : ν ≤ C := by
  by_contra! lt
  obtain ⟨q, ⟨p,hp⟩, hq, hb⟩ := (approx.and_eventually
    ((eventually_ge_atTop (1:ℕ)).and h)).exists
  have hq1 : 1 ≤ (q : ℝ) := by exact_mod_cast hq
  exact (not_lt_of_ge ((Real.rpow_le_rpow_of_exponent_le hq1
    (neg_le_neg lt.le)).trans (hb p))) hp

end OAI.NumberTheory.Transcendence.Finite25

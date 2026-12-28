-- Article I, 27 December 2026. Retain only the unconditional quantitative conclusion.
-- ELEGANCE J28, 26 December 2026. Revised geometry, precision and quantitative parameters.
-- ELEGANCE J22. 2026-12-26. Tightened Braid width, rank, mesh and board scale.
-- ELEGANCE J21. Modified quantitative scales and constants, 2026-12-26.
module
-- ELEGANCE J20. Revised prime batches and quantitative bounds, 2026-12-26.
-- ELEGANCE J19. Modified quantitative bounds, 2026-12-26.
public import MuAdd.Questions
public import Finite25.Certificate
import MuAdd.Dirichlet

/- The exponent bounds for Article I. -/
public noncomputable section
namespace ELEGANCEMu
open Filter
set_option exponentiation.threshold 50000
set_option maxHeartbeats 1000000

theorem hit_le {x w : ℝ} (h : Hit x w) : (w : EReal) ≤ exponent x :=
  le_iSup_of_le w (le_iSup_of_le h le_rfl)

theorem dirichlet {x : ℝ} (hx : Irrational x) : Hit x 2 := by
  have inf := Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hx
  rw [Hit, frequently_atTop]
  intro m
  obtain ⟨t,ht⟩ := exists_nat_gt ((|x|+1)*m)
  have H : ∃ r : ℚ, m ≤ r.den ∧ |x - r| < 1/(r.den:ℝ)^2 := by
    by_contra! hu
    apply inf
    refine (((Set.finite_Icc (-(t:ℤ)) (t:ℤ)).prod (Set.finite_Iic m)).image
      (fun u : ℤ × ℕ => (u.1:ℚ) / u.2)).subset ?_
    intro r hr
    change |x - (r:ℝ)| < 1 / (r.den:ℝ)^2 at hr
    have hm : r.den < m := lt_of_not_ge fun hm => (hr.not_ge (hu r hm))
    have hd : 1 ≤ (r.den:ℝ) := by exact_mod_cast (r.den_pos : 1 ≤ r.den)
    have h1 : |x - (r:ℝ)| < 1 := hr.trans_le (one_div_le_one_div_of_le
      zero_lt_one (one_le_pow₀ hd) |>.trans (by norm_num))
    have hb : |(r:ℝ)| ≤ |x|+1 := by
      have h2 := abs_sub_le (r:ℝ) x 0
      rw [sub_zero, sub_zero, abs_sub_comm (r:ℝ) x] at h2
      linarith
    have hnum : |(r.num:ℝ)| < (t:ℝ) := by
      rw [Rat.cast_def, abs_div, abs_of_pos (by linarith : 0 < (r.den:ℝ))] at hb
      exact ((div_le_iff₀ (by linarith : 0 < (r.den:ℝ))).mp hb).trans_lt
        ((mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm.le) (by positivity)).trans_lt ht)
    have num : |r.num| ≤ (t:ℤ) := by exact_mod_cast hnum.le
    exact ⟨(r.num,r.den),⟨abs_le.mp num,hm.le⟩,Rat.num_div_den r⟩
  obtain ⟨r,hm,hr⟩ := H
  refine ⟨r.den,hm,r.num,r.reduced,?_⟩
  rw [← Rat.cast_def, Real.rpow_neg (by positivity), Real.rpow_two, ← one_div]
  exact hr

private lemma simplifyExponent (i j k a : ℕ) (he : (i*j+1)*k=a) :
    (10*((10:ℕ)^i)^j)^k = 10^a := by
  rw [← pow_mul, ← pow_succ', ← pow_mul, he]

private theorem combine (x C : ℝ)
    (h : (∃ Q : ℕ, 2 ≤ Q ∧ ∀ q : ℕ, Q ≤ q → ∀ p : ℤ, |x - (p:ℝ)/q| ≥ (q:ℝ)^(-C)) ∧
      Irrational x ∧ exponent x ≤ (C : EReal)) :
    Irrational x ∧
    (∃ Q : ℕ, 2 ≤ Q ∧ ∀ q : ℕ, Q ≤ q → ∀ p : ℤ, |x - (p:ℝ)/q| ≥ (q:ℝ)^(-C)) ∧
    ((2:ℝ):EReal) ≤ exponent x ∧ exponent x ≤ (C:EReal) :=
  ⟨h.2.1,h.1,hit_le (dirichlet h.2.1),h.2.2⟩

theorem closed : Conclusion := by
  have h := verified
  unfold Goal at h
  dsimp only at h
  rw [simplifyExponent 10 124 2 2482 (by decide), ← pow_add (10:ℕ) 2482 300] at h
  exact combine _ _ h
#print axioms closed
end ELEGANCEMu


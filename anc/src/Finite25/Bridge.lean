-- ELEGANCE J28, 26 December 2026. Revised geometry, precision and quantitative parameters.
-- ELEGANCE J22. 2026-12-26. Tightened Braid width, rank, mesh and board scale.
module
-- ELEGANCE 2026-12-25. Adaptation for a two-scale proof. See NOTICE.md.
public import Finite25.Split
@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves.Continuation
open Kernel Matrix Metric Filter MatrixApprox MumfordTate.L
open Real (exp log)
open scoped Matrix.Norms.Operator Topology Kronecker
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 2048

/-- Both estimates refer to the very same raw jet matrix, for every scale. -/
theorem splitContinuation [KernelClaim]
    (t : ℕ) (X : ℝ) (hlarge : 1000 * overhead (4 * 100) * (t+1) ≤ X)
    (hprec : 1000 * wideCost * 2^t ≤ X) (hx : 4 ≤ X)
    (m : ℕ) (hm : X^20 ≤ m)
    {A : Finset ℂ} (hg : Geometry A 100)
    {ι : Type} [Fintype ι] [DecidableEq ι]
    (s : System A ι) (z : ℕ → U A) (hz : Chain 2 (exp (-(137/8))) t z)
    (hd : (Fintype.card ι : ℝ) ≤ Real.exp (m / X^20))
    (hs : ∀ {x y}, Edge (Real.exp (X^20)) x y → MatSmall (m / X^20) (s.T (direct x y))) :
    GateModel (-X * m) (Fintype.card ι * (m : ℝ) / X) (-2 * m)
      {g | ∃ p : πpath (z 0) (z t), Short (4*100) ⌈X^20⌉₊ p ∧ g = s.T p}
      ((z 0 : ℂ) - z t) (s.T (path t z)) (s.full m t z) := by
  have huge : 1 ≤ X^20 := one_le_pow₀ (by linarith only [hx])
  have hm1 := huge.trans hm
  have control : s.Control (exp (X^20)) (2 * (m / X^20)) := by
    intro x y h
    rw [two_mul, Real.exp_add]
    exact (hs h).op.trans (mul_le_mul_of_nonneg_right hd (Real.exp_nonneg _))
  obtain ⟨g⟩ := s.exists_backwardGauge (hg.mono (by norm_num : (100:ℝ) ≤ 4*100))
    ((hz.inCore le_rfl).mono (by norm_num) (by norm_num)) hlarge hm control
  have c : SplitCourse t z := ⟨hz⟩
  have ref := cut_small ((c.raw (le_rfl : (21:ℝ)/10 ≤ _) g).directLow rfl c.step c.size)
  rw [c.raw_eval] at ref
  refine ⟨ref,?_⟩
  have hk : 1 ≤ wideCost := by linarith [wideHigh]
  have hl : (len m t : ℝ) = 2^t * m := by rw [len_eq]; push_cast; rfl
  have budget : 1000*wideCost*len m t ≤ X*m := by
    rw [hl, ← mul_assoc];exact mul_le_mul_of_nonneg_right hprec (by positivity)
  have bound :
      16*wideCost*len m t + log (Fintype.card (Fin (len m t))) ≤ 20*wideCost*len m t := by
    rw [Fintype.card_fin]
    nlinarith only [hk,Real.log_le_self (Nat.cast_nonneg (len m t))]
  obtain ⟨M,hb,_,he⟩ := ((c.localized g).edgeHull hk c.step hm1).approx
  have err : Paid (-X*m) (M - (c.localized g).eval) := by
    rw [norm_sub_rev] at he
    exact (Paid.of_op he).mono (by linarith only [bound,budget,
      show 0 ≤ wideCost*(len m t:ℝ) by have := hk; positivity])
  have hr := c.rank g
  have hr' : LowRank (Fintype.card ι * (m : ℝ) / X)
      ((c.localized g).eval - (c.raw wideHigh g).eval) :=
    neg_sub (c.raw wideHigh g).eval (c.localized g).eval ▸ hr.neg
  have near := (Near.of_corrected err.small hr').symm.prodSwap
  rw [c.raw_eval] at near
  exact ⟨M.prodSwap,mem_allowed_iff.mpr (fun i l => (hb i l).mem_span),near⟩
end OAI.NumberTheory.Transcendence.Curves.Continuation

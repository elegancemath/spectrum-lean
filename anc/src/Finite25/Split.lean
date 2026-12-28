-- ELEGANCE J28, 26 December 2026. Revised geometry, precision and quantitative parameters.
-- ELEGANCE J22. 2026-12-26. Tightened Braid width, rank, mesh and board scale.
module
-- ELEGANCE 2026-12-25. Adaptation for a two-scale proof. See NOTICE.md.
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Finite25.ShortMatrix
public import OAI.NumberTheory.Transcendence.Curves.Continuation.Conclusion

public import OAI.NumberTheory.Transcendence.Curves.Continuation.Localization
public import OAI.NumberTheory.Transcendence.Curves.Continuation.Passage

/-!
# Two passages along a chain

Here are our two versions of the analytic continuation algorithm as
`Passage`s:

* The raw passage, using the given analytic frames.
* The localized passage, using the backward-localizing polynomial.

They may be compared by the rank lemma from `Passage`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Continuation

open Kernel Matrix Metric Filter
open Real (exp)
open scoped Matrix.Norms.Operator Topology Kronecker

open MatrixApprox MumfordTate.L
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 2048

variable {A : Finset ℂ} {ι : Type} [Fintype ι] [DecidableEq ι]
  {R k X : ℝ} {t m : ℕ} {z : ℕ → U A}


/-- Only the two estimates used by Drive.Gate. -/
def GateModel {I : Type} [Fintype I] [DecidableEq I] {q n : ℕ}
    (e r j : ℝ) (S : Set (Matrix I I ℂ)) (d : ℂ)
    (T : Matrix I I ℂ) (F : Matrix (I × Fin q) (I × Fin n) ℂ) : Prop :=
  MatSmall j (cut d F - T ⊗ₖ (1 : Matrix (Fin q) (Fin q) ℂ)) ∧
    ∃ U ∈ allowed q n S, Near r e F U

/-- Accuracy uses the large disc, without a localizer. -/
theorem Passage.directLow {w : ℕ → ℂ} {D : Set (Matrix ι ι ℂ)}
    {p : ℝ} {T : Matrix ι ι ℂ} (a : Passage k t m p w D T) (hk : k = 21/10)
    (step : ∀ i < t, ‖w (i+1) - w i‖ ≤ exp (-(137/8)))
    (size : ∀ i ≤ t, ‖w i - w t‖ ≤ exp k) :
    Paid (-2*m)
      (a.eval * (translateMat (len m t) m (w 0 - w t) ⊗ₖ (1 : Matrix ι ι ℂ)) -
        (1 : Matrix (Fin m) (Fin m) ℂ) ⊗ₖ T) := by
  have tr : ShortTrail k m t w a.f := ⟨fun i h => (a.disk_f i h).onDisk,step,a.germ⟩
  have h := tr.matrix hk (w t) size m
  rw [sub_self, translateMat_zero, one_kronecker_one, Matrix.mul_one] at h
  have h' := (a.disk_g.paid (by linarith) m).mul h
  rw [Matrix.mul_sub, a.finish, ← Matrix.mul_assoc, ← Matrix.mul_assoc] at h'
  refine h'.mono ?_
  rw [hk]
  linarith [Nat.cast_nonneg (α:=ℝ) m]

/-- Localization uses small endpoint discs. No accuracy premise for this passage. -/
theorem Passage.edgeHull {w : ℕ → ℂ} {D : Set (Matrix ι ι ℂ)}
    {p : ℝ} {T : Matrix ι ι ℂ} (a : Passage k t m p w D T) (hk : 1 ≤ k)
    (step : ∀ i < t, ‖w (i+1) - w i‖ ≤ exp (-(137/8))) (hm : 1 ≤ (m : ℝ)) :
    BlockHull D (16*k*len m t) p a.eval := by
  have nonneg := zero_le_one.trans hk
  have toll : Paid (5 * len m t) (tau m t w) := by
    simpa only [mul_zero, add_zero] using paid_tau m t w le_rfl
      (fun i hi => (step i hi).trans (Real.exp_le_exp.mpr (by norm_num)))
  rw [eval, Matrix.mul_assoc]
  refine ((a.disk_g.hull nonneg m).mul
    (((a.disk_f 0 (Nat.zero_le _)).hull nonneg _).left toll.op)
    a.mul).weaken ?_
  have hl : (m : ℝ) ≤ len m t := Nat.cast_le.mpr (le_len ..)
  rw [Fintype.card_fin]
  nlinarith [Real.log_le_self (Nat.cast_nonneg m)]

def wideCost := max 2 (overhead (4*100))

lemma wideHigh : 21/10 ≤ wideCost := by
  have h := overhead_ge (by norm_num : (1:ℝ) ≤ 4*100)
  exact le_trans (by norm_num) (h.trans (le_max_right ..))

structure SplitCourse (t : ℕ) (z : ℕ → U A) : Prop where
  chain : Chain 2 (exp (-(137/8))) t z

namespace SplitCourse
variable (c : SplitCourse t z) {i : ℕ}
lemma diskCost : exp (-(21/10 : ℝ)) ≤ 1/2/4 := by
  rw [show 1/2/4 = ((2:ℝ)^3)⁻¹ by norm_num, Real.exp_neg]
  apply inv_anti₀ (by positivity)
  rw [← Real.log_le_iff_le_exp (by positivity), Real.log_pow]
  push_cast
  linarith [Real.log_two_lt_d9]

lemma spacing : exp (-(137/8)) ≤ 1/2/2 :=
  (Real.exp_le_exp.mpr (by norm_num : (-(137/8):ℝ) ≤ -(21/10))).trans
    (diskCost.trans (by norm_num))

include c
lemma step (i) (h : i < t) : ‖(z (i+1):ℂ) - (z i:ℂ)‖ ≤ exp (-(137/8)) := by
  rw [← dist_eq_norm,dist_comm]
  exact c.chain.dist_le h

lemma size (i) (h : i ≤ t) : ‖(z i:ℂ) - (z t:ℂ)‖ ≤ exp (21/10) := by
  have hx := diskCost
  rw [Real.exp_neg,inv_le_iff_one_le_mul₀ (Real.exp_pos _)] at hx
  exact (norm_sub_le ..).trans ((add_le_add (c.chain.inCore h).norm_le
    (c.chain.inCore le_rfl).norm_le).trans (by linarith))

lemma disk_edge (hk : 21/10 ≤ k) (hi : i ≤ t) {w : ℂ} (hw : w ∈ disk k (z i)) :
    ∃ y : U A, w = y ∧ Edge (4*100) (z i) y ∧ dist (z i) y ≤ exp (-k) := by
  have hz := c.chain.inCore hi
  have hd := mem_closedBall.mp hw
  have close := (Real.exp_le_exp.mpr (neg_le_neg hk)).trans diskCost
  let y : U A := ⟨w, hz.ball_subset (mem_ball.mpr (by linarith))⟩
  have h : dist (z i) y ≤ exp (-k) := dist_comm y (z i) ▸ hd
  exact ⟨y, rfl, (Edge.of_close hz (by norm_num) (h.trans close)).mono
    (by norm_num) (by norm_num), h⟩

omit c in
lemma thin : exp (-wideCost) ≤ 1/overhead (4*100) := by
  have hf := overhead_ge (by norm_num : (1:ℝ) ≤ 4*100)
  rw [Real.exp_neg,one_div]
  exact inv_anti₀ (by linarith)
    (by linarith [Real.add_one_le_exp wideCost,show overhead (4*100) ≤ wideCost from le_max_right ..])

variable {s : System A ι}

lemma short_along (hi : i ≤ t) {w : U A} (hw : Edge (4 * 100) (z i) w) :
    ∃ p : πpath (z 0) w, Short (4 * 100) (t+1) p ∧ s.along z i w = s.T p :=
  ⟨_, ((c.chain.short spacing hi).mono (by norm_num) (by norm_num) hi).step hw,
    by rw [System.along, s.forward_coe, s.trans]⟩

def raw (hk : 21/10 ≤ k) (g : s.BackwardGauge (4 * 100) X t m (z t)) :
    Passage k t m (4 * X * m) (fun i => (z i : ℂ)) Set.univ (s.T (path t z)) where
  f := s.along z
  g := s.backward (z t)
  germ _ hi := s.along_germ c.chain spacing hi
  last := .of_forall fun w => by
    rw [System.along, ← Matrix.mul_assoc, s.backward_mul_forward, Matrix.one_mul]
  Sf := Set.univ
  Sg := Set.univ
  mul _ _ _ _ := Set.mem_univ _
  disk_f i hi w hw := by
    obtain ⟨y, rfl, he, -⟩ := c.disk_edge hk hi hw
    obtain ⟨p, hp, eqn⟩ := c.short_along (s := s) hi he
    exact ⟨s.analytic_along he.segment_subset, eqn.symm ▸
      HullApprox.of_mem (Set.mem_univ _) (Nat.cast_nonneg _) (g.raw hp)⟩
  disk_g w hw := by
    obtain ⟨y, rfl, he, -⟩ := c.disk_edge hk le_rfl hw
    refine ⟨s.analytic_backward he.segment_subset, ?_⟩
    rw [s.backward_coe]
    exact .of_mem (Set.mem_univ _) (Nat.cast_nonneg _)
      (g.raw (he.symm.short.mono_length (Nat.le_add_left ..)))

lemma gauge_end (g : s.BackwardGauge (4 * 100) X t m (z t)) :
    s.backward (z t) =ᶠ[𝓝 (z t : ℂ)] fun w =>
      (g.P w * s.forward (z t) w)⁻¹ * g.P w := by
  filter_upwards [disk_mem (k := wideCost) (z t)] with w hw
  obtain ⟨y, rfl, he, hd⟩ := c.disk_edge wideHigh le_rfl hw
  have hu := (isUnit_iff_isUnit_det _).mp (g.invert he (hd.trans thin)).1
  rw [← Matrix.one_mul (s.backward (z t) y), ← nonsing_inv_mul _ hu,
    Matrix.mul_assoc, Matrix.mul_assoc, s.forward_mul_backward, Matrix.mul_one]

def localized (g : s.BackwardGauge (4 * 100) X t m (z t)) :
    Passage wideCost t m (4 * X * m) (fun i => (z i : ℂ))
      (s.atoms (4 * 100) ⌈X^20⌉₊ (z 0) (z t)) (s.T (path t z)) where
  f i w := g.P w * s.along z i w
  g w := (g.P w * s.forward (z t) w)⁻¹
  germ i hi := by
    filter_upwards [s.along_germ c.chain spacing hi] with w hw
    rw [hw]
  last := by
    filter_upwards [c.gauge_end g] with w hw
    rw [← Matrix.mul_assoc, ← hw, System.along, ← Matrix.mul_assoc,
      s.backward_mul_forward, Matrix.one_mul]
  Sf := s.atoms (4 * 100) g.L (z 0) (z t)
  Sg := s.atoms (4 * 100) g.J (z t) (z t)
  mul := s.mul_atoms g.length
  disk_f i hi w hw := by
    obtain ⟨y, rfl, he, -⟩ := c.disk_edge wideHigh hi hw
    refine ⟨(g.poly.analyticAt _).op_mul (s.analytic_along he.segment_subset), ?_⟩
    obtain ⟨p, hp, eqn⟩ := c.short_along (s := s) hi he
    dsimp only
    rw [eqn]
    exact g.localize hp
  disk_g w hw := by
    obtain ⟨y, rfl, he, hd⟩ := c.disk_edge wideHigh le_rfl hw
    obtain ⟨hu, ha⟩ := g.invert he (hd.trans thin)
    exact ⟨((g.poly.analyticAt _).op_mul (s.analytic_forward he.segment_subset)).op_inv hu, ha⟩

lemma rank (g : s.BackwardGauge (4 * 100) X t m (z t)) :
    LowRank (Fintype.card ι * (m : ℝ) / X) ((c.raw wideHigh g).eval - (c.localized g).eval) := by
  refine ((c.raw wideHigh g).lowRank (c.localized g) g.poly .rfl (c.gauge_end g)).mono ?_
  rw [mul_comm, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left g.degree (Nat.cast_nonneg _)


theorem raw_eval {s : System A ι} (hk : 21/10 ≤ k)
    (g : s.BackwardGauge (4*100) X t m (z t)) :
    (c.raw hk g).eval.prodSwap = s.full m t z := by
  simp only [Passage.eval, raw, s.along_zero, germJet, prodSwap_mul, prodSwap_kron, prodSwap_conv]
  rfl
end SplitCourse

end OAI.NumberTheory.Transcendence.Curves.Continuation

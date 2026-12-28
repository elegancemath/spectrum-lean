module
public import OAI.NumberTheory.Transcendence.Exponential.Lift.Build
public import OAI.NumberTheory.Transcendence.MatrixApprox.Height
public import Finite25.Blocks

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Lift.Config
open Finite25 Probe Drive PolyAction Arith MatrixApprox Layout
open Matrix Filter Real
open scoped Kronecker
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000
variable (P : Config)

variable {H μ : ℝ}

theorem entry (p : Polynomial ℂ) (r : ℂ) (hp : 0 < H)
    (hc : (P.A:ℝ)*H < μ) :
    ∀ᶠ q : ℕ in atTop, ∀ z : ℂ, ‖z‖ ≤ 1 → ‖z-r‖ ≤ (q:ℝ)^(-μ) →
    ‖p.eval z‖ ≤ exp (token (Finite25.length H q)) ∧
    ‖p.eval z-p.eval r‖ ≤ exp (-(P.A*(Finite25.length H q:ℝ))) := by
  obtain ⟨L,hL,lf⟩ := lip p r
  have ap : 0 < (P.A:ℝ) := by exact_mod_cast P.Apos
  have u := (tendsto_exp_atTop.comp (tok_top.comp (length_top hp))).eventually
    (eventually_ge_atTop (L * (1+‖r‖)+‖p.eval r‖))
  filter_upwards [budget ap hp (D:=0) (by linarith) hc L 0, u] with q h hu
  intro z hz he
  have line := lf z hz
  constructor
  · refine le_trans ?_ hu
    refine (norm_le_insert' (p.eval z) (p.eval r)).trans ?_
    rw [add_comm ‖p.eval r‖]
    exact (add_le_add_left
      (line.trans (mul_le_mul_of_nonneg_left
        ((norm_sub_le z r).trans (add_le_add_left hz _)) hL)) _)
  · exact line.trans ((mul_le_mul_of_nonneg_left he hL).trans h.2)

theorem block_uniform (f : P.T → Polynomial ℂ)
    (r : ℂ) (hp : 0 < H) (hc : (P.A:ℝ)*H < μ) :
    ∀ᶠ q : ℕ in atTop, ∀ z : ℂ, ‖z‖ ≤ 1 → ‖z-r‖ ≤ (q:ℝ)^(-μ) →
    ∀ c w d a b, MatSmall (token (Finite25.length H q))
      (P.L.xBlock (P.padC c) w (P.readX (P.evalAt f z) d a b)) ∧
      MatSmall (-(P.A*(Finite25.length H q:ℝ)))
      (P.L.xBlock (P.padC c) w (P.signal d • P.readX (P.evalAt f z) d a b) -
       P.L.xBlock (P.padC c) w (P.signal d • P.readX (P.evalAt f r) d a b)) := by
  have u := eventually_all.mpr fun (c : P.Znˣ) =>
    eventually_all.mpr fun (w : P.L.ZDir P.Zn) =>
    eventually_all.mpr fun (d : P.Addr) => eventually_all.mpr fun (a : d.Arg) =>
    eventually_all.mpr fun (b : Bool) => eventually_all.mpr fun (i : P.L.Reg) =>
    eventually_all.mpr fun (j : P.L.Reg) =>
     (P.entry (P.symbol (P.padC c) f 1 w d a b i j) r hp hc).and
     (P.entry (P.symbol (P.padC c) f (P.signal d) w d a b i j) r hp hc)
  filter_upwards [u] with q hq
  intro z hz he c w d a b
  constructor
  · intro i j
    have h := P.realize (P.padC c) f 1 w d a b z
    rw [one_smul] at h
    rw [← h]
    exact ((hq c w d a b i j).1 z hz he).1
  · intro i j
    rw [← P.realize, ← P.realize]
    exact ((hq c w d a b i j).2 z hz he).2

def complexify (f : P.T → Polynomial qbar) :=
  fun t => (f t).map qbar.val.toRingHom

theorem mapped (f : P.T → Polynomial qbar) (z : qbar) :
    P.taps (P.evalAt f z) = P.evalAt (P.complexify f) (z : ℂ) := by
  funext t
  change qbar.val ((f t).eval z) = ((f t).map qbar.val.toRingHom).eval (qbar.val z)
  rw [← Polynomial.eval₂_eq_eval_map]
  exact (Polynomial.eval₂_at_apply qbar.val.toRingHom z).symm

theorem tuned_uniform (f : P.T → Polynomial qbar)
    (r : ℂ) {E : P.B.W → ℂ} (sep : P.Sep E)
    (law : P.exactLaw (P.evalAt (P.complexify f) r) E)
    (hp : 0 < H) (hc : (P.A:ℝ)*H < μ) :
    ∀ᶠ q : ℕ in atTop, ∀ z : qbar, ‖(z:ℂ)‖ ≤ 1 → ‖(z:ℂ)-r‖ ≤ (q:ℝ)^(-μ) →
      (∀ t, qbar.val (P.evalAt f z t) ∈ P.s.K) →
      P.Tuned (Finite25.length H q) (P.evalAt f z) E := by
  filter_upwards [P.block_uniform (P.complexify f) r hp hc,
    (length_top hp).eventually (P.gauge_uniform sep)] with q h g
  intro z hz he hf
  refine P.fixed_tuned sep g.1 g.2 _ hf ?_ ?_
  · rw [mapped]
    exact fun c w d a b => (h z hz he c w d a b).1
  · intro c w d a b
    rw [mapped,← P.solder_at law]
    exact (h z hz he c w d a b).2

end OAI.NumberTheory.Transcendence.Exponential.Lift.Config

module
public import OAI.NumberTheory.Transcendence.Exponential.Lift.Build
public import OAI.NumberTheory.Transcendence.MatrixApprox.Height
public import Finite25.Threshold

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Lift.Config
open Probe Drive PolyAction Arith MatrixApprox Layout
open Matrix Filter Real
open scoped Kronecker
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000
variable (P : Config)

theorem tok_top : Tendsto token atTop atTop :=
  tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num)
theorem fixsmall {I J : Type} [Fintype I] [Fintype J]
    (G : Coord I J ℂ) : ∀ᶠ m : ℕ in atTop, G.Small (token m) := by
  have grow := Real.tendsto_exp_atTop.comp tok_top
  have hf (z : ℂ) : ∀ᶠ m : ℕ in atTop, ‖z‖ ≤ exp (token m) :=
    grow.eventually (eventually_ge_atTop _)
  exact (eventually_all.mpr fun i => eventually_all.mpr fun j => hf (G.mat i j)).and
    (eventually_all.mpr fun i => eventually_all.mpr fun j => hf (G.inv i j))

def kept (E : P.B.W → ℂ) (a : GL P.T P.Zn) (c : P.Znˣ) : P.L.System where
  C := P.C
  ℓ := P.link E
  twist := a
  p := P.padC c
  padRep := P.padC_rep _

theorem gauge_uniform {E : P.B.W → ℂ} (sep : P.Sep E) :
    ∀ᶠ m : ℕ in atTop, (P.refDecoder m sep).Small (token m) ∧
      ∀ M, (P.saveDecoder m M sep).Small (token m) := by
  have fix := eventually_all.mpr fun (a : GL P.T P.Zn) =>
    eventually_all.mpr fun (c : P.Znˣ) => eventually_all.mpr fun (t : P.Znˣ) =>
    eventually_all.mpr fun (s : P.L.Shell P.H) =>
      fixsmall ((P.baseChart.here (P.kept E a c) s).comp (P.L.grid (P.wave sep t)))
  filter_upwards [fixsmall (P.sonde sep P.home),fix] with m ref save
  constructor
  · apply Coord.Small.reindex
    apply Coord.Small.symm
    exact Coord.blockDiagonal_small (fun _ => ref)
  · intro M
    apply Coord.Small.reindex
    apply Coord.Small.symm
    refine Coord.blockDiagonal_small fun s => ?_
    exact save (P.twist M.σ) (P.cyc M.σ) (P.freq M) (s.1,P.head m M s.2)

theorem fixed_tuned {m : ℕ} {E : P.B.W → ℂ} (sep : P.Sep E)
    (ref : (P.refDecoder m sep).Small (token m))
    (save : ∀ M, (P.saveDecoder m M sep).Small (token m))
    (u : P.T → qbar) (field : ∀ t, (u t : ℂ) ∈ P.s.K)
    (low : ∀ c z d a b, MatSmall (token m)
      (P.L.xBlock (P.padC c) z (P.readX (P.taps u) d a b)))
    (err : ∀ c z d a b, MatSmall (-(P.A * (m:ℝ)))
      (P.L.xBlock (P.padC c) z (P.signal d • P.readX (P.taps u) d a b) -
        P.L.xBlock (P.padC c) z (P.target E d a b))) :
    P.Tuned m u E := by
  have stable (M : P.Mode) : P.emb M.σ ∘ u = P.taps u :=
    funext fun t => congrArg qbar.val ((mem_GK _).mp M.fixed (u t) (field t))
  refine ⟨sep,ref,save,fun M d a b => ?_,fun M d a b => ?_⟩
  · rw [P.map_mechX _ _ _ _ _ _ (stable M)]
    apply MatSmall.route
    exact fun _ => low _ _ d a b
  · rw [P.map_mechX _ _ _ _ _ _ (stable M), grad_X, exact_X]
    intro i j
    rw [Matrix.sub_apply, rawX, rawX, route_apply, route_apply]
    split_ifs
    · exact err _ _ d a b i.1 j.1
    · rw [sub_zero, norm_zero]; exact exp_nonneg _

end OAI.NumberTheory.Transcendence.Exponential.Lift.Config

-- ELEGANCE J28, 26 December 2026. Revised geometry, precision and quantitative parameters.
-- ELEGANCE J22. 2026-12-26. Tightened Braid width, rank, mesh and board scale.
module
-- ELEGANCE 2026-12-25. Adaptation for a two-scale proof. See NOTICE.md.
public import Finite25.Matrix
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Finite25.Output
public import OAI.NumberTheory.Transcendence.Shared.ModCyc
public import Mathlib.Analysis.SpecialFunctions.Complex.Log
@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Finite25.Fourier
open Drive Curves Curves.Kernel Curves.Continuation MatrixApprox Matrix Finite25.One
open scoped Kronecker
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 2048
variable {n : ℕ} [NeZero n]

variable {J : Type} [Fintype J] [DecidableEq J]
    {K : IntermediateField ℚ ℂ} (V : Vertex K Unit)
    (ρ : AGL Unit ℂ →* Matrix J J ℂ)

/-- Topological/logarithmic input still to be constructed. Includes no
matrix transport, polynomial action, Fourier or height estimates. -/
structure LogData where
  L : ∀ {x y : U {0}}, πpath x y → ℂ
  nil (x : U {0}) : L (.refl x) = 0
  add {x y z : U {0}} (p : πpath x y) (q : πpath y z) : L (p.trans q) = L p + L q
  close {x y : U {0}} (p : πpath x y) : (x:ℂ) = (y:ℂ) → Complex.exp (L p) = 1
  direct_small {R : ℝ} {x y : U {0}} : Edge R x y → ‖L (direct x y)‖ ≤ 1
  ana (x) : AnalyticAt ℂ (fun z => L (direct x (toU {0} z))) (x:ℂ)
  rev (x) : AnalyticAt ℂ (fun z => L (direct (toU {0} z) x)) (x:ℂ)

namespace LogData
variable (G : LogData)

theorem short_norm {x y : U {0}} {p : πpath x y} {r : ℝ} {k : ℕ}
    (h : Short r k p) : ‖G.L p‖ ≤ k := by
  induction h with
  | refl => simp [G.nil]
  | step hp he ih =>
    rw [G.add,Nat.cast_succ]
    exact (norm_add_le _ _).trans (add_le_add ih (G.direct_small he))

theorem wind {x y : U {0}} {p : πpath x y} {r : ℝ} {k : ℕ} (h : Short r k p)
    (e : (x:ℂ) = (y:ℂ)) : ∃ j : ℤ, j.natAbs ≤ k ∧ G.L p = j*ω0 := by
  obtain ⟨j,hj⟩ := Complex.exp_eq_one_iff.mp (G.close p e)
  rw [show (2*Real.pi*Complex.I) = ω0 by unfold ω0; ring] at hj
  refine ⟨j,?_,hj⟩
  have hb := G.short_norm h
  rw [hj,norm_mul,ω0,norm_mul,norm_mul,Complex.norm_I,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos Real.pi_pos,Complex.norm_intCast] at hb
  norm_num at hb
  have hl : |(j:ℝ)| ≤ (k:ℝ) := by
    nlinarith [mul_le_mul_of_nonneg_left Real.pi_gt_three.le (abs_nonneg (j:ℝ)),
      abs_nonneg (j:ℝ)]
  have ev : |j| ≤ (k:ℤ) := by exact_mod_cast hl
  have := abs_le.mp ev
  omega

def system {d : ℕ} (rep : SmallRep d ρ) (n : ℕ) [NeZero n] (a : Unit → ℤ) :
    System {0} (Tile.Sheet n × J) where
  T p := mono ρ n a (G.L p)
  refl x := by rw [G.nil]; exact zero ρ a
  trans p q := by rw [G.add, Fourier.add]
  analytic x i j := (Fourier.analytic ρ rep a _ i j).comp (G.ana x)
  analytic_rev x i j := (Fourier.analytic ρ rep a _ i j).comp (G.rev x)

structure ChainData (G : LogData) (t : ℕ) where
  z : ℕ → U {0}
  closed : (z 0 : ℂ) = (z t : ℂ)
  chain : Chain 2 (Real.exp (-(137/8))) t z
  winding : G.L (path t z) = ω0

structure Sizes (n A c t : ℕ) (Y : ℕ → ℕ) : Prop where
  two : 2 ≤ A
  cost : 2 ≤ c
  tiles (B) : 2 ≤ B → B ≤ A →
    0 < width Y B ∧ width Y B ≤ n ∧ width Y B ≤ B^c
  scale (B) : 2 ≤ B → B ≤ A →
    2*(B:ℝ) ≤ Y B ∧ 1000*overhead (4*100)*((t:ℝ)+1) ≤ Y B ∧
    1000*radiusK*2^t ≤ Y B

def loop {t d A c : ℕ} {Y : ℕ → ℕ} (sz : Sizes n A c t Y)
    (chain : G.ChainData t) (rep : SmallRep d ρ)
    (hV : V.P.val = Matrix.diagonal (fun _ => ω0)) :
    Loop V ρ Y n A c t where
  two := sz.two
  cost := sz.cost
  tiles := sz.tiles
  scale := sz.scale
  z := chain.z
  closed := chain.closed
  chain := chain.chain
  s a := G.system ρ rep n a.val
  edge a B _ _ := by
    obtain ⟨L,h⟩ := small ρ rep a.val n
    exact ⟨L, fun e => h _ (G.direct_small e)⟩
  turn a := by
    change mono ρ n a.val (G.L (path t chain.z)) = _
    rw [chain.winding]
    simpa using closed_form (n:=n) V ρ hV Y a.val 1
  short a B _ _ p h := by
    obtain ⟨j,hj,he⟩ := G.wind h chain.closed
    rw [← Nat.cast_pow,Nat.ceil_natCast] at hj
    refine ⟨j,hj,?_⟩
    change mono ρ n a.val (G.L p) = _
    rw [he]
    exact closed_form V ρ hV Y a.val j
end LogData
end OAI.NumberTheory.Transcendence.Finite25.Fourier

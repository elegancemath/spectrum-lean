module
public import Finite25.Project
public import Finite25.Denom
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Finite25.Fourier
open Drive Curves Curves.Kernel Curves.Continuation MatrixApprox Matrix Finite25.One
open scoped Kronecker
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 2048
variable {n : ℕ} [NeZero n]

open Filter PowerSeries
open scoped Topology
variable {J : Type} [Fintype J] [DecidableEq J]
    (ρ : AGL Unit ℂ →* Matrix J J ℂ)
    {d : ℕ} (rep : SmallRep d ρ)

def line (a : Unit → ℤ) (r : ZMod n) (i j : J) (z : ℂ) :=
  phase (a ()) (Complex.log z) r *
    ρ (AGL.shift fun k => (a k:ℂ) * Complex.log z) i j

omit [NeZero n] in
include rep in
lemma line_analytic (a : Unit → ℤ) (r : ZMod n) (i j : J) {x : ℂ}
    (hx : x ∈ Complex.slitPlane) : AnalyticAt ℂ (line ρ a r i j) x := by
  have h := clog_at hx
  obtain ⟨p,_,_,e⟩ := rep.polynomial i j
  unfold line phase
  refine AnalyticAt.mul (AnalyticAt.cexp' ((analyticAt_const.mul h).div_const)) ?_
  simp_rw [← e]
  apply polynomial_analytic
  intro b
  cases b <;> simp only [AGL.coord,AGL.lin_shift,AGL.offset_shift,
    AGL.offset_inv,inv_one,Units.val_one,Matrix.one_mulVec,Pi.neg_apply]
  · exact analyticAt_const
  · exact analyticAt_const
  · exact analyticAt_const.mul h
  · exact (analyticAt_const.mul h).neg

def frame (a : Unit → ℤ) (r : ZMod n) : Matrix J J (PowerSeries ℂ) :=
  Matrix.of fun i j => taylorSeries 1 (line ρ a r i j)

lemma mono_split (a : Unit → ℤ) (x y : Tile.Sheet n) (i j : J) (z : ℂ) :
    mono ρ n a (Complex.log z) (x,i) (y,j) =
      ∑ r : ZMod n, proj r x y * line ρ a r i j z := by
  simp only [mono,proj,wave,line,of_apply,kroneckerMap_apply,Finset.sum_div,
    Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  ring

lemma mono_neg (a : Unit → ℤ) (z : ℂ) : mono ρ n a (-z) = mono ρ n (-a) z := by
  unfold mono wave phase
  simp only [Pi.neg_apply,Int.cast_neg,mul_neg,neg_mul]

include rep in
lemma split_jet {R : Matrix (Tile.Sheet n × J) (Tile.Sheet n × J) (PowerSeries ℂ)}
    (a : Unit → ℤ) (m : ℕ)
    (hR : ∀ x y, R x y = taylorSeries 1 (fun z => mono ρ n a (Complex.log z) x y)) :
    jetMat m R = mix (fun r => jetMat m (frame ρ a r)) := by
  apply Matrix.ext
  rintro ⟨⟨x,i⟩,u⟩ ⟨⟨y,j⟩,v⟩
  have an (r : ZMod n) (_ : r ∈ Finset.univ) :
      AnalyticAt ℂ (fun z => proj r x y * line ρ a r i j z) 1 :=
    analyticAt_const.mul (line_analytic ρ rep a r i j Complex.one_mem_slitPlane)
  rw [jetMat_apply,hR]
  simp_rw [mono_split ρ a x y i j]
  rw [taylorSeries_fun_sum an,map_sum]
  simp only [mix,Matrix.sum_apply,liftM,of_apply,jetMat_apply,frame,
    taylorSeries_const_mul,coeff_C_mul]
  split <;> simp_all

structure Based (G : LogData) {t : ℕ} (C : G.ChainData t) : Prop where
  start : (C.z 0 : ℂ) = 1
  initial : (fun z => G.L (direct (C.z 0) (toU {0} z))) =ᶠ[𝓝 (1:ℂ)] Complex.log
  final : (fun z => G.L (direct (toU {0} z) (C.z t))) =ᶠ[𝓝 (1:ℂ)] fun z => -Complex.log z

variable {t : ℕ} {G : LogData} (C : G.ChainData t)
def product (a : Unit → ℤ) (m : ℕ) (r : ZMod n) :=
  jetMat m (frame ρ (-a) r) *
    ((1 : Matrix J J ℂ) ⊗ₖ tau m t (fun i => (C.z i:ℂ))) *
    jetMat (len m t) (frame ρ a r)

theorem diagonalize (h : Based G C) (a : Unit → ℤ) (m : ℕ) :
    (G.system ρ rep n a).full m t C.z = mix (product (n:=n) ρ C a m) := by
  have hi (x y) : (G.system ρ rep n a).I (C.z t) x y =
      taylorSeries 1 (fun z => mono ρ n (-a) (Complex.log z) x y) := by
    rw [System.I,of_apply,← C.closed,h.start]
    apply taylorSeries_congr
    filter_upwards [h.final] with z hz
    change mono ρ n a (G.L (direct (toU {0} z) (C.z t))) x y = _
    rw [show G.L (direct (toU {0} z) (C.z t)) = -Complex.log z from hz,mono_neg]
  have hh (x y) : (G.system ρ rep n a).H (C.z 0) x y =
      taylorSeries 1 (fun z => mono ρ n a (Complex.log z) x y) := by
    rw [System.H,of_apply,h.start]
    apply taylorSeries_congr
    filter_upwards [h.initial] with z hz
    change mono ρ n a (G.L (direct (C.z 0) (toU {0} z))) x y = _
    rw [show G.L (direct (C.z 0) (toU {0} z)) = Complex.log z from hz]
  rw [System.full,split_jet ρ rep (-a) m hi, split_jet ρ rep a (len m t) hh,
    mix_mid,mix_mul]
  rfl

end OAI.NumberTheory.Transcendence.Finite25.Fourier

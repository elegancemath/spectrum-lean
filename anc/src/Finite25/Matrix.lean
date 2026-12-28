module
public import Finite25.Fourier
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

def mono (n : ℕ) [NeZero n] (a : Unit → ℤ) (L : ℂ) :
    Matrix (Tile.Sheet n × J) (Tile.Sheet n × J) ℂ :=
  ((1 : Matrix (GL Unit (ZMod n)) (GL Unit (ZMod n)) ℂ) ⊗ₖ
    Matrix.of (wave (n:=n) (a ()) L)) ⊗ₖ ρ (AGL.shift fun i => (a i:ℂ) * L)

lemma zero (a : Unit → ℤ) : mono ρ n a 0 = 1 := by
  have ew : Matrix.of (wave (n:=n) (a ()) 0) = 1 := by
    ext i j
    simpa [Matrix.one_apply] using character_sum (a ()) 0 i j
  simp only [mono,ew,mul_zero,show (fun _ : Unit => (0:ℂ)) = 0 by rfl,
    AGL.shift_zero,map_one,one_kronecker_one]

lemma add (a : Unit → ℤ) (p q : ℂ) :
    mono ρ n a (p+q) = mono ρ n a q * mono ρ n a p := by
  unfold mono
  rw [← mul_kronecker_mul,← mul_kronecker_mul,Matrix.one_mul,← map_mul ρ,← AGL.shift_add]
  have h : (fun i => (a i:ℂ) * (p+q)) =
      (fun i => (a i:ℂ) * q)+(fun i => (a i:ℂ) * p) := by
    funext i
    simp only [Pi.add_apply]; ring
  have e : Matrix.of (wave (n:=n) (a ()) (p+q)) =
      Matrix.of (wave (n:=n) (a ()) q) * Matrix.of (wave (n:=n) (a ()) p) := by
    ext i j
    rw [add_comm p q]
    exact (convolution (a ()) q p i j).symm
  rw [h,e]

lemma closed_form (hV : V.P.val = Matrix.diagonal (fun _ => ω0))
    (Y : ℕ → ℕ) (a : Unit → ℤ) (j : ℤ) :
    mono ρ n a ((j:ℂ)*ω0) =
      transport (loopDeck V Y n) V ρ (fun i => a i * j) := by
  have hm : V.dR (AGL.shift fun i => a i*j) =
      AGL.shift (fun i => (a i:ℂ)*(j*ω0)) := by
    rw [V.dR_shift,hV]
    congr 1
    funext i
    simp [Matrix.mulVec_diagonal]
    ring
  have hm' (v : GL Unit (ZMod n)) (h : ZMod n) :
      (loopDeck V Y n).move (fun i => a i*j) (v,h) =
        ((v,h + ((a ()*j:ℤ):ZMod n)) : Tile.Sheet n) := by
    change ((AGL.shift _ * Tile.toFrame n (v,h)).lin,
      (AGL.shift _ * Tile.toFrame n (v,h)).offset ()) = _
    simp [Tile.toFrame]
  apply Matrix.ext
  rintro ⟨⟨v',h'⟩,i'⟩ ⟨⟨v,h⟩,i⟩
  rw [mono,kronecker_apply,kronecker_apply,Matrix.of_apply,character_sum,Matrix.one_apply]
  let g : Tile.Sheet n := (loopDeck V Y n).move (fun i => a i*j) (v,h)
  change _ = if ((v',h') : Tile.Sheet n) = g then
      ρ (V.dR (AGL.shift (fun i => a i*j))) i' i else 0
  have he : g = ((v,h + ((a ()*j:ℤ):ZMod n)) : Tile.Sheet n) := hm' v h
  rw [hm,he]
  simp only [Prod.mk.injEq]
  split_ifs <;> simp_all

lemma polynomial_analytic {T : Type} (f : ℂ → T → ℂ) (x : ℂ)
    (hf : ∀ t, AnalyticAt ℂ (fun z => f z t) x) (p : MvPolynomial T ℤ) :
    AnalyticAt ℂ (fun z => MvPolynomial.aeval (f z) p) x := by
  induction p using MvPolynomial.induction_on with
  | C a => simp only [MvPolynomial.aeval_C]; exact analyticAt_const
  | add p q h g => simp only [map_add]; exact h.add g
  | mul_X p i h => simp only [map_mul,MvPolynomial.aeval_X]; exact h.mul (hf i)

lemma analytic {d : ℕ} (hp : SmallRep d ρ) (a : Unit → ℤ) (x : ℂ)
    (i j : Tile.Sheet n × J) : AnalyticAt ℂ (fun z => mono ρ n a z i j) x := by
  obtain ⟨p,_,_,e⟩ := hp.polynomial i.2 j.2
  simp only [mono,kroneckerMap_apply,Matrix.of_apply]
  refine AnalyticAt.mul (analyticAt_const.mul ?_) ?_
  · unfold wave
    apply AnalyticAt.div_const
    apply Finset.analyticAt_fun_sum
    intro r _
    exact analyticAt_const.mul
      (AnalyticAt.cexp' ((analyticAt_const.mul analyticAt_id).div_const))
  · simp_rw [← e]
    apply polynomial_analytic
    intro t
    cases t <;> simp only [AGL.coord,AGL.lin_shift,AGL.offset_shift,
      AGL.offset_inv,inv_one,Units.val_one,Matrix.one_mulVec,Pi.neg_apply]
    · exact analyticAt_const
    · exact analyticAt_const
    · exact analyticAt_const.mul analyticAt_id
    · exact (analyticAt_const.mul analyticAt_id).neg

lemma small {d : ℕ} (hp : SmallRep d ρ) (a : Unit → ℤ) (n : ℕ) [NeZero n] :
    ∃ L : ℝ, ∀ z : ℂ, ‖z‖ ≤ 1 → MatSmall L (mono ρ n a z) := by
  have bd (b : (Tile.Sheet n × J) × (Tile.Sheet n × J)) :=
    (isCompact_closedBall (0:ℂ) 1).exists_bound_of_continuousOn
      (f:=fun z => mono ρ n a z b.1 b.2)
      (fun z _ => (analytic ρ hp a z b.1 b.2).continuousAt.continuousWithinAt)
  choose M hM using bd
  obtain ⟨L,h⟩ := Finite.exists_le M
  refine ⟨L,fun z hz i j => ?_⟩
  exact (hM (i,j) z (by simpa using hz)).trans ((h _).trans (by linarith [Real.add_one_le_exp L]))
end OAI.NumberTheory.Transcendence.Finite25.Fourier

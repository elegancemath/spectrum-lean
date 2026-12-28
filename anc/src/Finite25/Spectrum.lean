module
public import Finite25.Paths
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

def scalar (f : ZMod n → qbar) (h' h : Tile.Sheet n) : qbar :=
  if h'.1 = h.1 then ∑ r, tateChar n (r * (h.2-h'.2)) * f r else 0

def Cyclo (n : ℕ) [NeZero n] : Prop :=
  ∀ σ : GK K, (V.galMod n σ).val () () = (modCyc n σ.val).val

theorem covariance (cyclo : Cyclo V n) (Y : ℕ → ℕ) (σ : GK K)
    (f : ZMod n → qbar) (hf : ∀ r, (σ : GQ) (f r) = f r)
    (h' h : Tile.Sheet n) :
    (σ : GQ) (scalar f h' h) =
    scalar f ((loopDeck V Y n).gal σ h') ((loopDeck V Y n).gal σ h) := by
  have act (a : Tile.Sheet n) : ((loopDeck V Y n).gal σ a : Tile.Sheet n) =
      (V.galMod n σ * a.1, (modCyc n σ.val).val * a.2) := by
    change ((AGL.linear (V.galMod n σ)*Tile.toFrame n a).lin,
      (AGL.linear (V.galMod n σ)*Tile.toFrame n a).offset ()) = _
    simp [Tile.toFrame,mulVec,dotProduct,cyclo σ]
  rw [act,act]
  simp only [scalar,mul_right_inj]
  split
  · rw [map_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [map_mul,gal_tateChar,hf,← mul_sub,mul_left_comm]
  · exact map_zero _

theorem integral {f : ZMod n → qbar} {Δ : ℕ}
    (hf : ∀ r, IsIntegral ℤ ((Δ:qbar) * f r)) (h' h : Tile.Sheet n) :
    IsIntegral ℤ ((Δ:qbar) * scalar f h' h) := by
  unfold scalar
  split
  · rw [Finset.mul_sum]
    apply IsIntegral.sum
    intro r _
    rw [mul_left_comm]
    refine IsIntegral.mul ?_ (hf r)
    exact IsIntegral.of_pow (NeZero.pos n) (by rw [tateChar_pow]; exact isIntegral_one)
  · rw [mul_zero]
    exact isIntegral_zero

theorem unitNorm (σ : qbar →+* ℂ) (a : ZMod n) :
    ‖σ (tateChar n a)‖ = 1 := by
  have e : ‖σ (tateChar n a)‖ ^ n = 1 := by
    rw [← norm_pow, ← map_pow,tateChar_pow,map_one,norm_one]
  exact (pow_left_inj₀ (norm_nonneg _) (by norm_num) (NeZero.ne n)).mp (by simpa using e)

theorem conjugate {f : ZMod n → qbar} {Δ : ℕ} {L : ℝ} (σ : qbar →+* ℂ)
    (hf : ∀ r, ‖σ ((Δ:qbar)*f r)‖ ≤ Real.exp L / n) (h' h : Tile.Sheet n) :
    ‖σ ((Δ:qbar)*scalar f h' h)‖ ≤ Real.exp L := by
  unfold scalar
  split
  · rw [Finset.mul_sum,map_sum]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _ : ZMod n, Real.exp L / n := by
        apply Finset.sum_le_sum
        intro r _
        rw [mul_left_comm,map_mul,norm_mul,unitNorm,one_mul]
        exact hf r
      _ = Real.exp L := by
        have nz : (n:ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
        simp [ZMod.card]
        field_simp
  · simp [Real.exp_nonneg]

variable {A c t d m : ℕ} {V ρ} {Y : ℕ → ℕ} (U : Loop V ρ Y n A c t)

structure Spectrum (d m : ℕ) where
  coeff : Cube Unit A → Fin m → J → Fin m → J → ZMod n → qbar
  fixed (σ : GK K) (a u i v j r) : (σ:GQ) (coeff a u i v j r) = coeff a u i v j r
  agrees (a u i v j) (h' h : Tile.Sheet n) :
    qbar.val (scalar (coeff a u i v j) h' h) =
    cut 0 (U.F m a) ((h',i),u) ((h,j),v)
  Δ : ℕ
  pos : 0 < Δ
  cost : (Δ:ℝ) ≤ Real.exp (c*m*Real.log ((n:ℝ)*d*A))
  whole (a u i v j r) : IsIntegral ℤ ((Δ:qbar) * coeff a u i v j r)
  size (σ : qbar →+* ℂ) (a u i v j r) :
    ‖σ ((Δ:qbar)*coeff a u i v j r)‖ ≤ Real.exp (c*m*Real.log ((n:ℝ)*d*A)) / n

def arithmetic (cyclo : Cyclo V n) (S : Spectrum U d m) : U.Arithmetic d m where
  G a := Matrix.of fun x y => scalar (S.coeff a x.1.2 x.2 y.1.2 y.2) x.1.1 y.1.1
  eq_cut a := Matrix.ext fun _x _y => S.agrees a _ _ _ _ _ _
  invariant a σ h' u i h v j := covariance V cyclo Y σ _ (S.fixed σ a u i v j) h' h
  Δ := S.Δ
  pos := S.pos
  cost := S.cost
  integral a x y := integral (S.whole a x.1.2 x.2 y.1.2 y.2) x.1.1 y.1.1
  bound σ a x y := conjugate σ (S.size σ a x.1.2 x.2 y.1.2 y.2) x.1.1 y.1.1
end OAI.NumberTheory.Transcendence.Finite25.Fourier

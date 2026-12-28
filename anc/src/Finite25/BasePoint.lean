module
public import Finite25.Reduction
public import OAI.NumberTheory.Transcendence.Shared.FieldDerivation
public import Mathlib.RingTheory.AlgebraicIndependent.Transcendental

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Finite25.Fourier
open Drive Curves Curves.Kernel Curves.Continuation MatrixApprox Matrix Finite25.One
open scoped Kronecker
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 2048
variable {n : ℕ} [NeZero n]

open IntermediateField
namespace Axis
lemma iIntegral : IsIntegral ℚ Complex.I :=
  IsIntegral.of_pow (by decide : 0 < 2) (by rw [Complex.I_sq]; exact isIntegral_one.neg)

def K : IntermediateField ℚ ℂ := ℚ⟮Complex.I⟯
instance nf : NumberField K where
  to_finiteDimensional := adjoin.finiteDimensional iIntegral

def ξ : qbar := ⟨Complex.I, iIntegral⟩
def θ : qbar := (2*ξ)⁻¹
lemma iv : qbar.val ξ = Complex.I := rfl
lemma theta : qbar.val θ * (2*Complex.I) = 1 := by
  rw [θ,map_inv₀,map_mul,map_ofNat,iv,inv_mul_cancel₀]
  exact mul_ne_zero (by norm_num) Complex.I_ne_zero

lemma member : qbar.val θ ∈ K := by
  rw [θ,map_inv₀,map_mul,map_ofNat,iv]
  exact K.inv_mem (K.mul_mem (by norm_num) (mem_adjoin_simple_self _ _))

lemma lift_exists (σ : GQ) : ∃ z : ZHat, ∀ m : ℕ+, ZHat.mod m z = (modCyc m σ).val :=
  ZHat.exists_of_compatible (fun m => (modCyc m σ).val) (fun _ _ h => cast_modCyc h σ)
def liftZ (σ : GQ) : ZHat := (lift_exists σ).choose

lemma reduce (σ : GQ) : ZHat.mod n (liftZ σ) = (modCyc n σ).val :=
  (lift_exists σ).choose_spec ⟨n,NeZero.pos n⟩

def action : GQ →* ZHat where
  toFun := liftZ
  map_one' := ZHat.eq_of_mod fun m _ => by rw [reduce,map_one,map_one];rfl
  map_mul' a b := ZHat.eq_of_mod fun m _ => by
    rw [map_mul,reduce,reduce,reduce,map_mul];rfl

def units : GQ →* ZHatˣ := action.toHomUnits
lemma nonzero : ω0 ≠ 0 := by
  unfold ω0
  exact mul_ne_zero (mul_ne_zero (by norm_num) Complex.I_ne_zero)
    (by exact_mod_cast Real.pi_ne_zero)

def V : Vertex K Unit where
  P := GeneralLinearGroup.scalar Unit (Units.mk0 ω0 nonzero)
  gal := (GeneralLinearGroup.scalar Unit).comp (units.comp (GK K).subtype)

lemma period : V.P.val = Matrix.diagonal (fun _ => ω0) := rfl
lemma cyclo : Cyclo V n := by
  intro σ
  change ZHat.mod n ((Matrix.scalar Unit (liftZ σ.val)) () ()) = _
  rw [Matrix.scalar_apply,Matrix.diagonal_apply_eq,reduce]

lemma indep (ht : Transcendental ℚ x0) : AlgebraicIndependent ℚ (point x0) := by
  let : Subsingleton Ix := ⟨by
    rintro (⟨⟨⟩,⟨⟩⟩|a) (⟨⟨⟩,⟨⟩⟩|b) <;> first | rfl | contradiction⟩
  exact (algebraicIndependent_singleton_iff key).mpr ht

lemma orig (ht : Transcendental ℚ x0) : Nonempty Origin := by
  obtain ⟨D,hD⟩ := FieldDerivation.derivation_of_independent (indep ht) (point x0)
  exact ⟨⟨indep ht,D,hD key⟩⟩

def basis (ht : Transcendental ℚ x0) : Origin := Classical.choice (orig ht)
end Axis

end OAI.NumberTheory.Transcendence.Finite25.Fourier

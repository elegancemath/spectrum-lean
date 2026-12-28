module
public import Finite25.Moves
import all OAI.NumberTheory.Transcendence.Exponential.Displacement.Sampling
@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Finite25.Fourier
open Drive Curves Curves.Kernel Curves.Continuation MatrixApprox Matrix Finite25.One
open scoped Kronecker
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 2048
variable {n : ℕ} [NeZero n]

namespace Axis
open Exponential Exponential.Displacement Exponential.Displacement.Witness
open Exponential.Probe Arith PolyAction
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 100000000

abbrev Γ := GK K
def χ (p : Nat.Primes) : Γ →* (ZMod p)ˣ := (modCyc p).comp Γ.subtype

lemma distinct (p : Nat.Primes) (hp : 17 ≤ p.val) (a : (ZMod p)ˣ) (z : ZMod p) :
    ∃ j : Fin 3, (4:ZMod p)^j.val*a.val ≠ 1 ∧ (4:ZMod p)^j.val*a.val ≠ z := by
  have dis (l m : ℕ) (hl : l ≤ 16) (hm : m ≤ 16) (hne : l ≠ m) :
      (l:ZMod p)*a.val ≠ m*a.val := by
    intro e
    have eq := mul_right_cancel₀ a.ne_zero e
    rw [ZMod.natCast_eq_natCast_iff',Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at eq
    exact hne eq
  have e1 := dis 1 4 (by decide) (by decide) (by decide)
  have e2 := dis 1 16 (by decide) (by decide) (by decide)
  have e3 := dis 4 16 (by decide) (by decide) (by decide)
  by_contra! h
  have h0 := h 0
  have h1 := h 1
  have h2 := h 2
  change (4:ZMod p)^0 * a.val ≠ 1 → (4:ZMod p)^0 * a.val = z at h0
  change (4:ZMod p)^1 * a.val ≠ 1 → (4:ZMod p)^1 * a.val = z at h1
  change (4:ZMod p)^2 * a.val ≠ 1 → (4:ZMod p)^2 * a.val = z at h2
  norm_num only [pow_zero,pow_one,one_mul] at e1 e2 e3 h0 h1 h2
  by_cases ha : a.val = 1
  · exact e3 ((h1 (fun hh => e1 (ha.trans hh.symm))).trans
      (h2 (fun hh => e2 (ha.trans hh.symm))).symm)
  · have hb : (4:ZMod p)*a.val = 1 := by
      by_contra hb
      exact e1 ((h0 ha).trans (h1 hb).symm)
    exact e2 ((h0 ha).trans (h2 (fun hh => e3 (hb.trans hh.symm))).symm)

theorem cover (p : Nat.Primes) (hp : 17 ≤ p.val) (z : ZMod p)
    {C : ℕ} (hc : 6 ≤ C) :
    Often (C:ℝ)⁻¹ fun σ => ∃ h : σ ∈ Γ, (χ p ⟨σ,h⟩).val ≠ 1 ∧ (χ p ⟨σ,h⟩).val ≠ z := by
  obtain ⟨τ,hτ⟩ := moves p hp
  have hl : IsLocallyConstant (χ p) :=
    (isLocallyConstant_modCyc p.val).comp_continuous continuous_subtype_val
  let t := {u : (ZMod p)ˣ | u.val ≠ 1 ∧ u.val ≠ z}
  have ht : IsClopen ((χ p) ⁻¹' t) := ⟨⟨hl tᶜ⟩,hl t⟩
  have h : ∃ w : Fin 3 → Γ, ∀ σ : Γ, ∃ j, w j * σ ∈ (χ p) ⁻¹' t := by
    refine ⟨fun j => τ^j.val, fun σ => ?_⟩
    obtain ⟨j,hj⟩ := distinct p hp (χ p σ) z
    use j
    change (χ p (τ^j.val * σ)).val ≠ 1 ∧ (χ p (τ^j.val * σ)).val ≠ z
    have e : (χ p τ).val = 4 := hτ
    simpa only [map_mul,map_pow,Units.val_mul,Units.val_pow_eq_pow_val,e] using
      (show (4:ZMod p)^j.val*(χ p σ).val ≠ 1 ∧
        (4:ZMod p)^j.val*(χ p σ).val ≠ z from hj)
  refine (oftenLeftCover _ (isOpen_GK K) _ ht h).mono ?_ (fun _ => id)
  have hi : 0 < (GK K).index := by rw [index_GK]; exact Module.finrank_pos
  apply inv_anti₀ (by positivity)
  rw [Nat.cast_le,Fintype.card_fin]
  have hi' := index
  omega

end Axis

end OAI.NumberTheory.Transcendence.Finite25.Fourier

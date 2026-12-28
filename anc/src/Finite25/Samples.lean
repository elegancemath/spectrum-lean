module
public import Finite25.Installed
public import OAI.NumberTheory.Transcendence.Shared.PolyAction.Span
public import OAI.NumberTheory.Transcendence.Exponential.Displacement.Sampling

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

open MvPolynomial

lemma frame_surj {k : Type} [Field k] (c : Matrix (Fin 1) (Fin 1) k)
    (h : c 0 0 ≠ 0) : Function.Surjective (vecMul · (bFrame 0 c)) := by
  intro z
  refine ⟨Sum.elim (fun _ => z 0) (fun _ => z 0-z 1/c 0 0),?_⟩
  funext a
  change Fin 2 at a
  fin_cases a <;> simp [vecMul,dotProduct,Fintype.sum_sum_type,bFrame]
  field_simp
  ring

lemma good {k : Type} [Field k] (z : Ix → k) (h : z key ≠ 1) : H.Good z := by
  have hd : 1-z key ≠ 0 := sub_ne_zero.mpr h.symm
  have hc : (H.c.map (aeval z)) (0:Fin 1) (0:Fin 1) ≠ 0 := by
    change aeval z ((1-X key)^2 : MvPolynomial Ix ℤ) ≠ 0
    simpa using pow_ne_zero 2 hd
  refine ⟨?_,?_,frame_surj _ hc⟩
  · change aeval z (1-X key : MvPolynomial Ix ℤ) ≠ 0
    simpa using hd
  · rw [isUnit_iff_isUnit_det,isUnit_iff_ne_zero]
    change Matrix.det (H.c.map (aeval z) : Matrix (Fin 1) (Fin 1) k) ≠ 0
    exact ne_of_eq_of_ne (Matrix.det_fin_one (H.c.map (aeval z) : Matrix (Fin 1) (Fin 1) k)) hc

lemma shift {k : Type} [Field k] (z z' : Ix → k)
    (h : z key ≠ 1) (h' : z' key ≠ 1) (ne : z key ≠ z' key) :
    aeval z (H.u (0:Fin 1)) / aeval z H.d ≠ aeval z' (H.u (0:Fin 1)) / aeval z' H.d := by
  change aeval z (-X key : MvPolynomial Ix ℤ) / aeval z (1-X key : MvPolynomial Ix ℤ)
    ≠ aeval z' (-X key : MvPolynomial Ix ℤ) / aeval z' (1-X key : MvPolynomial Ix ℤ)
  simp only [map_neg,map_sub,map_one,aeval_X]
  intro e
  have he := (div_eq_div_iff (sub_ne_zero.mpr h.symm) (sub_ne_zero.mpr h'.symm)).mp e
  apply ne
  linear_combination -he

theorem samples (p : Nat.Primes) (J : ℕ) (hj : 2+J < p.val) :
    ∃ pt : H.Key J → Ix → ZMod p, H.Sample pt ∧
      ∀ j, pt j key ≠ 0 ∧ pt j key ≠ 1 := by
  let f : MvPolynomial Ix (ZMod p) := X key * (1-X key)
  have he : f ≠ 0 := by
    apply mul_ne_zero (X_ne_zero _)
    intro h
    have e := congrArg (eval (fun _ => (0:ZMod p))) h
    simp at e
  have hd : f.totalDegree ≤ 2 := by
    refine (totalDegree_mul _ _).trans ?_
    exact (add_le_add (le_refl _) (totalDegree_sub _ _)).trans (by simp)
  have hdeg : f.totalDegree + J < Nat.card (ZMod p) := by
    rw [Nat.card_eq_fintype_card,ZMod.card]
    omega
  obtain ⟨pt,hpt,hb⟩ := exists_basis_evalVec (span_evalVec_open f he (Or.inr hdeg))
  have g (j) : pt j key ≠ 0 ∧ pt j key ≠ 1 := by
    have y : eval (pt j) f ≠ 0 := hpt j
    simp only [f,eval_mul,eval_sub,map_one,eval_X,ne_eq,mul_eq_zero,sub_eq_zero,not_or] at y
    exact ⟨y.1,Ne.symm y.2⟩
  exact ⟨pt,⟨fun j => good _ (g j).2,hb⟩,g⟩

end Axis

end OAI.NumberTheory.Transcendence.Finite25.Fourier

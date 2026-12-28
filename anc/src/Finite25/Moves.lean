module
public import Finite25.BasePoint
public import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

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

open IntermediateField Polynomial
lemma index : (GK K).index ≤ 2 := by
  rw [index_GK,K,adjoin.finrank iIntegral,natDegree_le_iff_degree_le]
  let f : ℚ[X] := X^2+1
  have h : f ≠ 0 := by
    intro he
    have e := congrArg (Polynomial.eval 0) he
    simp [f] at e
  exact (minpoly.degree_le_of_ne_zero ℚ Complex.I h (by simp [f,Complex.I_sq])).trans
    (by unfold f;compute_degree; norm_num)

lemma square (g : GQ) : g^2 ∈ GK K := by
  have hi : 0 < (GK K).index := by rw [index_GK];exact Module.finrank_pos
  have h := index
  rcases (by omega : (GK K).index = 1 ∨ (GK K).index = 2) with h1|h2
  · rw [Subgroup.index_eq_one.mp h1]; trivial
  · exact Subgroup.sq_mem_of_index_two h2 _

lemma moves (p : Nat.Primes) (hp : 17 ≤ p.val) :
    ∃ τ : GK K, (modCyc p.val τ.val).val = 4 := by
  have hc : Nat.Coprime 2 p.val := by
    apply Nat.Coprime.symm
    exact p.2.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) (by omega))
  have hz := isPrimitiveRoot_tateRoot p.val
  have hz' := hz.pow_of_coprime 2 hc
  have irr := cyclotomic.irreducible_rat p.2.pos
  have eq : minpoly ℚ (tateRoot p.val ^ 2) = minpoly ℚ (tateRoot p.val) :=
    (hz'.minpoly_eq_cyclotomic_of_irreducible irr).symm.trans
      (hz.minpoly_eq_cyclotomic_of_irreducible irr)
  obtain ⟨g,hg⟩ := minpoly.exists_algEquiv_of_root
    (Algebra.IsAlgebraic.isAlgebraic (R:=ℚ) (tateRoot p.val ^ 2))
    (x:=tateRoot p.val) (by rw [eq,minpoly.aeval])
  have h2 : (modCyc p.val g).val = 2 := by
    apply injective_tateChar
    rw [← gal_tateRoot,hg,← tateChar_natCast]
    norm_num
  refine ⟨⟨g^2,square g⟩,?_⟩
  change (modCyc p.val (g^2)).val = 4
  rw [map_pow,Units.val_pow_eq_pow_val,h2]
  norm_num

end Axis

end OAI.NumberTheory.Transcendence.Finite25.Fourier

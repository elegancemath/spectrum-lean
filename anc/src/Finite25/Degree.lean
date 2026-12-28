module
public import OAI.NumberTheory.Transcendence.Exponential.Lift.Build
public import OAI.NumberTheory.Transcendence.MatrixApprox.Height
public import Finite25.Entries

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Lift.Config
open Finite25 Probe Drive PolyAction Arith MatrixApprox Layout
open Matrix Filter Real
open scoped Kronecker
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000
variable (P : Config)

namespace DegAux
open MvPolynomial
variable {σ : Type} [DecidableEq σ] {D F : ℕ}
abbrev PP := Polynomial qbar
def bounded (p : MvPolynomial σ PP) (d : ℕ) :=
  ∀ m, (p.coeff m).natDegree ≤ d

lemma mul {p q : MvPolynomial σ PP} (hp : bounded p D) (hq : bounded q F) :
    bounded (p*q) (D+F) := by
  intro m
  rw [coeff_mul_apply]
  exact Polynomial.natDegree_sum_le_of_forall_le _ _ (fun t _ =>
    Polynomial.natDegree_mul_le.trans (Nat.add_le_add (hp _) (hq _)))

lemma pow {p : MvPolynomial σ PP} (hp : bounded p D) (n : ℕ) :
    bounded (p^n) (D*n) := by
  induction n with
  | zero =>
    intro m
    rw [pow_zero,coeff_one_apply]
    split <;> simp
  | succ n ih =>
    rw [pow_succ,Nat.mul_succ]
    exact mul ih hp

lemma mono (p : σ → MvPolynomial σ PP) (hp : ∀ i, bounded (p i) D) (α : σ →₀ ℕ) :
    bounded (α.prod (fun k n => p k ^ n)) (D*α.degree) := by
  induction α using Finsupp.induction with
  | zero =>
    intro m
    rw [Finsupp.prod_zero_index, coeff_one_apply]
    split <;> simp
  | single_add i n f _ _ ih =>
    rw [map_add,Finsupp.degree_single,Nat.mul_add,
      Finsupp.prod_add_index' (fun i => pow_zero (p i)) (fun i a b => pow_add (p i) a b),
      Finsupp.prod_single_index (h := fun k n => p k ^ n) (pow_zero _)]
    exact mul (pow (hp i) n) ih

lemma aff [Fintype σ] (M : Matrix σ σ PP) (v : σ → PP)
    (hM : ∀ i j, (M i j).natDegree ≤ D) (hv : ∀ i, (v i).natDegree ≤ D) (i : σ) :
    bounded (affine M v i) D := by
  intro m
  rw [affine,coeff_add_apply,coeff_sum_apply]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun j _ => ?_)
    rw [coeff_C_mul_apply, coeff_X_apply]
    split <;> simp [hM]
  · rw [coeff_C_apply]
    split <;> simp [hv]

lemma book (b : Book) (ℓ : Matrix b.τ b.σ PP)
    (h : ∀ i j, (ℓ i j).natDegree ≤ D) (p q : b.Leaf) :
    (b.X ℓ p q).natDegree ≤ D*b.d := by
  have hM : ∀ i j, (b.lin 1 ℓ 1 i j).natDegree ≤ D := by
    rintro (i|i) (j|j) <;> simp [Book.lin, Matrix.one_apply, h] <;> split <;> simp
  have hv : ∀ i : b.σ ⊕ b.τ, (Sum.elim (0 : b.σ → PP) (0 : b.τ → PP) i).natDegree ≤ D := by
    rintro (i|i) <;> simp
  rw [Book.X, Book.act, Matrix.of_apply]
  split
  · rename_i hp
    exact (mono _ (aff _ _ hM hv) (b.powers p) (b.powers q)).trans (Nat.mul_le_mul_left D hp)
  · rw [Matrix.one_apply]
    split <;> simp

lemma read (f : P.T → PP) (h : ∀ t, (f t).natDegree ≤ D)
    (d : P.Addr) (a : d.Arg) (b : Bool) (i j) :
    (P.readX f d a b i j).natDegree ≤ D := by
  rw [readX,Matrix.mul_apply]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun k _ => ?_)
  refine Polynomial.natDegree_mul_le.trans ?_
  simp [Layout.sense]
  split <;> simp [h]

end DegAux

theorem degree_entries {D : ℕ} (f : P.T → Polynomial qbar)
    (h : ∀ t, (f t).natDegree ≤ D) : P.Deg f (D*P.degree) := by
  intro d b i
  dsimp only [entries, symbol,xBlock]
  rw [Matrix.kroneckerMap_apply,← map_padAll]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Matrix.map_apply, Polynomial.natDegree_C, Nat.add_zero]
  apply DegAux.book
  intro u v
  rw [Matrix.kroneckerMap_apply,map_one,one_smul]
  refine Polynomial.natDegree_mul_le.trans ?_
  rw [Matrix.one_apply]
  split <;> simp [DegAux.read P f h]

end OAI.NumberTheory.Transcendence.Exponential.Lift.Config

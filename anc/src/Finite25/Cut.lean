module
public import OAI.NumberTheory.Transcendence.Curves.Continuation.Spec
public import OAI.NumberTheory.Transcendence.MatrixApprox.Basic

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Finite25
open MatrixApprox Matrix Curves.Continuation
open scoped Kronecker
variable {I : Type} [Fintype I] [DecidableEq I] {m l : ℕ}

theorem cut_zero (h : m ≤ l)
    (U : Matrix (I × Fin m) (I × Fin l) ℂ) (i v : I × Fin m) :
    cut 0 U i v = U i (v.1,Fin.castLE h v.2) := by
  rw [cut, Matrix.mul_apply, Finset.sum_eq_single (v.1, Fin.castLE h v.2)]
  · simp [Matrix.kroneckerMap_apply, translateMat_zero_apply]
  · rintro ⟨a,b⟩ _ hne
    rw [Matrix.kroneckerMap_apply, Matrix.one_apply, translateMat_zero_apply]
    by_cases h₁ : a = v.1
    · have h₂ : b.val ≠ v.2.val := fun e => hne (Prod.ext h₁ (Fin.ext e))
      simp [h₂]
    · simp [h₁]
  · simp

theorem near_cut_zero (h : m ≤ l) {r e : ℝ} {F M : Matrix (I × Fin m) (I × Fin l) ℂ}
    (hFM : Near r e F M) : Near r e (cut 0 F) (cut 0 M) := by
  have eq (G : Matrix (I × Fin m) (I × Fin l) ℂ) :
      cut 0 G = G.submatrix id (fun j : I × Fin m => (j.1, Fin.castLE h j.2)) :=
    Matrix.ext (cut_zero h G)
  rw [eq, eq]
  exact hFM.submatrix _ _

theorem cut_product (h : m ≤ l) {S : Set (Matrix I I ℂ)}
    {M : Matrix (I × Fin m) (I × Fin l) ℂ} (hm : M ∈ allowed m l S) :
    cut 0 M ∈ allowed m m S := by
  unfold allowed at hm ⊢
  induction hm using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨a, ha, b, rfl⟩ := hx
    apply Submodule.subset_span
    refine ⟨a,ha,b.submatrix id (Fin.castLE h),?_⟩
    exact Matrix.ext fun i j => cut_zero h _ i j
  | zero => simp [cut]
  | add x y _ _ hx hy =>
    rw [show cut 0 (x+y) = cut 0 x + cut 0 y by simp [cut, Matrix.add_mul]]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [show cut 0 (c • x) = c • cut 0 x by simp [cut, Matrix.smul_mul]]
    exact Submodule.smul_mem _ c hx

end OAI.NumberTheory.Transcendence.Finite25

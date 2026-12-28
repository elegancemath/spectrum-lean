module
public import Finite25.Spectrum

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Finite25.Fourier
open Drive Curves Curves.Kernel Curves.Continuation MatrixApprox Matrix Finite25.One
open scoped Kronecker
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 2048
variable {n : ℕ} [NeZero n]

def proj (r : ZMod n) : Matrix (Tile.Sheet n) (Tile.Sheet n) ℂ :=
  (1 : Matrix (GL Unit (ZMod n)) (GL Unit (ZMod n)) ℂ) ⊗ₖ
  Matrix.of fun x z : ZMod n => ZMod.stdAddChar (r*(z-x)) / (n:ℂ)

theorem idem (r s : ZMod n) : proj r * proj s = if r = s then proj r else 0 := by
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  let M (r : ZMod n) := Matrix.of fun x z : ZMod n => ZMod.stdAddChar (r*(z-x)) / (n:ℂ)
  have d : M r * M s = if r = s then M r else 0 := by
    ext x z
    rw [Matrix.mul_apply]
    simp only [M,of_apply,div_mul_div_comm,← Finset.sum_div]
    have eq (y : ZMod n) :
        ZMod.stdAddChar (r*(y-x)) * ZMod.stdAddChar (s*(z-y)) =
        ZMod.stdAddChar (s*z-r*x) * (ZMod.stdAddChar (r*y) * ZMod.stdAddChar (-(s*y))) := by
      rw [← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul]
      congr 1
      ring
    simp_rw [eq]
    rw [← Finset.mul_sum,orth]
    split
    · subst s
      rw [← mul_sub, of_apply]
      field_simp
    · simp
  unfold proj
  rw [← Matrix.mul_kronecker_mul,Matrix.one_mul,d]
  split <;> simp [M]

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {p q l : ℕ}

def liftM (P : Matrix (Tile.Sheet n) (Tile.Sheet n) ℂ)
    (B : Matrix (I × Fin p) (J × Fin q) ℂ) :
    Matrix ((Tile.Sheet n × I) × Fin p) ((Tile.Sheet n × J) × Fin q) ℂ :=
  Matrix.of fun x y => P x.1.1 y.1.1 * B (x.1.2,x.2) (y.1.2,y.2)

omit [Fintype I] [Fintype K] in
theorem liftM_mul (P Q : Matrix (Tile.Sheet n) (Tile.Sheet n) ℂ)
    (B : Matrix (I × Fin p) (J × Fin q) ℂ) (C : Matrix (J × Fin q) (K × Fin l) ℂ) :
    liftM P B * liftM Q C = liftM (P*Q) (B*C) := by
  apply Matrix.ext
  rintro ⟨⟨x,i⟩,a⟩ ⟨⟨z,k⟩,c⟩
  simp only [liftM, Matrix.mul_apply, of_apply, Fintype.sum_prod_type]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  repeat' (apply Finset.sum_congr rfl; intro _ _)
  ring

def mix (B : ZMod n → Matrix (I × Fin p) (J × Fin q) ℂ) :=
  ∑ r, liftM (proj r) (B r)

omit [Fintype I] [Fintype K] in
theorem mix_mul (B : ZMod n → Matrix (I × Fin p) (J × Fin q) ℂ)
    (C : ZMod n → Matrix (J × Fin q) (K × Fin l) ℂ) :
    mix B * mix C = mix (fun r => B r * C r) := by
  unfold mix
  rw [Matrix.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.mul_sum, Finset.sum_eq_single r]
  · rw [liftM_mul,idem,ite_eq_left rfl]
  · intro s _ he
    rw [liftM_mul,idem,ite_eq_right (Ne.symm he)]
    ext
    simp [liftM]
  · simp

omit [Fintype I] in
theorem mix_mid [DecidableEq J] (B : ZMod n → Matrix (I × Fin p) (J × Fin q) ℂ)
    (T : Matrix (Fin q) (Fin l) ℂ) :
    mix B * ((1 : Matrix (Tile.Sheet n × J) (Tile.Sheet n × J) ℂ) ⊗ₖ T) =
    mix (fun r => B r * ((1 : Matrix J J ℂ) ⊗ₖ T)) := by
  have h : (1 : Matrix (Tile.Sheet n × J) (Tile.Sheet n × J) ℂ) ⊗ₖ T =
      liftM (1 : Matrix (Tile.Sheet n) (Tile.Sheet n) ℂ) ((1 : Matrix J J ℂ) ⊗ₖ T) := by
    apply Matrix.ext
    rintro ⟨⟨x,i⟩,a⟩ ⟨⟨z,k⟩,c⟩
    simp only [liftM,of_apply,kroneckerMap_apply,Matrix.one_apply,Prod.mk.injEq]
    split_ifs <;> simp_all
  unfold mix
  rw [h,Matrix.sum_mul]
  exact Finset.sum_congr rfl fun _ _ => by rw [liftM_mul,Matrix.mul_one]

end OAI.NumberTheory.Transcendence.Finite25.Fourier

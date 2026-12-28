module
public import OAI.NumberTheory.Transcendence.Exponential.Displacement.Schedule
public import Finite25.Ratio
public import Mathlib.Tactic.FinCases
@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Finite25.One
open Exponential.Displacement PolyAction Matrix MvPolynomial
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 2048

abbrev Ix := Coord Unit Empty
def key : Ix := Sum.inl ((),())
def point (x : ℂ) : Ix → ℂ := fun _ => x

theorem frame {c : Matrix (Fin 1) (Fin 1) ℂ} (hc : c 0 0 ≠ 0) :
    Function.Bijective (bFrame 0 c).mulVec := by
  let M := bFrame (0 : Fin 1) c
  have e₁ (u : Fin 2 → ℂ) : (M *ᵥ u) (.inl 0) = u 0 + c 0 0 * u 1 := by
    change (∑ a : Fin 2, M (.inl 0) a * u a) = _
    simp [Fin.sum_univ_two, M, bFrame]
  have e₂ (u : Fin 2 → ℂ) : (M *ᵥ u) (.inr 0) = -(c 0 0) * u 1 := by
    change (∑ a : Fin 2, M (.inr 0) a * u a) = _
    simp [Fin.sum_univ_two, M, bFrame]
  constructor
  · intro u v h
    have h1 := congrFun h (.inl 0)
    have h2 := congrFun h (.inr 0)
    rw [e₁,e₁] at h1
    rw [e₂,e₂] at h2
    have he := mul_left_cancel₀ (neg_ne_zero.mpr hc) h2
    rw [he] at h1
    change (u : Fin 2 → ℂ) = v
    funext i
    fin_cases i
    · exact add_right_cancel h1
    · exact he
  · intro v
    let u : Fin 2 → ℂ := fun i => if i = 0 then v (.inl 0)+v (.inr 0) else -v (.inr 0)/c 0 0
    refine ⟨u, ?_⟩
    funext i
    rcases i with (i|i) <;> have hi : i = 0 := Subsingleton.elim .. <;> subst i
    · rw [e₁]; simp [u]; field_simp; ring
    · rw [e₂]; simp [u]; field_simp

def witness (x : ℂ) (hx : x ≠ 0) (hy : 1-x ≠ 0)
    (ind : AlgebraicIndependent ℚ (point x))
    (D : Derivation ℚ ℂ ℂ) (der : D x = x) :
    Witness (⊤ : Subgroup (GL Unit ℂ)) (point x) (1-x) where
  D := D
  L := 1
  w := -x/(1-x)
  e := 1
  d := 1-X key
  u := fun _ => -X key
  c := Matrix.of fun _ _ => (1-X key)^2
  indep := ind
  y_ne := hy
  D_x := by
    rw [Matrix.map_one, Matrix.one_mulVec] <;> try simp
    funext i
    exact der
  equivariance := by intros; simp
  w_eq := by simp [der]
  e_pos := by decide
  d_ne := by simpa [point] using hy
  linearIndependent := by rw [linearIndependent_unique_iff]; simp
  w_pow := by simp [point]; field_simp
  y_mul := by intro j; have hj : j = 0 := Subsingleton.elim ..; subst j; simp [point,pow_two]
  moves := by
    let g := Matrix.GeneralLinearGroup.scalar Unit (Units.mk0 (2 : ℂ) (by norm_num))
    have ev : translate (point x) g.val key = x*2 := by
      unfold key
      rw [translate_inl, Fintype.sum_unique]
      rfl
    refine ⟨0,g,Subgroup.mem_top _,?_⟩
    simp only [map_neg,map_sub,map_one,aeval_X, ev,point]
    intro h
    apply hx
    linear_combination h
  det_ne := by
    rw [Matrix.det_fin_one]
    intro h
    have he := congrArg (aeval (point x)) h
    simp [point,hy] at he
  frame := by
    apply frame
    simp [point,hy]
end OAI.NumberTheory.Transcendence.Finite25.One

module
public import OAI.NumberTheory.Transcendence.Exponential.Displacement.Schedule
public import Finite25.One
public import Mathlib.Tactic.FinCases
@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Finite25.One
open Exponential.Displacement PolyAction Matrix MvPolynomial
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 2048

def r0 := (↑X0 : ℂ)⁻¹
def x0 := (Real.pi : ℂ) * r0
def ω0 := 2 * Complex.I * (Real.pi : ℂ)

theorem y0 : Complex.exp 1 * r0 = 1-x0 := by
  have hx : X0 ≠ 0 := by linarith [span_X0.1]
  have h : (↑X0:ℂ) ≠ 0 := by exact_mod_cast hx
  rw [eq_sub_iff_add_eq, x0, ← add_mul]
  have e : Complex.exp 1 + ↑Real.pi = (↑X0:ℂ) := by simp [X0]
  rw [e,r0,mul_inv_cancel₀ h]

theorem scale (θ : qbar) (h : qbar.val θ * (2*Complex.I) = 1)
    (l j : ℕ) (a : ℤ) :
    Complex.exp 1 ^ l * ((a:ℂ) * (qbar.val θ)^j * r0^(l+j)) * ω0^j =
      (1-x0)^l * (a:ℂ) * x0^j := by
  have e : qbar.val θ * r0 * ω0 = x0 := by
    unfold ω0 x0
    rw [← mul_assoc, show qbar.val θ * r0 * (2*Complex.I) = r0 by
      rw [mul_right_comm,h,one_mul]]
    ring
  rw [← y0, ← e, pow_add, mul_pow, mul_pow, mul_pow]
  ring

theorem evalPower {J : ℕ} (m : Mon Ix J) (x : ℂ) :
    evalVec J (point x) m = x^m.val.degree := by
  rw [evalVec,Finsupp.prod_pow,Finsupp.degree_eq_sum]
  exact Finset.prod_pow_eq_pow_sum _ _ _

theorem diffPower {D : Derivation ℚ ℂ ℂ} {x : ℂ} (hx : D x = x) (j : ℕ) :
    D (x^j) = (j:ℂ) * x^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ,D.leibniz,ih,hx,smul_eq_mul,smul_eq_mul,Nat.cast_succ]
    ring

abbrev W := Witness (⊤ : Subgroup (GL Unit ℂ)) (point x0) (1-x0)
variable (w : W) {J N : ℕ}

def factor (t : ℤ) (l : ℕ) (i : w.Island) (a : w.Arg J i) : ℤ :=
  match i with
  | none => t ^ a.1.val
  | some _ => t^a.1.val * (t^(w.e+1) - (l:ℤ)*t - (a.2.val.degree:ℤ))

theorem column {l : ℕ} (hl : l ≤ N) (hw : w.D x0 = x0)
    (t : ℤ) (i : w.Island) (a : w.Arg J i) :
    ((w.ev (J:=J) (N:=N) (t:ℂ)) ᵥ* ((w.mat J N l i).map (Int.castRingHom ℂ))) a =
      (1-x0)^l * (factor w t l i a : ℂ) * x0^a.2.val.degree := by
  cases i with
  | none =>
    rcases a with ⟨i,m⟩
    refine (w.ev_matA hl (t:ℂ) i m).trans ?_
    rw [evalPower]
    simp [factor, mul_assoc]
  | some k =>
    rcases a with ⟨i,m⟩
    refine (w.ev_matB hl (t:ℂ) i m).trans ?_
    rw [evalPower, diffPower hw]
    simp [factor]
    ring
end OAI.NumberTheory.Transcendence.Finite25.One

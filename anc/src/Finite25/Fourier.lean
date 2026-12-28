module
public import Finite25.Code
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

def phase (a : ℤ) (L : ℂ) (r : ZMod n) :=
  Complex.exp ((a:ℂ) * (r.val:ℂ) * L / (n:ℂ))

def wave (a : ℤ) (L : ℂ) (h' h : ZMod n) :=
  (∑ r : ZMod n, ZMod.stdAddChar (r*(h-h')) * phase a L r) / (n:ℂ)

lemma periodic (a j : ℤ) (r : ZMod n) :
    phase a (j*ω0) r = ZMod.stdAddChar (r*((a*j:ℤ):ZMod n)) := by
  have eq : r*((a*j:ℤ):ZMod n) = (((r.val:ℤ) * (a*j):ℤ):ZMod n) := by simp
  rw [eq, ZMod.stdAddChar_coe, phase, ω0]
  push_cast
  congr 1
  ring

theorem character_sum (a j : ℤ) (h' h : ZMod n) :
    wave a (j*ω0) h' h = if h' = h + ((a*j:ℤ):ZMod n) then 1 else 0 := by
  unfold wave
  simp_rw [periodic,← AddChar.map_add_eq_mul,← mul_add]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar n), ZMod.card,
    show h-h'+((a*j:ℤ):ZMod n) = h+((a*j:ℤ):ZMod n)-h' by ring]
  simp only [sub_eq_zero,eq_comm (a:=h'),Nat.cast_ite,Nat.cast_zero]
  split
  · exact div_self (by exact_mod_cast (NeZero.ne n))
  · exact zero_div _

lemma orth (r s : ZMod n) :
    ∑ h : ZMod n, ZMod.stdAddChar (r*h) * ZMod.stdAddChar (-(s*h)) =
    if r = s then (n:ℂ) else 0 := by
  simp_rw [← AddChar.map_add_eq_mul,
    show ∀ h : ZMod n, r*h + -(s*h) = h*(r-s) from fun h => by ring]
  rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar n), ZMod.card]
  simp [sub_eq_zero]

lemma convolution (a : ℤ) (p q : ℂ) (x z : ZMod n) :
    ∑ y : ZMod n, wave a p x y * wave a q y z = wave a (p+q) x z := by
  have nn : (n:ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  let f (y r s : ZMod n) :=
    ZMod.stdAddChar (r*(y-x)) * phase a p r * (ZMod.stdAddChar (s*(z-y)) * phase a q s)
  have h (r s) : ∑ y, f y r s =
      (ZMod.stdAddChar (s*z-r*x) * (phase a p r * phase a q s)) *
      (if r = s then (n:ℂ) else 0) := by
    rw [← orth, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    unfold f
    rw [mul_mul_mul_comm,← AddChar.map_add_eq_mul,← AddChar.map_add_eq_mul,
      show r*(y-x)+s*(z-y)=s*z-r*x+(r*y+ -(s*y)) by ring,AddChar.map_add_eq_mul]
    ring
  have aux : ∑ y, ∑ r, ∑ s, f y r s =
      (∑ r, ZMod.stdAddChar (r*(z-x)) * phase a (p+q) r) * (n:ℂ) := by
    rw [Finset.sum_comm,Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_comm]
    simp_rw [h]
    rw [Finset.sum_eq_single r]
    · rw [ite_eq_left rfl,← mul_sub,phase,phase,phase,← Complex.exp_add]
      congr 3
      ring
    · intro s _ e
      rw [ite_eq_right (Ne.symm e),mul_zero]
    · simp
  unfold wave
  simp_rw [div_mul_div_comm,Finset.sum_mul_sum,← Finset.sum_div]
  exact (congrArg (fun t => t / ((n:ℂ)*n)) aux).trans (by field_simp)
end OAI.NumberTheory.Transcendence.Finite25.Fourier

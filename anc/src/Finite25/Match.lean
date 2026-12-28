module
public import OAI.NumberTheory.Transcendence.Exponential.Lift.Build
public import OAI.NumberTheory.Transcendence.MatrixApprox.Height
public import Finite25.Conclude
public import Finite25.Code

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Lift.Config
open Finite25 Finite25.One Probe Drive PolyAction Arith MatrixApprox Layout
open Matrix Filter Real
open scoped Kronecker
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000
variable (P : Config) (w : One.W) (J N : ℕ)

def ell (i : P.Key) := P.B.pos i.1 i.2.1

/-- Required identification of the fixed board and the actual Witness columns.
    'column' concerns only entries of E*T before M and before the transfer. -/
structure Align where
  t : ℤ
  E : P.B.W → ℂ
  θ : qbar
  hθ : qbar.val θ * (2*Complex.I) = 1
  mem : qbar.val θ ∈ P.s.K
  β : (P.s.β : ℂ) = 1
  deriv : w.D x0 = x0
  count : ∀ u, P.ell u ≤ N
  side : P.Key → w.Island
  arg : ∀ u, w.Arg J (side u)
  reg : P.Key → P.V
  column : ∀ i k j,
    (E ᵥ* castZ[ℂ] (P.B.T i k)) j =
      (w.ev (J:=J) (N:=N) (t:ℂ) ᵥ*
        (w.mat J N (P.B.pos i k) (side ⟨i,k,j⟩)).map (Int.castRingHom ℂ)) (arg ⟨i,k,j⟩)
  select : ∀ i k j s v, P.s.M i j s v =
    if s = j then (if v = reg ⟨i,k,j⟩ then 1 else 0) else 0
  period : ∀ u v, P.C.val (reg u) v =
    if v = reg u then ω0^(arg u).2.val.degree else 0

namespace Align
variable {P w J N} (U : P.Align w J N)

def j (a : P.Key) := (U.arg a).2.val.degree
def factorZ (a : P.Key) := One.factor w U.t (P.ell a) (U.side a) (U.arg a)
def poly (i : P.T) : Polynomial qbar :=
  if i.2 = U.reg i.1 then
    Polynomial.C (((U.factorZ i.1 : ℤ) : qbar) * U.θ ^ U.j i.1) *
      Polynomial.X^(P.ell i.1 + U.j i.1)
  else 0

theorem deg (t : P.T) : (U.poly t).natDegree ≤ N + J := by
  unfold poly
  split
  · refine Polynomial.natDegree_mul_le.trans ?_
    rw [Polynomial.natDegree_C,zero_add,Polynomial.natDegree_X_pow]
    exact Nat.add_le_add (U.count _) (U.arg t.1).2.le
  · simp

theorem field (t : P.T) (k : ℕ) : qbar.val ((U.poly t).coeff k) ∈ P.s.K := by
  unfold poly
  split
  · rw [Polynomial.C_mul_X_pow_eq_monomial,Polynomial.coeff_monomial]
    split
    · rw [map_mul,map_intCast,map_pow]
      exact P.s.K.mul_mem (intCast_mem _ _) (pow_mem U.mem _)
    · simp
  · simp

theorem law : P.exactLaw (P.evalAt (P.complexify U.poly) r0) U.E := by
  intro i k j
  let a : P.Key := ⟨i,k,j⟩
  have ev (v : P.V) : P.evalAt (P.complexify U.poly) r0 (a,v) =
      if v = U.reg a then ((U.factorZ a:ℂ) * (qbar.val U.θ)^U.j a * r0^(P.ell a+U.j a))
      else 0 := by
    simp only [evalAt,complexify,poly]
    split <;> simp
  funext v
  rw [Pi.smul_apply, smul_eq_mul,U.β,vecMul,vecMul,dotProduct,dotProduct]
  change Complex.exp 1 ^ P.ell a * (∑ s, P.evalAt (P.complexify U.poly) r0 (a,s) * P.C.val s v) = _
  rw [Finset.sum_eq_single (U.reg a),Finset.sum_eq_single j]
  · have lim : P.B.pos i k ≤ N := U.count a
    rw [ev,ite_eq_left rfl,U.period,U.column,One.column w lim U.deriv,
      Matrix.map_apply, U.select i k j j v,ite_eq_left rfl]
    by_cases hv : v = U.reg a
    · rw [ite_eq_left hv,ite_eq_left hv,map_one,mul_one,← mul_assoc]
      exact One.scale U.θ U.hθ (P.ell a) (U.j a) (U.factorZ a)
    · rw [ite_eq_right hv,ite_eq_right hv,map_zero,mul_zero,mul_zero,mul_zero]
  · intro s _ h
    rw [Matrix.map_apply,U.select i k j s v,ite_eq_right h,map_zero,mul_zero]
  · simp
  · intro s _ h
    rw [ev, ite_eq_right h,zero_mul]
  · simp

theorem fromWitness {H μ : ℝ} (hs : 10^10 ≤ P.B.s)
    (sep : P.Sep U.E) (hg : P.Offered)
    (hh : 1000*(((N+J)*P.degree:ℕ):ℝ) < H) (hc : (P.A:ℝ)*H < μ) :
    Finite25.Bound X0 μ :=
  P.concluded hs U.poly U.E sep U.law U.field U.deg (P.instruments hg) hh hc

end Align

end OAI.NumberTheory.Transcendence.Exponential.Lift.Config

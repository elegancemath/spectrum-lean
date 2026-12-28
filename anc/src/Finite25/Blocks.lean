module
public import OAI.NumberTheory.Transcendence.Exponential.Lift.Build
public import OAI.NumberTheory.Transcendence.MatrixApprox.Height
public import Finite25.Gauges
public import Finite25.Horner

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Lift.Config
open Finite25 Probe Drive PolyAction Arith MatrixApprox Layout
open Matrix Filter Real
open scoped Kronecker
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000
variable (P : Config)

def evalAt {R : Type} [CommRing R] (f : P.T → Polynomial R) (r : R) :=
  fun t => (f t).eval r

def symbol {R : Type} [CommRing R] (p : P.L.PadRule R)
    (f : P.T → Polynomial R) (k : R) (z : P.L.ZDir P.Zn)
    (d : P.Addr) (a : d.Arg) (b : Bool) :=
  P.L.xBlock (fun i => (p i).map (Polynomial.C : R →+* Polynomial R)) z
    (Polynomial.C k • P.readX f d a b)

theorem realize {R : Type} [CommRing R] (p : P.L.PadRule R)
    (f : P.T → Polynomial R) (k : R) (z : P.L.ZDir P.Zn)
    (d : P.Addr) (a : d.Arg) (b : Bool) (r : R) :
    (P.symbol p f k z d a b).map (Polynomial.evalRingHom r) =
    P.L.xBlock p z (k • P.readX (P.evalAt f r) d a b) := by
  rw [symbol, map_xBlock]
  have e : (fun i => ((p i).map (Polynomial.C : R →+* Polynomial R)).map
      (Polynomial.evalRingHom r)) = p := by
    funext i
    ext
    simp
  rw [e]
  congr 1
  rw [show P.evalAt f r = (Polynomial.evalRingHom r) ∘ f from rfl, ← map_readX]
  ext
  simp

def exactLaw (u : P.T → ℂ) (E : P.B.W → ℂ) :=
  ∀ i k j, (Complex.exp P.s.β) ^ P.B.pos i k •
    ((fun v => u (⟨i,k,j⟩,v)) ᵥ* P.C.val) =
       (E ᵥ* castZ[ℂ] (P.B.T i k)) ᵥ* castZ[ℂ] (P.s.M i j)

theorem solder_at {u : P.T → ℂ} {E : P.B.W → ℂ}
    (h : P.exactLaw u E) (d : P.Addr) (a : d.Arg) (b : Bool) :
    P.signal d • P.readX u d a b = P.target E d a b := by
  suffices g : P.signal d • (P.readX u d a b * P.C.val) =
      P.readX (P.link E) d a b by
    rw [target, ← g, Matrix.smul_mul, Matrix.mul_assoc, Units.mul_inv, Matrix.mul_one]
  ext i v
  refine congrFun (show P.signal d •
    ((P.readX u d a b).row i ᵥ* P.C.val) =
    (P.readX (P.link E) d a b).row i from ?_) v
  rw [signal,readX, readX, dirX, sense_x, sense_x, sum_vecMul, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [smul_vecMul, smul_comm]
  exact congrArg (_ • ·) (h _ _ j)

end OAI.NumberTheory.Transcendence.Exponential.Lift.Config

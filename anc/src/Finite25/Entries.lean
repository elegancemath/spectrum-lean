module
public import OAI.NumberTheory.Transcendence.Exponential.Lift.Build
public import OAI.NumberTheory.Transcendence.MatrixApprox.Height
public import Finite25.Blocks

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Lift.Config
open Finite25 Probe Drive PolyAction Arith MatrixApprox Layout
open Matrix Filter Real
open scoped Kronecker
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1800000
variable (P : Config)

def entries (f : P.T → Polynomial qbar) (d : P.Addr) (b : Bool)
    (i : (d.Arg × P.L.ZDir P.Zn) × P.L.Reg × P.L.Reg) :=
  P.symbol P.padQ f 1 i.1.2 d i.1.1 b i.2.1 i.2.2

def Deg (f : P.T → Polynomial qbar) (D : ℕ) : Prop :=
  ∀ d b i, (P.entries f d b i).natDegree ≤ D

theorem familyX {D : ℕ} {H : ℝ} (f : P.T → Polynomial qbar)
    (hD : P.Deg f D) (hh : 1000 * (D:ℝ) < H) :
    ∀ᶠ q : ℕ in atTop, ∀ (p : ℤ), 0 < p → (p:ℝ) ≤ 6*q →
    ∀ d b, MatHeight (token (Finite25.length H q))
      (fun a => P.mechX (Finite25.length H q) (P.evalAt f ((q:qbar)/p)) d a b) := by
  have hp : 0 < H := by linarith [Nat.cast_nonneg (α:=ℝ) D]
  suffices h : ∀ d b, ∀ᶠ q : ℕ in atTop, ∀ (p : ℤ), 0 < p → (p:ℝ) ≤ 6*q →
      MatHeight (token (Finite25.length H q))
        (fun a => P.mechX (Finite25.length H q) (P.evalAt f ((q:qbar)/p)) d a b) by
    filter_upwards [eventually_all.mpr (fun d => eventually_all.mpr (h d))] with q hq
    exact fun p h0 h6 d b => hq d b p h0 h6
  intro d b
  obtain ⟨K,hK⟩ := horner D (P.entries f d b) (hD d b)
  filter_upwards [budget (A:=1) (C:=H+1) (by norm_num) hp hh (by linarith) 0
    ((D:ℝ)*log 6 + K),eventually_gt_atTop (0:ℕ)] with q hb hq
  intro p hp₀ hp₆
  let r := (q:qbar)/p
  let g (x : d.Arg × P.L.ZDir P.Zn) :=
    P.L.xBlock P.padQ x.2 (P.readX (P.evalAt f r) d x.1 b)
  have h : MatHeight (token (Finite25.length H q)) g := by
    rw [matHeight_iff]
    have eg : (fun i : (d.Arg × P.L.ZDir P.Zn) × P.L.Reg × P.L.Reg =>
        g i.1 i.2.1 i.2.2) = fun i => (P.entries f d b i).eval r := by
      funext i
      have e := P.realize P.padQ f 1 i.1.2 d i.1.1 b r
      rw [one_smul] at e
      exact congrArg (fun t => t i.2.1 i.2.2) e.symm
    rw [eg]
    apply (hK r).trans
    have h1 : height r ≤ log q + log 6 := height_ratio hq hp₀ hp₆
    unfold token
    linarith [hb.1,mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α:=ℝ) D)]
  refine h.restrict fun a i j => ?_
  rw [mechX, rawX, route_apply]
  split_ifs
  · exact fun _ => ⟨(a,_), _, _, rfl⟩
  · simp

theorem familyY :
    ∀ᶠ m : ℕ in atTop, ∀ d b, SmallHeight (token m) (P.mechY m d b) := by
  simp only [eventually_all]
  intro d b
  let g (_ : Unit) := P.L.yBlock (castZ[qbar] (P.dirY d b))
  have h : ∀ᶠ m : ℕ in atTop, MatHeight (token m) g := by
    simp only [matHeight_iff]
    exact tok_top.eventually (eventually_ge_atTop _)
  filter_upwards [h] with m hn
  refine hn.restrict fun _ i j => ?_
  rw [mechY, rawY, route_apply]
  split_ifs
  · exact fun _ => ⟨(), _, _, rfl⟩
  · simp

end OAI.NumberTheory.Transcendence.Exponential.Lift.Config

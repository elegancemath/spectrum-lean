-- Modified by ELEGANCE J29, 2026-12-27. Reduced log scale and recalibrated bounds.
module
-- ELEGANCE J20. Revised prime batches and quantitative bounds, 2026-12-26.
-- ELEGANCE J19. Modified quantitative bounds, 2026-12-26.
-- J3. Independent board scale, prime scale and local admission constant.
public import Finite25.Constants
public import Finite25.Output
public import OAI.NumberTheory.Transcendence.Exponential.Probe.Numeric
public import OAI.NumberTheory.Transcendence.Exponential.Probe.Global

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Finite25.One
open Exponential Exponential.Displacement Exponential.Probe Exponential.Lift
open Drive PolyAction Arith Matrix Filter
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 2048
set_option exponentiation.threshold 100000000
variable {K : IntermediateField ℚ ℂ} [NumberField K] (V : Vertex K Unit) {w : W} (S : w.Schedule)

def register (i : w.Island) (a : w.Arg S.J i) : Mon Unit S.J :=
  ⟨Finsupp.single () a.2.val.degree, by rw [Finsupp.degree_single]; exact a.2.le⟩

theorem cardOne (d : ℕ) : Nat.card (Mon Unit d) ≤ d+1 := by
  simpa [Nat.card_eq_fintype_card] using (Mon.card_le Unit d)

def seed (hsize : S.J+1 ≤ S.b) : Seed S.board where
  F := K
  K := K
  β := 1
  ι := Unit
  V := V
  d := S.J
  x := fun _ => 1
  M := fun i j => Matrix.of fun s v =>
    if s = j then (if v = register S i j then 1 else 0) else 0
  β_mem := by simp
  card_ι := by change Nat.card Unit ≤ S.b; simp; omega
  card_Mon := (cardOne S.J).trans hsize
  d_le := (Nat.le_succ _).trans hsize
  x_le := fun _ => by change (1:ℤ).natAbs ≤ S.b; simp; omega
  M_le := by
    intro i j a m
    have bound := Real.one_le_exp_iff.mpr (Nat.cast_nonneg (α:=ℝ) S.board.b)
    rw [Matrix.of_apply]
    split_ifs <;> simp <;> linarith

structure Data (S : w.Schedule) (V : Vertex K Unit) (Y : ℕ → ℕ) (c : ℕ) where
  I : Kit
  pack : Real.log I.n ≤ (S.b:ℝ)*10^300*((2*2^35+1)*8)
  big : Real.exp 1000 ≤ S.b
  hs : 10^10 ≤ S.s
  size : S.N+S.J ≤ S.b
  sj : S.J+1 ≤ S.b
  A2 : 2 ≤ S.b^50000
  c2 : 2 ≤ c
  cmax : c ≤ S.b^42000
  capLog : Real.log S.b ≤ 3000
  b2 : 2 ≤ S.b
  localWidth : width Y (S.b^50000) ≤ (S.b^50000)^60
  tiles (B) : 2 ≤ B → B ≤ S.b^50000 → 0 < width Y B ∧ width Y B ≤ B^S.b
  valid : (S.board.expand I).Valid
  κ : (ZMod I.n)ˣ
  act : (seed V S sj).Activates κ
  pad : (S.board.expand I).Pad
  ref : (S.board.expand I).Reference pad
  save : (show Seed (S.board.expand I) from {seed V S sj with}).Saves pad

namespace Data
variable {S V} {Y : ℕ → ℕ} {c : ℕ} (R : Data S V Y c)

def config : Config where
  B := S.board.expand R.I
  valid := R.valid
  large := R.big
  s := {seed V S R.sj with}
  κ := R.κ
  activates := R.act
  pad := R.pad
  refPad := R.ref
  saves := R.save
  A := S.b^50000
  Aeq := rfl
  A2 := R.A2
  cost := c
  cost_le := R.cmax
  deck := loopDeck V Y R.I.n
  capLog := R.capLog
  works := Tile.good V R.I.n R.A2 R.b2 R.tiles
  tileLog := by
    intro h i
    let A := S.b^50000
    have hA : 2 ≤ A := R.A2
    change Tile.Sheet R.I.n at h
    change AGL.Coord Unit at i
    have t0 : 0 < width Y A := (R.tiles A hA le_rfl).1
    have hle := (Nat.mod_lt h.2.val t0).le.trans R.localWidth
    have one : 1 ≤ A^60 := Nat.one_le_pow _ _ (by omega)
    change ((AGL.shift (fun _ : Unit => ((h.2.val % width Y A:ℕ):ℤ))).coord i).natAbs ≤ A^60
    have hz : (↑(h.2.val % width Y A) : ℤ).natAbs ≤ A^60 := by rw [Int.natAbs_natCast]; exact hle
    cases i <;> simp [AGL.offset_inv,one] <;> simpa using hz
  degree := R.I.n ^ Fintype.card S.board.W * S.b ^ 110000
  degree_eq := rfl

theorem offered {t : ℕ} (U : Loop V R.config.rep Y R.I.n (S.b^50000) c t)
    (h : ∀ᶠ m : ℕ in atTop, Nonempty (U.Arithmetic R.config.repCost m)) :
    R.config.Offered := by
  filter_upwards [U.create h] with m hm
  exact ⟨Curves.Continuation.len m t, hm⟩

end Data
end OAI.NumberTheory.Transcendence.Finite25.One

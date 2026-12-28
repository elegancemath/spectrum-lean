-- Modified by ELEGANCE J29, 2026-12-27. Reduced log scale and recalibrated bounds.
module
-- ELEGANCE J20. Revised prime batches and quantitative bounds, 2026-12-26.
-- ELEGANCE J19. Modified quantitative bounds, 2026-12-26.
-- J3. Independent board scale, prime scale and local admission constant.
-- ELEGANCE 2026-12-25. Adaptation for a two-scale proof. See NOTICE.md.
public import Finite25.Width
public import Finite25.Base
public import Finite25.Separate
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

omit [NumberField K] in
theorem carrier (hV : V.P.val = Matrix.diagonal (fun _ => ω0))
    (i : w.Island) (a : w.Arg S.J i) (v : Mon Unit S.J) :
    affMat S.J V.P.val 0 (register S i a) v =
      if v = register S i a then ω0^a.2.val.degree else 0 := by
  rw [hV,affMat_diagonal,Matrix.diagonal_apply]
  by_cases hh : v = register S i a
  · subst v
    rw [ite_eq_left rfl, ite_eq_left rfl,evalVec,Finsupp.prod_pow]
    simp [register]
  · rw [ite_eq_right (Ne.symm hh),ite_eq_right hh]

namespace Data
variable {S V} {Y : ℕ → ℕ} {c : ℕ} (R : Data S V Y c)
def alignment (hV : V.P.val = Matrix.diagonal (fun _ => ω0)) (hw : w.D x0 = x0)
    (θ : qbar) (hθ : qbar.val θ * (2*Complex.I) = 1)
    (mem : qbar.val θ ∈ K) (t : ℤ) :
    R.config.Align w S.J S.N where
  t := t
  E := w.ev t
  θ := θ
  hθ := hθ
  mem := mem
  β := by change qbar.val 1 = 1; exact map_one _
  deriv := hw
  count := fun u => S.time_le u.1 u.2.1
  side := fun u => u.1
  arg := fun u => u.2.2
  reg := fun u => register S u.1 u.2.2
  column := fun _ _ _ => rfl
  select := fun _ _ _ _ _ => rfl
  period := fun u v => carrier V S hV u.1 u.2.2 v

theorem result (hV : V.P.val = Matrix.diagonal (fun _ => ω0)) (hw : w.D x0 = x0)
    (θ : qbar) (hθ : qbar.val θ * (2*Complex.I) = 1)
    (mem : qbar.val θ ∈ K) {t : ℕ}
    (U : Loop V R.config.rep Y R.I.n (S.b^50000) c t)
    (h : ∀ᶠ m : ℕ in atTop, Nonempty (U.Arithmetic R.config.repCost m)) :
    Finite25.Bound X0 (Config.cNew S.b) := by
  obtain ⟨z,hz⟩ := separated w S.J S.N R.I.n
  exact R.config.numerical (R.alignment hV hw θ hθ mem z) R.hs R.size R.pack hz (R.offered U h)
end Data

structure Local (S : w.Schedule) (V : Vertex K Unit) (Y : ℕ → ℕ) (c : ℕ) where
  big : Real.exp 1000 ≤ S.b
  hs : 10^10 ≤ S.s
  size : S.N + S.J ≤ S.b
  sj : S.J+1 ≤ S.b
  A2 : 2 ≤ S.b^50000
  c2 : 2 ≤ c
  cmax : c ≤ S.b^42000
  capLog : Real.log S.b ≤ 3000
  b2 : 2 ≤ S.b
  localWidth : width Y (S.b^50000) ≤ (S.b^50000)^60
  tiles (B) : 2 ≤ B → B ≤ S.b^50000 → 0 < width Y B ∧ width Y B ≤ B^S.b
  fixed : S.s = 10^10
  C : ℕ
  e : ℕ
  d : ℕ
  d' : ℕ
  bigBoard : Board.Narrow C S.s e
  model : S.board.Model C e d d'
  p : Board.LeanIndex S.b S.s → Nat.Primes
  inj : Function.Injective p
  prime : ∀ i, Real.log (p i : ℕ) ∈ Set.Icc Board.tauPrime (2*Board.tauPrime)
  admission : ∀ i, Admits (seed V S sj) (GK K) le_rfl (p i) 6 (e*d')

namespace Local
variable {S V} {Y : ℕ → ℕ} {c : ℕ} (R : Local S V Y c)
include R in
theorem assemble : Nonempty (Data S V Y c) := by
  obtain ⟨I,hn,hb,pack⟩ := Board.allocateActual R.bigBoard R.model R.p R.prime
  obtain ⟨⟨κ,act⟩,pad,ref,save⟩ := finiteCRT (seed V S R.sj) (GK K) le_rfl le_rfl
    R.inj hn hb R.admission
  have hp : Real.log I.n ≤ (S.b:ℝ)*10^300*((2*2^35+1)*8) := by
    change Real.log I.n ≤ (S.b:ℝ)*(8*(S.s:ℝ)^30)*(2*2^35+1) at pack
    rw [R.fixed,Nat.cast_pow,Nat.cast_ofNat,←pow_mul] at pack
    convert pack using 1 <;> ring
  exact ⟨⟨I,hp,R.big,R.hs,R.size,R.sj,R.A2,R.c2,R.cmax,R.capLog,R.b2,R.localWidth,R.tiles,hb.valid,κ,act,pad,ref,save⟩⟩
end Local

#print axioms Data.result
#print axioms Local.assemble
end OAI.NumberTheory.Transcendence.Finite25.One

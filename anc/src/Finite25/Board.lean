-- ELEGANCE J28, 26 December 2026. Revised geometry, precision and quantitative parameters.
-- ELEGANCE J22. 2026-12-26. Tightened Braid width, rank, mesh and board scale.
-- ELEGANCE J21. Modified quantitative scales and constants, 2026-12-26.
module
-- ELEGANCE J19. Modified quantitative bounds, 2026-12-26.
-- J3. Independent board scale, prime scale and local admission constant.
-- ELEGANCE 2026-12-25. Adaptation for a two-scale proof. See NOTICE.md.
public import Finite25.Supply
public import Finite25.Packet
public import Finite25.Depth
import all OAI.NumberTheory.Transcendence.Exponential.Displacement.Schedule
import OAI.NumberTheory.Transcendence.Arith.Scl
@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Finite25.Fourier
open Drive Curves Curves.Kernel Curves.Continuation MatrixApprox Matrix Finite25.One
open scoped Kronecker
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 2048
variable {n : ℕ} [NeZero n]

namespace Axis
open Exponential Exponential.Displacement Exponential.Displacement.Witness
open Exponential.Probe Arith PolyAction
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 100000000

open Real

def chart (s : ℕ) [NeZero s] : H.Schedule where
  s := s
  b := amplify s
  L := s^92
  stride := s^1
  J := 3*s^124
  N := s^92*s^1 + 2
  nz_b := ⟨mul_ne_zero (by decide) (pow_ne_zero _ (NeZero.ne _))⟩
  le := le_rfl

variable {s : ℕ} [NeZero s]

lemma mon_bound (j : ℕ) : H.dim j = j+1 := by
  unfold dim
  rw [Mon.card]
  simp [Displacement.Coord]

def EntryBound : Prop := ∀ (J N l b : ℕ), l ≤ N → (N+1)*5 ≤ b →
    ∀ (i : H.Island) (w : H.Space J N) (j : H.Arg J i),
    |(H.mat J N l i w j : ℝ)| ≤ Real.exp b

lemma layout (hs : s=sReport) (entries : EntryBound) :
    (chart s).board.Model cost H.e (H.dim (chart s).J) (H.dim (H.deg (chart s).J (chart s).N)) := by
  have z := setup hs
  have hc : Fintype.card Ix = 1 := by simp [Ix,Displacement.Coord]
  have hw : H.deg (chart s).J (chart s).N ≤ 3*s^124 + (s^92*s^1+2+1)*2 :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ depth) _
  have under (k : ℕ) (hk : k ≤ 124) : s^k ≤ amplify s :=
    (Nat.pow_le_pow_right (NeZero.pos s) hk).trans (Nat.le_mul_of_pos_left _ (by decide))
  have hsb := under 1 (by decide)
  refine H.boardModel (chart s) cost (by change 1 ≤ 125;decide) rfl ?_ z.stride hsb ?_ ?_ ?_ ?_
  · change s^92 ≤ amplify s
    exact under _ (by decide)
  · exact z.limit
  · change Fintype.card Ix * (((chart s).N+1)*H.dBase) * (s^31+1) ≤ (chart s).J
    rw [hc]
    exact (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ depth))).trans z.gap
  · rw [mon_bound]
    exact (Nat.mul_le_mul_left 3 (Nat.add_le_add_right hw 1)).trans z.ticks
  · intro l hl
    exact entries _ _ _ _ hl z.exp_ok

lemma enough {b j p : ℕ} (hb : exp 1000 ≤ b) (hj : j+1 ≤ b)
    (h : (b:ℝ)^102 ≤ p) : 17 ≤ p ∧ 2+j < p := by
  constructor <;> scl only [hb,hj,h]

open Fourier.Grid

theorem buildLocal (hs : s=sReport) (h : s=sReport) (entries : EntryBound) :
    Nonempty (Local (chart s) V (steps (4*partsU)) (charge (4*partsU))) := by
  have z := setup hs
  obtain ⟨p,hi,hp⟩ := supply hs
  have hb : (chart s).b = bReport := congrArg amplify h
  refine ⟨{ big := z.big, hs := z.high, size := z.size, sj := z.sj,
            A2 := ?_, c2 := Fourier.Grid.two Fourier.Grid.positive,
            cmax := by rw [hb]; exact Fourier.Grid.cheap
            capLog := by rw [hb]; exact Fourier.Grid.highB
            b2 := by rw [hb]; exact Fourier.Grid.twoB
            fixed := hs
            localWidth := smallWidth hb le_rfl
            tiles := fun _ hB _ => Fourier.Grid.useWidth hb hB,
            C := cost, e := H.e, d := H.dim (chart s).J,
            d' := H.dim (H.deg (chart s).J (chart s).N), bigBoard := ample hs,
            model := layout hs entries, p := p, inj := hi, prime := hp, admission := ?_ }⟩
  · change 2 ≤ (amplify s)^50000
    have hx := z.big
    scl only [hx]
  · intro i
    have he : (amplify s:ℝ)^102 ≤ (p i).val :=
      z.small.trans ((le_log_iff_exp_le (Nat.cast_pos.mpr (p i).2.pos)).mp (hp i).1)
    obtain ⟨h1,h2⟩ := enough z.big z.sj he
    exact admission _ _ (by decide : 6 ≤ 6) _ h1 h2

theorem complete (hs : s=sReport) (h : s=sReport) (entries : EntryBound) : Claim := by
  obtain ⟨R⟩ := buildLocal hs h entries
  exact from_local (congrArg amplify h) R

end Axis

end OAI.NumberTheory.Transcendence.Finite25.Fourier

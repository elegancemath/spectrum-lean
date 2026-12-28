-- Modified by ELEGANCE J29, 2026-12-27. Reduced log scale and recalibrated bounds.
module
-- ELEGANCE J20. Revised prime batches and quantitative bounds, 2026-12-26.
-- ELEGANCE J19. Modified quantitative bounds, 2026-12-26.
-- J3. Independent board scale, prime scale and local admission constant.
-- ELEGANCE 2026-12-25. Adaptation for a two-scale proof. See NOTICE.md.
public import OAI.NumberTheory.Transcendence.Exponential.Lift.Build
public import OAI.NumberTheory.Transcendence.MatrixApprox.Height
public import Finite25.Match
import OAI.NumberTheory.Transcendence.Arith.Scl

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Lift.Config
open Finite25 Finite25.One Probe Drive PolyAction Arith MatrixApprox Layout
open Matrix Filter Real
open scoped Kronecker
set_option synthInstance.maxSize 2048
set_option exponentiation.threshold 500
set_option maxHeartbeats 1800000
variable (P : Config)


def hNew (b : ℕ) : ℝ := exp ((2*2^38+16:ℝ)*((b:ℝ)^2*10^300))
def cNew (b : ℕ) : ℝ := 2^(3*2^38*(b^2*10^300))
def cOld (b : ℕ) : ℝ := 2^(b^111)

theorem first {d : ℕ} (hd : d ≤ P.B.b)
    (pack : log P.B.n ≤ (P.B.b:ℝ)*10^300*((2*2^35+1)*8)) :
    1000 * ((d * P.degree : ℕ) : ℝ) < hNew P.B.b := by
  have card : Fintype.card P.B.W ≤ P.B.b := by simpa using P.valid.card_W
  have pop : 0 < P.B.n := NeZero.pos _
  have bp : 0 < P.B.b := NeZero.pos _
  have pagesLog : log P.pages ≤ ((P.B.b : ℝ)^2*10^300) * ((2*2^35+1)*8) := by
    rw [pages, Nat.cast_pow, log_pow, sq, mul_assoc (P.B.b:ℝ),mul_assoc (P.B.b:ℝ)]
    exact mul_le_mul (Nat.cast_le.mpr card) pack
      (Real.log_nonneg (by exact_mod_cast pop : (1:ℝ) ≤ P.B.n)) (by positivity)
  have pp : 0 < P.pages := NeZero.pos _
  have eq : P.degree = P.pages * P.B.b ^ 110000 := P.degree_eq
  have rest : log (1000 * (P.B.b:ℝ)^110001) < ((P.B.b:ℝ)^2*10^300) / 5 := by
    scl only [P.large]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (Nat.mul_le_mul_right P.degree hd)) (by norm_num)) ?_
  rw [eq, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, hNew,
      ← Real.log_lt_iff_lt_exp (by positivity)]
  rw [show 1000 * ((P.B.b:ℝ) * (P.pages * (P.B.b:ℝ)^110000)) =
    1000 * (P.B.b:ℝ)^110001 * P.pages by rw [pow_succ' _ 110000]; ring,
    log_mul (by positivity) (by positivity)]
  have hpos : 0 < (P.B.b:ℝ)^2*10^300 := by positivity
  linarith only [pagesLog,rest,hpos]

theorem second : (P.A:ℝ) * hNew P.B.b < cNew P.B.b := by
  have ap := P.Apos
  have bp : 0 < P.B.b := NeZero.pos _
  have h : log P.A < ((P.B.b:ℝ)^2*10^300) / 10 := by
    scl only [P.Aeq,P.large]
  apply (Real.log_lt_log_iff (by unfold hNew; positivity) (by unfold cNew; positivity)).mp
  rw [Real.log_mul (by positivity) (by unfold hNew; positivity), hNew,cNew,log_exp,log_pow]
  push_cast
  have hpos : 0 < (P.B.b:ℝ)^2*10^300 := by positivity
  linarith only [h,hpos,mul_lt_mul_of_pos_left log_two_gt_d9 hpos]

theorem better : cNew P.B.b < cOld P.B.b := by
  apply pow_lt_pow_right₀ (by norm_num : (1:ℝ)<2)
  scl only [P.large]

theorem numerical {w : One.W} {J N : ℕ} (U : P.Align w J N)
    (hs : 10^10 ≤ P.B.s) (size : N+J ≤ P.B.b)
    (pack : log P.B.n ≤ (P.B.b:ℝ)*10^300*((2*2^35+1)*8)) (sep : P.Sep U.E) (hg : P.Offered) :
    Finite25.Bound X0 (cNew P.B.b) :=
  U.fromWitness hs sep hg (P.first size pack) P.second

#print axioms numerical

end OAI.NumberTheory.Transcendence.Exponential.Lift.Config

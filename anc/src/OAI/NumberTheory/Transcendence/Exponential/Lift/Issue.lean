-- Adapted from openai/math for Spectrum and ELEGANCE, December 2026.
-- See NOTICE.md and origin/sources.tsv for the base revision and changes.
module

public import OAI.NumberTheory.Transcendence.Exponential.Lift.Build
import OAI.NumberTheory.Transcendence.Arith.Scale.Light
public import OAI.NumberTheory.Transcendence.MatrixApprox.Height

/-!
# Synthesis, tuning and issue

Construct simultaneously working column instructions using the scale
sequence representatives, assuming resource bounds `CanIssue`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Lift.Config
open Probe Drive PolyAction Arith MatrixApprox Layout
open Matrix Filter
open scoped Kronecker

set_option synthInstance.maxSize 1024

variable (P : Config)

section

open Instructions Real
/-- Remaining resource bounds. -/
public structure CanIssue : Prop where
  timed : ∀ᶠ m in atTop, P.Timed m
  drive (m : ℕ) : P.cost * m * log ((P.B.n : ℝ) * P.repCost * P.A) ≤ P.allowance m / 16
  cost : 2 ≤ P.repCost
  rep : SmallRep P.repCost P.rep

variable {P} (W : P.CanIssue)
include W

private lemma height_mech {m} (g : P.Instrument m) (b) :
    SmallHeight (P.allowance m / 16) (P.mech g b) := by
  have hh : MatHeight (P.allowance m / 16) g.mat :=
    matHeight_iff.mpr (g.height.trans (W.drive m))
  rw [mech, inflate, ← add_zero (_ / _)]
  exact ((hh.eval _).kronecker SmallHeight.one).reindex _ _


public lemma finiteIssue {m : ℕ} [NeZero m] (u : P.T → qbar) (E : P.B.W → ℂ)
    (T : P.Timed m) (U : P.Tuned m u E) (g : P.Instrument m)
    (hX : ∀ d b, MatHeight (token m) (fun a => P.mechX m u d a b))
    (hY : ∀ d b, SmallHeight (token m) (P.mechY m d b)) :
    ∃ C : Columns P.B, C.Valid P.s.β P.wtMax (P.price m) := by
  refine ⟨_, valid_columns T U g ?_⟩
  intro d
  have le : token m ≤ P.allowance m / 16 := by
    unfold token; linarith [T.spend, T.length]
  have hh (l) : MatHeight (P.allowance m / 16)
      (fun a => P.letter u g d a l) := by
    cases l <;> simp only [letter]
    case X => exact (hX _ _).mono le
    case Y => exact ((hY _ _).mono le).const
    case H => exact (height_mech W g _).const
  refine ((MatHeight.list_prod (l := word) (fun l _ => hh l)).mono ?_).affineHeight_le
  rw [word_length]
  linarith [T.dim]

end

end OAI.NumberTheory.Transcendence.Exponential.Lift.Config

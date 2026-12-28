module
-- ELEGANCE 2026-12-25. Adaptation for a two-scale proof. See NOTICE.md.
public import Finite25.ShortTrail
public import OAI.NumberTheory.Transcendence.Curves.Continuation.Matrix

public import OAI.NumberTheory.Transcendence.Curves.Continuation.Accuracy
public import OAI.NumberTheory.Transcendence.MumfordTate.L.MatSeries
public import OAI.NumberTheory.Transcendence.Shared.BlockHull
import OAI.NumberTheory.Transcendence.Shared.HullCauchy

/-!
# Continuing matrix jets

Estimates in operator norm:
`blockHull_conv`, `ShortTrail.matrix`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Curves.Continuation

open Kernel Matrix Metric Filter
open Real (exp)
open scoped Matrix.Norms.Operator Topology Kronecker

open MumfordTate.L
variable {Y X : Type} {n m : ℕ} {k h p : ℝ} {z : ℂ}

variable [Fintype X] [Fintype Y]

variable [DecidableEq X]

variable [DecidableEq Y] {t : ℕ}

/-- Translate input jets centered at `a` to the initial point of a chain,
apply the initial multiplication there, and then continue on the chain.
Comparison with multiplying by the final matrix function on the translated
jets at the final point. The input jet length is the desired output length;
intermediate jets for continuation are longer. -/
theorem ShortTrail.matrix {z : ℕ → ℂ} {f : ℕ → ℂ → Matrix Y X ℂ}
    (hf : ShortTrail k h t z f) (hk : k = 21/10) (a : ℂ)
    (ha : ∀ i ≤ t, ‖z i - a‖ ≤ exp k) (m : ℕ) :
    Paid (h - 37/5*m)
      ((tau m t z ⊗ₖ (1 : Matrix Y Y ℂ)) * germJet (len m t) (z 0) (f 0) *
          (translateMat (len m t) m (z 0 - a) ⊗ₖ (1 : Matrix X X ℂ)) -
        germJet m (z t) (f t) * (translateMat m m (z t - a) ⊗ₖ (1 : Matrix X X ℂ))) := by
  have hk0 : 0 ≤ k := by linarith
  rw [Matrix.mul_assoc]
  refine (Paid.blocks (a := h - 42/5*m) ?_).mono ?_
  · intro i j
    rw [prodBlock_sub, prodBlock_mul]
    simp only [prodBlock_kronecker, Matrix.smul_mul, Matrix.one_mul,
      germJet_translate_block (hf.disk 0 (Nat.zero_le _)).analytic,
      germJet_translate_block (hf.disk _ le_rfl).analytic]
    refine Paid.of_op ?_
    rw [norm_sub_rev]
    refine ((hf.monomial hk a ha j).acc hk m i).trans ?_
    have hj : (j.val : ℝ) ≤ m := by exact_mod_cast j.isLt.le
    rw [Real.exp_le_exp]
    rw [hk]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  · rw [Fintype.card_fin]
    nlinarith [fee_le (K := ℂ)]


end OAI.NumberTheory.Transcendence.Curves.Continuation

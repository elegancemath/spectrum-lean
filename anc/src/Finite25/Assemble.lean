module
-- ELEGANCE 2026-12-25. Adaptation for a two-scale proof. See NOTICE.md.
public import Finite25.Bridge
public import Finite25.Gate

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Finite25
open Drive MatrixApprox Matrix Curves.Continuation
open scoped Kronecker
variable {K : IntermediateField ℚ ℂ} {n : ℕ} {ι J : Type}
  [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  (D : Deck K ι n) (V : Vertex K ι)
  (ρ : AGL ι ℂ →* Matrix J J ℂ) {m l : ℕ}

theorem interval_budget {R W Z B Y : ℝ}
    (hR : 0 ≤ R) (hW : 0 ≤ W) (b : 0 < B) (y : 2*B ≤ Y)
    (hZ : 4*B*Z ≤ R) :
    R * W / Y + Z * W ≤ R * W / B := by
  have h : R*W/Y ≤ R*W/(2*B) :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) y
  have h' : Z*W ≤ R*W/(2*B) := by
    apply (le_div_iff₀ (by positivity : 0 < 2*B)).2
    nlinarith [mul_le_mul_of_nonneg_right hZ hW, mul_nonneg hR hW]
  linarith [show R*W/(2*B) + R*W/(2*B) = R*W/B by field_simp; ring]

theorem inside_to_near {B : ℕ} {Y : ℝ} (b : 2 ≤ B) (y : 2*(B : ℝ) ≤ Y)
    (bad : D.H → Prop) [DecidablePred bad]
    (count : 4 * B * Fintype.card {h : D.H // bad h} ≤ Fintype.card D.H)
    (S : Set (Matrix (D.H × J) (D.H × J) ℂ))
    (paths : ∀ t ∈ S, ∃ a, t = transport D V ρ a ∧ inside D B bad a)
    (len : m ≤ l) {F U : Matrix ((D.H × J) × Fin m) ((D.H × J) × Fin l) ℂ}
    (hu : U ∈ allowed m l S)
    (near : Near (Fintype.card (D.H × J) * (m : ℝ) / Y) (-Y*m) F U) :
    ∃ M, D.Localizes V ρ B M ∧
      Near ((Fintype.card (D.State m J) : ℝ)/B) (-(B : ℝ) * m) (reblock D (cut 0 F)) M := by
  obtain ⟨M,hl,small⟩ := erase_bad D V ρ bad (onGood_span D V ρ paths (cut_product len hu))
  refine ⟨M,hl,(((near_cut_zero len near).submatrix (swapIn D) (swapIn D)).trans_lowRank
    small).mono ?_ ?_⟩
  · have bp : 0 < (B:ℝ) := by exact_mod_cast (by omega : 0 < B)
    have hdr : 4 * (B:ℝ) * Fintype.card {h : D.H // bad h} ≤ Fintype.card D.H :=
      by exact_mod_cast count
    have est := interval_budget (Nat.cast_nonneg _) (show 0 ≤ (m:ℝ)*Fintype.card J by positivity)
      bp y hdr
    rw [bad_count]
    simp only [Deck.State, Fintype.card_prod, Fintype.card_fin]
    push_cast
    convert est using 1 <;> ring
  · have : (B:ℝ) ≤ Y := by linarith [Nat.cast_nonneg (α := ℝ) B]
    exact mul_le_mul_of_nonneg_right (neg_le_neg this) (Nat.cast_nonneg _)

/-- The analytic data used here have one fixed F for all scales B.
    These fields are hypotheses to be proved for the arithmetic loop. -/
structure ContinuationInput (c A d m l : ℕ) where
  len : m ≤ l
  F : Cube ι A → Matrix ((D.H × J) × Fin m) ((D.H × J) × Fin l) ℂ
  G : Cube ι A → Matrix (D.State m J) (D.State m J) qbar
  eq_cut (a) : (G a).map qbar.val = reblock D (cut 0 (F a))
  invariant (a) : D.Invariant (G a)
  height : Arith.affineHeight (fun t : Cube ι A × D.State m J × D.State m J =>
      G t.1 t.2.1 t.2.2) ≤ c * m * Real.log ((n:ℝ) * d * A)
  two : 2 ≤ A
  atScale (a : Cube ι A) (B : ℕ) : 2 ≤ B → B ≤ A → (∀ i, (a.val i).natAbs ≤ B) →
    ∃ (bad : D.H → Prop) (_ : DecidablePred bad) (Y : ℝ)
      (S : Set (Matrix (D.H × J) (D.H × J) ℂ)),
      2*(B:ℝ) ≤ Y ∧
      4*B*Fintype.card {v : D.H // bad v} ≤ Fintype.card D.H ∧
      (∀ t ∈ S, ∃ a, t = transport D V ρ a ∧ inside D B bad a) ∧
      GateModel (-Y*m) (Fintype.card (D.H × J) * (m:ℝ) / Y) (-2*m)
        S 0 (transport D V ρ a.val) (F a)

def makeGate {c A d : ℕ} (input : ContinuationInput D V ρ c A d m l) :
    Gate V D ρ 1 c A d m where
  mat := input.G
  invariant := input.invariant
  height := input.height
  ref a := by
    obtain ⟨_,_,_,_,_,_,_,hr,_⟩ := input.atScale a A input.two le_rfl a.property
    rw [input.eq_cut, ← transport_ideal]
    exact (hr.submatrix (swapIn D) (swapIn D)).mono (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) m])
  loc a := by
    intro B hB hBA ha
    obtain ⟨bad,inst,Y,S,hy,hc,hp,_,U,hu,hn⟩ := input.atScale a B hB hBA ha
    rw [input.eq_cut]
    simpa only [neg_mul] using inside_to_near D V ρ hB hy bad hc S hp input.len hu hn

end OAI.NumberTheory.Transcendence.Finite25

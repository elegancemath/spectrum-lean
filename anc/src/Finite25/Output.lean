module
-- ELEGANCE 2026-12-25. Adaptation for a two-scale proof. See NOTICE.md.
public import Finite25.Loop

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Finite25.Loop
open Drive Matrix Curves Curves.Kernel Curves.Continuation MatrixApprox Arith Filter Real
open scoped Kronecker
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 2048
variable {K : IntermediateField ℚ ℂ} {J : Type} [Fintype J] [DecidableEq J]
  {n A c t d : ℕ} [NeZero n] {V : Vertex K Unit}
  {ρ : AGL Unit ℂ →* Matrix J J ℂ} {Y : ℕ → ℕ}
  (U : Loop V ρ Y n A c t)

def Bad (Y : ℕ → ℕ) (n : ℕ) [NeZero n] (B : ℕ) (h : Tile.Sheet n) :=
  Tile.Bad n (width Y B) (stepCap Y B) h.2.val

instance badDec (Y : ℕ → ℕ) (n : ℕ) [NeZero n] (B) : DecidablePred (Bad Y n B) :=
  fun _ => by unfold Bad; infer_instance

theorem support (a : Cube Unit A) (B) (b : 2 ≤ B) (ba : B ≤ A)
    (ha : ∀ i, (a.val i).natAbs ≤ B) :
    ∀ g ∈ U.paths a B, ∃ v, g = transport (loopDeck V Y n) V ρ v ∧
      inside (loopDeck V Y n) B (Bad Y n B) v := by
  rintro g ⟨p,hp,rfl⟩
  obtain ⟨j,hj,e⟩ := U.short a B b ba p hp
  refine ⟨_,e,Tile.landing V n U.good (U.tiles B b ba).1 _ ?_⟩
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul (ha ()) hj

/-- Arithmetic certificate for the *same* full matrix, prior to choosing B.
    One denominator and one archimedean bound for the entire family. -/
structure Arithmetic (d m : ℕ) where
  G : Cube Unit A → Matrix ((loopDeck V Y n).State m J) ((loopDeck V Y n).State m J) qbar
  eq_cut (a) : (G a).map qbar.val = reblock (loopDeck V Y n) (cut 0 (U.F m a))
  invariant (a) : (loopDeck V Y n).Invariant (G a)
  Δ : ℕ
  pos : 0 < Δ
  cost : (Δ:ℝ) ≤ exp (c * m * log ((n:ℝ) * d * A))
  integral (a i j) : IsIntegral ℤ ((Δ:qbar) * G a i j)
  bound (σ : qbar →+* ℂ) (a i j) :
    ‖σ ((Δ:qbar)*G a i j)‖ ≤ exp (c * m * log ((n:ℝ)*d*A))

theorem create (hc : ∀ᶠ m : ℕ in atTop, Nonempty (U.Arithmetic d m)) :
    ∀ᶠ m : ℕ in atTop,
      Nonempty (ContinuationInput (loopDeck V Y n) V ρ c A d m (len m t)) := by
  let I := ↥(Finset.Icc 2 A)
  let : Fintype I := inferInstanceAs (Fintype ↥(Finset.Icc 2 A))
  have hf := eventually_all.mpr fun (a : Cube Unit A) => eventually_all.mpr fun (B : I) =>
    U.model a B.val (Finset.mem_Icc.mp B.property).1 (Finset.mem_Icc.mp B.property).2
  filter_upwards [hc,hf] with m hg hq
  obtain ⟨z⟩ := hg
  refine ⟨⟨?_, U.F m, z.G, z.eq_cut, z.invariant, ?_, U.two, ?_⟩⟩
  · rw [len_eq]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  · have h1 : 1 ≤ (z.Δ:ℝ) := by exact_mod_cast z.pos
    have hpos := Real.one_le_exp_iff.mp (h1.trans z.cost)
    have hne : (z.Δ:qbar) ≠ 0 := by exact_mod_cast z.pos.ne'
    exact affineHeight_le_of_denom (Set.finite_range _) hpos hne (isIntegral_natCast z.Δ)
      (fun σ => by rw [map_natCast,Complex.norm_natCast]; exact z.cost)
      (fun i => z.integral i.1 i.2.1 i.2.2) (fun σ i => z.bound σ i.1 i.2.1 i.2.2)
  · intro a B b ba ha
    have r := U.tiles B b ba
    refine ⟨Bad Y n B,badDec Y n B,(Y B:ℝ),U.paths a B,(U.scale B b ba).1,?_,
      U.support a B b ba ha, hq a ⟨B,Finset.mem_Icc.mpr ⟨b,ba⟩⟩⟩
    exact Tile.count (R:=GL Unit (ZMod n)) r.1 r.2.1 (le_refl (16*B*stepCap Y B))

theorem realizeGate (hc : ∀ᶠ m : ℕ in atTop, Nonempty (U.Arithmetic d m)) :
    ∀ᶠ m : ℕ in atTop, Nonempty (Gate V (loopDeck V Y n) ρ 1 c A d m) := by
  filter_upwards [U.create hc] with m h
  exact h.map (makeGate _ _ _)
#print axioms realizeGate
end OAI.NumberTheory.Transcendence.Finite25.Loop

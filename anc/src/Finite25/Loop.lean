-- ELEGANCE J28, 26 December 2026. Revised geometry, precision and quantitative parameters.
-- ELEGANCE J22. 2026-12-26. Tightened Braid width, rank, mesh and board scale.
module
-- ELEGANCE 2026-12-25. Adaptation for a two-scale proof. See NOTICE.md.
public import Finite25.Bridge
public import Finite25.Kernel
public import Finite25.Deck
public import Finite25.Horner

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Finite25
open Drive Matrix Curves Curves.Kernel Curves.Continuation MatrixApprox Arith Filter Real
open scoped Kronecker
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 2048
def radiusK := max 2 (overhead (4*100))
def stepCap (Y : ℕ → ℕ) (B : ℕ) := B*(Y B)^20
def width (Y : ℕ → ℕ) (B : ℕ) := 16*B*stepCap Y B
variable {K : IntermediateField ℚ ℂ} {J : Type} [Fintype J] [DecidableEq J]
  {n A c t d : ℕ} [NeZero n] (V : Vertex K Unit)
  (ρ : AGL Unit ℂ →* Matrix J J ℂ) (Y : ℕ → ℕ)

abbrev loopDeck (n : ℕ) [NeZero n] := Tile.deck V n (width Y)

lemma punctured : Geometry {0} 100 := by
  constructor
  · exact le_rfl
  · norm_num
  · intro a ha
    simp at ha
    norm_num [ha]
  · simp

structure Loop (n A c t : ℕ) [NeZero n] where
  two : 2 ≤ A
  cost : 2 ≤ c
  tiles (B) : 2 ≤ B → B ≤ A →
    0 < width Y B ∧ width Y B ≤ n ∧ width Y B ≤ B^c
  scale (B) : 2 ≤ B → B ≤ A →
    2*(B:ℝ) ≤ Y B ∧ 1000*overhead (4*100)*((t:ℝ)+1) ≤ Y B ∧
    1000*radiusK*2^t ≤ Y B
  z : ℕ → U {0}
  closed : (z 0 : ℂ) = (z t : ℂ)
  chain : Chain 2 (exp (-(137/8))) t z
  s : Cube Unit A → System {0} ((loopDeck V Y n).H × J)
  edge (a) (B) : 2 ≤ B → B ≤ A → ∃ L : ℝ, ∀ {x y}, Edge (exp ((Y B:ℝ)^20)) x y →
    MatSmall L ((s a).T (direct x y))
  turn (a) : (s a).T (path t z) = transport (loopDeck V Y n) V ρ a.val
  short (a) (B) : 2 ≤ B → B ≤ A →
    ∀ p : πpath (z 0) (z t), Short (4*100) ⌈(Y B:ℝ)^20⌉₊ p →
    ∃ j : ℤ, j.natAbs ≤ (Y B)^20 ∧
      (s a).T p = transport (loopDeck V Y n) V ρ (fun i => a.val i * j)

namespace Loop
variable {V ρ Y} (U : Loop V ρ Y n A c t)
def F (m : ℕ) (a : Cube Unit A) := (U.s a).full m t U.z

def paths (a : Cube Unit A) (B : ℕ) : Set (Matrix ((loopDeck V Y n).H × J)
    ((loopDeck V Y n).H × J) ℂ) :=
  {g | ∃ p : πpath (U.z 0) (U.z t), Short (4*100) ⌈(Y B:ℝ)^20⌉₊ p ∧ g = (U.s a).T p}

include U in
theorem good : (loopDeck V Y n).Good V c A :=
  Tile.good V n U.two U.cost (fun B h h' => ⟨(U.tiles B h h').1,(U.tiles B h h').2.2⟩)

theorem model (a : Cube Unit A) (B : ℕ) (b : 2 ≤ B) (ba : B ≤ A) :
    ∀ᶠ m : ℕ in atTop,
      GateModel (-(Y B:ℝ)*m)
        (Fintype.card ((loopDeck V Y n).H × J) * (m:ℝ) / Y B) (-2*m)
        (U.paths a B) 0 (transport (loopDeck V Y n) V ρ a.val) (U.F m a) := by
  obtain ⟨hy,hbig,hprec⟩ := U.scale B b ba
  have b' : 2 ≤ (B:ℝ) := by exact_mod_cast b
  have hx : 4 ≤ (Y B:ℝ) := by linarith
  have yp : 0 < (Y B:ℝ) := by linarith
  obtain ⟨L,hL⟩ := U.edge a B b ba
  have top : Tendsto (fun m : ℕ => (m:ℝ)/(Y B:ℝ)^20) atTop atTop :=
    tendsto_natCast_atTop_atTop.atTop_div_const (by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((Y B:ℝ)^20)),
    top.eventually (eventually_ge_atTop L),
    (tendsto_exp_atTop.comp top).eventually (eventually_ge_atTop
      (Fintype.card ((loopDeck V Y n).H × J):ℝ))] with m hm hL' hd
  have h := @splitContinuation kernel t (Y B) hbig hprec hx
    m hm _ punctured _ _ _ (U.s a) U.z U.chain hd
    (fun e => (hL e).mono hL')
  rw [sub_eq_zero.mpr U.closed, U.turn] at h
  exact h
end Loop
end OAI.NumberTheory.Transcendence.Finite25

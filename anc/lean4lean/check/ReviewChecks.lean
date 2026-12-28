import Paper

noncomputable section
namespace FinalReview
open Filter
def approximable (x w : ℝ) : Prop :=
  ∀ B : ℕ, ∃ q : ℕ, q > B ∧ ∃ p : ℤ, Nat.Coprime p.natAbs q ∧
    |x - (p:ℝ)/q| < (q:ℝ)^(-w)

def textbook (x : ℝ) : EReal :=
  sSup {y : EReal | ∃ w : ℝ, approximable x w ∧ y = (w:EReal)}

theorem convention (x : ℝ) : textbook x = Paper.exponent x := by
  apply le_antisymm
  · refine sSup_le ?_
    rintro _ ⟨w,hw,rfl⟩
    unfold Paper.exponent
    exact le_iSup_of_le w (le_iSup_of_le (frequently_atTop'.mpr hw) le_rfl)
  · unfold Paper.exponent
    exact iSup_le fun w => iSup_le fun hw => le_sSup ⟨w,frequently_atTop'.mp hw,rfl⟩

theorem decimal : 10*((10:ℕ)^10)^124 = 10^1241 ∧
    (10*((10:ℕ)^10)^124)^2 * 10^300 = 10^2782 := by
  have h : 10*((10:ℕ)^10)^124 = 10^1241 := by rw [← pow_mul, ← pow_succ']
  exact ⟨h,by rw [h,← pow_mul,← pow_add]⟩

theorem printed :
    let X := Real.exp 1 + Real.pi
    let C : ℝ := 2^(3*2^38*10^2782 : ℕ)
    (∃ q₀ : ℕ, q₀ ≥ 2 ∧ ∀ q : ℕ, q ≥ q₀ → ∀ p : ℤ,
        |X-(p:ℝ)/q| ≥ (q:ℝ)^(-C)) ∧
      Irrational X ∧ ((2:ℝ):EReal) ≤ textbook X ∧ textbook X ≤ (C:EReal) ∧
      (2:ℝ)^(2^9281:ℕ) < C ∧ C < (2:ℝ)^(2^9282:ℕ) := by
  intro X C
  rw [convention]
  exact Paper.theoremOne
end FinalReview

namespace OAI.NumberTheory.Transcendence.Finite25.Fourier.Axis.Review
open Drive Curves Curves.Kernel Curves.Continuation MatrixApprox Matrix Finite25.One
open Fourier.Grid Filter
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 2048

local instance qa_ne : NeZero sReport :=
  ⟨(show 0 < sReport from Nat.cast_pos (α:=ℝ) |>.mp
    ((Real.exp_pos 22).trans_le bigS)).ne'⟩

theorem widths (B : ℕ) (lo : 2 ≤ B) (hi : B ≤ bReport^50000) :
    let t := 4*partsU
    0 < width (steps t) B ∧ width (steps t) B ≤ B^bReport ∧
    width (steps t) B ≤ B^(charge t) ∧ width (steps t) B ≤ (bReport^50000)^60 :=
  ⟨(useWidth rfl lo).1,(useWidth rfl lo).2,(tiles positive lo).2,smallWidth rfl hi⟩

theorem common {J : Type} [Fintype J] [DecidableEq J]
    {ρ : AGL Unit ℂ →* Matrix J J ℂ} {Y : ℕ → ℕ} {n A c t : ℕ} [NeZero n]
    (U : Loop V ρ Y n A c t) :
    ∀ᶠ m : ℕ in atTop, ∀ a B, 2 ≤ B → B ≤ A →
      GateModel (-(Y B:ℝ)*m)
        (Fintype.card ((loopDeck V Y n).H × J) * (m:ℝ) / Y B) (-2*m)
        (U.paths a B) 0 (Finite25.transport (loopDeck V Y n) V ρ a.val) (U.F m a) := by
  let I := ↥(Finset.Icc 2 A)
  let : Fintype I := inferInstanceAs (Fintype ↥(Finset.Icc 2 A))
  have hall := eventually_all.mpr fun (a : Cube Unit A) => eventually_all.mpr fun (B : I) =>
    U.model a B.val (Finset.mem_Icc.mp B.property).1 (Finset.mem_Icc.mp B.property).2
  filter_upwards [hall] with m hm a B lo hi
  exact hm a ⟨B,Finset.mem_Icc.mpr ⟨lo,hi⟩⟩

theorem together (R : Source) :
    let U := instanceLoop R
    let n := R.pick.I.n
    let d := R.pick.config.repCost
    let t := 4*partsU
    let A := (chart sReport).b^50000
    ∀ᶠ m : ℕ in atTop, ∃ S : Spectrum U d m,
      S.Δ = delta partsU t (len m t) n d ∧
      (∀ a u i v j r, qbar.val (S.coeff a u i v j r) =
        product R.pick.config.rep pathChain a.val m r (i,u) (j,Fin.castLE (m_le_len m t) v) / n) ∧
      (∀ a u i v j x y, qbar.val (scalar (S.coeff a u i v j) x y) =
        cut 0 (U.F m a) ((x,i),u) ((y,j),v)) ∧
      (∀ a B, 2 ≤ B → B ≤ A → let Y := steps t B
       GateModel (-(Y:ℝ)*m) (Fintype.card ((loopDeck V (steps t) n).H × R.pick.config.L.Leaf) *
         (m:ℝ) / Y) (-2*m) (U.paths a B) 0
         (Finite25.transport (loopDeck V (steps t) n) V R.pick.config.rep a.val) (U.F m a)) := by
  intro U n d t A
  filter_upwards [exact_for R, common (A:=A) (c:=charge t) (n:=n) (Y:=steps t) (t:=t) U] with m he hh
  obtain ⟨S,hD,hcut⟩ := he
  refine ⟨S,hD,?_,hcut,hh⟩
  let D : Mesh K pathChain (charge (4*partsU)) :=
    Walk.mesh partsU ((show 2 ≤ 800 by decide).trans large) tiny (Walk.imag θ theta member) (bill positive)
  intro a u i v j
  exact Paper.identify R.pick.config.rep (repSmall _) pathChain D.based a.val u v i j _
    (m_le_len m t) (hcut a u i v j)

theorem twoDeckBounds (R : Source) :
    let A := (chart sReport).b^50000
    let t := 4*partsU
    let D := loopDeck V (steps t) R.pick.I.n
    D.Good V (chart sReport).b A ∧ D.Good V (charge t) A :=
  ⟨R.pick.config.works,(instanceLoop R).good⟩

theorem nonvacuous : Nonempty Source := buildLocal rfl rfl mat_limit

#print axioms widths
#print axioms common
#print axioms together
#print axioms twoDeckBounds
#print axioms nonvacuous
#print axioms FinalReview.convention
#print axioms FinalReview.decimal
#print axioms FinalReview.printed
end OAI.NumberTheory.Transcendence.Finite25.Fourier.Axis.Review

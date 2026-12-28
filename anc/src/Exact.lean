-- Spectrum. Article I, 27 December 2026. Revised for the calibrated J29 proof.
module
public import Finite25.Board
public import Finite25.HeightOne
public import Finite25.Statement
import all OAI.NumberTheory.Transcendence.Exponential.Lift.Close

/- An additional check of the exact witness. This file is downstream of the proof.
   It does not import the certificate and does not invoke Axis.estimate. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Finite25.Fourier.Axis.Review
open Drive Curves Curves.Kernel Curves.Continuation MatrixApprox Matrix Finite25.One
open Fourier.Grid Filter
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 2048

local instance report_ne : NeZero sReport :=
  ⟨(show 0 < sReport from Nat.cast_pos (α:=ℝ) |>.mp
    ((Real.exp_pos 22).trans_le bigS)).ne'⟩

abbrev Source := Local (chart sReport) V (steps (4*partsU)) (charge (4*partsU))

def instanceLoop (R : Source) :=
  Walk.natural.loop V R.pick.config.rep
    (sizes (show (chart sReport).b = bReport from rfl) R.big R.A2 R.pick.valid.n_low)
    pathChain (repSmall _) period

/-- The same spectrum has the exact prescribed denominator and agrees with the
    truncated full matrix at every entry, for every sufficiently large length. -/
def Exact (R : Source) : Prop :=
  ∀ᶠ m : ℕ in atTop, ∃ S : Spectrum (instanceLoop R) R.pick.config.repCost m,
    S.Δ = delta partsU (4*partsU) (len m (4*partsU)) R.pick.I.n R.pick.config.repCost ∧
    ∀ a u i v j x y,
      qbar.val (scalar (S.coeff a u i v j) x y) =
        cut 0 ((Walk.natural.system R.pick.config.rep (repSmall _) R.pick.I.n a.val).full
          m (4*partsU) pathChain.z) ((x,i),u) ((y,j),v)

theorem exact_for (R : Source) : Exact R := by
  let ρ := R.pick.config.rep
  let n := R.pick.I.n
  let sz := sizes (show (chart sReport).b = bReport from rfl) R.big R.A2 R.pick.valid.n_low
  let D : Mesh K pathChain (charge (4*partsU)) :=
    Walk.mesh partsU ((show 2 ≤ 800 by decide).trans large) tiny
      (Walk.imag θ theta member) (bill positive)
  obtain ⟨B₀,_,hR⟩ := frame_bound ρ (repSmall _) ((chart sReport).b^50000) n
  unfold Exact
  filter_upwards [eventually_ge_atTop (1:ℕ),eventually_ge_atTop (Fintype.card R.pick.config.L.Leaf),
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop B₀)] with m h hj hr
  obtain ⟨S,he⟩ := at_length V ρ (repSmall _) pathChain D R.pick.config.rep_nat sz period hR h
    (hr.trans (bge m (m_le_len m (4*partsU)))) (hj.trans (m_le_len m (4*partsU)))
  exact ⟨S,he,S.agrees⟩

theorem realized : ∃ R : Source, Exact R := by
  obtain ⟨R⟩ := buildLocal rfl rfl mat_limit
  exact ⟨R,exact_for R⟩

theorem using_exact : Claim := by
  obtain ⟨R,h⟩ := realized
  refine if_constructed R rfl period origin.derivative θ theta member ?_
  refine ⟨4*partsU,instanceLoop R,?_⟩
  filter_upwards [h] with m hm
  obtain ⟨S,_,_⟩ := hm
  exact ⟨arithmetic _ cyclo S⟩

private lemma decimal (i j k a : ℕ) (he : (i*j+1)*k=a) :
    (10*((10:ℕ)^i)^j)^k = 10^a := by
  rw [← pow_mul, ← pow_succ', ← pow_mul, he]

theorem viaExact :
    let x := Real.exp 1 + Real.pi
    let C : ℝ := 2^(3*2^38*10^2782 : ℕ)
    (∃ Q : ℕ, 2 ≤ Q ∧ ∀ q : ℕ, Q ≤ q → ∀ p : ℤ,
      (q:ℝ)^(-C) ≤ |x - (p:ℝ)/q|) ∧ Irrational x := by
  have h := using_exact
  have hc : Cprime = (2:ℝ)^(3*2^38*10^2782 : ℕ) := by
    unfold Cprime Exponential.Lift.Config.cNew bReport amplify sReport
    rw [decimal 10 124 2 2482 (by decide),← pow_add (10:ℕ) 2482 300]
  obtain ⟨q,hq⟩ := eventually_atTop.mp h.1
  refine ⟨⟨max 2 q,le_max_left ..,?_⟩,h.2.1⟩
  intro v hv p
  rw [← hc]
  exact hq v ((le_max_right 2 q).trans hv) p

end OAI.NumberTheory.Transcendence.Finite25.Fourier.Axis.Review

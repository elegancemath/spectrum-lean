-- ELEGANCE J28, 26 December 2026. Revised geometry, precision and quantitative parameters.
-- ELEGANCE J22. 2026-12-26. Tightened Braid width, rank, mesh and board scale.
-- ELEGANCE J21. Modified quantitative scales and constants, 2026-12-26.
module
-- ELEGANCE J19. Modified quantitative bounds, 2026-12-26.
-- J3. Independent board scale, prime scale and local admission constant.
-- ELEGANCE 2026-12-25. Adaptation for a two-scale proof. See NOTICE.md.
public import Finite25.Join
public import Mathlib.NumberTheory.Real.Irrational

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Finite25
open Filter Real Exponential Exponential.Lift Drive Arith Matrix
set_option maxHeartbeats 2200000
set_option synthInstance.maxSize 2048

def exponents (x : ℝ) : Set ℝ :=
  {ν | ∃ᶠ q : ℕ in atTop, ∃ p : ℤ, Nat.Coprime p.natAbs q ∧
    |x - (p:ℝ)/q| < (q:ℝ)^(-ν)}
def μ (x : ℝ) : ℝ := sSup (exponents x)

theorem exponent_le {x C : ℝ} (h : Bound x C) : μ x ≤ C := by
  have h0 : (-1 : ℝ) ∈ exponents x := by
    apply Eventually.frequently
    filter_upwards [eventually_ge_atTop (1:ℕ),
      tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (|x|+1))] with q hq hbig
    have hq' : 1 ≤ (q : ℝ) := by exact_mod_cast hq
    refine ⟨1,by simp,?_⟩
    rw [neg_neg, rpow_one, Int.cast_one,one_div]
    have ht : |(q:ℝ)⁻¹| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      exact inv_le_one_of_one_le₀ hq'
    exact ((abs_sub _ _).trans (add_le_add le_rfl ht)).trans_lt hbig
  refine csSup_le ⟨_,h0⟩ (fun ν hν => exponent h ?_)
  exact (show ∃ᶠ q : ℕ in atTop, ∃ p : ℤ, Nat.Coprime p.natAbs q ∧
     |x - (p:ℝ)/q| < (q:ℝ)^(-ν) from hν).mono fun _ ⟨p,_,e⟩ => ⟨p,e⟩

theorem irrational {x C : ℝ} (h : Bound x C) : Irrational x := by
  rintro ⟨u,rfl⟩
  obtain ⟨N,hN⟩ := eventually_atTop.1 h
  let q := u.den * (N+1)
  have hq : N < q := lt_of_lt_of_le (Nat.lt_succ_self N)
    (Nat.le_mul_of_pos_left _ u.den_pos)
  have hq' : 0 < (q:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hq)
  have he : (u:ℝ) = ((↑(u.num * (N+1:ℕ)) : ℝ) / (q:ℝ)) := by
    have hu := u.den_pos
    rw [Rat.cast_def]
    unfold q
    push_cast
    field_simp
  have ha := hN q hq.le (u.num * (N+1:ℕ))
  rw [← he,sub_self,abs_zero] at ha
  exact (Real.rpow_pos_of_pos hq' (-C)).not_ge ha

namespace One
def twoLevel (a : ℕ) : ℕ := 2^(2^a:ℕ)
def threeLevel (a : ℕ) : ℕ := 2^(twoLevel a)
def sReport : ℕ := 10^10
def amplify (s : ℕ) : ℕ := 10*s^124
def bReport : ℕ := amplify sReport
def Cprime : ℝ := Config.cNew bReport
def Creport : ℝ := Config.cOld bReport

variable {K : IntermediateField ℚ ℂ} [NumberField K] {V : Vertex K Unit}
  {w : W} {S : w.Schedule} {Y : ℕ → ℕ} {c : ℕ}

def Local.pick (R : Local S V Y c) : Data S V Y c := Classical.choice R.assemble

def GateInput (R : Data S V Y c) : Prop :=
  ∃ t : ℕ, ∃ U : Loop V R.config.rep Y R.I.n (S.b^50000) c t,
    ∀ᶠ m : ℕ in atTop, Nonempty (U.Arithmetic R.config.repCost m)

/-- Conditional specialization, with all data chosen before the approximation.
 The two existential construction problems (local arithmetic, analytic gate)
 have not been postulated as axioms. -/
theorem if_constructed (R : Local S V Y c)
    (hb : S.b = bReport)
    (hv : V.P.val = Matrix.diagonal (fun _ => ω0)) (hw : w.D x0 = x0)
    (θ : qbar) (hθ : qbar.val θ * (2*Complex.I) = 1) (mem : qbar.val θ ∈ K)
    (gate : GateInput R.pick) :
    Bound (Real.exp 1 + Real.pi) Cprime ∧
    Irrational (Real.exp 1 + Real.pi) ∧
    μ (Real.exp 1 + Real.pi) ≤ Cprime ∧ Cprime < Creport := by
  obtain ⟨_,U,h⟩ := gate
  have b := R.pick.result hv hw θ hθ mem U h
  have z : Config.cNew S.b < Config.cOld S.b := R.pick.config.better
  rw [hb] at b z
  exact ⟨b,irrational b,exponent_le b,z⟩

#print axioms if_constructed
end One
end OAI.NumberTheory.Transcendence.Finite25

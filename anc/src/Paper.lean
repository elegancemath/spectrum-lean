-- Spectrum. Article I, 27 December 2026. Revised for the calibrated J29 proof.
module
public import Printed
public import Challenge
public import OAI.MinimalColumn
public import OAI.NumberTheory.Transcendence.Exponential.Lift.Close
public import Exact
public import Timeline
public import Compact29
public import Finite25.Realize
public import Finite25.Project

/- Strengthened statements for the accompanying paper. No changes to Finite25. -/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Finite25.Fourier.Paper
open Drive Curves Curves.Kernel Curves.Continuation MatrixApprox Matrix Filter Arith Real Finite25.One
open scoped Kronecker
set_option maxHeartbeats 4000000
set_option synthInstance.maxSize 2048
variable {n : ℕ} [NeZero n]

theorem resolution : (∑ r : ZMod n, proj r) = 1 := by
  ext ⟨g,x⟩ ⟨h,y⟩
  simp only [Matrix.sum_apply,proj,kroneckerMap_apply,Matrix.one_apply,of_apply]
  by_cases e : g = h
  · subst h
    have hw := character_sum 0 0 x y
    simpa [wave, phase, ← Finset.sum_div] using hw
  · simp [e]

def fourier (f : ZMod n → ℂ) (x : ZMod n) : ℂ :=
  ∑ r : ZMod n, ZMod.stdAddChar (r*x) * f r

theorem invert (f : ZMod n → ℂ) (s : ZMod n) :
    (∑ x, fourier f x * ZMod.stdAddChar (-(s*x))) = (n:ℂ) * f s := by
  simp only [fourier, Finset.sum_mul]
  rw [Finset.sum_comm]
  have step (r : ZMod n) :
      ∑ x, ZMod.stdAddChar (r*x) * f r * ZMod.stdAddChar (-(s*x)) =
        (if r=s then (n:ℂ) else 0) * f r := by
    rw [← orth r s, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun x _ => mul_right_comm _ _ _)
  simp_rw [step]
  simp

theorem injective : Function.Injective (fourier (n:=n)) := by
  intro f g he
  funext s
  have pos : (n:ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne n)
  apply mul_left_cancel₀ pos
  rw [← invert, ← invert, he]

variable {J : Type} [Fintype J] [DecidableEq J]
  {K : IntermediateField ℚ ℂ} [NumberField K] (V : Vertex K Unit)
  (ρ : AGL Unit ℂ →* Matrix J J ℂ) {d : ℕ} (rep : SmallRep d ρ)
  {G : LogData} {m t A c : ℕ} {Y : ℕ → ℕ} (C : G.ChainData t)

/-- The cut identity determines every individual complex coefficient. -/
theorem identify (h : Based G C) (a : Unit → ℤ) (u v : Fin m)
    (i j : J) (f : ZMod n → qbar) (hle : m ≤ len m t)
    (eq : ∀ x y : Tile.Sheet n, qbar.val (scalar f x y) =
      cut 0 ((G.system ρ rep n a).full m t C.z) ((x,i),u) ((y,j),v)) :
    ∀ r, qbar.val (f r) = product ρ C a m r (i,u) (j,Fin.castLE hle v) / n := by
  suffices he : (fun r => qbar.val (f r)) =
      (fun r : ZMod n => product ρ C a m r (i,u) (j,Fin.castLE hle v) / n) from
    fun r => congrFun he r
  apply injective
  funext z
  have hh := eq (1,0) (1,z)
  rw [cut_zero hle, diagonalize ρ rep C h a m] at hh
  simp only [scalar, ite_true, sub_zero, map_sum, map_mul, mix, Matrix.sum_apply,
    liftM, proj, of_apply, kroneckerMap_apply, Matrix.one_apply, one_mul] at hh
  unfold fourier
  convert hh using 1
  · refine Finset.sum_congr rfl fun r _ => ?_
    change _ = (↑(tateChar n (r*z)) : ℂ) * qbar.val (f r)
    rw [coe_tateChar]
  · refine Finset.sum_congr rfl fun r _ => ?_
    ring

/-- Simultaneous coefficient identity and exact denominator, with one choice of S. -/
theorem simultaneous (D : Mesh K C c) (hd : 2 ≤ d)
    (sz : LogData.Sizes n A c t Y)
    (hV : V.P.val = Matrix.diagonal (fun _ => ω0)) :
    ∀ᶠ k : ℕ in atTop, ∃ S : Spectrum (G.loop V ρ sz C rep hV) d k,
      S.Δ = delta D.u t (len k t) n d ∧
      ∀ a u i v j r, qbar.val (S.coeff a u i v j r) =
        product ρ C a.val k r (i,u) (j,Fin.castLE (m_le_len k t) v) / n := by
  obtain ⟨R,_,hR⟩ := frame_bound ρ rep A n
  filter_upwards [eventually_ge_atTop (1:ℕ),eventually_ge_atTop (Fintype.card J),
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R)] with k hk hj hr
  obtain ⟨S,he⟩ := at_length V ρ rep C D hd sz hV hR hk
    (hr.trans (bge k (m_le_len k t))) (hj.trans (m_le_len k t))
  refine ⟨S,he,?_⟩
  intro a u i v j
  exact identify ρ rep C D.based a.val u v i j _ (m_le_len k t) (S.agrees a u i v j)

end OAI.NumberTheory.Transcendence.Finite25.Fourier.Paper

namespace Paper
open Filter

theorem mono (x : ℝ) (hx : Irrational x) : exponent x ≤ ExternalCheck.rate x := by
  refine iSup_le fun w => iSup_le fun hw => ?_
  have hz : ∃ᶠ q : ℕ in atTop, ∃ p : ℤ,
      x ≠ (p:ℝ)/q ∧ |x - (p:ℝ)/q| < q ^ (-w) := by
    apply hw.mono
    rintro q ⟨p,_,hp⟩
    exact ⟨p,hx.ne_rational p q,hp⟩
  exact le_iSup_of_le w (le_iSup_of_le hz le_rfl)

theorem main :
    let x := Real.exp 1 + Real.pi
    let N := ExternalCheck.magnitude (3*2^38*10^2782)
    (∃ Q : ℕ, 2 ≤ Q ∧ ∀ q : ℕ, Q ≤ q → ∀ p : ℤ, 1 ≤ (q:ℝ)^N * |x - (p:ℝ)/q|) ∧
    Irrational x ∧ exponent x ≤ ((N:ℝ) : EReal) ∧ exponent x < ⊤ := by
  have raw := OAI.NumberTheory.Transcendence.Finite25.Fourier.Axis.Review.viaExact
  have z := ExternalCheck.interpret (Real.exp 1 + Real.pi) (3*2^38*10^2782) raw.1
  have hi := raw.2
  exact ⟨z.1,hi,(mono _ hi).trans z.2.1,(mono _ hi).trans_lt z.2.2⟩
/-- The article statement is elaborated in Printed, with Mathlib imports only. -/
theorem theoremOne : TheoremOne := by
  have h := Compact29.checked
  exact ⟨h.2.1,h.1,h.2.2⟩

theorem positivePower : ExternalCheck.required :=
  ExternalCheck.interpret _ (3*2^38*10^2782) OAI.NumberTheory.Transcendence.Finite25.Fourier.Axis.Review.viaExact.1

open OAI.NumberTheory.Transcendence OAI.NumberTheory.Transcendence.Exponential
  OAI.NumberTheory.Transcendence.MatrixApprox
/-- Proposition 2, including the construction of the required NoColumn proof. -/
theorem obstruction (P : Lift.Config) (hs : 10^10 ≤ P.B.s) :
    ∀ᶠ m : ℕ in atTop, ∀ (u : P.T → qbar) (E : P.B.W → ℂ),
      P.Tuned m u E → Nonempty (P.Instrument m) →
      (∀ d b, MatHeight (Lift.Config.token m) (fun a => P.mechX m u d a b)) →
      (∀ d b, SmallHeight (Lift.Config.token m) (P.mechY m d b)) → False :=
  Lift.finiteStop Instructions.NoColumn.assembled P hs
end Paper

open OAI.NumberTheory.Transcendence.Finite25.Fourier
#print axioms Paper.resolution
#print axioms Paper.invert
#print axioms Paper.identify
#print axioms Paper.simultaneous
#print axioms _root_.Paper.main
#print axioms Paper.injective
#print axioms _root_.Paper.mono
#print _root_.Paper.exponent
#check _root_.Paper.main

#print _root_.Paper.TheoremOne
#check _root_.Paper.theoremOne
#print axioms _root_.Paper.theoremOne
#print axioms _root_.Paper.obstruction
#print axioms _root_.Paper.positivePower
#print axioms _root_.Paper.timeline

namespace Paper

private theorem between {f g i j : ℕ} (a : Bracket f i) (b : Bracket g j)
    (h : i ≤ j-1) : (2:ℝ)^f < (2:ℝ)^g :=
  lt_of_lt_of_le a.2 ((pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2)
    (Nat.pow_le_pow_right (by decide : 0 < 2) h)).trans b.1.le)

def stages (a b c d e f g : ℝ) : Prop :=
  g < f ∧ f < e ∧ e < d ∧ d < c ∧ c < b ∧ b < a ∧
  ∃ Q : ℕ, 2 ≤ Q ∧ ∀ q : ℕ, Q ≤ q → ∀ p : ℤ,
    ∀ C ∈ [a,b,c,d,e,f,g],
    |Real.exp 1 + Real.pi - (p:ℝ)/q| ≥ (q:ℝ)^(-C)

private theorem uniform {a b c d e f g : ℝ} (gf : g < f) (fe : f < e) (ed : e < d)
    (dc : d < c) (cb : c < b) (ba : b < a)
    (h : ∃ Q : ℕ, 2 ≤ Q ∧ ∀ q : ℕ, Q ≤ q → ∀ p : ℤ,
      |Real.exp 1 + Real.pi - (p:ℝ)/q| ≥ (q:ℝ)^(-g)) :
    stages a b c d e f g := by
  obtain ⟨Q,hQ,hx⟩ := h
  refine ⟨gf,fe,ed,dc,cb,ba,Q,hQ,?_⟩
  intro q hq p C hC
  have lb : (1:ℝ) ≤ q := by exact_mod_cast (show 1 ≤ q by omega)
  have ge := gf.trans fe
  have gd := ge.trans ed
  have gc := gd.trans dc
  have gb := gc.trans cb
  have low : g ≤ C := by
    simp only [List.mem_cons,List.not_mem_nil, or_false] at hC
    rcases hC with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (gb.trans ba).le
    · exact gb.le
    · exact gc.le
    · exact gd.le
    · exact ge.le
    · exact gf.le
    · exact le_rfl
  exact (Real.rpow_le_rpow_of_exponent_le lb (neg_le_neg low)).trans (hx q hq p)

/-- One threshold for the seven endpoint estimates, with strict comparisons. -/
theorem seven : stages
    (2^(2^49*10^101000202101 : ℕ)) (2^(2^49*10^48472 : ℕ))
    (2^(3*2^48*10^48462 : ℕ)) (2^(3*2^48*10^45102 : ℕ))
    (2^(3*2^48*10^16622 : ℕ)) (2^(3*2^48*10^2782 : ℕ))
    (2^(3*2^38*10^2782 : ℕ)) := by
  obtain ⟨a,b,c,d,e,f,g,_⟩ := timeline
  exact uniform (between g f (by decide)) (between f e (by decide))
    (between e d (by decide)) (between d c (by decide))
    (between c b (by decide)) (between b a (by decide)) theoremOne.1
end Paper
#print axioms _root_.Paper.seven

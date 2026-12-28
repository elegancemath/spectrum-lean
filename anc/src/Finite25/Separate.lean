module
public import Mathlib.Analysis.Real.Cardinality
public import OAI.NumberTheory.Transcendence.Exponential.Displacement.Schedule
public import Finite25.Code
public import Finite25.Conclude
public import Mathlib.Tactic.FinCases
@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Finite25.One
open Exponential.Displacement PolyAction Matrix MvPolynomial
set_option maxHeartbeats 1200000
set_option synthInstance.maxSize 2048

open Filter
lemma avoid (f : Polynomial ℂ) {s : ℂ} (hs : f.eval s ≠ 0) :
    ∀ᶠ t : ℕ in atTop, f.eval (t:ℂ) ≠ 0 := by
  have hf : f ≠ 0 := by intro h; simp [h] at hs
  have fin := (Polynomial.finite_setOfPred_isRoot hf).preimage
    (Set.injOn_of_injective (Nat.cast_injective (R:=ℂ)))
  obtain ⟨n,hn⟩ := fin.bddAbove
  filter_upwards [eventually_gt_atTop n] with t ht
  exact fun he => ht.not_ge (hn (show f.IsRoot (t:ℂ) from he))

variable (w : W) (J N n : ℕ) [NeZero n]

def nd (t : ℂ) (x : w.Space J N → ZMod n) :=
  w.ev t ⬝ᵥ fun i => ((x i).val:ℂ)

omit [NeZero n] in
theorem poly_ev : ∃ f : w.Space J N → Polynomial ℂ,
    ∀ t : ℂ, w.ev (J:=J) (N:=N) t = fun i => (f i).eval t := by
  let k : Option (Fin w.e ⊕ Fin w.e) → ℕ :=
    fun o => o.elim 0 (Sum.elim (fun j => j.val+1) (fun j => w.e+1+j.val))
  refine ⟨fun ap =>
      Polynomial.monomial (k ap.1) (w.evalTrack ap.2) -
      w.tagRow 0
        (fun j p => Polynomial.monomial j.val (w.w * w.evalTrack p))
        (fun j p => Polynomial.monomial j.val (w.D (w.evalTrack p))) ap, ?_⟩
  intro t
  funext i
  rcases i with ⟨(_|j|j),p⟩ <;>
    simp [Witness.ev, k, Witness.tagRow, Polynomial.eval_monomial] <;> ring

theorem separated : ∃ t : ℤ, Function.Injective (nd w J N n (t:ℂ)) := by
  have un : ¬ (Set.univ : Set ℂ).Countable := by
    intro h
    exact Set.not_countable_univ (α:=ℝ)
      (by simpa using h.preimage Complex.ofReal_injective)
  obtain ⟨s,_,hs⟩ := w.exists_ev J N (s:=Set.univ) un
  have hin : Function.Injective (nd w J N n s) := by
    intro x y h
    have he := Fintype.linearIndependent_iff.mp hs
      (fun i => ((x i).val : ℚ) - ((y i).val : ℚ)) (by
        simp only [sub_smul, Finset.sum_sub_distrib, sub_eq_zero]
        simpa only [Rat.cast_natCast, Rat.smul_def, nd, dotProduct, mul_comm] using h)
    funext i
    exact ZMod.val_injective _ (by exact_mod_cast sub_eq_zero.mp (he i))
  obtain ⟨f,hf⟩ := poly_ev w J N
  let p (x : w.Space J N → ZMod n) := ∑ i, f i * Polynomial.C ((x i).val : ℂ)
  have ep (t : ℂ) (x) : (p x).eval t = nd w J N n t x := by
    rw [nd,hf,dotProduct]
    simp [p,Polynomial.eval_finsetSum]
  have line (x y) : ∀ᶠ t : ℕ in atTop,
      nd w J N n t x = nd w J N n t y → x = y := by
    by_cases h : x = y
    · exact Eventually.of_forall (fun _ _ => h)
    have he : (p x - p y).eval s ≠ 0 := by
      rw [Polynomial.eval_sub,ep,ep]
      exact sub_ne_zero.mpr (hin.ne h)
    filter_upwards [avoid _ he] with t ht
    rw [Polynomial.eval_sub,ep,ep] at ht
    exact fun q => (ht (sub_eq_zero.mpr q)).elim
  obtain ⟨t,ht⟩ := (eventually_all.mpr (fun x => eventually_all.mpr (line x))).exists
  refine ⟨(t:ℤ),?_⟩
  rw [Int.cast_natCast]
  exact fun x y => ht x y
end OAI.NumberTheory.Transcendence.Finite25.One

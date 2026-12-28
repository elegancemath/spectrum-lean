module
public import OAI.NumberTheory.Transcendence.Shared.TaylorSeries
public import OAI.NumberTheory.Transcendence.PadicLogarithms.Torus.Binom
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import OAI.NumberTheory.Transcendence.Drive.Defs
public import OAI.NumberTheory.Transcendence.Arith.Lcm
@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Finite25.Fourier
open Drive Arith PadicLogarithms.Torus Filter PowerSeries
open scoped Topology

set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 2048
variable {n : ℕ} [NeZero n]
theorem clog_at {z : ℂ} (hz : z ∈ Complex.slitPlane) : AnalyticAt ℂ Complex.log z := by
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [Complex.isOpen_slitPlane.eventually_mem hz] with y hy
  exact Complex.differentiableAt_log hy

lemma shift_coeff (g : PowerSeries ℂ) (k : ℕ) :
    coeff k (derivative g * (X + 1)) =
     coeff (k+1) g * (k+1 : ℂ) + coeff k g * k := by
  rw [mul_add,mul_one,map_add,coeff_derivative]
  cases k with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ k =>
    rw [coeff_succ_mul_X,coeff_derivative,Nat.cast_succ]
    ring

def lc := taylorSeries 1 Complex.log

theorem log_clear (k : ℕ) : Cleared (⊥ : Subring ℂ) (denom k 1) (coeff k lc) := by
  have he : derivative lc * (X+1) = 1 := by
    unfold lc
    rw [show (X + 1 : PowerSeries ℂ) = taylorSeries 1 id by simp,← taylorSeries_deriv,← taylorSeries_mul (clog_at Complex.one_mem_slitPlane).deriv
        analyticAt_id,← taylorSeries_one 1]
    apply taylorSeries_congr
    filter_upwards [Complex.isOpen_slitPlane.eventually_mem Complex.one_mem_slitPlane] with z hz
    change deriv Complex.log z * z = 1
    rw [Complex.deriv_log hz,inv_mul_cancel₀ (Complex.slitPlane_ne_zero hz)]
  have aux (i : ℕ) : (i:ℂ) * coeff i lc ∈ (⊥ : Subring ℂ) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have e := shift_coeff lc i
      rw [he] at e
      rw [Nat.cast_succ, show ((i:ℂ)+1)*coeff (i+1) lc =
        coeff i (1:PowerSeries ℂ) - (i:ℂ)*coeff i lc by linear_combination -e]
      apply Subring.sub_mem _ _ ih
      cases i <;> simp
  cases k with
  | zero => simp [lc,coeff_zero_eq_constantCoeff,Cleared]
  | succ k => exact Cleared.mono (n:=k+1) (aux (k+1)) (denom.dvd_self (Nat.succ_pos _))

theorem exp_coeff (b : ℂ) (k : ℕ) :
    coeff k (taylorSeries 1 (fun z => Complex.exp (b*Complex.log z))) = Ring.choose b k := by
  let f := fun z : ℂ => Complex.exp (b*Complex.log z)
  have ha : AnalyticAt ℂ f 1 :=
    AnalyticAt.cexp' (analyticAt_const.mul (clog_at Complex.one_mem_slitPlane))
  have e : derivative (taylorSeries 1 f) * (X+1) = C b * taylorSeries 1 f := by
    rw [show (X + 1 : PowerSeries ℂ) = taylorSeries 1 id by simp,← taylorSeries_deriv,← taylorSeries_mul ha.deriv analyticAt_id,← taylorSeries_const_mul]
    apply taylorSeries_congr
    filter_upwards [Complex.isOpen_slitPlane.eventually_mem Complex.one_mem_slitPlane] with z hz
    change deriv f z * z = b*f z
    have hd := ((Complex.hasDerivAt_log hz).const_mul b).cexp
    unfold f
    rw [hd.deriv]
    field_simp [Complex.slitPlane_ne_zero hz]
  induction k with
  | zero => simp [coeff_zero_eq_constantCoeff]
  | succ i ih =>
    have h := shift_coeff (taylorSeries 1 f) i
    rw [e,coeff_C_mul,show coeff i (taylorSeries 1 f) = Ring.choose b i from ih] at h
    change coeff (i+1) (taylorSeries 1 f) = Ring.choose b (i+1)
    apply mul_left_cancel₀ (Nat.cast_ne_zero (R:=ℂ) |>.mpr (Nat.succ_ne_zero i))
    rw [succ_mul_choose,Nat.cast_succ]
    linear_combination -h

def Thin (d : ℕ) (p : PowerSeries ℂ) : Prop :=
  ∀ j, Cleared (⊥ : Subring ℂ) (denom j d) (coeff j p)

namespace Thin
variable {d e : ℕ} {p q : PowerSeries ℂ}
theorem cint (a : ℤ) (d : ℕ) : Thin d (C (a:ℂ)) := by
  intro j
  rw [coeff_C]
  split
  · exact Cleared.of_mem (intCast_mem _ _)
  · exact .zero

theorem mul (h : Thin d p) (g : Thin e q) : Thin (d+e) (p*q) := by
  intro j
  rw [coeff_mul]
  apply Cleared.sum
  rintro ⟨u,v⟩ huv
  have he : u+v = j := Finset.mem_antidiagonal.mp huv
  exact ((h u).mul (g v)).mono (he ▸ denom.mul_dvd_add u d v e)

theorem pow (h : Thin d p) (k : ℕ) : Thin (d*k) (p^k) := by
  induction k with
  | zero => simpa using cint 1 0
  | succ k ih => rw [pow_succ,Nat.mul_succ]; exact ih.mul h

theorem mono (h : Thin d p) (hde : d ≤ e) : Thin e p :=
  fun j => (h j).mono (denom.dvd_mono le_rfl hde)

theorem mono_eval {T : Type} (f : T → PowerSeries ℂ)
    (hf : ∀ i, Thin 1 (f i)) (α : T →₀ ℕ) :
    Thin α.degree (α.prod (fun k n => f k ^ n)) := by
  classical
  induction α using Finsupp.induction with
  | zero => simpa [Finsupp.prod_zero_index] using cint 1 0
  | single_add i n g _ _ ih =>
    rw [map_add,Finsupp.degree_single,
      Finsupp.prod_add_index' (fun i => pow_zero (f i)) (fun i a b => pow_add (f i) a b),
      Finsupp.prod_single_index (h := fun k n => f k ^ n) (pow_zero _)]
    exact mul (by simpa using (hf i).pow n) ih

theorem eval {T : Type} (f : T → PowerSeries ℂ) (hf : ∀ i, Thin 1 (f i))
    (P : MvPolynomial T ℤ) (hp : P.totalDegree ≤ d) : Thin d (MvPolynomial.aeval f P) := by
  intro j
  rw [P.as_sum,map_sum,map_sum]
  apply Cleared.sum
  intro α hα
  rw [MvPolynomial.aeval_monomial]
  have a : Thin 0 (algebraMap ℤ (PowerSeries ℂ) (P.coeff α)) := by
    simpa using cint (P.coeff α) 0
  exact ((a.mul (mono_eval f hf α)).mono
    (by rw [zero_add]; exact (MvPolynomial.le_totalDegree hα).trans hp)) j
end Thin

end OAI.NumberTheory.Transcendence.Finite25.Fourier

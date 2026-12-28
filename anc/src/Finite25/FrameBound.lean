module
public import Finite25.JetSplit

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Finite25.Fourier
open Drive Curves Curves.Kernel Curves.Continuation MatrixApprox Matrix Finite25.One
open scoped Kronecker
set_option maxHeartbeats 290000
set_option synthInstance.maxSize 2048
variable {n : ℕ} [NeZero n]

open Arith PadicLogarithms.Torus PowerSeries Metric
variable {J : Type} [Fintype J] [DecidableEq J]
    (ρ : AGL Unit ℂ →* Matrix J J ℂ)
    {d : ℕ} (rep : SmallRep d ρ)

theorem phase_clear (a : ℤ) (r : ZMod n) (k : ℕ) :
    Cleared (⊥ : Subring ℂ) (n^(2*k))
      (coeff k (taylorSeries 1 (fun z => phase a (Complex.log z) r))) := by
  have hn : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  let b := (a:ℂ)*r.val/n
  have h (z : ℂ) : phase a (Complex.log z) r = Complex.exp (b*Complex.log z) := by
    unfold phase b
    rw [div_mul_eq_mul_div]
  simp_rw [h]
  rw [exp_coeff]
  refine choose_cleared _ ?_ _
  unfold Cleared b
  rw [mul_div_cancel₀ _ hn]
  exact Subring.mul_mem _ (intCast_mem _ _) (natCast_mem _ _)

include rep in
theorem body_thin (a : Unit → ℤ) (i j : J) :
    Thin d (taylorSeries 1 (fun z => ρ (AGL.shift (fun k => (a k:ℂ) * Complex.log z)) i j)) := by
  obtain ⟨p,deg,_,ev⟩ := rep.polynomial i j
  let f := fun (z : ℂ) => (AGL.shift fun k => (a k:ℂ) * Complex.log z).coord
  have hlog := clog_at Complex.one_mem_slitPlane
  have pair (u : AGL.Coord Unit) : AnalyticAt ℂ (fun z => f z u) 1 ∧
      Thin 1 (taylorSeries 1 (fun z => f z u)) := by
    have hl : Thin 1 (taylorSeries 1 Complex.log) := log_clear
    have hh (b : ℤ) : AnalyticAt ℂ (fun z => (b:ℂ) * Complex.log z) 1 ∧
        Thin 1 (taylorSeries 1 (fun z => (b:ℂ) * Complex.log z)) := by
      refine ⟨analyticAt_const.mul hlog,?_⟩
      rw [taylorSeries_const_mul (1:ℂ) (b:ℂ) Complex.log]
      simpa only [Nat.zero_add] using Thin.mul (Thin.cint b 0) hl
    have h1 : AnalyticAt ℂ (fun _ : ℂ => (1:ℂ)) 1 ∧
        Thin 1 (taylorSeries 1 (fun _ => (1:ℂ))) := by
      refine ⟨analyticAt_const,?_⟩
      rw [taylorSeries_const]
      simpa using Thin.cint 1 1
    cases u <;> simp only [f,AGL.coord,AGL.lin_shift,AGL.offset_shift,
      AGL.offset_inv,inv_one,Units.val_one,Matrix.one_mulVec,Pi.neg_apply]
    · simpa [Matrix.one_apply,show ∀ i j : Unit, (i = j) ↔ True from fun i j => iff_true_intro (Subsingleton.elim _ _)] using h1
    · simpa [Matrix.one_apply,show ∀ i j : Unit, (i = j) ↔ True from fun i j => iff_true_intro (Subsingleton.elim _ _)] using h1
    · exact hh (a ())
    · simpa only [Int.cast_neg,neg_mul] using hh (-a ())
  simp_rw [← ev]
  change Thin d (taylorSeries 1 (fun z => MvPolynomial.aeval (f z) p))
  rw [taylorSeries_aeval_mvPolynomial (f:=f) (fun u => (pair u).1)]
  exact Thin.eval _ (fun u => (pair u).2) p deg

def side (n M d : ℕ) := n^(2*M)*denom M d

include rep in
theorem frame_clear (a : Unit → ℤ) (r : ZMod n) (i j : J) {k M : ℕ} (hk : k ≤ M) :
    Cleared (⊥ : Subring ℂ) (side n M d) (coeff k (frame ρ a r i j)) := by
  have ha := clog_at Complex.one_mem_slitPlane
  have body : AnalyticAt ℂ (fun z => ρ (AGL.shift fun x => (a x:ℂ) * Complex.log z) i j) 1 := by
    obtain ⟨p,_,_,e⟩ := rep.polynomial i j
    simp_rw [← e]
    apply polynomial_analytic
    intro b
    cases b <;> simp only [AGL.coord,AGL.lin_shift,AGL.offset_shift,
      AGL.offset_inv,inv_one,Units.val_one,Matrix.one_mulVec,Pi.neg_apply]
    · exact analyticAt_const
    · exact analyticAt_const
    · exact analyticAt_const.mul ha
    · exact (analyticAt_const.mul ha).neg
  have hph : AnalyticAt ℂ (fun z => phase (a ()) (Complex.log z) r) 1 :=
    AnalyticAt.cexp' ((analyticAt_const.mul ha).div_const)
  rw [frame,of_apply]
  unfold line
  rw [taylorSeries_fun_mul hph body,coeff_mul]
  apply Cleared.sum
  rintro ⟨u,v⟩ huv
  have h : u+v = k := Finset.mem_antidiagonal.mp huv
  exact ((phase_clear (a ()) r u).mul (body_thin ρ rep a i j v)).mono
    (Nat.mul_dvd_mul (pow_dvd_pow _ (by omega)) (denom.dvd_mono (by omega) le_rfl))

theorem half_slit {z : ℂ} (h : z ∈ closedBall (1:ℂ) ((2:ℝ)⁻¹)) :
    z ∈ Complex.slitPlane := by
  have h1 := (Complex.abs_re_le_norm (z-1)).trans (show ‖z-1‖ ≤ (2:ℝ)⁻¹ by
    rwa [← dist_eq_norm,← mem_closedBall])
  rw [Complex.sub_re,Complex.one_re] at h1
  exact Or.inl (by linarith [(abs_le.mp h1).1])

include rep in
theorem frame_bound (A n : ℕ) [NeZero n] :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ a : Cube Unit A, ∀ r : ZMod n, ∀ i j k,
      ‖coeff k (frame ρ a.val r i j)‖ ≤ R * 2^k := by
  let bd (x : (Cube Unit A) × ZMod n × J × J) :=
    (isCompact_closedBall (1:ℂ) (2:ℝ)⁻¹).exists_bound_of_continuousOn
      (f:=line ρ x.1.val x.2.1 x.2.2.1 x.2.2.2)
      (fun z hz => (line_analytic ρ rep _ _ _ _ (half_slit hz)).continuousAt.continuousWithinAt)
  choose M hM using bd
  obtain ⟨R,hR⟩ := Finite.exists_le M
  refine ⟨max R 1,le_max_right _ _,?_⟩
  intro a r i j k
  have dif : DifferentiableOn ℂ (line ρ a.val r i j) (closedBall (1:ℂ) (2:ℝ)⁻¹) :=
    fun z hz => (line_analytic ρ rep _ _ _ _ (half_slit hz)).differentiableAt.differentiableWithinAt
  have he := norm_coeff_taylorSeries_le (by norm_num : 0 < (2:ℝ)⁻¹)
    (dif.diffContOnCl_ball (Set.Subset.refl _))
    (fun z hz => ((hM (a,r,i,j) z (sphere_subset_closedBall hz)).trans
      (hR _)).trans (le_max_left R 1)) k
  simpa [frame,div_eq_mul_inv] using he

end OAI.NumberTheory.Transcendence.Finite25.Fourier

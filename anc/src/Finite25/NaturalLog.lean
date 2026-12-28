module
public import Finite25.LiftExp
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Finite25.Fourier
open Drive Curves Curves.Kernel Curves.Continuation MatrixApprox Matrix Finite25.One
open scoped Kronecker
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 2048
variable {n : ℕ} [NeZero n]

namespace Walk
open Filter Metric
open scoped Topology
variable {a b : X}

lemma ratio (a : X) (z : ℂ) (h : dist z (a:ℂ) ≤ ‖(a:ℂ)‖/2) :
    ‖z/(a:ℂ) - 1‖ ≤ 1/2 := by
  rw [dist_eq_norm] at h
  rw [show z/(a:ℂ)-1 = (z-(a:ℂ))/(a:ℂ) by rw [sub_div,div_self (nz a)],norm_div,div_le_iff₀ (norm_pos_iff.mpr (nz a))]
  linarith

theorem near (a b : X) (h : dist (b:ℂ) (a:ℂ) ≤ ‖(a:ℂ)‖/2) :
    inc (direct a b) = Complex.log ((b:ℂ)/(a:ℂ)) := by
  have hs : segment ℝ (a:ℂ) b ⊆ closedBall (a:ℂ) (‖(a:ℂ)‖/2) :=
    (convex_closedBall _ _).segment_subset (mem_closedBall_self (by positivity)) h
  have hsl (z) (hz : z ∈ segment ℝ (a:ℂ) b) : z/(a:ℂ) ∈ Complex.slitPlane := by
    apply half_slit
    rw [mem_closedBall,dist_eq_norm,← one_div]
    exact ratio _ _ (hs hz)
  rw [local_log (nz a) hsl,div_self (nz a),Complex.log_one,sub_zero]

lemma near_rev (a b : X) : inc (direct b a) = -inc (direct a b) := by
  have e := inc_add (direct a b) (direct a b).symm
  rw [Path.Homotopic.Quotient.trans_symm,inc_nil,direct_symm] at e
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm];exact e.symm)

lemma right (a : X) :
    (fun z => inc (direct a (toU {0} z))) =ᶠ[𝓝 (a:ℂ)] fun z => Complex.log (z/(a:ℂ)) := by
  have hp := norm_pos_iff.mpr (nz a)
  filter_upwards [eventually_coe_toU a, closedBall_mem_nhds (a:ℂ) (half_pos hp)] with z hx hz
  rw [near a (toU {0} z) (by rw [hx]; exact hz),hx]

lemma left (a : X) :
    (fun z => inc (direct (toU {0} z) a)) =ᶠ[𝓝 (a:ℂ)] fun z => -Complex.log (z/(a:ℂ)) := by
  filter_upwards [right a] with z hz
  rw [near_rev,show inc (direct a (toU {0} z)) = _ from hz]

lemma analytic_base (a : X) :
    AnalyticAt ℂ (fun z => Complex.log (z/(a:ℂ))) (a:ℂ) := by
  have g : AnalyticAt ℂ (fun z : ℂ => z/(a:ℂ)) (a:ℂ) := analyticAt_id.div_const
  have hz : (fun z : ℂ => z/(a:ℂ)) (a:ℂ) ∈ Complex.slitPlane := by simp [nz a]
  exact AnalyticAt.comp (f:=fun z : ℂ => z/(a:ℂ)) (clog_at hz) g

def natural : LogData where
  L := inc
  nil := inc_nil
  add := inc_add
  close {x y} γ h := by rw [inc_exp,h,div_self (nz y)]
  direct_small {R x y} he := by
    have h : dist (y:ℂ) (x:ℂ) ≤ ‖(x:ℂ)‖/2 := by
      rw [dist_comm]
      simpa only [Subtype.dist_eq,dist_zero_right] using he.left (Finset.mem_singleton_self 0)
    rw [near _ _ h,← add_sub_cancel (1:ℂ) ((y:ℂ)/(x:ℂ))]
    exact (Complex.norm_log_one_add_half_le_self (ratio _ _ h)).trans (by linarith [ratio _ _ h])
  ana x := (analyticAt_congr (right x)).mpr (analytic_base x)
  rev x := (analyticAt_congr (left x)).mpr (analytic_base x).neg

theorem based {t : ℕ} (C : natural.ChainData t) (h : (C.z 0 : ℂ) = 1) : Based natural C := by
  have a := right (C.z 0)
  have b := left (C.z t)
  have e := C.closed.symm.trans h
  rw [h] at a
  rw [e] at b
  exact ⟨h,by simpa [natural] using a,by simpa [natural] using b⟩
end Walk

end OAI.NumberTheory.Transcendence.Finite25.Fourier

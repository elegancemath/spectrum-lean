-- ELEGANCE J28, 26 December 2026. Revised geometry, precision and quantitative parameters.
-- ELEGANCE J22. 2026-12-26. Tightened Braid width, rank, mesh and board scale.
module
-- J3. Independent board scale, prime scale and local admission constant.
-- ELEGANCE 2026-12-25. Adaptation for a two-scale proof. See NOTICE.md.
public import Finite25.Route

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Finite25.Fourier
open Drive Curves Curves.Kernel Curves.Continuation MatrixApprox Matrix Finite25.One
open scoped Kronecker
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 2048
variable {n : ℕ} [NeZero n]

namespace Walk
open Complex
variable {K : IntermediateField ℚ ℂ} [NumberField K] {u : ℕ}
def arc (a : ℂ) := segment ℝ a (a*I)

theorem arc_geom {a z : ℂ} (ha : ‖a‖ = 1) (hz : z ∈ arc a) :
    z/a ∈ slitPlane ∧ 1/2 ≤ ‖z‖ ∧ ‖z‖ ≤ 1 := by
  obtain ⟨b,c,hb,hc,hs,rfl⟩ := hz
  have hn : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; norm_num)
  have e : (b • a + c • (a*I))/a = (b:ℂ) + (c:ℂ)*I := by
    rw [Complex.real_smul,Complex.real_smul]
    field_simp
  have lo : 1/2 ≤ ‖(b:ℂ) + (c:ℂ)*I‖ := by
    have br := Complex.re_le_norm ((b:ℂ)+(c:ℂ)*I)
    have ci := Complex.im_le_norm ((b:ℂ)+(c:ℂ)*I)
    simp only [add_re, add_im,ofReal_re,ofReal_im,mul_re,mul_im,I_re,I_im] at br ci
    linarith
  refine ⟨?_,?_,?_⟩
  · rw [e,mem_slitPlane_iff]
    simp only [add_re, add_im,ofReal_re,ofReal_im,mul_re,mul_im,I_re,I_im]
    by_cases he : c=0
    · left;linarith
    · right;simpa
  · rwa [←e,norm_div,ha,div_one] at lo
  · refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,norm_mul,ha,norm_I,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg hb,abs_of_nonneg hc]
    linarith

def pt (a : ℂ) (u k : ℕ) := a + (k:ℂ)*(a*((I-1)/u))

lemma pt_mem (a : ℂ) (hu : 2 ≤ u) {k : ℕ} (hk : k ≤ u) : pt a u k ∈ arc a := by
  have h : 0 < (u:ℝ) := by exact_mod_cast (show 0 < u by omega)
  have h' : (u:ℂ) ≠ 0 := by exact_mod_cast (show u ≠ 0 by omega)
  refine ⟨1-k/(u:ℝ),k/(u:ℝ),sub_nonneg.mpr ((div_le_one h).mpr (by exact_mod_cast hk)),
    by positivity,by ring,?_⟩
  rw [Complex.real_smul,Complex.real_smul,pt]
  push_cast
  field_simp
  ring

def leg (u : ℕ) (hu : 2 ≤ u) (hs : (3/2)/(u:ℝ) ≤ Real.exp (-(137/8)))
    (a : ℂ) (ha : ‖a‖ = 1) (hk : Car K 1 1 a) (hi : Car K 1 1 I) :
    Route K u u a (a*I) (log I) := by
  have h' : (u:ℂ) ≠ 0 := by exact_mod_cast (show u ≠ 0 by omega)
  have ha' : a ≠ 0 := norm_ne_zero_iff.mp (by rw [ha];norm_num)
  let z := fun k => toU {0} (pt a u k)
  have vz (i) (h : i ≤ u) : (z i:ℂ) = pt a u i := by
    apply coe_toU
    simp only [mem_U,Finset.mem_singleton]
    exact norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (arc_geom ha (pt_mem a hu h)).2.1)
  have h0 : (z 0:ℂ) = a := by rw [vz _ (by omega)];simp [pt]
  have h1 : (z u:ℂ) = a*I := by
    rw [vz _ le_rfl,pt]
    field_simp
    ring
  have hmem (i) (h : i ≤ u) : (z i:ℂ) ∈ arc a := by
    rw [vz _ h]
    exact pt_mem a hu h
  have dif (i) (h : i < u) : (z (i+1):ℂ)-(z i:ℂ) = a*((I-1)/u) := by
    rw [vz _ h,vz _ h.le,pt,pt,Nat.cast_succ]
    ring
  refine ⟨z,h0,h1,?_,?_,?_,?_⟩
  · intro i h
    have b := (arc_geom ha (hmem i h)).2
    refine ⟨by linarith [b.2],?_⟩
    intro x hx
    rw [Finset.mem_singleton.mp hx,dist_zero_right]
    linarith [b.1]
  · intro i h
    rw [dist_comm,Subtype.dist_eq,dist_eq_norm,dif _ h,norm_mul,ha,one_mul,norm_div,
      norm_natCast]
    have hh : ‖I - 1‖ ≤ (3:ℝ)/2 := by
      have e : ‖I - 1‖^2 = 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        norm_num
      nlinarith
    exact le_trans (div_le_div_of_nonneg_right hh (by positivity)) hs
  · intro i h
    rw [dif _ h]
    exact unit_side a hk hi hu
  · let f (k : ℕ) := log ((z k:ℂ)/a)
    calc
      _ = ∑ i ∈ Finset.range u, (f (i+1)-f i) := by
        refine Finset.sum_congr rfl fun i hi' => ?_
        have h := Finset.mem_range.mp hi'
        exact local_log ha' fun w hw => (arc_geom ha
          ((convex_segment (𝕜:=ℝ) a (a*I)).segment_subset (hmem i h.le) (hmem _ h) hw)).1
      _ = _ := by
        rw [Finset.sum_range_sub]
        simp [f,h0,h1,ha']

def diamond (u : ℕ) (hu : 2 ≤ u) (hs : (3/2)/(u:ℝ) ≤ Real.exp (-(137/8)))
    (hi : Car K 1 1 I) : Route K u (4*u) 1 1 ω0 := by
  have unit (k : ℕ) : Car K 1 1 (I^k) := by simpa using hi.pow k
  let turn (k : ℕ) : Route K u u (I^k) (I^(k+1)) (log I) := by
    rw [pow_succ]
    exact leg u hu hs _ (by simp) (unit k) hi
  have e : log I + log I + log I + log I = ω0 := by rw [log_I,ω0];ring
  have q : I^4 = 1 := by rw [show 4 = 2*2 by decide,pow_mul,I_sq];norm_num
  have z := join (join (join (turn 0) (turn 1)) (turn 2)) (turn 3)
  rw [show u+u+u+u = 4*u by omega,pow_zero,show 3+1=4 by decide,q,e] at z
  exact z

def circuit (u : ℕ) (hu : 2 ≤ u) (hs : (3/2)/(u:ℝ) ≤ Real.exp (-(137/8)))
    (hi : Car K 1 1 I) : natural.ChainData (4*u) :=
  let r := diamond u hu hs hi
  { z := r.z
    closed := r.start.trans r.finish.symm
    chain := ⟨fun {i} => r.core i,fun {i} => r.short i⟩
    winding := (path_sum r.z _).trans r.changeLog }

def mesh (u : ℕ) (hu : 2 ≤ u) (hs : (3/2)/(u:ℝ) ≤ Real.exp (-(137/8)))
    (hi : Car K 1 1 I) {c : ℕ} (hc : 100*(4*u+1)^2*2^(4*u) ≤ c) :
    Mesh K (circuit u hu hs hi) c where
  based := based _ (diamond u hu hs hi).start
  u := u
  pos := by omega
  small := by
    push_cast
    have hp : 0 < (u:ℝ) := by exact_mod_cast (show 0 < u by omega)
    linarith [Real.log_le_sub_one_of_pos hp]
  scale := hc
  step := (diamond u hu hs hi).good
end Walk

end OAI.NumberTheory.Transcendence.Finite25.Fourier

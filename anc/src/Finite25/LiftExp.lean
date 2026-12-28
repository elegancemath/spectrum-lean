module
public import Finite25.Realize
public import Mathlib.Analysis.Complex.CoveringMap
public import Mathlib.Topology.Homotopy.Lifting
public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Finite25.Fourier
open Drive Curves Curves.Kernel Curves.Continuation MatrixApprox Matrix Finite25.One
open scoped Kronecker
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 2048
variable {n : ℕ} [NeZero n]

namespace Walk
open scoped unitInterval Topology
open Filter Set
abbrev X := U {0}
abbrev Y := {z : ℂ // z ≠ 0}
abbrev p : ℂ → Y := fun z => ⟨Complex.exp z,Complex.exp_ne_zero z⟩
theorem nz (x : X) : (x:ℂ) ≠ 0 := by simpa only [X,mem_U,Finset.mem_singleton] using x.property

def send : C(X,Y) := ⟨fun x => ⟨x,nz x⟩,continuous_subtype_val.subtype_mk _⟩
lemma cv : IsCoveringMap p := Complex.isCoveringMap_exp
def base (w : Y) : p ⁻¹' {w} := ⟨Complex.log w,Subtype.ext (Complex.exp_log w.property)⟩

variable {w y v : Y}
def adv (γ : πpath w y) : ℂ := (cv.monodromy γ (base w)).val - (base w).val

lemma exp_fiber (e : p ⁻¹' {w}) : Complex.exp e.val = w.val :=
  congrArg Subtype.val (show p e.val = w from e.property)

theorem adv_start (γ : πpath w y) (e : p ⁻¹' {w}) :
    adv γ = (cv.monodromy γ e).val - e.val := by
  let b := base w
  have h : Complex.exp b.val = Complex.exp e.val := (exp_fiber b).trans (exp_fiber e).symm
  obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp h
  let d : AddSubgroup.zmultiples (2 * (Real.pi:ℂ) * Complex.I) :=
    ⟨b.val-e.val,AddSubgroup.mem_zmultiples_iff.mpr ⟨k,by rw [zsmul_eq_mul,hk];ring⟩⟩
  have h₁ := Complex.isAddQuotientCoveringMap_exp.monodromy_toPermFiber (g:=d) (γ:=γ) (e:=e)
  have h₂ : (Complex.isAddQuotientCoveringMap_exp.toMultiplicative.toPermFiber w d) e = b :=
    Subtype.ext (sub_add_cancel _ _)
  rw [h₂] at h₁
  have h₃ : (cv.monodromy γ b).val = b.val-e.val + (cv.monodromy γ e).val :=
    congrArg Subtype.val h₁
  change (cv.monodromy γ b).val - b.val = _
  rw [h₃]
  abel

theorem adv_trans (γ : πpath w y) (η : πpath y v) :
    adv (γ.trans η) = adv γ + adv η := by
  rw [adv_start η (cv.monodromy γ (base w))]
  unfold adv
  rw [cv.monodromy_trans_apply]
  abel

lemma via (γ : Path w y) (f : C(I,ℂ)) (hf : ∀ t, p (f t) = γ t) :
    adv (.mk γ) = f 1 - f 0 := by
  rw [adv_start _ ⟨f 0,(hf 0).trans γ.source⟩]
  congr 1
  exact congrFun ((cv.eq_liftPath_iff (γ:=γ.toContinuousMap) (hf 0).symm).mpr
    ⟨f.continuous,funext hf,rfl⟩).symm 1

variable {a b c : X}
def inc (γ : πpath a b) := adv (γ.map send)
lemma inc_nil (x : X) : inc (.refl x) = 0 := by
  change adv (.refl (send x)) = 0
  rw [adv,cv.monodromy_refl]
  exact sub_self _
lemma inc_add (γ : πpath a b) (η : πpath b c) :
    inc (γ.trans η) = inc γ + inc η := by
  unfold inc
  rw [πpath.map_trans, adv_trans]
lemma inc_exp (γ : πpath a b) : Complex.exp (inc γ) = (b:ℂ) / (a:ℂ) := by
  unfold inc adv
  rw [Complex.exp_sub,exp_fiber,exp_fiber]
  rfl

lemma local_log {d : ℂ} (hd : d ≠ 0)
    (h : ∀ z ∈ segment ℝ (a:ℂ) b, z/d ∈ Complex.slitPlane) :
    inc (direct a b) = Complex.log ((b:ℂ)/d) - Complex.log ((a:ℂ)/d) := by
  have hu : segment ℝ (a:ℂ) b ⊆ U {0} := by
    intro z hz
    have he := Complex.slitPlane_ne_zero (h z hz)
    simp only [mem_U,Finset.mem_singleton]
    exact fun e => he (by rw [e,zero_div])
  let γ := segPathRep a b hu
  have hm (s : I) : (γ s:ℂ)/d ∈ Complex.slitPlane := h _ (segPathRep_mem hu s)
  let f : C(I,ℂ) := ⟨fun s => Complex.log d + Complex.log ((γ s:ℂ)/d),
    continuous_const.add (((continuous_subtype_val.comp γ.continuous).div_const d).clog hm)⟩
  have hf (s : I) : p (f s) = (γ.map send.continuous) s := by
    apply Subtype.ext
    change Complex.exp (Complex.log d + Complex.log ((γ s:ℂ)/d)) = (γ s:ℂ)
    rw [Complex.exp_add,Complex.exp_log hd,Complex.exp_log (Complex.slitPlane_ne_zero (hm s))]
    field_simp
  rw [direct_eq hu]
  change adv (.mk (γ.map send.continuous)) = _
  rw [via _ f hf]
  change Complex.log d + Complex.log ((γ 1:ℂ)/d) -
    (Complex.log d + Complex.log ((γ 0:ℂ)/d)) = _
  rw [γ.source,γ.target]
  abel
end Walk

end OAI.NumberTheory.Transcendence.Finite25.Fourier

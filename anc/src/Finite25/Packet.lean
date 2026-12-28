module
public import Finite25.Mask
public import Finite25.Cover

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Finite25.Fourier
open Drive Curves Curves.Kernel Curves.Continuation MatrixApprox Matrix Finite25.One
open scoped Kronecker
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 2048
variable {n : ℕ} [NeZero n]

namespace Axis
open Exponential Exponential.Displacement Exponential.Displacement.Witness
open Exponential.Probe Arith PolyAction
set_option maxHeartbeats 5000000
set_option exponentiation.threshold 100000000

variable (S : H.Schedule) (p : Nat.Primes) {pt : H.Key S.J → Ix → ZMod p}

def spot (σ : Γ) (z : Ix → ZMod p) := (χ p σ)⁻¹.val • z
lemma spot_one : spot p 1 = id := by funext; simp [spot]

/-- Specialization of the packet formula from Displacement.Contradiction to scalar action. -/
def bundle (hp : H.Sample pt) : S.board.Packet p Γ where
  F := H.chiSet S.J S.N
  d σ j := pointRow S.J (spot p σ (pt j)) H.topLane
  b σ j := pointRow S.J (spot p σ (pt j)) (H.oblique (pt j) (0 : Fin 1))
  surj_A k r := H.surj_pullA hp (S.time_le none k) r
  surj_B k r := by
    have hl (a : Fin (2*H.e)) : S.time none k + 1 + a.val ≤ S.N := by
      rw [← S.time_some]; exact S.time_le _ _
    obtain ⟨u,hu⟩ := H.surj_pullB hp hl r
    exact ⟨u, fun a => by specialize hu a; rw [← S.time_some] at hu; exact hu⟩
  zero_B _ v hv _ := H.pullB_zero v hv
  fill_A k r := by
    rw [spot_one]
    exact H.reachable_fill hp (S.time_le none k) r
  absorbed_A k j := by
    rw [spot_one]
    exact H.reachable_oblique S.J (hp.good j) (S.time_le none k) _

lemma change_pt (σ : Γ) (z : Ix → ZMod p) (hz : z key ≠ 0) (h1 : (χ p σ).val ≠ 1)
    (h2 : (χ p σ).val ≠ z key) :
    spot p σ z key ≠ 1 ∧ z key ≠ spot p σ z key := by
  have e : spot p σ z key = z key / (χ p σ).val := by
    change (χ p σ)⁻¹.val * z key = _
    rw [Units.val_inv_eq_inv_val,div_eq_mul_inv,mul_comm]
  rw [e]
  have hn := (χ p σ).ne_zero
  refine ⟨fun h => h2 (by simpa using ((div_eq_iff hn).mp h).symm),?_⟩
  intro h
  exact h1 (mul_left_cancel₀ hz (by simpa using (eq_div_iff hn).mp h))

theorem admission {C : ℕ} (hc : 6 ≤ C) (sj : S.J+1 ≤ S.b) (hp : 17 ≤ p.val)
    (hj : 2+S.J < p.val) :
    Admits (One.seed V S sj) Γ le_rfl p C (H.e * H.dim (H.deg S.J S.N)) := by
  obtain ⟨f,hf,avoid⟩ := samples p S.J hj
  refine ⟨⟨1,activate S sj p⟩,bundle S p hf,H.card_chiSet,?_,?_⟩
  · intro j
    apply (cover p hp (f j key) hc).mono le_rfl
    rintro σ ⟨hσ,ha,hb⟩
    obtain ⟨h1,h2⟩ := change_pt p ⟨σ,hσ⟩ _ (avoid j).1 ha hb
    obtain ⟨a,b⟩ := H.reachable_shift S.J S.N (0:Fin 1) (good _ h1)
      (shift _ _ (avoid j).2 h1 h2)
    exact ⟨hσ,a,fun k => b _ (S.time_le none k)⟩
  · intro σ
    refine ⟨1,fun j => ?_⟩
    simp only [bundle,spot_one,id_eq]
    exact ⟨transport S sj p σ _ _,transport S sj p σ _ _⟩

end Axis

end OAI.NumberTheory.Transcendence.Finite25.Fourier

module
public import Finite25.MatrixCost
public import Finite25.Agreement

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Finite25.Fourier
open Drive Curves Curves.Kernel Curves.Continuation MatrixApprox Matrix Finite25.One
open scoped Kronecker
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 2048
variable {n : ℕ} [NeZero n]

open Filter Arith Real
variable {J : Type} [Fintype J] [DecidableEq J]
  {K : IntermediateField ℚ ℂ} [NumberField K] (V : Vertex K Unit)
  (ρ : AGL Unit ℂ →* Matrix J J ℂ) {d : ℕ} (rep : SmallRep d ρ)
  {G : LogData} {m t A c : ℕ} {Y : ℕ → ℕ} (C : G.ChainData t)

structure Mesh (K : IntermediateField ℚ ℂ) [NumberField K]
    {G : LogData} {t : ℕ} (C : G.ChainData t) (c : ℕ) where
  based : Based G C
  u : ℕ
  pos : 0 < u
  small : log u ≤ t
  scale : 100*(t+1)^2*2^t ≤ c
  step (i) : i < t → Car K u 1 ((C.z (i+1):ℂ) - (C.z i:ℂ))

theorem at_length (D : Mesh K C c) (hd : 2 ≤ d)
    (sz : LogData.Sizes n A c t Y)
    (hV : V.P.val = Matrix.diagonal (fun _ => ω0))
    {R : ℝ} (bx : Box ρ n A R) (hm : 1 ≤ m)
    (hr : R ≤ B (len m t)) (hJ : Fintype.card J ≤ len m t) :
    ∃ s : Spectrum (G.loop V ρ sz C rep hV) d m,
      s.Δ = delta D.u t (len m t) n d := by
  let M := len m t
  let δ := delta D.u t M n d
  have hc : (δ:ℝ)*B M^(2*t+8) ≤ exp (price n d A c m) :=
    price_bound D.pos D.small hd sz.two hm D.scale
  have hp : 0 < δ := dp D.pos _ _ _
  have H (a : Cube Unit A) (v : Fin m) (i : J) (w : Fin m) (j : J) (r : ZMod n) :=
    product_cost ρ rep C bx hr a r hJ D.step (i,v) (j,Fin.castLE (m_le_len m t) w)
  unfold Car at H
  choose f hf using H
  refine ⟨{ coeff := f
            fixed := fun σ a v i w j r => (hf a v i w j r).2.1 σ
            agrees := ?_
            Δ := δ
            pos := hp
            cost := ?_
            whole := fun a v i w j r => (hf a v i w j r).2.2.1
            size := ?_ },rfl⟩
  · intro a v i w j x y
    exact cut_agrees ρ rep C D.based a.val v w i j x y _ (m_le_len m t)
      (fun r => (hf a v i w j r).1)
  · exact le_trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (b1 _))) hc
  · intro σ a v i w j r
    rw [map_mul,map_natCast,norm_mul,Complex.norm_natCast]
    refine (mul_le_mul_of_nonneg_left ((hf a v i w j r).2.2.2 σ) (Nat.cast_nonneg δ)).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hc (by positivity)

theorem eventually_spectrum (D : Mesh K C c) (hd : 2 ≤ d)
    (sz : LogData.Sizes n A c t Y)
    (hV : V.P.val = Matrix.diagonal (fun _ => ω0)) :
    ∀ᶠ m : ℕ in atTop, Nonempty (Spectrum (G.loop V ρ sz C rep hV) d m) := by
  obtain ⟨R,_,hR⟩ := frame_bound ρ rep A n
  filter_upwards [eventually_ge_atTop (1:ℕ),eventually_ge_atTop (Fintype.card J),
      tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop R)] with m h hj hr
  obtain ⟨s,_⟩ := at_length V ρ rep C D hd sz hV hR h
    (hr.trans (bge m (m_le_len m t))) (hj.trans (m_le_len m t))
  exact ⟨s⟩

end OAI.NumberTheory.Transcendence.Finite25.Fourier

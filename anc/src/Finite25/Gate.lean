module
public import Finite25.Cut
public import OAI.NumberTheory.Transcendence.Drive.Defs

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Finite25
open Drive MatrixApprox Matrix Curves.Continuation
open scoped Kronecker
variable {K : IntermediateField ℚ ℂ} {n : ℕ} {ι J : Type}
  [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
  (D : Deck K ι n) (V : Vertex K ι)
  (ρ : AGL ι ℂ →* Matrix J J ℂ) {m l : ℕ}

def swapIn (s : D.State m J) : (D.H × J) × Fin m := ((s.1.1,s.2),s.1.2)
def reblock (U : Matrix ((D.H × J) × Fin m) ((D.H × J) × Fin m) ℂ) :=
  U.submatrix (swapIn D) (swapIn D)

def transport (a : ι → ℤ) : Matrix (D.H × J) (D.H × J) ℂ :=
  Matrix.of fun t s =>
    if t.1 = D.move a s.1 then ρ (V.dR (AGL.shift a)) t.2 s.2 else 0

theorem transport_ideal (a : ι → ℤ) :
    reblock D (transport D V ρ a ⊗ₖ (1 : Matrix (Fin m) (Fin m) ℂ)) =
      D.ideal V ρ m a := by
  ext ⟨⟨h',b'⟩,j'⟩ ⟨⟨h,b⟩,j⟩
  by_cases he : h' = D.move a h <;> by_cases hb : b' = b <;>
    simp [reblock, swapIn, transport, kroneckerMap_apply, one_apply, Deck.ideal, he, hb]

def inside (B : ℕ) (bad : D.H → Prop) (a : ι → ℤ) : Prop :=
  ∀ h, ¬ bad h → D.center B (D.move a h) = D.center B h ∧
    D.tile B (D.move a h) * (D.tile B h)⁻¹ = AGL.shift a

def onGood (B : ℕ) (bad : D.H → Prop)
    (U : Matrix ((D.H × J) × Fin m) ((D.H × J) × Fin m) ℂ) : Prop :=
  ∀ h' (b' : Fin m) h (b : Fin m), ¬ bad h →
    ∃ z : ℂ, (z ≠ 0 → D.center B h' = D.center B h) ∧
      ∀ i j, U ((h',i),b') ((h,j),b) =
        z * ρ (V.dR (D.tile B h' * (D.tile B h)⁻¹)) i j

theorem onGood_span {B : ℕ} {bad : D.H → Prop} {S : Set (Matrix (D.H × J) (D.H × J) ℂ)}
    (paths : ∀ t ∈ S, ∃ a, t = transport D V ρ a ∧ inside D B bad a)
    {U : Matrix ((D.H × J) × Fin m) ((D.H × J) × Fin m) ℂ}
    (hU : U ∈ allowed m m S) : onGood D V ρ B bad U := by
  unfold allowed at hU
  induction hU using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨t,ht,f,rfl⟩ := hx
    obtain ⟨a,rfl,ha⟩ := paths t ht
    intro h' b' h b hg
    obtain ⟨hc,htile⟩ := ha h hg
    by_cases e : h' = D.move a h
    · subst h'
      refine ⟨f b' b,fun _ => hc,fun i j => ?_⟩
      simp [kroneckerMap_apply, transport, htile, mul_comm]
    · refine ⟨0,by simp,fun i j => ?_⟩
      simp [kroneckerMap_apply, transport, e]
  | zero =>
    intro _ _ _ _ _
    exact ⟨0,by simp,by simp⟩
  | add x y _ _ hx hy =>
    intro h' b' h b hg
    obtain ⟨u,hu,eu⟩ := hx h' b' h b hg
    obtain ⟨v,hv,ev⟩ := hy h' b' h b hg
    refine ⟨u+v,?_,fun i j => ?_⟩
    · intro hne
      by_cases h0 : u = 0
      · exact hv (by simpa [h0] using hne)
      · exact hu h0
    · rw [Matrix.add_apply, eu, ev, add_mul]
  | smul c x _ hx =>
    intro h' b' h b hg
    obtain ⟨u,hu,eu⟩ := hx h' b' h b hg
    refine ⟨c*u,fun e => hu (right_ne_zero_of_mul e),fun i j => ?_⟩
    rw [Matrix.smul_apply, eu, smul_eq_mul, mul_assoc]

theorem erase_bad {B : ℕ} (bad : D.H → Prop) [DecidablePred bad]
    {U : Matrix ((D.H × J) × Fin m) ((D.H × J) × Fin m) ℂ} (h : onGood D V ρ B bad U) :
    ∃ M : Matrix (D.State m J) (D.State m J) ℂ, D.Localizes V ρ B M ∧
      LowRank (Fintype.card {s : D.State m J // bad s.1.1}) (reblock D U - M) := by
  let M : Matrix (D.State m J) (D.State m J) ℂ :=
    Matrix.of fun i j => if bad j.1.1 then 0 else reblock D U i j
  refine ⟨M,?_,?_⟩
  · intro h' b' k b
    by_cases hb : bad k
    · exact ⟨0,by simp,by simp [M,hb]⟩
    · obtain ⟨z,hz,he⟩ := h h' b' k b hb
      refine ⟨z,hz,fun i j => ?_⟩
      simpa only [M,Matrix.of_apply,ite_eq_right hb,reblock,submatrix_apply,swapIn] using he i j
  · apply LowRank.of_cols (fun j : D.State m J => bad j.1.1)
    intro i j hj
    simp [M,hj]

omit [DecidableEq J] in
theorem bad_count (bad : D.H → Prop) [DecidablePred bad] :
    Fintype.card {s : D.State m J // bad s.1.1} =
      Fintype.card {h : D.H // bad h} * m * Fintype.card J := by
  let e : {s : D.State m J // bad s.1.1} ≃ ({h : D.H // bad h} × Fin m) × J :=
    { toFun := fun s => ((⟨s.val.1.1,s.property⟩,s.val.1.2),s.val.2)
      invFun := fun y => ⟨((y.1.1.val,y.1.2),y.2),y.1.1.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr e,Fintype.card_prod,Fintype.card_prod,Fintype.card_fin]

end OAI.NumberTheory.Transcendence.Finite25

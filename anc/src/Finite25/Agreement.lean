module
public import Finite25.JetSplit

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Finite25.Fourier
open Drive Curves Curves.Kernel Curves.Continuation MatrixApprox Matrix Finite25.One
open scoped Kronecker
set_option maxHeartbeats 2300000
set_option synthInstance.maxSize 2048
variable {n : ℕ} [NeZero n]

variable {J : Type} [Fintype J] [DecidableEq J]
  (ρ : AGL Unit ℂ →* Matrix J J ℂ) {d : ℕ} (rep : SmallRep d ρ)
  {G : LogData} {m t : ℕ} (C : G.ChainData t)

omit [Fintype J] [DecidableEq J] in
lemma mix_at (T : ZMod n → Matrix (J × Fin m) (J × Fin (len m t)) ℂ)
    (x y : Tile.Sheet n) (i j : J) (u : Fin m) (v : Fin (len m t)) (f : ZMod n → qbar)
    (hf : ∀ r, qbar.val (f r) = T r (i,u) (j,v) / n) :
    qbar.val (scalar f x y) = mix T ((x,i),u) ((y,j),v) := by
  simp only [mix, Matrix.sum_apply,liftM,proj,of_apply,kroneckerMap_apply,
    Matrix.one_apply,scalar]
  split
  · rw [map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_mul,hf,one_mul]
    change (↑(tateChar n (r*(y.2-x.2))) : ℂ) * _ = _
    rw [coe_tateChar]
    ring
  · simp

theorem cut_agrees (h : Based G C) (a : Unit → ℤ) (u v : Fin m)
    (i j : J) (x y : Tile.Sheet n) (f : ZMod n → qbar) (hle : m ≤ len m t)
    (hf : ∀ r, qbar.val (f r) = product ρ C a m r (i,u) (j,Fin.castLE hle v) / n) :
    qbar.val (scalar f x y) =
    cut 0 ((G.system ρ rep n a).full m t C.z) ((x,i),u) ((y,j),v) := by
  rw [cut_zero hle,diagonalize ρ rep C h a m]
  exact mix_at (product ρ C a m) x y i j u (Fin.castLE hle v) f hf

end OAI.NumberTheory.Transcendence.Finite25.Fourier

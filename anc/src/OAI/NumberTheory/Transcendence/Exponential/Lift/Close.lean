-- Adapted from openai/math for Spectrum and ELEGANCE, December 2026.
-- See NOTICE.md and origin/sources.tsv for the base revision and changes.
-- Modified by ELEGANCE J29, 2026-12-27. Reduced log scale and recalibrated bounds.
module
-- ELEGANCE J19. Modified quantitative bounds, 2026-12-26.

public import OAI.NumberTheory.Transcendence.Exponential.Instructions.Defs
public import OAI.NumberTheory.Transcendence.Exponential.Lift.Spec
public import OAI.NumberTheory.Transcendence.Exponential.Lift.Issue
import OAI.NumberTheory.Transcendence.Exponential.Lift.Budget
import OAI.NumberTheory.Transcendence.Arith.Scl

/-!
# Closing the lift estimates

We prove `NoLift` from `NoColumn`, by finishing the estimates for
column instruction gates. The board parameters were chosen with
this in mind; in particular:

* many more rows than columns; very many columns too. Auxiliary
  overheads are row-proportional with a low cost (insensitive
  to the column count); they hold all the X/Y variables and
  the lower monomials.
* the carrier, cells, etc. have polynomially many variables.
  The degree for power registers is much higher, allowing
  interpolation on the large central boxes, yet a low-complexity
  representation for the purposes of the drive (which needs
  only log-degree small).
* rank budget strikes a balance: we can afford action in a tile
  at polynomial drive-localization scale, with tile coordinates and
  the resulting offsets absorbed in the
  gap between argument range U and modulus n.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Exponential.Lift
namespace Config
open Probe Drive PolyAction MatrixApprox Layout Instructions
open Matrix Filter Fintype Real
open scoped Kronecker

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 2800000
set_option maxRecDepth 9000

variable (P : Config)

/-! ### Dimensions -/

lemma pop : 0 < P.B.n := NeZero.pos _

lemma cardW : card P.B.W ≤ P.B.b := by
  simpa using P.valid.card_W

lemma cardI (i) : card (P.B.I i) ≤ P.B.b := by
  simpa using P.valid.card_I i

lemma cardV : card P.V ≤ P.B.b := by
  simpa using P.s.card_Mon

lemma cardInputs : card P.s.ι ≤ P.B.b := by
  simpa using P.s.card_ι

lemma cardCol : card P.B.Col = P.B.b ^ 500 := (card_fin _).trans P.valid.c_eq

lemma cardAxis : card P.L.Axis ≤ P.B.b ^ 502 := by
  rw [card_prod]
  change card P.B.Col * card P.V ≤ _
  scl only [P.cardCol, P.cardV, P.large]

lemma cardCell : card P.L.Cell ≤ P.B.b ^ 10502 := by
  rw [card_prod, card_fin P.B.r]
  change card P.B.Col * _ ≤ _
  scl only [P.cardCol, P.valid.r_eq, P.large]

lemma cardKey : card P.Key ≤ P.B.b ^ 5 := by
  rw [card_sigma]
  have hslot : P.B.L ≤ P.B.b := P.valid.L_eq.trans_le P.valid.b_low
  have hs : P.B.s ≤ P.B.b := (Nat.le_self_pow (by decide) _).trans P.valid.b_low
  have hib := P.valid.ib_le.trans hs
  calc
    _ ≤ ∑ _i : P.B.Island, P.B.b * P.B.b := Finset.sum_le_sum fun i _ => by
      rw [card_prod, card_fin]
      exact Nat.mul_le_mul hslot (P.cardI i)
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, card_option, card_fin, smul_eq_mul]
      scl only [P.large, hib]

lemma cardLens : card P.L.Lens ≤ P.B.b ^ 10010 := by
  rw [card_prod, card_prod, card_fin]
  scl only [P.large, P.valid.r_eq, P.cardKey, P.cardV]

lemma powerPage : P.degree = P.pages * P.B.b ^ 110000 := P.degree_eq

lemma pages_pos : 0 < P.pages := NeZero.pos _

lemma degree_pos : 0 < P.degree := by
  rw [P.powerPage]; exact Nat.mul_pos P.pages_pos (pow_pos (NeZero.pos _) _)

lemma pages_log : log P.pages ≤ (P.B.b : ℝ) ^ 103 := by
  scl unfold [pages] only [P.cardW, P.valid.n_high, P.pop, P.large]

lemma degree_log : log (P.degree + 1) ≤ (P.B.b : ℝ) ^ 104 := by
  scl only [P.powerPage, P.pages_pos, P.pages_log, P.large]

lemma lower_log : logCard P.L.book.Lower ≤ (P.B.b : ℝ) ^ 610 := by
  rw [logCard_eq_log_fintype_card]
  change log (card (Mon P.L.Axis P.degree)) ≤ _
  scl only [P.cardAxis, P.degree_log, P.large, Mon.card_le P.L.Axis P.degree]

lemma xy_log : logCard P.L.XY ≤ (P.B.b : ℝ) ^ 10120 := by
  rw [logCard_eq_log_fintype_card, card_XY, Nat.cast_pow, log_pow]
  change ((card P.L.Lens * card P.V + card P.V * card P.B.Col : ℕ) : ℝ) * log P.B.n ≤ _
  scl only [P.cardLens, P.cardV, P.cardCol, P.valid.n_high, P.large]

lemma aux_log : logCard P.Aux ≤ P.B.r * (P.B.b : ℝ)^200 := by
  rw [logCard_prod]
  scl only [P.lower_log, P.xy_log, P.valid.r_eq, P.large]

lemma leaf_log : logCard P.L.Leaf ≤ (P.B.b : ℝ) ^ 10610 := by
  rw [logCard_prod, logCard_fun, logCard_fin, Nat.card_eq_fintype_card]
  change _ + (card P.L.Cell : ℝ) * log P.pages ≤ _
  scl only [P.lower_log, P.cardCell, P.pages_log, P.large]

lemma ports_log : 8 * logCard P.H ≤ (P.B.b : ℝ)^2000 := by
  rw [logCard_eq_log_fintype_card]
  change 8 * log (card P.deck.H) ≤ _
  scl only [P.works.card, P.pop, P.valid.n_high, P.Aeq, P.large]

/-! ### Cost of drive representation -/

lemma rep_lower : (P.B.b : ℝ) ^ 105 ≤ log P.repCost := by
  scl unfold [repCost] only [P.large, P.pop, P.valid.n_low]

lemma rep_upper : log P.repCost ≤ (P.B.b : ℝ) ^ 212 := by
  scl unfold [repCost] only [P.large, P.pop, P.valid.n_high]

lemma rep_nat : 2 ≤ P.repCost := by
  scl only [P.rep_lower, P.large]

lemma drive_bill (m : ℕ) :
    P.cost * m * log ((P.B.n : ℝ) * P.repCost * P.A) ≤ P.allowance m / 16 := by
  scl unfold [allowance, price] only [P.pop, P.valid.n_high, P.rep_upper, P.rep_nat,
    P.Aeq, P.cost_le, P.large]

def variablesMat := (1 : Matrix P.B.Col P.B.Col _) ⊗ₖ AGL.symPoly P.s.ι P.s.d

open scoped MvPolynomialNorm

lemma variablesMat_degree (i j) : (P.variablesMat i j).totalDegree ≤ P.s.d := by
  simp [variablesMat, one_apply]
  split_ifs <;> simp [AGL.totalDegree_symPoly_le]

lemma variablesMat_norm (i j) : ‖P.variablesMat i j‖ ≤ exp ((P.B.b : ℝ)^3) := by
  simp [variablesMat, one_apply]
  split
  · refine (AGL.norm_symPoly_le _ _).trans ?_
    scl only [P.cardInputs, P.s.d_le, P.large]
  · rw [norm_zero]; exact exp_nonneg _

lemma complexity : SmallRep P.repCost P.rep := by
  constructor
  · rw [← Nat.card_eq_fintype_card, ← logCard_le_iff_le_exp]
    scl only [P.rep_lower, P.leaf_log, P.large]
  intro i j
  refine ⟨P.L.book.H P.variablesMat i j, ?_, ?_, fun g => ?_⟩
  · refine (P.L.book.totalDegree_H_le P.variablesMat_degree i j).trans ?_
    change P.degree * _ ≤ _
    scl only [P.degree_log, P.rep_lower, P.large, P.s.d_le]
  · rw [← MvPolynomial.norm_eq_sum]
    refine (P.L.book.norm_H_le (one_le_exp (by positivity)) P.variablesMat_norm i j).trans ?_
    rw [card_sum]
    change (((card P.L.Axis + card P.L.Cell : ℕ) + 1 : ℝ) * _) ^ P.degree ≤ _
    calc
      _ ≤ exp ((P.B.b : ℝ)^4) ^ P.degree := by
        apply pow_le_pow_left₀ (by positivity)
        scl only [P.large, P.cardAxis, P.cardCell]
      _ ≤ _ := by scl only [P.degree_pos, P.degree_log, P.rep_nat, P.rep_lower, P.large]
  · change (P.L.book.H P.variablesMat).map (MvPolynomial.aeval g.coord).toRingHom i j = _
    rw [Book.map_H, variablesMat, map_kronecker]
    simp [rep, AGL.map_symPoly]

/-! ### Tile, window and carry estimates -/

local notation "bb" => (P.B.b : ℝ)

lemma bone : 1 ≤ bb := (one_le_exp (by norm_num)).trans P.large
lemma bpos : 0 < bb := zero_lt_one.trans_le P.bone

lemma ecard {n : ℕ} (h : n ≤ P.B.b) : (n:ℝ) ≤ exp bb :=
  (Nat.cast_le.mpr h).trans ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))

lemma tile_small (h : P.H) (i j) :
    ‖(P.tile h).val i j‖ ≤ exp (bb*9100000000) ∧
      ‖(P.tile h)⁻¹.val i j‖ ≤ exp (bb*9100000000) := by
  have ht (k) :
      ‖(P.deck.tile P.A h).coord k‖ ≤ exp ((9000000000:ℝ)) := by
    rw [Int.norm_eq_abs, ← Int.cast_abs,← Nat.cast_natAbs]
    refine (Nat.cast_le (α:=ℝ) |>.mpr (P.tileLog h k)).trans ?_
    rw [P.Aeq,Nat.cast_pow,Nat.cast_pow,← log_le_iff_le_exp (pow_pos (pow_pos P.bpos _) _),log_pow,log_pow]
    push_cast
    linarith only [P.capLog]
  have ho : 1 ≤ exp ((9000000000:ℝ)) := one_le_exp (by positivity)
  have hx : log ((card P.s.ι:ℝ)+1) ≤ 3002 := by
    have hl : (card P.s.ι:ℝ)+1 ≤ 2*bb := by
      linarith only [P.bone,(Nat.cast_le (α:=ℝ)).mpr P.cardInputs]
    refine (Real.log_le_log (by positivity) hl).trans ?_
    rw [log_mul (by norm_num) P.bpos.ne']
    linarith only [P.capLog,Real.log_le_self (by norm_num : (0:ℝ) ≤ 2)]
  have up :
      ((card P.s.ι + 1) * exp ((9000000000:ℝ))) ^ P.s.d ≤ exp (bb*9100000000) := by
    rw [← log_le_iff_le_exp (by positivity),log_pow,log_mul (by positivity) (by positivity),log_exp]
    exact (mul_le_mul_of_nonneg_left (by linarith only [hx] : log ((card P.s.ι:ℝ)+1) + 9000000000 ≤ 9100000000) (Nat.cast_nonneg P.s.d)).trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr P.s.d_le) (by norm_num))
  rw [tile, ← map_inv]
  exact ⟨(AGL.norm_sym_le ho ht i j).trans up, (AGL.norm_sym_inv_le ho ht i j).trans up⟩

lemma window_bounds :
    exp (bb*9200000000) ≤ P.window ∧ (P.window : ℝ) ≤ exp (bb*(9200000000+1)) := by
  rw [window,Nat.cast_min]
  constructor
  · refine le_min ?_ (Nat.le_ceil _)
    rw [← le_log_iff_exp_le (Nat.cast_pos.mpr P.pop)]
    linarith only [P.bpos,P.valid.n_low]
  · refine (min_le_right _ _).trans ((Nat.ceil_lt_add_one (by positivity : 0 ≤ exp (bb*9200000000))).le.trans ?_)
    rw [mul_add,mul_one,exp_add]
    have hh := mul_le_mul_of_nonneg_left (add_one_le_exp bb) (exp_pos (bb*9200000000)).le
    have h1 := one_le_exp (by positivity : 0 ≤ bb*9200000000)
    linarith only [hh,one_le_mul_of_one_le_of_one_le h1 P.bone]

lemma gap_tame {z : ℤ} (hz : ‖z‖ ≤ P.B.U * exp (bb*18600000000)) :
    3 * |(z : ℝ)| ≤ P.dust * P.B.n := by
  rw [← Int.norm_eq_abs,dust,←div_eq_inv_mul,le_div_iff₀ (pow_pos P.bpos _)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hz (by norm_num : (0:ℝ)≤3)) (by positivity : 0 ≤ bb^80000)).trans ?_
  have hu : 0 < (P.B.U:ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hp := P.bpos
  rw [← Real.log_le_log_iff (by positivity) (Nat.cast_pos.mpr P.pop),
      log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
      log_mul hu.ne' (by positivity),log_exp,log_pow]
  push_cast
  linarith only [P.bone,P.valid.U_gap,Real.log_le_self hp.le,Real.log_le_self (by norm_num : (0:ℝ) ≤ 3)]

lemma dot_step {I : Type} [Fintype I] {u v : I → ℤ} {a b : ℝ}
    (ha : ∀ i, ‖u i‖ ≤ a) (hb : ∀ i, ‖v i‖ ≤ b) :
    ‖u ⬝ᵥ v‖ ≤ card I * (a * b) := by
  suffices ∀ i, ‖u i * v i‖ ≤ a * b from
    (norm_sum_le_of_le _ (fun i _ => this i)).trans (by simp)
  exact fun i => (norm_mul_le ..).trans
    (mul_le_mul (ha i) (hb i) (norm_nonneg _) ((norm_nonneg _).trans (ha i)))

section
variable (d : P.Addr) (a : d.Arg) (b : Bool)

lemma coeff_small (r j) : ‖P.coeff d a b r j‖ ≤ P.B.U := by
  rw [Int.norm_eq_abs]
  simpa using Nat.cast_le (α := ℝ) |>.mpr (P.coeff_lt d a b r j).le

lemma dirX_small (i j) :
    ‖P.dirX d a b i j‖ ≤ card (P.B.I d.i) * ((P.B.U : ℝ) * 1) := by
  simp only [dirX, x, of_apply, select, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  apply dot_step (P.coeff_small d a b _)
  intro k; simp [atKey]; split <;> simp

lemma x_carry (h : P.H) (i j) :
    3 * |(P.baseChart.xStep (P.dirX d a b) h i j : ℝ)| ≤ P.dust * P.B.n := by
  apply P.gap_tame
  refine (dot_step (I := P.V) (P.dirX_small d a b i)
    (fun k => (P.tile_small h k j).1)).trans ?_
  refine (mul_le_mul (P.ecard P.cardV) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (P.ecard (P.cardI d.i)) (by positivity : 0 ≤ (P.B.U:ℝ)*1))
    (by positivity : 0 ≤ exp (bb*9100000000))) (by positivity) (by positivity)).trans ?_
  rw [mul_one, mul_comm (exp bb) (P.B.U:ℝ),mul_assoc (P.B.U:ℝ),mul_left_comm (exp bb) (P.B.U:ℝ),
    ←exp_add,←exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [P.bpos])) (by positivity)

lemma dirY_small (i j) : ‖P.dirY d b i j‖ ≤ 1 := by
  have he : ‖P.e i‖ ≤ 1 := by
    simpa [e] using norm_evalVec_le (a := (0 : P.s.ι → ℤ)) le_rfl (by simp) i
  cases b <;> simp [dirY, insertY] <;> split <;> simp [he]

lemma y_carry (h : P.H) (i j) :
    3 * |(P.baseChart.yStep (P.dirY d b) h i j : ℝ)| ≤ P.dust * P.window := by
  rw [← Int.norm_eq_abs]
  refine (mul_le_mul_of_nonneg_left (dot_step (I := P.V) (fun k => (P.tile_small h i k).2)
    (fun k => P.dirY_small d b k j)) (by norm_num : (0 : ℝ) ≤ 3)).trans ?_
  have hp := P.bpos
  rw [mul_one,dust,←div_eq_inv_mul,le_div_iff₀ (pow_pos hp _)]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr P.cardV) (exp_pos _).le) (by norm_num : (0:ℝ) ≤ 3))
    (by positivity : 0 ≤ bb^80000)).trans (le_trans ?_ P.window_bounds.1)
  rw [←log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul hp.ne' (by positivity),log_exp,log_pow]
  push_cast
  linarith only [P.bone,Real.log_le_self hp.le,Real.log_le_self (by norm_num : (0:ℝ)≤3)]

lemma localY_small (h xy i j) : ‖P.localY h xy i j‖ ≤ exp (bb*18400000000) := by
  have hl (k) : ‖P.baseChart.lo (xy,h) k j‖ ≤ P.window := by
    rw [Int.norm_eq_abs]
    simpa using! Nat.cast_le (α := ℝ) |>.mpr (P.baseChart.lo_lt (xy,h) k j).le
  refine (dot_step (I := P.V) (fun k => (P.tile_small h i k).1) hl).trans ?_
  refine (mul_le_mul (P.ecard P.cardV) (mul_le_mul_of_nonneg_left P.window_bounds.2 (exp_pos _).le)
    (by positivity) (by positivity)).trans ?_
  rw [←exp_add,←exp_add,exp_le_exp]
  linarith only [P.bpos]

lemma aim_small (i j) : ‖P.aim d i j‖ ≤ exp (bb*18400000000) := by
  have hx (i) : ‖P.s.x i‖ ≤ P.B.b := by
    simpa [Int.norm_eq_abs] using Nat.cast_le (α := ℝ) |>.mpr (P.s.x_le i)
  rw [aim, insertY, of_apply]
  split
  · refine (norm_evalVec_le (by exact_mod_cast NeZero.pos P.B.b) hx i).trans ?_
    change (P.B.b : ℝ) ^ P.s.d ≤ _
    rw [←log_le_iff_le_exp (pow_pos P.bpos _),log_pow]
    exact (mul_le_mul_of_nonneg_left (P.capLog.trans (by norm_num : (3000:ℝ) ≤ 18400000000)) (Nat.cast_nonneg _)).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr P.s.d_le) (by norm_num))
  · rw [norm_zero]; exact exp_nonneg _

lemma hits (y : P.L.YDir ℤ) (hy : ∀ i j, ‖y i j‖ ≤ exp (bb*18400000000)) :
    P.Hits d.i d.k (P.coeff d a b) y := by
  intro r j w
  have hT (i) : ‖P.B.T d.i d.k w i‖ ≤ exp P.B.b := by
    rw [Int.norm_eq_abs]; exact P.valid.T_le ..
  have hM (i i' k) : ‖P.s.M d.i i i' k‖ ≤ exp P.B.b := by
    rw [Int.norm_eq_abs]; exact P.s.M_le ..
  have ha (i) :
      ‖P.arg d.i (P.coeff d a b r) (y.col j) i‖ ≤ P.B.U * exp (bb*18500000000) := by
    simp only [arg, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    refine (dot_step (P.coeff_small d a b r) (fun k =>
      dot_step (I := P.V) (hM k i) (fun u => hy u j))).trans ?_
    refine (mul_le_mul (P.ecard (P.cardI d.i)) (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (P.ecard P.cardV) (by positivity : 0 ≤ exp bb * exp (bb*18400000000))) (Nat.cast_nonneg P.B.U))
        (by positivity) (by positivity)).trans ?_
    rw [mul_left_comm (exp bb) (P.B.U:ℝ),←exp_add,←exp_add,←exp_add]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [P.bpos])) (by positivity)
  apply P.gap_tame
  refine (dot_step hT ha).trans ?_
  refine (mul_le_mul (P.ecard (P.cardI d.i)) le_rfl (by positivity) (by positivity)).trans ?_
  rw [mul_left_comm (exp bb) (P.B.U:ℝ),mul_left_comm (exp bb) (P.B.U:ℝ),←exp_add,←exp_add]
  exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith only [P.bpos])) (by positivity)

end

lemma waste_small : P.L.book.waste ≤ P.dust := by
  have h : card P.L.Cell * P.pages ≤ P.degree := by
    scl only [P.powerPage, P.cardCell, P.large]
  refine (P.L.book.waste_le P.degree_pos h).trans ?_
  change (card P.L.Cell * (P.pages : ℝ) * card P.L.Axis) / P.degree ≤ _
  scl unfold [dust] only [P.powerPage, P.pages_pos, P.cardCell, P.cardAxis, P.large]

lemma fee_small : P.fee ≤ P.rate / 2 := by
  scl unfold [dust, rate, fee] only [P.waste_small, P.cardCell, P.cardW, P.Aeq, P.large]

lemma tight_proven : P.Tight where
  hits d a := P.hits d a false _ (P.aim_small d)
  kick d a b h xy := P.hits d a b _ (P.localY_small h xy)
  x := P.x_carry
  y := P.y_carry
  xFee := by
    rw [card_prod]
    scl unfold [rate, dust] only [P.cardV, P.cardLens, P.fee_small, P.Aeq, P.large]
  yFee := by scl unfold [rate, dust] only [P.cardAxis, P.Aeq, P.large]
  fee := P.fee_small.trans (half_le_self P.rate_pos.le)

/-! ### Jet length -/

lemma token_big (z : ℂ) : ∀ᶠ m in atTop, ‖z‖ ≤ exp (token m) :=
  (tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.atTop_div_const (by norm_num))).eventually
    (eventually_ge_atTop _)

lemma grad_small :
    ∀ᶠ m in atTop, ∀ d, (P.grad d m).Small (token m) := by
  apply eventually_all.mpr
  intro d
  let f i := P.signal d ^ P.L.book.weight i
  filter_upwards [eventually_all.mpr fun i => token_big (f i),
    eventually_all.mpr fun i => token_big (f i)⁻¹] with m h h'
  exact ⟨MatSmall.diagonal (fun _ => h _), MatSmall.diagonal (fun _ => h' _)⟩

lemma y_small :
    ∀ᶠ m in atTop, ∀ d b,
      MatSmall (token m) (P.L.rawY (P.incrY m d b) (castZ[ℂ] (P.dirY d b))) := by
  rw [eventually_all]; intro d
  rw [eventually_all]; intro b
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j =>
    token_big (P.L.yBlock (castZ[ℂ] (P.dirY d b)) i j)] with m h
  exact MatSmall.route (fun _ => h) _

lemma std_small :
    ∀ᶠ m in atTop, ∀ b, MatSmall (token m) (P.std m b) := by
  rw [eventually_all]; intro b
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j =>
    token_big (P.rep (P.s.V.dR (AGL.shift (P.pulse b).1)) i j)] with m h
  rintro ⟨⟨_,_⟩,_⟩ ⟨⟨_,_⟩,_⟩
  simp only [std, Deck.ideal, of_apply]
  split
  · apply h
  · rw [norm_zero]; exact exp_nonneg _

def staticCost := logCard P.L.Reg + logCard P.L.XY + logCard P.H

lemma state_log (m : ℕ) [NeZero m] :
    logCard (P.State m) = P.staticCost + log m := by
  rw [logCard_prod, logCard_prod P.L.XY, logCard_prod P.H, logCard_fin, staticCost]
  ring

lemma timed : ∀ᶠ m in atTop, P.Timed m := by
  generic_point m =>
    have hg := event_here m P.grad_small
    have hs := event_here m P.std_small
    have hy := event_here m P.y_small
    have hm : 0 < m := event_here m (eventually_gt_atTop 0)
    have : NeZero m := ⟨hm.ne'⟩
    refine ⟨P.tight_proven, P.aux_log, P.ports_log, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hg, hs, hy⟩
    · scl -generic unfold [rate] only [P.large, P.Aeq]
    · scl only
    · rw [← logCard_eq_log_fintype_card, P.state_log]
      scl unfold [token] only
    · rw [P.state_log]
      scl unfold [price] only [P.large]
    · scl -generic unfold [allowance, price] only [P.large]
    · scl unfold [price] only [P.large]
    · scl -generic unfold [price] only [P.large, P.Aeq]

lemma issues : P.CanIssue :=
  ⟨P.timed, P.drive_bill, P.rep_nat, P.complexity⟩

end Config

open Probe Instructions Filter MatrixApprox Arith


/-- Proposed finite reduction only. Requires the four listed inputs. -/
public theorem finiteStop (stop : NoColumn) (P : Config) (hs : 10^10 ≤ P.B.s) :
    ∀ᶠ m : ℕ in atTop, ∀ (u : P.T → qbar) (E : P.B.W → ℂ),
      P.Tuned m u E → Nonempty (P.Instrument m) →
      (∀ d b, MatHeight (Config.token m) (fun a => P.mechX m u d a b)) →
      (∀ d b, SmallHeight (Config.token m) (P.mechY m d b)) → False := by
  have hp : Tendsto P.price atTop atTop := by
    change Tendsto (fun m : ℕ => (P.B.b : ℝ)^48000 * (m : ℝ)) atTop atTop
    exact tendsto_natCast_atTop_atTop.const_mul_atTop
      (by have := NeZero.pos P.B.b; positivity)
  filter_upwards [P.timed, eventually_gt_atTop 0,
    hp.eventually (stop P.B.s hs P.B rfl P.valid P.s.β P.wtMax)] with m ht hz hno
  intro u E U hg hx hy
  have : NeZero m := ⟨hz.ne'⟩
  obtain ⟨g⟩ := hg
  obtain ⟨C, hv⟩ := Config.finiteIssue P.issues u E ht U g hx hy
  exact hno C hv
end OAI.NumberTheory.Transcendence.Exponential.Lift

-- Modified by ELEGANCE J29, 2026-12-27. Reduced log scale and recalibrated bounds.
-- ELEGANCE J28, 26 December 2026. Revised geometry, precision and quantitative parameters.
-- ELEGANCE J22. 2026-12-26. Tightened Braid width, rank, mesh and board scale.
-- ELEGANCE J21. Modified quantitative scales and constants, 2026-12-26.
module
-- ELEGANCE J20. Revised prime batches and quantitative bounds, 2026-12-26.
-- ELEGANCE J19. Modified quantitative bounds, 2026-12-26.
-- J3. Independent board scale, prime scale and local admission constant.
-- ELEGANCE 2026-12-25. Adaptation for a two-scale proof. See NOTICE.md.
public import OAI.NumberTheory.Transcendence.Exponential.Probe.Numeric
@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Exponential.Probe
open Filter
open Real (exp log)
namespace Board
def tauPrime : ℝ := 2^35

structure Narrow (C s e : ℕ) : Prop where
  abs : (10610 : ℝ) ≤ s
  coeff : 2*C ≤ s
  margin : (width e : ℝ) * 4 * 6 * tauPrime ≤ (s:ℝ)^2 * log 2
  room : ((s : ℝ)^C)^10610 ≤ exp tauPrime

structure LeanPlan (B : Board) (C e d d' : ℕ) : Prop extends Model B C e d d', Narrow C B.s e where
  row : B.r = 2 * B.b^10000
  col : B.c = B.b^500
  dvd : B.m ∣ B.n
  pay : log B.m ∈ Set.Icc ((B.b : ℝ)*(8*(B.s:ℝ)^30) * tauPrime) ((B.b : ℝ)*(8*(B.s:ℝ)^30) * (2 * tauPrime))
  rail : log B.U - log B.m ∈ Set.Icc ((B.b : ℝ) * tauPrime) ((B.b : ℝ) * (2 * tauPrime))
  last : log B.n - log B.U ∈ Set.Icc ((B.b : ℝ) * tauPrime) ((B.b : ℝ) * (2 * tauPrime))

abbrev LeanIndex (t u : ℕ) := (Fin (t*(8*u^30)) ⊕ Fin t) ⊕ Fin t

theorem card_index (t u : ℕ) :
    (Nat.card (LeanIndex t u) : ℝ) = (t : ℝ)*(8*(u:ℝ)^30) + t + t := by
  simp [LeanIndex, Nat.card_eq_fintype_card]

theorem card_index_le {t u : ℕ} (ht : 3 ≤ (t : ℝ)) (hu : (u:ℝ)^31 ≤ t) :
    (Nat.card (LeanIndex t u) : ℝ) ≤ (t : ℝ)^101 := by
  have ht1 : 1 ≤ (t : ℝ) := by linarith
  rw [card_index]
  have hv : 8*(u:ℝ)^30 ≤ 8*t := by
    have : (u:ℝ)^30 ≤ (t:ℝ) := by
      by_cases h : u=0
      · simp [h]
      exact (pow_le_pow_right₀ (by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr h)) (by decide : 30≤31)).trans hu
    exact mul_le_mul_of_nonneg_left this (by norm_num)
  have hh := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg t : (0:ℝ) ≤ t)
  refine le_trans ?_ (pow_le_pow_right₀ ht1 (by decide : 5 ≤ 101))
  have h4 : 27*(t:ℝ)^2 ≤ (t:ℝ)^5 := by
    have e : (3:ℝ)^3 ≤ (t:ℝ)^3 := pow_le_pow_left₀ (by norm_num) ht _
    linarith only [mul_le_mul_of_nonneg_right e (sq_nonneg (t:ℝ))]
  nlinarith only [h4,hh,ht1,mul_le_mul_of_nonneg_right ht1 (Nat.cast_nonneg t)]

namespace LeanPlan

variable {B : Board} {C e d d' : ℕ} (P : B.LeanPlan C e d d')
include P

local notation "s" => (B.s : ℝ)
local notation "b" => (B.b : ℝ)

theorem s1 : 1 ≤ s := by linarith only [P.abs]
theorem s0 : 0 < s := zero_lt_one.trans_le P.s1

theorem sbPow {k : ℕ} (hk : k ≤ 92) : s^k ≤ b :=
  (pow_le_pow_right₀ P.s1 hk).trans (by exact_mod_cast P.b_low)

theorem sb : s ≤ b := (pow_one s).symm.trans_le (P.sbPow (by decide))

theorem tb6 : 6 * tauPrime ≤ b := calc
  _ ≤ (10610:ℝ)^4 := by norm_num [tauPrime]
  _ ≤ s^4 := pow_le_pow_left₀ (by norm_num) P.abs _
  _ ≤ b := P.sbPow (by decide)
theorem b1 : 1 ≤ b := P.s1.trans P.sb
theorem b2 : 2 ≤ b := by linarith only [P.abs, P.sb]
theorem b0 : 0 < b := zero_lt_one.trans_le P.b1

theorem bmono {i j : ℕ} (h : i ≤ j) : b^i ≤ b^j := pow_le_pow_right₀ P.b1 h

theorem bExp : b^10610 ≤ exp tauPrime :=
  (pow_le_pow_left₀ P.b0.le (show b ≤ s^C by exact_mod_cast P.b_high) 10610).trans P.room

/-! ### Modulus sizes -/

theorem pay_low : b * tauPrime ≤ log B.m :=
  (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right P.b0.le (by linarith only [one_le_pow₀ (n:=30) P.s1] : 1≤8*s^30))
    (by norm_num [tauPrime])).trans P.pay.1

theorem pay1 : b^1 ≤ log B.m := by
  rw [pow_one]
  exact (le_mul_of_one_le_right P.b0.le (by norm_num [tauPrime] : 1 ≤ tauPrime)).trans P.pay_low

theorem pay_pos : 0 < log B.m := (pow_pos P.b0 _).trans_le P.pay1

theorem rail_low : b * tauPrime ≤ log B.U - log B.m := P.rail.1
theorem last_low : b * tauPrime ≤ log B.n - log B.U := P.last.1

theorem mu : log B.m < log B.U := sub_pos.mp ((mul_pos P.b0 (by norm_num [tauPrime])).trans_le P.rail_low)
theorem un : log B.U < log B.n := sub_pos.mp ((mul_pos P.b0 (by norm_num [tauPrime])).trans_le P.last_low)

theorem n_low : b * tauPrime ≤ log B.n := P.pay_low.trans (P.mu.trans P.un).le
theorem n_pos : 0 < log B.n := P.pay_pos.trans (P.mu.trans P.un)

theorem nExact : log B.n ≤ b * (8*s^30) * (2*tauPrime + 1) := by
  have hs : 4*tauPrime ≤ 8*s^30 := calc
    _ ≤ 8*(10610:ℝ)^30 := by norm_num [tauPrime]
    _ ≤ _ := by gcongr;exact P.abs
  linarith only [P.pay.2,P.rail.2,P.last.2,mul_le_mul_of_nonneg_left hs P.b0.le]

theorem nHigh : log B.n ≤ b^101 := calc
  _ ≤ b * (8*s^30) * (2*tauPrime+1) := P.nExact
  _ ≤ b * b * b := by
    have ha : 8*s^30 ≤ b := by
      refine le_trans ?_ (P.sbPow (by decide : 31 ≤ 92))
      rw [pow_succ' s 30]
      exact mul_le_mul_of_nonneg_right (by linarith only [P.abs]) (by positivity)
    have ht : 2*tauPrime+1 ≤ b := by linarith only [P.tb6,show 1≤tauPrime by norm_num [tauPrime]]
    exact mul_le_mul (mul_le_mul_of_nonneg_left ha P.b0.le) ht (by norm_num [tauPrime]) (by positivity)
  _ = b^3 := by ring
  _ ≤ _ := P.bmono (by decide)

theorem gap : log B.n - log B.m ≤ b^60 := calc
  _ ≤ b * (4 * tauPrime) := by linarith only [P.rail.2, P.last.2]
  _ ≤ b^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (by linarith [P.tb6,show 0 < tauPrime by norm_num [tauPrime]]) P.b0.le
  _ ≤ _ := P.bmono (by decide)

theorem double : log B.n ≤ 2 * log B.m := by
  have hs : 4 ≤ 8*s^30 := by linarith only [one_le_pow₀ (n:=30) P.s1]
  linarith only [P.rail.2, P.last.2, P.pay.1, mul_le_mul_of_nonneg_left hs
    (by unfold tauPrime; positivity : 0 ≤ b*tauPrime)]

/-- Close fit: per enlarged dimension of multiplicity d'. -/
theorem scalar :
    d' * log B.n ≤ d * log B.m * (1 + (s^30)⁻¹) := by
  have hd : (d : ℝ) ≤ d' := by exact_mod_cast P.d_le
  have hd1 : ((d' : ℝ)-d) * s^31 ≤ d := by
    rw [← Nat.cast_sub P.d_le]; exact_mod_cast P.d_gap
  have hs : s^30 * 4 ≤ s^31 := calc
    _ ≤ s^31 := by rw [pow_succ s 30]; gcongr; linarith only [P.abs]
    _ ≤ _ := pow_le_pow_right₀ P.s1 (by decide)
  have a : ((d' : ℝ)-d) * (s^30*4) * log B.n ≤ d * (2 * log B.m) :=
    mul_le_mul ((mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hd)).trans hd1)
      P.double P.n_pos.le (by positivity)
  have g : (log B.n - log B.m) * s^30 * 2 ≤ log B.m := calc
    _ ≤ b*(4*tauPrime) * s^30 * 2 := by
      have hg : log B.n - log B.m ≤ b*(4*tauPrime) := by linarith only [P.rail.2,P.last.2]
      gcongr
    _ = b*s^30*8*tauPrime := by ring
    _ = b*(8*s^30)*tauPrime := by ring
    _ ≤ _ := P.pay.1
  rw [mul_add, mul_one, ← div_eq_mul_inv, ← sub_le_iff_le_add']
  apply (le_div_iff₀ (pow_pos P.s0 _)).mpr
  linarith only [a, mul_le_mul_of_nonneg_left g (Nat.cast_nonneg d)]

/-! ### Counting payload -/

local notation "cells" => (Nat.card B.Cell : ℝ)

theorem width_room : (e+1) * d' ≤ Nat.card B.W := by
  rw [P.card_W]
  have he : 1 ≤ e^2 := one_le_pow₀ P.e_pos
  exact Nat.mul_le_mul_right _ (by omega)

theorem d_room : d ≤ B.b := calc
  _ ≤ (e+1) * d' := P.d_le.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos e))
  _ ≤ _ := P.width_room.trans P.width

theorem I_room (i : B.Island) : Nat.card (B.I i) ≤ B.b := by
  apply le_trans _ (P.width_room.trans P.width)
  cases i with
  | none => rw [P.card_A]; exact Nat.mul_le_mul_left _ P.d_le
  | some i => rw [P.card_B]; exact Nat.mul_le_mul (Nat.le_succ _) P.d_le

omit P in
theorem cells_eq : cells = B.r * (B.c : ℝ) := by
  rw [Nat.card_prod, Nat.card_fin, Nat.card_fin, Nat.cast_mul]

omit P in
theorem cells_ge : 1 ≤ cells :=
  Nat.one_le_cast.mpr Nat.card_pos

theorem cells_le : cells ≤ b^10501 := by
  rw [cells_eq, P.row, P.col]
  push_cast
  rw [mul_assoc, ← pow_add, pow_succ' b 10500]
  exact mul_le_mul_of_nonneg_right P.b2 (pow_nonneg P.b0.le _)

theorem card_args :
    (Nat.card B.Ia : ℝ) + Nat.card B.Ib =
      cells * (width e * (d : ℝ)) := by
  rw [Nat.card_prod, Nat.card_sigma]
  simp_rw [Nat.card_prod, P.card_A, P.card_B]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, P.ib_eq, width]
  push_cast
  ring

omit P in
theorem args_ge :
    cells ≤ (Nat.card B.Ia : ℝ) + Nat.card B.Ib := by
  apply le_trans _ (le_add_of_nonneg_right (Nat.cast_nonneg _))
  conv_rhs => rw [Nat.card_prod, Nat.cast_mul]
  exact le_mul_of_one_le_right (Nat.cast_nonneg _) (Nat.one_le_cast.mpr Nat.card_pos)

theorem args_le :
    (Nat.card B.Ia : ℝ) + Nat.card B.Ib ≤ b^10503 := by
  have hw : width e * d ≤ B.b + B.b := by
    unfold width
    rw [add_mul, one_mul]
    refine Nat.add_le_add ?_ P.d_room
    apply le_trans _ P.width
    rw [P.card_W]
    exact Nat.mul_le_mul_left _ P.d_le
  have hw' : width e * (d : ℝ) ≤ b + b := by exact_mod_cast hw
  have hh : b + b ≤ b^2 := by rw [← two_mul, sq]; exact mul_le_mul_of_nonneg_right P.b2 P.b0.le
  rw [P.card_args, show 10503 = 10501 + 2 from rfl, pow_add]
  exact mul_le_mul P.cells_le (hw'.trans hh) (by positivity) (pow_nonneg P.b0.le _)

omit P in
theorem pay_eq :
    B.N = ((Nat.card B.Ia : ℝ) + Nat.card B.Ib) * log B.m := by
  rw [N, payloadA, payloadB, logCard_fun, logCard_fun, logCard_fin, add_mul]

theorem total_ge : cells * b^1 ≤ B.N := by
  rw [pay_eq]
  exact mul_le_mul args_ge P.pay1 (pow_nonneg P.b0.le _) (by positivity)

theorem total_pos : 0 < B.N :=
  (mul_pos (Nat.cast_pos.mpr Nat.card_pos) (pow_pos P.b0 _)).trans_le P.total_ge

theorem total_s : s^92 ≤ B.N :=
  (P.sbPow le_rfl).trans (calc
    _ ≤ b^1 := le_self_pow₀ P.b1 (by decide)
    _ ≤ _ := (le_mul_of_one_le_left (pow_nonneg P.b0.le _) cells_ge).trans P.total_ge)

theorem total_le : B.N ≤ b^10610 := calc
  _ ≤ b^10503 * b^101 := by
    rw [pay_eq]
    exact mul_le_mul P.args_le ((P.mu.trans P.un).le.trans P.nHigh) P.pay_pos.le
      (pow_nonneg P.b0.le _)
  _ ≤ _ := by rw [← pow_add]; exact P.bmono (by decide)

theorem log_total : log B.N ≤ log B.n / s^30 := by
  apply (le_div_iff₀ (pow_pos P.s0 _)).mpr
  calc
    _ ≤ 10610 * log b * s^30 := by
      have h := Real.log_le_log P.total_pos P.total_le
      rw [Real.log_pow, Nat.cast_ofNat] at h
      exact mul_le_mul_of_nonneg_right h (pow_nonneg P.s0.le _)
    _ ≤ 10610 * b * s^30 := by
      gcongr
      exact Real.log_le_self P.b0.le
    _ ≤ b*(8*s^30)*tauPrime := by
      linarith only [mul_le_mul_of_nonneg_right (by norm_num [tauPrime] : 10610 ≤ 8*tauPrime)
        (by positivity : 0 ≤ b*s^30)]
    _ ≤ _ := P.pay.1.trans (P.mu.trans P.un).le

theorem tiny {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : b*tauPrime ≤ log y - log x) {k : ℕ} (hk : k ≤ 3000000) :
    ((Nat.card B.Ia : ℝ) + Nat.card B.Ib) * x / y ≤ (s^k)⁻¹ := by
  rw [← one_div, div_le_div_iff₀ hy (pow_pos P.s0 _), one_mul, mul_right_comm]
  apply (le_div_iff₀ hx).mp
  calc
    _ ≤ b^10503 * b^3000000 :=
      mul_le_mul P.args_le ((pow_le_pow_left₀ P.s0.le P.sb k).trans (P.bmono hk))
        (pow_nonneg P.s0.le _) (pow_nonneg P.b0.le _)
    _ ≤ _ := by
      rw [← pow_add, ← Real.log_le_log_iff (pow_pos P.b0 _) (div_pos hy hx), Real.log_div hy.ne' hx.ne', Real.log_pow]
      refine le_trans ?_ h
      rw [mul_comm b]
      exact mul_le_mul (by norm_num [tauPrime]) (Real.log_le_self P.b0.le)
        (Real.log_nonneg P.b1) (by norm_num [tauPrime])

/-- Signal space pays for all reads, up to a small relative loss. -/
theorem sig_le : logCard B.Sig ≤ B.N * (1 + (s^30)⁻¹) := by
  rw [logCard_fun, logCard_prod, logCard_fun, logCard_fun, logCard_zmod,
    ← add_mul, pay_eq, P.card_args]
  have h : Nat.card B.W + Nat.card B.M ≤ width e * d' := by
    rw [P.card_W, P.card_M, width, add_mul _ 1, one_mul]
    exact Nat.add_le_add_left P.d_le _
  calc
    _ ≤ cells * (width e * (d' : ℝ) * log B.n) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (by exact_mod_cast h) P.n_pos.le)
        (Nat.cast_nonneg _)
    _ ≤ _ := by
      simp only [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      simpa only [mul_assoc] using P.scalar

theorem follows :
    cells * ((Nat.card B.M + ((e*d' : ℕ) : ℝ)) * log B.n) ≤
      B.payloadA + B.N / s^30 := by
  have room : B.payloadA ≤ B.N :=
    le_add_of_nonneg_right (logCard_nonneg B.PayloadB)
  rw [P.card_M, Nat.cast_mul]
  calc
    _ ≤ cells * (((e:ℝ)+1) * d' * log B.n) := by
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      refine mul_le_mul_of_nonneg_right ?_ P.n_pos.le
      rw [add_mul, one_mul, add_comm]
      gcongr
      exact P.d_le
    _ ≤ B.payloadA * (1 + (s^30)⁻¹) := by
      have ha : B.payloadA = cells * (((e:ℝ)+1) * d) * log B.m := by
        rw [payloadA, logCard_fun, Nat.card_prod, P.card_A, logCard_fin]
        push_cast
        rfl
      rw [ha]
      simp only [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      simpa only [mul_assoc] using P.scalar
    _ ≤ _ := by
      rw [mul_add, mul_one, ← div_eq_mul_inv]
      exact add_le_add le_rfl (div_le_div_of_nonneg_right room (pow_nonneg P.s0.le _))

theorem valid : B.Valid := by
  have hn : 0 < (B.n : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hm : 0 < (B.m : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hu : 0 < (B.U : ℝ) := Nat.cast_pos.mpr (NeZero.pos _)
  have hm2 : 1 < (B.m : ℝ) :=
    (Real.log_lt_log_iff zero_lt_one hm).mp (Real.log_one.trans_lt P.pay_pos)
  exact {
    s_low := by exact_mod_cast (show 2 ≤ s by linarith only [P.abs])
    b_low := P.b_low
    L_eq := P.L_eq
    r_eq := P.row
    c_eq := P.col
    stride_low := P.stride_low
    stride_high := P.stride_high
    ib_le := P.ib_eq.trans_le ((Nat.mul_le_mul_left _ P.e_le).trans P.coeff)
    n_low := P.n_low
    n_high := P.nHigh
    m_dvd := P.dvd
    m_low := by change 1 < B.m; exact_mod_cast hm2
    m_lt_U := Nat.cast_lt.mp ((Real.log_lt_log_iff hm hu).mp P.mu)
    U_lt_n := Nat.cast_lt.mp ((Real.log_lt_log_iff hu hn).mp P.un)
    m_gap := P.gap
    U_gap := P.last_low
    m_U_gap := P.rail_low
    card_W := P.width
    card_M := P.card_M.trans_le P.d_room
    card_I := P.I_room
    T_le := P.T_le
    N_pos := P.total_pos
    N_s := P.total_s
    N_low := by
      rw [← cells_eq]
      exact le_trans (mul_le_mul_of_nonneg_left (P.bmono (by decide)) (Nat.cast_nonneg _))
        P.total_ge
    N_high := P.total_le
    log_N := P.log_total
    logCard_sig := by rw [zpow_neg, zpow_ofNat]; exact P.sig_le
    U_tiny := by rw [zpow_neg, zpow_ofNat]; exact P.tiny hu hn P.last_low (by decide)
    m_tiny := by rw [zpow_neg, zpow_ofNat]; exact P.tiny hm hu P.rail_low (by decide)
    log_U := P.un.le.trans P.double
  }

/-! ### Charging encoding costs -/

theorem saving_rate :
    (width e : ℝ) * (2*tauPrime) ≤ ((6 : ℝ)⁻¹ / 2 * log 2) * s^2 := by
  linarith only [P.margin]

theorem saving :
    B.N / s^2 ≤ cells *
      ((Nat.card (LeanIndex B.b B.s) * (Nat.card B.M : ℝ)) * ((6 : ℝ)⁻¹ / 2) * log 2) := by
  have hc : b*(8*s^30) ≤ Nat.card (LeanIndex B.b B.s) := by
    rw [card_index]
    exact (le_add_of_nonneg_right P.b0.le).trans (le_add_of_nonneg_right P.b0.le)
  let r := (Nat.card (LeanIndex B.b B.s) : ℝ)
  have hl : log B.m ≤ r * (2*tauPrime) :=
    P.pay.2.trans (mul_le_mul_of_nonneg_right hc (by unfold tauPrime; positivity))
  rw [pay_eq, P.card_args, P.card_M]
  apply (div_le_iff₀ (pow_pos P.s0 _)).mpr
  calc
    _ ≤ cells * (width e * (d : ℝ)) * (r * (2*tauPrime)) :=
      mul_le_mul_of_nonneg_left hl (by positivity)
    _ = cells * (r*d) * (width e * (2*tauPrime)) := by ring
    _ ≤ cells * (r*d) * (((6 : ℝ)⁻¹ / 2 * log 2) * s^2) :=
      mul_le_mul_of_nonneg_left P.saving_rate (by unfold r; positivity)
    _ = _ := by unfold r; ring

omit P in
theorem charge {a a' c c' u u' v v' z z' : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hz : 0 ≤ z)
    (ha' : a ≤ a') (hc' : c ≤ c') (hu' : u ≤ u') (hv' : v ≤ v') (hz' : z ≤ z') :
    a * (c * (u*v)) * z ≤ a' * (c' * (u'*v')) * z' := by
  have := ha.trans ha'
  have := hc.trans hc'
  have := hu.trans hu'
  have := hv.trans hv'
  gcongr

theorem pad_capacity :
    cells * ((Nat.card (LeanIndex B.b B.s) : ℝ) * (Nat.card B.M * 2)) * s^30 ≤ exp tauPrime := by
  have hc := card_index_le ((show 3 ≤ s by linarith only [P.abs]).trans P.sb) (P.sbPow (by decide))
  calc
    _ ≤ b^10501 * (b^101 * (b*b)) * b := by
      have ht : (Nat.card B.M : ℝ) ≤ b := by exact_mod_cast (P.card_M.trans_le P.d_room)
      exact charge (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        (by norm_num) (pow_nonneg P.s0.le _) P.cells_le hc ht P.b2 (P.sbPow (by decide))
    _ = b^10605 := by ring
    _ ≤ _ := (P.bmono (by decide)).trans P.bExp

theorem budget {p : LeanIndex B.b B.s → Nat.Primes} (hp : ∀ i, tauPrime ≤ log (p i : ℕ)) :
    B.Budget p 6 (e*d') := by
  have hlow i := (Real.le_log_iff_exp_le (Nat.cast_pos.mpr (p i).2.pos)).mp (hp i)
  refine {
    valid := P.valid
    even_cells := by
      rw [Nat.card_prod, Nat.card_fin, P.row, mul_assoc]
      exact even_two_mul _
    prime_low := fun i => by
      have hL : (B.L : ℝ) ≤ b := by exact_mod_cast (P.L_eq.trans_le P.b_low)
      have hb : 1 < b := (by norm_num : (1:ℝ)<2).trans_le P.b2
      have h : b < b^10610 := by
        simpa only [pow_one] using pow_lt_pow_right₀ hb (show 1 < 10610 by decide)
      exact_mod_cast (max_le P.b2 hL).trans_lt (h.trans_le (P.bExp.trans (hlow i)))
    width := by
      rw [P.card_M]
      apply le_trans _ P.width_room
      rw [add_mul, one_mul]
      exact Nat.add_le_add_left P.d_le _
    padding := ?_
    follower := P.follows
    saving := P.saving
    cover := by
      rw [div_eq_mul_inv, ← mul_inv_rev]
      push_cast
      exact (inv_le_inv₀ P.s0 (by norm_num)).mpr (by linarith [P.abs])
  }
  calc
    _ ≤ cells * (∑ _ : LeanIndex B.b B.s, Nat.card B.M * (2 / exp tauPrime)) := by
      gcongr with i
      exact hlow i
    _ ≤ _ := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
      simp only [← mul_div_assoc]
      rw [zpow_neg, zpow_ofNat, ← one_div, div_le_div_iff₀ (Real.exp_pos _) (pow_pos P.s0 _), one_mul]
      exact P.pad_capacity

end LeanPlan

/-! ### Allocating from batches of primes -/

theorem batch {s : ℝ} {k : ℕ} (p : Fin k → Nat.Primes)
    (h : ∀ i, log (p i : ℕ) ∈ Set.Icc s (2*s)) :
    0 < ∏ i, (p i : ℕ) ∧ log (∏ i, (p i : ℕ) : ℕ) ∈ Set.Icc (k*s) (k*(2*s)) := by
  refine ⟨Finset.prod_pos (fun i _ => (p i).2.pos), ?_⟩
  rw [Nat.cast_prod, Real.log_prod (fun i _ => (Nat.cast_pos.mpr (p i).2.pos).ne')]
  constructor
  · simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).1)
  · simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => (h i).2)

-- `B.expand` preserves large formal powers of symbolic bases definitionally;
-- raise the closed-eval threshold locally as base may be inspected second
-- (there is no large closed-power evaluation here).
set_option exponentiation.threshold 100000000 in
theorem allocateActual {B : Board} {C e d d' : ℕ}
    (hL : Narrow C B.s e) (h : B.Model C e d d') (p : LeanIndex B.b B.s → Nat.Primes)
    (hp : ∀ i, log (p i : ℕ) ∈ Set.Icc tauPrime (2*tauPrime)) :
    ∃ K : Kit, K.n = ∏ i, (p i : ℕ) ∧ (B.expand K).Budget p 6 (e*d') ∧ log K.n ≤ (B.b:ℝ)*(8*(B.s:ℝ)^30) * (2 * tauPrime + 1) := by
  let m := ∏ i, (p (.inl (.inl i)) : ℕ)
  let x := ∏ i, (p (.inl (.inr i)) : ℕ)
  let y := ∏ i, (p (.inr i) : ℕ)
  obtain ⟨hm,hpm⟩ := batch (fun i => p (.inl (.inl i))) (fun _ => hp _)
  obtain ⟨hx,hpx⟩ := batch (fun i => p (.inl (.inr i))) (fun _ => hp _)
  obtain ⟨hy,hpy⟩ := batch (fun i => p (.inr i)) (fun _ => hp _)
  have hu : 0 < m*x := Nat.mul_pos hm hx
  rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow] at hpm
  have hb := NeZero.pos B.b
  let K : Kit := {
    n := m*x*y
    m := m
    U := m*x
    r := 2 * B.b^10000
    c := B.b^500
    nz_n := ⟨(Nat.mul_pos hu hy).ne'⟩
    nz_m := ⟨hm.ne'⟩
    nz_U := ⟨hu.ne'⟩
    nz_r := ⟨(Nat.mul_pos (by decide) (pow_pos hb _)).ne'⟩
    nz_c := ⟨(pow_pos hb _).ne'⟩
  }
  have plan : (B.expand K).LeanPlan C e d d' := {
    toModel := { h with }
    toNarrow := hL
    row := rfl
    col := rfl
    dvd := dvd_mul_of_dvd_left (dvd_mul_right m x) y
    pay := hpm
    rail := by
      change log (m*x : ℕ) - log m ∈ _
      rw [Nat.cast_mul, Real.log_mul (Nat.cast_pos.mpr hm).ne' (Nat.cast_pos.mpr hx).ne',
        add_sub_cancel_left]
      exact hpx
    last := by
      change log (m*x*y : ℕ) - log (m*x : ℕ) ∈ _
      rw [Nat.cast_mul, Real.log_mul (Nat.cast_pos.mpr hu).ne' (Nat.cast_pos.mpr hy).ne',
        add_sub_cancel_left]
      exact hpy
  }
  refine ⟨K, ?_, plan.budget (p := p) (fun i => (hp i).1), plan.nExact⟩
  rw [Fintype.prod_sum_type, Fintype.prod_sum_type]

end Board
end OAI.NumberTheory.Transcendence.Exponential.Probe

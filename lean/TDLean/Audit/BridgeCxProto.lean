/-
  TDLean.Audit.BridgeCxProto -- prototype of the classical map from the Constructive tower's reals
  and complex numbers to Mathlib's `ℝ` and `ℂ` (Phase A of the `cx_rh_iff_zeta_rh` cross-check,
  plan in /home/dev/pureport/port308/bridge/constructive_plan.md).

  * `qR : Q → ℝ` (`num / den`), a ring map on the setoid, `Q.Le ↔ ≤`;
  * `toReal : R → ℝ`, the limit of the regular sequence, with `|xₙ − toReal x| ≤ 1/(n+1)`;
  * `R.Eqv x y ↔ toReal x = toReal y`, `R.Le x y ↔ toReal x ≤ toReal y`;
  * `toReal` sends `ofQ, +, −, ×, |·|` to the Mathlib operations;
  * `ofReal : ℝ → R` (floor approximations) with `toReal (ofReal x) = x` (classically, every
    Mathlib real is hit);
  * `toC : Cx → ℂ`, ring operations, and the tower's ℓ¹ norm `↦ |re| + |im|`.

  Classical (Audit only). Not a proof of anything about RH.
-/
import TDLean.Constructive.CxDeriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

namespace TDLean.Audit.BridgeCx

open TDLean.Constructive Q Filter Topology

/-! ## Rationals -/

/-- The value of a tower rational in `ℝ`. -/
noncomputable def qR (a : Q) : ℝ := (a.num : ℝ) / (a.den : ℝ)

theorem den_posR (a : Q) : (0 : ℝ) < a.den := by exact_mod_cast a.den_pos

theorem qR_add (a b : Q) : qR (a + b) = qR a + qR b := by
  have ha := (den_posR a).ne'; have hb := (den_posR b).ne'
  simp only [qR, Q.add_num, Q.add_den]; push_cast; field_simp

theorem qR_neg (a : Q) : qR (-a) = -qR a := by
  show ((-a.num : Int) : ℝ) / (a.den : ℝ) = -((a.num : ℝ) / (a.den : ℝ))
  push_cast; ring

theorem qR_sub (a b : Q) : qR (a - b) = qR a - qR b := by
  show qR (a + -b) = _
  rw [qR_add, qR_neg]; ring

theorem qR_mul (a b : Q) : qR (a * b) = qR a * qR b := by
  show ((a.num * b.num : Int) : ℝ) / ((a.den * b.den : Nat) : ℝ) = _
  simp only [qR]; push_cast; rw [mul_div_mul_comm]

theorem qR_abs (a : Q) : qR (Q.abs a) = |qR a| := by
  show (((a.num.natAbs : Nat) : Int) : ℝ) / (a.den : ℝ) = _
  rw [qR, abs_div, abs_of_pos (den_posR a)]
  congr 1
  rw [Int.cast_natCast, Nat.cast_natAbs, Int.cast_abs]

theorem qR_le {a b : Q} : Q.Le a b ↔ qR a ≤ qR b := by
  unfold Q.Le qR
  rw [div_le_div_iff₀ (den_posR a) (den_posR b)]
  constructor
  · intro h; exact_mod_cast h
  · intro h; exact_mod_cast h

theorem qR_invSucc (n : Nat) : qR (invSucc n) = 1 / ((n : ℝ) + 1) := by
  show ((1 : Int) : ℝ) / ((n + 1 : Nat) : ℝ) = _
  push_cast; rfl

theorem qR_ofInt (k : Int) : qR (Q.ofInt k) = k := by
  show (k : ℝ) / ((1 : Nat) : ℝ) = _
  simp

theorem inv_succ_pos (n : Nat) : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity

theorem tendsto_inv_succ : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

/-! ## Reals: the limit map -/

/-- Regularity, read in `ℝ`. -/
theorem reg' (x : R) (m n : Nat) :
    |qR (x.seq m) - qR (x.seq n)| ≤ 1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1) := by
  have h := qR_le.1 (x.reg m n)
  rwa [qR_abs, qR_sub, qR_add, qR_invSucc, qR_invSucc] at h

theorem cauchy (x : R) : CauchySeq (fun n => qR (x.seq n)) := by
  refine cauchySeq_of_le_tendsto_0 (fun N : ℕ => 2 * (1 / ((N : ℝ) + 1))) ?_ ?_
  · intro m n N hm hn
    rw [Real.dist_eq]
    refine (reg' x m n).trans ?_
    have h1 : 1 / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hm 1)
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)
    linarith
  · simpa using tendsto_inv_succ.const_mul 2

/-- **The classical value of a tower real**: the limit of its regular sequence. -/
noncomputable def toReal (x : R) : ℝ := limUnder atTop (fun n => qR (x.seq n))

theorem tendsto_toReal (x : R) : Tendsto (fun n => qR (x.seq n)) atTop (𝓝 (toReal x)) :=
  (cauchy x).tendsto_limUnder

/-- **The approximation bound**: `|xₙ − toReal x| ≤ 1/(n+1)`. -/
theorem approx (x : R) (n : Nat) : |qR (x.seq n) - toReal x| ≤ 1 / ((n : ℝ) + 1) := by
  have hl : Tendsto (fun m => |qR (x.seq n) - qR (x.seq m)|) atTop
      (𝓝 (|qR (x.seq n) - toReal x|)) :=
    ((tendsto_const_nhds.sub (tendsto_toReal x)).abs)
  have hr : Tendsto (fun m : ℕ => 1 / ((n : ℝ) + 1) + 1 / ((m : ℝ) + 1)) atTop
      (𝓝 (1 / ((n : ℝ) + 1) + 0)) := tendsto_const_nhds.add tendsto_inv_succ
  rw [add_zero] at hr
  exact le_of_tendsto_of_tendsto' hl hr (fun m => reg' x n m)

/-- A sequence of tower reals read through a re-indexing that goes to infinity. -/
theorem tendsto_comp (x : R) {f : ℕ → ℕ} (hf : ∀ n, n ≤ f n) :
    Tendsto (fun n => qR (x.seq (f n))) atTop (𝓝 (toReal x)) :=
  (tendsto_toReal x).comp (tendsto_atTop_mono hf tendsto_id)

theorem toReal_eq_of_tendsto {x : R} {L : ℝ} (h : Tendsto (fun n => qR (x.seq n)) atTop (𝓝 L)) :
    toReal x = L := tendsto_nhds_unique (tendsto_toReal x) h

/-! ## Equality and order are the classical ones -/

theorem le_iff {x y : R} : R.Le x y ↔ toReal x ≤ toReal y := by
  constructor
  · intro h
    have hr : Tendsto (fun n : ℕ => qR (y.seq n) + 2 * (1 / ((n : ℝ) + 1))) atTop
        (𝓝 (toReal y + 2 * 0)) := (tendsto_toReal y).add (tendsto_inv_succ.const_mul 2)
    rw [mul_zero, add_zero] at hr
    refine le_of_tendsto_of_tendsto' (tendsto_toReal x) hr (fun n => ?_)
    have := qR_le.1 (h n)
    rw [qR_add, qR_add, qR_invSucc] at this; linarith
  · intro h n
    apply qR_le.2
    rw [qR_add, qR_add, qR_invSucc]
    have a1 := (abs_le.1 (approx x n)).2
    have a2 := (abs_le.1 (approx y n)).1
    linarith

theorem eqv_iff {x y : R} : R.Eqv x y ↔ toReal x = toReal y := by
  constructor
  · intro h
    have hl : Tendsto (fun n => |qR (x.seq n) - qR (y.seq n)|) atTop
        (𝓝 (|toReal x - toReal y|)) := ((tendsto_toReal x).sub (tendsto_toReal y)).abs
    have hr : Tendsto (fun n : ℕ => 2 * (1 / ((n : ℝ) + 1))) atTop (𝓝 (2 * 0)) :=
      tendsto_inv_succ.const_mul 2
    rw [mul_zero] at hr
    have h0 := le_of_tendsto_of_tendsto' hl hr (fun n => by
      have := qR_le.1 (h n)
      rw [qR_abs, qR_sub, qR_add, qR_invSucc] at this; linarith)
    exact sub_eq_zero.1 (abs_nonpos_iff.1 h0)
  · intro h n
    apply qR_le.2
    rw [qR_abs, qR_sub, qR_add, qR_invSucc]
    have a1 := abs_le.1 (approx x n)
    have a2 := abs_le.1 (approx y n)
    rw [h] at a1
    exact abs_le.2 ⟨by linarith [a1.1, a2.2], by linarith [a1.2, a2.1]⟩

/-! ## Operations -/

theorem toReal_ofQ (q : Q) : toReal (R.ofQ q) = qR q :=
  toReal_eq_of_tendsto tendsto_const_nhds

theorem toReal_add (x y : R) : toReal (x + y) = toReal x + toReal y :=
  toReal_eq_of_tendsto (by
    show Tendsto (fun n => qR (x.seq (2 * n + 1) + y.seq (2 * n + 1))) atTop _
    simp only [qR_add]
    exact (tendsto_comp x (fun n => by omega)).add (tendsto_comp y (fun n => by omega)))

theorem toReal_neg (x : R) : toReal (-x) = -toReal x :=
  toReal_eq_of_tendsto (by
    show Tendsto (fun n => qR (-x.seq n)) atTop _
    simp only [qR_neg]
    exact (tendsto_toReal x).neg)

theorem toReal_mul (x y : R) : toReal (x * y) = toReal x * toReal y := by
  have hB : 1 ≤ R.bound x + R.bound y := by have := R.two_le_bound x; omega
  refine toReal_eq_of_tendsto ?_
  show Tendsto (fun n => qR (x.seq (2 * (R.bound x + R.bound y) * n + 2 * (R.bound x + R.bound y) - 1) *
    y.seq (2 * (R.bound x + R.bound y) * n + 2 * (R.bound x + R.bound y) - 1))) atTop _
  simp only [qR_mul]
  have hf : ∀ n, n ≤ 2 * (R.bound x + R.bound y) * n + 2 * (R.bound x + R.bound y) - 1 := by
    intro n
    generalize R.bound x + R.bound y = B at hB ⊢
    have : n ≤ B * n := Nat.le_mul_of_pos_left n hB
    have : 2 * B * n = 2 * (B * n) := Nat.mul_assoc 2 B n
    omega
  exact (tendsto_comp x hf).mul (tendsto_comp y hf)

theorem toReal_abs (x : R) : toReal (R.abs x) = |toReal x| :=
  toReal_eq_of_tendsto (by
    show Tendsto (fun n => qR (Q.abs (x.seq n))) atTop _
    simp only [qR_abs]
    exact (tendsto_toReal x).abs)

/-! ## Every Mathlib real is a tower real (classically) -/

/-- `⌊x (n+1)⌋ / (n+1)`. -/
noncomputable def ofRealSeq (x : ℝ) (n : Nat) : Q := ⟨⌊x * ((n : ℝ) + 1)⌋, n + 1, Nat.succ_pos n⟩

theorem qR_ofRealSeq (x : ℝ) (n : Nat) :
    x - 1 / ((n : ℝ) + 1) < qR (ofRealSeq x n) ∧ qR (ofRealSeq x n) ≤ x := by
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have e : qR (ofRealSeq x n) = (⌊x * ((n : ℝ) + 1)⌋ : ℝ) / ((n : ℝ) + 1) := by
    show (⌊x * ((n : ℝ) + 1)⌋ : ℝ) / ((n + 1 : Nat) : ℝ) = _
    push_cast; rfl
  rw [e]
  constructor
  · rw [lt_div_iff₀ hn, sub_mul, one_div_mul_cancel hn.ne']
    have := Int.lt_floor_add_one (x * ((n : ℝ) + 1)); linarith
  · rw [div_le_iff₀ hn]; exact Int.floor_le _

/-- **A Mathlib real as a tower real.** -/
noncomputable def ofReal (x : ℝ) : R where
  seq := ofRealSeq x
  reg m n := by
    apply qR_le.2
    rw [qR_abs, qR_sub, qR_add, qR_invSucc, qR_invSucc]
    have a := qR_ofRealSeq x m; have b := qR_ofRealSeq x n
    have hm := inv_succ_pos m; have hn := inv_succ_pos n
    exact abs_le.2 ⟨by linarith [a.2, b.1], by linarith [a.1, b.2]⟩

theorem toReal_ofReal (x : ℝ) : toReal (ofReal x) = x := by
  refine toReal_eq_of_tendsto ?_
  have hlo : Tendsto (fun n : ℕ => x - 1 / ((n : ℝ) + 1)) atTop (𝓝 (x - 0)) :=
    tendsto_const_nhds.sub tendsto_inv_succ
  rw [sub_zero] at hlo
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlo tendsto_const_nhds
    (fun n => (qR_ofRealSeq x n).1.le) (fun n => (qR_ofRealSeq x n).2)

/-! ## Complex numbers -/

/-- **The classical value of a tower complex number.** -/
noncomputable def toC (z : Cx) : ℂ := ⟨toReal z.re, toReal z.im⟩

theorem cx_eqv_iff {z w : Cx} : Cx.Eqv z w ↔ toC z = toC w := by
  rw [Complex.ext_iff]
  exact ⟨fun h => ⟨eqv_iff.1 h.1, eqv_iff.1 h.2⟩, fun h => ⟨eqv_iff.2 h.1, eqv_iff.2 h.2⟩⟩

theorem toC_add (z w : Cx) : toC (z + w) = toC z + toC w := by
  apply Complex.ext
  · exact toReal_add z.re w.re
  · exact toReal_add z.im w.im

theorem toC_neg (z : Cx) : toC (-z) = -toC z := by
  apply Complex.ext
  · exact toReal_neg z.re
  · exact toReal_neg z.im

theorem toC_mul (z w : Cx) : toC (z * w) = toC z * toC w := by
  apply Complex.ext
  · show toReal (z.re * w.re + -(z.im * w.im)) = _
    rw [toReal_add, toReal_neg, toReal_mul, toReal_mul, Complex.mul_re]; rfl
  · show toReal (z.re * w.im + z.im * w.re) = _
    rw [toReal_add, toReal_mul, toReal_mul, Complex.mul_im]; rfl

theorem toC_ofR (x : R) : toC (Cx.ofR x) = (toReal x : ℂ) := by
  apply Complex.ext
  · rfl
  · show toReal (R.ofQ 0) = 0
    rw [toReal_ofQ]; simp [qR, show (0 : Q).num = 0 from rfl]

/-- The tower's `norm` is the ℓ¹ norm. -/
theorem toReal_norm (z : Cx) : toReal (Cx.norm z) = |(toC z).re| + |(toC z).im| := by
  show toReal (R.abs z.re + R.abs z.im) = _
  rw [toReal_add, toReal_abs, toReal_abs]; rfl

/-- Every Mathlib complex number is a tower complex number. -/
noncomputable def ofC (s : ℂ) : Cx := ⟨ofReal s.re, ofReal s.im⟩

theorem toC_ofC (s : ℂ) : toC (ofC s) = s := by
  apply Complex.ext
  · exact toReal_ofReal s.re
  · exact toReal_ofReal s.im

/-- **Sample transfer**: the constructive positivity bound `1/(k+1) ≤ ‖z‖` for some `k` is,
  classically, `z ≠ 0` read through `toC`. -/
theorem exists_lower_iff (z : Cx) :
    (∃ k, R.Le (R.ofQ (invSucc k)) (Cx.norm z)) ↔ toC z ≠ 0 := by
  have hn : ∀ k, R.Le (R.ofQ (invSucc k)) (Cx.norm z) ↔
      1 / ((k : ℝ) + 1) ≤ |(toC z).re| + |(toC z).im| := fun k => by
    rw [le_iff, toReal_ofQ, qR_invSucc, toReal_norm]
  simp only [hn]
  constructor
  · rintro ⟨k, hk⟩ h0
    rw [h0] at hk; simp at hk; linarith [inv_succ_pos k]
  · intro h0
    have hpos : 0 < |(toC z).re| + |(toC z).im| := by
      rcases ne_or_eq (toC z).re 0 with h | h
      · have := abs_pos.2 h; positivity
      · have him : (toC z).im ≠ 0 := fun h' => h0 (Complex.ext h h')
        have := abs_pos.2 him; positivity
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hpos
    exact ⟨k, hk.le⟩

end TDLean.Audit.BridgeCx

/-
  TDLean.Constructive.CxNTUncond -- **`N(T)` unconditionally**.

  `Cx.N_T_log` on the rectangle `Cx.nRect x₂ y_T` (`w`-plane, `s = 2w`), with
  * `m = 255(Z₀ + σ₀)` Backlund pieces and right edge `x₂ = tp(m+1) = 1/4 + (m+1)/255`;
  * half-height `y_T = ½(T + y_C)`, at the height chosen by `Cx.zC_line` (`|y_C| ≤ 1/4`);
  * `S_T = K = M = T + m + 2`.
  Every hypothesis of `Cx.N_T_log` is discharged: `|ξ|` on the contour by `Cx.bd_low`, `ζ` on the pieces by
  `Cx.piece_low`, and the geometry by rational arithmetic.

  * **`Cx.N_T_uncond`**: for every Nat `T ≥ 2Z₀ + 5` there is a height `T + y_C` (`|y_C| ≤ 1/4`) where the
    zero count `n` of `ξ` in the rectangle of height `2y_T = T + y_C` is an integer with
    `|2πn − 2(2Y log Y − 2Y − 2Y log π)| ≤ B`, `Y = y_T`. The bound `B` is explicit; it depends on `T` only
    through `zLg 15 (zN02 S_T) c'` with `c' = (T+7)c(T+8)^e − 1 + z_K` polynomial in `T`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxXiLow
import TDLean.Constructive.CxZetaLowMu
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace Cx

/-- The number of pieces less one. -/
def ntm : Nat := 256 * (Z0 + sig0)

/-- `S_T = K = M`. -/
def ntK (T : Nat) : Nat := T + ntm + 2

/-- The half-height `y_T = ½(T + y_C)`. -/
def nyT (T iy : Nat) : Q := invSucc 1 * (mq T + yC y0c (2 * zKc T - 1) iy)

/-! ## Rational facts -/

/-- `tp(n+1) = 1/4 + (n+1)/256`. -/
theorem tp_eqv (n : Nat) : Q.Eqv (tp (n + 1)) (invSucc 3 + mq (n + 1) * invSucc 255) := by
  unfold tp pa xc pd Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt, invSucc]
  push_cast; iring

theorem ntp_ge {n a : Nat} (h : 256 * a ≤ n) : Q.Le (mq a) (tp (n + 1)) := by
  refine Q.le_of_le_of_eqv ?_ (Q.eqv_symm (tp_eqv n))
  unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast; omega

theorem ntp_le (n : Nat) : Q.Le (tp (n + 1)) (mq (n + 1)) := by
  refine Q.le_of_eqv_of_le (Q.eqv_symm (tp_eqv n)) ?_
  unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast; omega

theorem ntm_Z0 : 256 * Z0 ≤ ntm := Nat.mul_le_mul_left _ (Nat.le_add_right _ _)
theorem ntm_sig : 256 * sig0 ≤ ntm := Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

/-- Bounds on `h = T + y_C`, from `|y_C| ≤ 1/4`. -/
theorem h_lo {T a : Nat} {q : Q} (hq : Q.Le (-invSucc 3) q) (h : a + 1 ≤ T) : Q.Le (mq a) (mq T + q) :=
  Q.le_trans (show Q.Le (mq a) (mq T + -invSucc 3) by
    unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den]; push_cast; omega) (Q.add_le_add (Q.le_refl _) hq)

theorem h_hi {T b : Nat} {q : Q} (hq : Q.Le q (invSucc 3)) (h : T + 1 ≤ b) : Q.Le (mq T + q) (mq b) :=
  Q.le_trans (Q.add_le_add (Q.le_refl _) hq) (by
    unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den]; push_cast; omega)

theorem half_ge {h : Q} {a : Nat} (H : Q.Le (mq (a + a)) h) : Q.Le (mq a) (invSucc 1 * h) := by
  refine Q.le_of_eqv_of_le (show Q.Eqv (invSucc 1 * mq (a + a)) (mq a) by
    unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring) ?_
  exact Q.mul_le_mul (invSucc_nonneg 1) (Q.le_refl _) (ofInt_nonneg _) H

theorem half_le {h : Q} {b : Nat} (h0 : Q.Le 0 h) (H : Q.Le h (mq b)) : Q.Le (invSucc 1 * h) (mq b) := by
  refine Q.le_trans (Q.mul_le_mul (invSucc_nonneg 1) (show Q.Le (invSucc 1) 1 by unfold Q.Le invSucc; decide) h0 (Q.le_refl h)) ?_
  exact Q.le_of_eqv_of_le (show Q.Eqv h (1 * h) by unfold Q.Eqv; simp only [mul_num, mul_den,
    show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring) H |> fun x => by
      exact Q.le_trans (Q.le_of_eqv (show Q.Eqv (1 * h) h by unfold Q.Eqv; simp only [mul_num, mul_den,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring)) H

theorem twice_half (h : Q) : Q.Eqv (invSucc 1 * h + invSucc 1 * h) h := by
  unfold Q.Eqv invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring

/-! ## Generic facts in the number of pieces -/

theorem x1_lt_q (n : Nat) : Q.Lt (invSucc 1 + -tp (n + 1)) (invSucc 3) := by
  unfold tp pa xc pd Q.Lt; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt, invSucc]; push_cast; omega

theorem q_lt_x2 (n : Nat) : Q.Lt (invSucc 3) (tp (n + 1)) := by
  unfold tp pa xc pd Q.Lt; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt, invSucc]; push_cast; omega

theorem x1_lt_x2 (n : Nat) : Q.Lt (invSucc 1 + -tp (n + 1)) (tp (n + 1)) := by
  unfold tp pa xc pd Q.Lt; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt, invSucc]; push_cast; omega

theorem x12_eqv (x : Q) : Q.Eqv ((invSucc 1 + -x) + x) (invSucc 1) := by
  unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring

theorem x2_half {n : Nat} (h : 256 ≤ n) : Q.Le (invSucc 1) (tp (n + 1) + -invSucc 1) := by
  unfold tp pa xc pd Q.Le; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt, invSucc]; push_cast; omega

theorem abs_x1 {n M : Nat} (h : n + 1 ≤ M) : Q.Le (Q.abs (invSucc 1 + -tp (n + 1))) (mq M) := by
  refine Q.abs_le_of_two ?_ ?_ <;>
  (unfold tp pa xc pd Q.Le; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt, invSucc,
    show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega)

theorem abs_x2 {n M : Nat} (h : n + 1 ≤ M) : Q.Le (Q.abs (tp (n + 1))) (mq M) := by
  refine Q.abs_le_of_two ?_ ?_ <;>
  (unfold tp pa xc pd Q.Le; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt, invSucc,
    show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega)

theorem abs_q {M : Nat} (h : 1 ≤ M) : Q.Le (Q.abs (invSucc 3)) (mq M) := by
  refine Q.abs_le_of_two ?_ ?_ <;>
  (unfold Q.Le; simp only [add_num, add_den, mq, ofInt, invSucc, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl];
    push_cast; omega)

theorem xc_ha (i : Nat) : Q.Le (invSucc 1) (xc i + -pd 15) := by
  unfold xc pd Q.Le; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt, invSucc]; push_cast; omega

theorem neg_neg_q (a : Q) : Q.Eqv (-(-a)) a := by unfold Q.Eqv; simp only [neg_num, neg_den]; iring

theorem neg_sum_q (a : Q) : Q.Eqv (-(-a + -a)) (a + a) := by
  unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring

theorem negsum_q (a : Q) : Q.Eqv (-a + -a) (-(a + a)) := by
  unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring

theorem y_sum0 (a : Q) : Q.Eqv (-a + a) 0 := by
  unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
  push_cast; iring

/-- `|a| ≤ M` from `0 ≤ a ≤ M`. -/
theorem abs_pos_le {a : Q} {M : Nat} (h0 : Q.Le 0 a) (h : Q.Le a (mq M)) : Q.Le (Q.abs a) (mq M) :=
  Q.abs_le_of_two h (add_nonneg h0 (ofInt_nonneg M))

/-- `|−a| ≤ M` from `0 ≤ a ≤ M`. -/
theorem abs_neg_le {a : Q} {M : Nat} (h0 : Q.Le 0 a) (h : Q.Le a (mq M)) : Q.Le (Q.abs (-a)) (mq M) :=
  Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_neg a)) (abs_pos_le h0 h)

/-- `a ≥ c ≥ 0` ⇒ `|−a| ≥ c`, `|a| ≥ c`. -/
theorem abs_ge {a c : Q} (h0 : Q.Le 0 a) (h : Q.Le c a) : Q.Le c (Q.abs a) :=
  Q.le_of_le_of_eqv h (Q.eqv_symm (Q.abs_of_nonneg h0))

theorem abs_neg_ge {a c : Q} (h0 : Q.Le 0 a) (h : Q.Le c a) : Q.Le c (Q.abs (-a)) :=
  Q.le_of_le_of_eqv (abs_ge h0 h) (Q.eqv_symm (Q.abs_neg a))

/-- The conjugate line from the line (the same height). -/
theorem line_conj {Y : R} {cL : Nat}
    (HL : ∀ s : Cx, R.Eqv s.im Y → R.Le (R.ofQ (invSucc 1)) s.re → R.Le s.re (R.ofQ s17) →
      ∀ {j S : Nat} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S))) (a : Apart s (ofR (R.ofQ 1))),
        R.Le (R.ofQ (invSucc cL)) (norm (zetaC j S s hs hS a))) :
    ∀ s : Cx, R.Eqv s.im (-Y) → R.Le (R.ofQ (invSucc 1)) s.re → R.Le s.re (R.ofQ s17) →
      ∀ {j S : Nat} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S))) (a : Apart s (ofR (R.ofQ 1))),
        R.Le (R.ofQ (invSucc cL)) (norm (zetaC j S s hs hS a)) := by
  intro s him hre1 hre2 j S hs hS a
  have hS' : R.Le (norm (conj s)) (R.ofQ (mq S)) := R.le_of_eqv_of_le (cj_norm s) hS
  have a' : Apart (conj s) (ofR (R.ofQ 1)) :=
    ⟨a.k, R.le_of_le_of_eqv a.bound (R.eqv_symm (R.eqv_trans (norm_respects (eqv_symm (cj_sub1 s))) (cj_norm _)))⟩
  have hσ : R.Le (R.ofQ 1 + R.ofQ (invSucc 15)) (s.re + R.ofQ (mq 4)) :=
    R.le_trans (cle (a := 1 + invSucc 15) (b := invSucc 1 + mq 4) (fun _ => rfl) (fun _ => rfl)
      (by unfold Q.Le invSucc mq ofInt; decide)) (R.add_le_add hre1 (R.le_refl _))
  have hc := HL (conj s) (R.eqv_trans (R.neg_respects him) (RE.eqv [Y] (e1 := .neg (.neg (.var 0))) (e2 := .var 0)
    fun v => by qringc)) hre1 hre2 (j := j) (S := S) hs hS' a'
  exact R.le_of_le_of_eqv hc (zetaC_norm_conj hs hS a hs hS' a' hσ)

/-! ## The theorem -/

/-- The error bound of `Cx.N_T_log` for `m` pieces, height bound `S_T` and piece constant `c'`. -/
abbrev nErr (m ST c' : Nat) : R :=
  ((((((((((R.ofQ (mq ((m + 1) * (zLg 15 (zN02 ST) c' + 2))) * (R.piHalf + R.piHalf) +
            R.ofQ (mq ((m + 1) * (zLg 15 (zN02 ST) c' + 2))) * (R.piHalf + R.piHalf)) + (R.piHalf + R.piHalf)) +
              (R.piHalf + R.piHalf)) + (R.piHalf + R.piHalf)) +
            (R.ofQ (mq 3) * (R.piHalf + R.piHalf) + R.ofQ (mq ((rhoK 1 * 2 + 2) + (rhoK 1 * 2 + 2))))))) +
          ((((((R.ofQ (mq ((m + 1) * (zLg 15 (zN02 ST) c' + 2))) * (R.piHalf + R.piHalf) +
            R.ofQ (mq ((m + 1) * (zLg 15 (zN02 ST) c' + 2))) * (R.piHalf + R.piHalf)) + (R.piHalf + R.piHalf)) +
              (R.piHalf + R.piHalf)) + (R.piHalf + R.piHalf)) +
            (R.ofQ (mq 3) * (R.piHalf + R.piHalf) + R.ofQ (mq ((rhoK 1 * 2 + 2) + (rhoK 1 * 2 + 2)))))))) + (R.ofQ (invSucc 15) + R.ofQ (invSucc 15)))

theorem ntK_ge (T : Nat) : T + 1 ≤ ntK T := by unfold ntK; omega
theorem ntK_m (T : Nat) : ntm + 1 ≤ ntK T := by unfold ntK; omega
theorem ntK_one (T : Nat) : 1 ≤ ntK T := by unfold ntK; omega
theorem ntK_mST (T : Nat) : 2 * ntm + 1 + 128 ≤ 256 * ntK T := by unfold ntK; omega

/-- **`N(T)` unconditionally.** For every Nat `T ≥ 2Z₀ + 5` there is a height `y_T = ½(T + y_C)`,
  `|y_C| ≤ 1/4`, such that the zero count `n` of `ξ` in `nRect x₂ y_T` (heights `|Im s| ≤ T + y_C`) is an
  integer with `|2πn − 2·Mn2| ≤ nErr`, with no hypotheses on `ξ` or `ζ`. -/
theorem N_T_uncond (T : Nat) (hT : 2 * Z0 + 5 ≤ T) :
    ∃ iy, iy ≤ zKc T ∧ ∃ (h1 : Q.Lt (invSucc 1 + -tp (ntm + 1)) (tp (ntm + 1))) (h2 : Q.Lt (-nyT T iy) (nyT T iy))
      (hM : (nRect (tp (ntm + 1)) (nyT T iy) h1 h2).Bd (ntK T)) (hY : Q.Le (invSucc 0) (nyT T iy)),
      ∃ n : Int, Eqv (xiCount hM (xiC (ntK T + ntK T) (ntK T)
          ((T + 6 + 1) * ((bpA_polyB (zK 7)).c * (T + 8) ^ (bpA_polyB (zK 7)).e) - 1 + zK 7)))
          (c2pi * ofR (R.ofQ (ofInt n))) ∧
        R.Le (R.abs ((R.ofQ 2 * R.pi) * R.ofQ (ofInt n) + -(Mn2 (nRect (tp (ntm + 1)) (nyT T iy) h1 h2) hY +
          Mn2 (nRect (tp (ntm + 1)) (nyT T iy) h1 h2) hY)))
          (nErr ntm (ntK T) ((T + 6 + 1) * ((bpA_polyB (zK 7)).c * (T + 8) ^ (bpA_polyB (zK 7)).e) - 1 + zK 7)) := by
  have hT5 : 5 ≤ T := Nat.le_trans (Nat.le_add_left 5 _) hT
  have hZT : Z0 + Z0 + 1 ≤ T := by generalize Z0 = z at hT; omega
  clear hT
  obtain ⟨iy, hiy, hline⟩ := zC_line hT5
  refine ⟨iy, hiy, ?_⟩
  -- the height
  have hq1 : Q.Le (-invSucc 3) (yC y0c (2 * zKc T - 1) iy) := yC_ge
  have hq2 : Q.Le (yC y0c (2 * zKc T - 1) iy) (invSucc 3) := yC_le (zKc_pos T) hiy
  generalize hqd : yC y0c (2 * zKc T - 1) iy = q at hq1 hq2 hline
  have hyT : nyT T iy = invSucc 1 * (mq T + q) := by unfold nyT; rw [hqd]
  rw [hyT]
  generalize hyd : invSucc 1 * (mq T + q) = yT
  have yy : Q.Eqv (yT + yT) (mq T + q) := hyd ▸ twice_half _
  have hh0 : Q.Le 0 (mq T + q) := Q.le_trans (ofInt_nonneg 0) (h_lo hq1 (Nat.le_trans (by decide : 0 + 1 ≤ 5) hT5))
  have hhZ : Q.Le (mq (Z0 + Z0)) (mq T + q) := h_lo hq1 hZT
  have hh2 : Q.Le (mq 2) (mq T + q) := h_lo hq1 (Nat.le_trans (by decide : 2 + 1 ≤ 5) hT5)
  have hhK : Q.Le (mq T + q) (mq (ntK T)) := h_hi hq2 (ntK_ge T)
  have hZy : Q.Le (mq Z0) yT := hyd ▸ half_ge hhZ
  have hyK : Q.Le yT (mq (ntK T)) := hyd ▸ half_le hh0 hhK
  have hy0 : Q.Le 0 yT := Q.le_trans (ofInt_nonneg Z0) hZy
  have hy1 : Q.Le (invSucc 0) yT := Q.le_trans (show Q.Le (invSucc 0) (mq Z0) from Q.le_trans (by unfold Q.Le invSucc mq ofInt; decide) Z0_ge8) hZy
  have hZx : Q.Le (mq Z0) (tp (ntm + 1)) := ntp_ge ntm_Z0
  have hxK : Q.Le (tp (ntm + 1)) (mq (ntK T)) := Q.le_trans (ntp_le ntm) (mq_le_of (ntK_m T))
  -- the line bounds at `2y_T`
  have HL : ∀ s : Cx, R.Eqv s.im (R.ofQ (yT + yT)) → R.Le (R.ofQ (invSucc 1)) s.re → R.Le s.re (R.ofQ s17) →
      ∀ {j S : Nat} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S))) (a : Apart s (ofR (R.ofQ 1))),
        R.Le (R.ofQ (invSucc ((T + 6 + 1) * ((bpA_polyB (zK 7)).c * (T + 8) ^ (bpA_polyB (zK 7)).e) - 1))) (norm (zetaC j S s hs hS a)) :=
    fun s him hr1 hr2 j S hs hS a => hline s (R.eqv_trans him (R.ofQ_eqv yy)) hr1 hr2 hs hS a
  have HLc := line_conj HL
  have h1 := x1_lt_x2 ntm
  have h2 : Q.Lt (-yT) yT := Q.lt_of_le_of_lt (qneg_le hy0) (Q.lt_of_lt_of_le (show Q.Lt (-0) (invSucc 0) by decide) hy1)
  have hM : (nRect (tp (ntm + 1)) yT h1 h2).Bd (ntK T) :=
    ⟨abs_x1 (ntK_m T), abs_x2 (ntK_m T), abs_neg_le hy0 hyK, abs_pos_le hy0 hyK⟩
  refine ⟨h1, h2, hM, hy1, ?_⟩
  have hlow := bd_low hZy hZx hyK hxK h1 h2 HL HLc
  have hn256 : 256 ≤ ntm := Nat.le_trans (Nat.mul_le_mul_left 256 Z0_pos) ntm_Z0
  have hTT : Q.Le (mq 2) (yT + yT) ∨ Q.Le (mq 2) (-(yT + yT)) := Or.inl (Q.le_of_le_of_eqv hh2 (Q.eqv_symm yy))
  have hTST : Q.Le (Q.abs (yT + yT)) (mq (ntK T)) :=
    abs_pos_le (Q.le_of_le_of_eqv hh0 (Q.eqv_symm yy)) (Q.le_of_eqv_of_le (Q.eqv_symm yy) hhK)
  have hTB : Q.Le (mq 2) (-yT + -yT) ∨ Q.Le (mq 2) (-(-yT + -yT)) :=
    Or.inr (Q.le_of_le_of_eqv hh2 (Q.eqv_symm (Q.eqv_trans (neg_sum_q yT) yy)))
  have hTSB : Q.Le (Q.abs (-yT + -yT)) (mq (ntK T)) :=
    Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_respects (negsum_q yT))) (abs_neg_le (Q.le_of_le_of_eqv hh0 (Q.eqv_symm yy))
      (Q.le_of_eqv_of_le (Q.eqv_symm yy) hhK))
  have hmST : 2 * ntm + 1 + 128 ≤ 256 * ntK T := ntK_mST T
  exact N_T_log (r := nRect (tp (ntm + 1)) yT h1 h2) hM (ntK_one T) _ hlow (abs_q (ntK_one T))
    (x1_lt_q ntm) (q_lt_x2 ntm) (x12_eqv _) (y_sum0 yT)
    (kB := 0) (kT := 0) (kR := 1) (e' := 0)
    (abs_neg_ge hy0 hy1) (Q.le_of_le_of_eqv hy1 (Q.eqv_symm (neg_neg_q yT))) (abs_neg_ge hy0 hZy)
    (abs_ge hy0 hy1) hy1 (abs_ge hy0 hZy) (x2_half hn256) (x2_half hn256) hZx
    (Q.le_trans (ntp_ge ntm_sig) (Q.le_add_of_nonneg_right (Q.le_trans (ofInt_nonneg Z0) hZx)))
    (ST := ntK T) (m := ntm) hTB hTSB hTT hTST hmST (Q.eqv_refl _)
    (fun i _ t => piece_low (Y := -R.ofQ (yT + yT)) hTB hTSB _ _ (xc_ha i)
      (R.eqv_trans (R.ofQ_eqv (negsum_q yT)) (R.eqv_symm (ofQ_neg_eqv _))) HLc t)
    (fun i _ t => piece_low (Y := R.ofQ (yT + yT)) hTT hTST _ _ (xc_ha i) (R.eqv_refl _) HL t) hy1

end Cx

end TDLean.Constructive

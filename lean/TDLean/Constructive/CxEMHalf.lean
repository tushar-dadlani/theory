/-
  TDLean.Constructive.CxEMHalf -- **`ζ` on `Re s ≥ ½` by a sharp Euler–Maclaurin bound** (W738, sharp Turing sides 21).

  `Cx.zseg_upper` bounds `ζ` along a Turing side by `z_EB ≍ S⁷` (`Cx.zetaE_bd`: every power by `2(n+1)⁴`, a tail that
  does not decay). Here, with `N₀ + 1 = 4^b`:
  * **`Cx.npow_half`**: `‖(n+1)^{−s}‖ ≤ 2/2^b` for `Re s ≥ ½`, `n + 1 ≥ 4^b`;
  * **`Cx.zsum_half`**: `‖Σ_{n < 4^b} (n+1)^{−s}‖ ≤ 6·2^b` (dyadic blocks `[4^i, 4^{i+1})`, `3·4^i` terms of size
    `≤ 2·2^{−i}` each; `Cx.dsum_block`);
  * **`Cx.zetaE_half`**: `‖ζ_E(s)‖ ≤ 6·2^b + 8(k+1)2^b + 2 + 2S + K(j+2) + 2` (`Cx.zHB`), the boundary term
    `4^{b(1−s)}/(s−1)` by `Cx.npow_bits` at `p = ½`, the tail decaying like `4^{−br}` (`Cx.emtail_bits`);
  * **`Cx.zseg_upperH`**: along a side at height `≤ H`, `‖ζ‖ ≤ zHB` with `2^b ≥ H + 4`, `13 b ≥ 2 lg(300(H+4)⁷)`
    (`r = 13/4`, `j = 6`, `K = 1`), and **`lg zHB ≤ b + 5`** (`Cx.lg_zHB`): `|ζ| ≲ H^{14/13}` instead of `H⁷`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEMBits
import TDLean.Constructive.CxZSideHi
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **`‖(n+1)^{−s}‖ ≤ 2/2^b`** for `Re s ≥ ½`, `4^b ≤ n + 1`. -/
theorem npow_half {s : Cx} (hs : R.Le (R.ofQ (invSucc 1)) s.re) (b : Nat) {n : Nat} (hn : 2 ^ (b + b) ≤ n + 1) :
    R.Le (norm (npow s n)) (R.ofQ (mq 2 * invSucc (2 ^ b - 1))) := by
  refine R.le_trans (norm_npow_le s n) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.rpow_anti hs n)) ?_)
  -- `e^{−½ log(n+1)} ≤ 1/2^b`
  have hg := lnat_ge_bits hn
  have h1 : R.Le (R.ofQ (mq b) * R.lnat 1) (R.ofQ (invSucc 1) * R.lnat n) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.lnat 1] (e1 := .mul (.const (mq b)) (.var 0))
      (e2 := .mul (.const (invSucc 1)) (.mul (.const (mq (b + b))) (.var 0))) fun v => ?_))
      (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) hg)
    simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring
  have hL : R.Le (R.ofQ (mq (2 ^ b))) (R.exp (R.ofQ (invSucc 1) * R.lnat n)) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm (R.exp_mul_lnat 1 b))) (R.exp_mono h1)
  have hP : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have he := expn_le_inv (x := R.ofQ (invSucc 1) * R.lnat n) (L := mq (2 ^ b)) (u := invSucc (2 ^ b - 1))
    (by unfold mq ofInt; show (0 : Int) < ((2 ^ b : Nat) : Int); omega) hL (by
      unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; rw [Nat.sub_add_cancel hP]; push_cast; omega)
  exact R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) he) (R.le_of_eqv (ofQ_mulE _ _))

/-- **A block of a partial sum**: `‖Σ_{M < n ≤ M + D} f n‖ ≤ D c` for terms `≤ c`. -/
theorem dsum_block {f : Nat → Cx} {c : R} (M : Nat) : ∀ D, (∀ n, M < n → n ≤ M + D → R.Le (norm (f n)) c) →
    R.Le (norm (dsum f (M + D) + -dsum f M)) (R.ofQ (mq D) * c)
  | 0, _ => R.le_of_eqv_of_le (norm_zero_eqv ⟨R.sub_self_eqv _, R.sub_self_eqv _⟩)
      (R.le_of_eqv (RE.eqv [c] (e1 := .const 0) (e2 := .mul (.const (mq 0)) (.var 0)) fun v => by qringc))
  | D + 1, h => by
    have ih := dsum_block M D fun n h1 h2 => h n h1 (by omega)
    have hl := h (M + D + 1) (by omega) (by omega)
    show R.Le (norm (dsum f (M + D) + f (M + D + 1) + -dsum f M)) _
    have e : Eqv (dsum f (M + D) + f (M + D + 1) + -dsum f M) ((dsum f (M + D) + -dsum f M) + f (M + D + 1)) :=
      ⟨RE.eqv [(dsum f (M + D)).re, (f (M + D + 1)).re, (dsum f M).re] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 2)))
          (e2 := .add (.add (.var 0) (.neg (.var 2))) (.var 1)) fun v => by qringc,
        RE.eqv [(dsum f (M + D)).im, (f (M + D + 1)).im, (dsum f M).im] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 2)))
          (e2 := .add (.add (.var 0) (.neg (.var 2))) (.var 1)) fun v => by qringc⟩
    refine R.le_of_eqv_of_le (norm_respects e) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add ih hl)
      (R.le_of_eqv ?_)))
    refine RE.eqv [c] (e1 := .add (.mul (.const (mq D)) (.var 0)) (.var 0)) (e2 := .mul (.const (mq (D + 1))) (.var 0))
      fun v => ?_
    simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den]
    push_cast; iring

/-- **The head on `Re s ≥ ½`**: `‖Σ_{n < 4^b} (n+1)^{−s}‖ ≤ 6·2^b`. -/
theorem zsum_half {s : Cx} (hs : R.Le (R.ofQ (invSucc 1)) s.re) :
    ∀ b, R.Le (norm (dsum (npow s) (2 ^ (b + b) - 1))) (R.ofQ (mq (6 * 2 ^ b)))
  | 0 => by
    show R.Le (norm (dsum (npow s) 0)) _
    exact R.le_trans (npow_half hs 0 (n := 0) (by decide)) (R.ofQ_le (by unfold Q.Le mq ofInt invSucc; decide))
  | b + 1 => by
    have ih := zsum_half hs b
    have hP : 1 ≤ 2 ^ b := Nat.one_le_two_pow
    have h4 : 2 ^ ((b + 1) + (b + 1)) = 2 ^ (b + b) * 4 := by
      rw [show (b + 1) + (b + 1) = (b + b) + 2 by omega, Nat.pow_add]
    have hQ : 2 ^ (b + b) = 2 ^ b * 2 ^ b := Nat.pow_add 2 b b
    have hQ1 : 1 ≤ 2 ^ (b + b) := Nat.one_le_two_pow
    have eN : 2 ^ ((b + 1) + (b + 1)) - 1 = (2 ^ (b + b) - 1) + 3 * 2 ^ (b + b) := by omega
    rw [eN]
    have hB := dsum_block (f := npow s) (c := R.ofQ (mq 2 * invSucc (2 ^ b - 1))) (2 ^ (b + b) - 1) (3 * 2 ^ (b + b))
      fun n h1 _ => npow_half hs b (by omega)
    generalize dsum (npow s) (2 ^ (b + b) - 1 + 3 * 2 ^ (b + b)) = A at hB ⊢
    generalize dsum (npow s) (2 ^ (b + b) - 1) = B at hB ih
    have e : Eqv A ((A + -B) + B) :=
      ⟨RE.eqv [A.re, B.re] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by qringc,
        RE.eqv [A.im, B.im] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by qringc⟩
    refine R.le_of_eqv_of_le (norm_respects e) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hB ih)
      (R.le_of_eqv ?_)))
    rw [hQ, Nat.pow_succ]
    obtain ⟨P, hP'⟩ : ∃ P, 2 ^ b = P + 1 := ⟨2 ^ b - 1, by omega⟩
    rw [hP', Nat.add_sub_cancel]
    refine RE.eqv [] (e1 := .add (.mul (.const (mq (3 * ((P + 1) * (P + 1))))) (.const (mq 2 * invSucc P)))
      (.const (mq (6 * (P + 1))))) (e2 := .const (mq (6 * ((P + 1) * 2)))) fun v => ?_
    simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring

/-- The bound of `Cx.zetaE_half`. -/
abbrev zHB (b k S K j : Nat) : Nat :=
  6 * 2 ^ b + 2 * 2 ^ (b + 1) * (2 * (k + 1)) + 1 * (2 * 2 ^ 0) + S * (2 * 2 ^ 0) + (K * (j + 2) + 2)

/-- **`ζ_E` on `Re s ≥ ½`, with `N₀ + 1 = 4^b`**: `‖ζ_E(s)‖ ≤ zHB`, the head `6·2^b` against the decaying tail
  `K(j+2) + 2`. -/
theorem zetaE_half {S k j b d K : Nat} {r : Q} {s : Cx} (hS : R.Le (norm s) (R.ofQ (mq S)))
    (hk : R.Le (R.ofQ (invSucc k)) (norm (s + -ofR (R.ofQ 1)))) (hN : S + 2 ≤ 2 ^ (b + b) + 1)
    (hs : R.Le (R.ofQ (invSucc 1)) s.re) (hr : Q.Le 0 r)
    (hσ : R.Le (R.ofQ 1 + R.ofQ (invSucc j) + R.ofQ r) (s.re + R.ofQ (mq 4))) (hd : Q.Le (mq d) (r * mq (b + b)))
    (hK : emK S k ≤ K * 2 ^ d) :
    R.Le (norm (zetaE (2 ^ (b + b) - 1) s ⟨k, hk⟩ (emtail_bits hS hk hN hr hσ hd hK)))
      (R.ofQ (mq (zHB b k S K j))) := by
  have h2a : 1 ≤ 2 ^ (b + b) := Nat.one_le_two_pow
  have hQ : 2 ^ (b + b) = 2 ^ b * 2 ^ b := Nat.pow_add 2 b b
  have hP : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have hs0 : R.Le (-(R.ofQ 0)) s.re :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; decide))
      (R.le_trans (R.ofQ_le (invSucc_nonneg 1)) hs)
  have hsm : R.Le (-(R.ofQ (invSucc 1))) (s + -ofR (R.ofQ 1)).re :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (invSucc 1))) (e2 := .add (.const (invSucc 1)) (.neg (.const 1)))
      fun v => by simp only [RE.ev]; unfold Q.Eqv invSucc; decide)) (R.add_le_add hs (R.le_refl _))
  have hsp : R.Le (-(R.ofQ 0)) (s + ofR (R.ofQ 1)).re :=
    R.le_trans hs0 (R.le_trans (R.le_of_eqv (RE.eqv [s.re] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qringc))
      (R.add_le_add (R.le_refl _) (R.ofQ_le (by decide))))
  have hn1 : 2 ^ (b + b) - 1 + 1 + 1 ≤ 2 ^ (b + b + 1) := by rw [Nat.pow_succ]; omega
  have t1 : R.Le (norm (zsum s (2 ^ (b + b) - 1))) (R.ofQ (mq (6 * 2 ^ b))) :=
    R.le_of_eqv_of_le (norm_respects (eqv_symm (dsum_npow s _))) (zsum_half hs b)
  have hc1 : Q.Le (invSucc 1 * mq (b + b + 1)) (mq (b + 1)) := by
    unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; omega
  have t2 : R.Le (norm (npow (s + -ofR (R.ofQ 1)) (2 ^ (b + b) - 1 + 1) * inv (s + -ofR (R.ofQ 1)) ⟨k, hk⟩))
      ((R.ofQ (mq 2) * R.ofQ (mq (2 ^ (b + 1)))) * R.ofQ (mq (2 * (k + 1)))) :=
    R.le_trans (norm_mul_le _ _) (rmul_le2 (npow_bits (invSucc_nonneg 1) hsm hn1 hc1) (inv_bdK ⟨k, hk⟩ rfl)
      (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (ofInt_nonneg _))) (norm_nonneg _))
  have t3 : R.Le (norm (ofR (R.ofQ (invSucc 1)) * npow s (2 ^ (b + b) - 1 + 1)))
      (R.ofQ (mq 1) * (R.ofQ (mq 2) * R.ofQ (mq (2 ^ 0)))) :=
    R.le_trans (norm_mul_le _ _) (rmul_le2 (norm_q_le1 (by unfold Q.Le Q.abs mq ofInt invSucc; decide))
      (npow_bits (p := 0) (by decide) hs0 hn1 (q0_mul_le _)) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))
  have t4 : R.Le (norm ((s * ofR (R.ofQ (invSucc 11))) * npow (s + ofR (R.ofQ 1)) (2 ^ (b + b) - 1 + 1)))
      ((R.ofQ (mq S) * R.ofQ (mq 1)) * (R.ofQ (mq 2) * R.ofQ (mq (2 ^ 0)))) :=
    R.le_trans (norm_mul_le _ _) (rmul_le2 (R.le_trans (norm_mul_le _ _) (rmul_le2 hS
      (norm_q_le1 (by unfold Q.Le Q.abs mq ofInt invSucc; decide)) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)))
      (npow_bits (p := 0) (by decide) hsp hn1 (q0_mul_le _)) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _))
        (R.ofQ_le (ofInt_nonneg _))) (norm_nonneg _))
  have t5 := dLim_bd (emtail_bits hS hk hN hr hσ hd hK)
  unfold zetaE
  refine R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add
    (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add t1 t2)) t3)) t4)) t5)
    (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .add (.add (.add (.add (.const (mq (6 * 2 ^ b)))
      (.mul (.mul (.const (mq 2)) (.const (mq (2 ^ (b + 1))))) (.const (mq (2 * (k + 1))))))
      (.mul (.const (mq 1)) (.mul (.const (mq 2)) (.const (mq (2 ^ 0))))))
      (.mul (.mul (.const (mq S)) (.const (mq 1))) (.mul (.const (mq 2)) (.const (mq (2 ^ 0))))))
      (.const (mq (K * (j + 2) + 2))))
    (e2 := .const (mq (zHB b k S K j))) fun v => by
      simp only [RE.ev]; unfold zHB; generalize 2 ^ b = A; generalize 2 ^ (b + 1) = C1
      unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt]; push_cast; iring

/-! ## Along a Turing side -/

/-- `d = lg(300(S+2)⁷)` for `S = H + 2`. -/
abbrev zdH (H : Nat) : Nat := lg2N (300 * (H + 2 + 2) ^ 7)

/-- `b = ⌈2d/13⌉`. -/
abbrev zbH (H : Nat) : Nat := (2 * zdH H + 12) / 13

/-- The pointwise bound along the side. -/
abbrev zUH (H : Nat) : Nat := zHB (zbH H) 0 (H + 2) 1 6

theorem emK0_le (S : Nat) : emK S 0 ≤ 300 * (S + 2) ^ 7 := by
  have hC : (S + 1) + (S * (S + 1) + S * (S + 1)) + 1 ≤ 3 * (S + 2) ^ 2 := by
    have m1 : S * (S + 1) ≤ (S + 2) * (S + 2) := Nat.mul_le_mul (by omega) (by omega)
    have m2 : 2 * (S + 2) ≤ (S + 2) * (S + 2) := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.pow_two]; omega
  unfold emK emCB; rw [eB1_eq]
  calc 2 * (0 + 1) * 2 * (5 * (((S + 1) + (S * (S + 1) + S * (S + 1)) + 1) * 5)) * (S + 2) ^ 5
      ≤ 2 * (0 + 1) * 2 * (5 * ((3 * (S + 2) ^ 2) * 5)) * (S + 2) ^ 5 :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hC)))
    _ = 300 * (S + 2) ^ 7 := by iring

/-- `S + 2 ≤ 2^b`. -/
theorem zbH_ge (H : Nat) : H + 2 + 2 ≤ 2 ^ zbH H := by
  have h1 : 300 * (H + 2 + 2) ^ 7 < 2 ^ zdH H := Nat.lt_log2_self
  have h2 : (H + 2 + 2) ^ 7 < 2 ^ zdH H := by have := Nat.one_le_pow 7 (H + 2 + 2) (by omega); omega
  have h3 : 2 * zdH H ≤ 13 * zbH H := by unfold zbH; omega
  have h4 : (H + 2 + 2) ^ 14 < 2 ^ (13 * zbH H) := by
    have e : (H + 2 + 2) ^ 14 = (H + 2 + 2) ^ 7 * (H + 2 + 2) ^ 7 := by rw [← Nat.pow_add]
    have e2 : 2 ^ (2 * zdH H) = 2 ^ zdH H * 2 ^ zdH H := by rw [Nat.two_mul, Nat.pow_add]
    calc (H + 2 + 2) ^ 14 = (H + 2 + 2) ^ 7 * (H + 2 + 2) ^ 7 := e
      _ < 2 ^ zdH H * 2 ^ zdH H := Nat.mul_lt_mul_of_lt_of_lt h2 h2
      _ = 2 ^ (2 * zdH H) := e2.symm
      _ ≤ 2 ^ (13 * zbH H) := Nat.pow_le_pow_right (by decide) h3
  have h5 : (H + 2 + 2) ^ 13 ≤ (H + 2 + 2) ^ 14 := Nat.pow_le_pow_right (by omega) (by omega)
  rcases Nat.lt_or_ge (2 ^ zbH H) (H + 2 + 2) with h | h
  · have h6 : (2 ^ zbH H) ^ 13 < (H + 2 + 2) ^ 13 := Nat.pow_lt_pow_left h (by decide)
    rw [← Nat.pow_mul, Nat.mul_comm] at h6
    omega
  · exact h

/-- **`lg zUH ≤ b + 5`**. -/
theorem lg_zUH (H : Nat) : lg2N (zUH H) ≤ zbH H + 5 := by
  have hg := zbH_ge H
  apply lg_lt (k := zbH H + 4)
  unfold zUH zHB
  rw [Nat.pow_succ, show zbH H + 4 + 1 = zbH H + 5 by omega, Nat.pow_add]
  generalize 2 ^ zbH H = P at hg ⊢
  omega

/-- **`lg zUH ≤ (14 lg(H + 4) + 32)/13 + 5`**. -/
theorem lg_zUH_le (H : Nat) : lg2N (zUH H) ≤ (14 * lg2N (H + 4) + 32) / 13 + 5 := by
  have h1 := lg_zUH H
  have m := lg2N_mul 300 ((H + 2 + 2) ^ 7)
  have p := lg2N_pow (H + 2 + 2) 7
  have c : lg2N 300 ≤ 9 := lg_lt (k := 8) (by decide)
  have e : H + 2 + 2 = H + 4 := by omega
  rw [e] at m p
  have hd : zdH H ≤ 7 * lg2N (H + 4) + 10 := by unfold zdH; rw [e]; omega
  unfold zbH at h1
  omega

section Seg
variable {h : Q} {H : Nat} (hh1 : Q.Le 1 h) (hhH : Q.Le (Q.abs h) (mq H))

include hh1 hhH in
/-- **`|ζ| ≤ zUH`** along the segment, by the sharp Euler–Maclaurin bound with `N₀ + 1 = 4^b`. -/
theorem zseg_upperH (x : R) : R.Le (norm (zseg h H hh1 hhH x)) (R.ofQ (mq (zUH H))) := by
  have hs := zsp_strip h x
  have hS := zsp_norm hhH x
  have hk := zsp_far hh1 x
  have hg := zbH_ge H
  have hN : H + 2 + 2 ≤ 2 ^ (zbH H + zbH H) + 1 := by
    have : 2 ^ zbH H ≤ 2 ^ (zbH H + zbH H) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hr : Q.Le 0 (mq 13 * invSucc 3) := Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)
  have hσ : R.Le (R.ofQ 1 + R.ofQ (invSucc 6) + R.ofQ (mq 13 * invSucc 3)) ((zsp h x).re + R.ofQ (mq 4)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.add (.const 1) (.const (invSucc 6))) (.const (mq 13 * invSucc 3)))
      (e2 := .const (1 + invSucc 6 + mq 13 * invSucc 3)) fun _ => Q.eqv_refl _)) (R.le_trans (R.ofQ_le
      (by unfold Q.Le invSucc mq ofInt; decide : Q.Le (1 + invSucc 6 + mq 13 * invSucc 3) (invSucc 1 + mq 4)))
      (R.le_trans (R.le_of_eqv (R.eqv_symm R.ofQ_add)) (R.add_le_add hs (R.le_refl _))))
  have hd : Q.Le (mq (zdH H)) (mq 13 * invSucc 3 * mq (zbH H + zbH H)) := by
    have h3 : 2 * zdH H ≤ 13 * zbH H := by unfold zbH; omega
    unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; omega
  have hK : emK (H + 2) 0 ≤ 1 * 2 ^ zdH H := by
    have := emK0_le (H + 2)
    have h1 : 300 * (H + 2 + 2) ^ 7 < 2 ^ zdH H := Nat.lt_log2_self
    omega
  have hb := zetaE_half (j := 6) hS hk hN hs hr hσ hd hK
  have he := zetaE_eqv_zetaC hs hS (zsp_apart hh1 x) (emtail_bits hS hk hN hr hσ hd hK)
  exact R.le_of_eqv_of_le (norm_respects he) hb

end Seg

/-- `u = ⌈(7/10) lg zUH⌉` at a Turing side of height `T`. -/
abbrev zUuH (T : Nat) : Nat := (7 * lg2N (zUH (T + 1)) + 9) / 10

theorem zUuH_ge (T : Nat) : Q.Le (mq (lg2N (zUH (T + 1))) * L2q) (mq (zUuH T)) := by
  have h : 7 * lg2N (zUH (T + 1)) ≤ 10 * zUuH T := by unfold zUuH; omega
  unfold Q.Le L2q mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; omega

/-- **The upper side by the sharp Euler–Maclaurin bound**: `∫_{½}^{17/10} log |ζ(σ + ih)| dσ ≤ u · 6/5`,
  `u = ⌈(7/10) lg zUH⌉` (pointwise `log |ζ| ≤ (7/10) lg zUH`, `Cx.zseg_upperH`). -/
theorem zeta_int_hiH {T iy : Nat} (hT : 5 ≤ T) (hiy : iy ≤ zKc T)
    (hl : ∀ x, R.Le (R.ofQ (invSucc (zLB T))) (norm (zseg (zHt T iy) (T + 1) (zHt_ge hT) (zHt_abs hT hiy) x)))
    {M : Nat} (hM1 : Q.Le (Q.abs (invSucc 1)) (mq M)) (hM2 : Q.Le (Q.abs s17) (mq M)) {ω : Nat → Nat}
    (hU : R.UCOn (logAbsU (zseg (zHt T iy) (T + 1) (zHt_ge hT) (zHt_abs hT hiy)) (zLB T)) M ω) :
    R.Le (R.integral hU hM1 hM2) (R.ofQ (mq (zUuH T)) * (R.ofQ s17 + -R.ofQ (invSucc 1))) := by
  have hpt : ∀ q, Q.Le (invSucc 1) q → Q.Le q s17 →
      R.Le (logAbsU (zseg (zHt T iy) (T + 1) (zHt_ge hT) (zHt_abs hT hiy)) (zLB T) (R.ofQ q))
        (R.ofQ (mq (zUuH T))) := fun q _ _ => by
    have hK := normSq_low (hl (R.ofQ q))
    have pb := R.posBound_of_ge _ hK
    have e : R.Eqv (R.logC (c2i (zLB T)) (normSq (zseg (zHt T iy) (T + 1) (zHt_ge hT) (zHt_abs hT hiy) (R.ofQ q))))
        (R.log _ pb) := R.log_respects _ _ (R.clamp_eqv hK)
    have hu := zseg_upperH (zHt_ge hT) (zHt_abs hT hiy) (R.ofQ q)
    have hy : R.Le (normSq (zseg (zHt T iy) (T + 1) (zHt_ge hT) (zHt_abs hT hiy) (R.ofQ q)))
        (R.ofQ (mq (zUH (T + 1) * zUH (T + 1)))) :=
      R.le_trans (normSq_le_norm_sq _) (R.le_of_le_of_eqv (rmul_le2 hu hu (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))
        (lq_mul_eqv _ _))
    have hq : Q.Le 0 qhalf := by unfold qhalf Q.Le; decide
    refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le hq) (R.le_of_eqv e)) (R.le_trans (half_log_le_lg pb hy)
      (R.le_trans (R.le_of_eqv (ofQ_mulE _ _)) (R.ofQ_le (zUuH_ge T))))
  have hmono := R.integral_mono' hU (R.ucOn_constR (R.ofQ (mq (zUuH T))) M) hM1 hM2 q_half_le_s17 hpt
  exact R.le_trans hmono (R.le_of_eqv (R.integral_constR _ q_half_le_s17 hM1 hM2))

/-- `lg zUH(T + 1) ≤ (14L + 32)/13 + 5`, `L = lg(T + 8)`. -/
theorem lg_zUH_T (T : Nat) : lg2N (zUH (T + 1)) ≤ (14 * lg2N (T + 8) + 32) / 13 + 5 := by
  have h := lg_zUH_le (T + 1)
  have l : lg2N (T + 1 + 4) ≤ lg2N (T + 8) := lg2N_mono (by omega)
  omega

end Cx

end TDLean.Constructive

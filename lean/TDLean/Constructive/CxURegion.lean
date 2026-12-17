/-
  TDLean.Constructive.CxURegion -- **W373: the region `σ ≥ 1 − c/log T` as a Newman region**.

  * `Cx.G_conj_norm`: `|G(s̄)| = |G(s)|`, `G = 1 + (s − 1)η`;
  * `Cx.G_right`: right of `1 + 1/(j+1)`, away from the real axis, `|G| ≥ 1/(2(2j+6))` (from `|ζ| ≥ 1/(2j+6)`);
  * `Cx.zone_hi`: a point within `1/8` of `Re = 1` and `11/20` of `T₁` is in the zone at `T₁`;
  * `Cx.MmR16_mono`, `Cx.lamR_anti`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaRegionW
import TDLean.Constructive.CxEFConj
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem G_conj_alg (s e : Cx) : Eqv (conj (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * e))
    (ofR (R.ofQ 1) + (conj s + -ofR (R.ofQ 1)) * conj e) :=
  eqv_trans (cj_add _ _) (add_respects (cj_ofR _) (eqv_trans (cj_mul _ _) (mul_respects
    (eqv_trans (cj_add _ _) (add_respects (eqv_refl _) (eqv_trans (cj_neg _) (neg_respects (cj_ofR _))))) (eqv_refl _))))

/-- **`|G(s̄)| = |G(s)|`.** -/
theorem G_conj_norm {S : Nat} {s : Cx} (hs : ZStrip 1 s) (hS : R.Le (norm s) (R.ofQ (mq S)))
    (hs' : ZStrip 1 (conj s)) (hS' : R.Le (norm (conj s)) (R.ofQ (mq S))) :
    R.Eqv (norm (ofR (R.ofQ 1) + (conj s + -ofR (R.ofQ 1)) * eta 1 S (conj s) hs' hS'))
      (norm (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * eta 1 S s hs hS)) :=
  R.eqv_trans (norm_respects (eqv_symm (eqv_trans (G_conj_alg s _) (add_respects (eqv_refl _)
    (mul_respects (eqv_refl _) (eta_conj hs hS hs' hS')))))) (cj_norm _)

/-- **Right of `1 + 1/(j+1)`**: `|G| ≥ 1/(2(2j+6))` where `|s − 1| ≥ 1`. -/
theorem G_right {j S : Nat} {s : Cx} (hj : ZHalf j s) (hk : R.Le (R.ofQ 1) (norm (s + -ofR (R.ofQ 1))))
    (hs : ZStrip 1 s) (hS : R.Le (norm s) (R.ofQ (mq S))) :
    R.Le (R.ofQ (invSucc (2 * (j + 2) + 2 - 1) * invSucc 1))
      (norm (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * eta 1 S s hs hS)) := by
  have hk0 : R.Le (R.ofQ (invSucc 0)) (norm (s + -ofR (R.ofQ 1))) := R.le_trans (R.ofQ_le (by decide)) hk
  have hz := zeta_lower_mu hj
  have lo : R.Le (R.ofQ (invSucc (2 * (j + 2) + 2 - 1) * invSucc 1)) (norm ((s + -ofR (R.ofQ 1)) * zeta j s hj)) :=
    G_low (by simp only [invSucc]; decide) hk hz
  have z1 : Eqv (zeta j s hj) (inv (s + -ofR (R.ofQ 1)) ⟨0, hk0⟩ + eta 1 S s hs hS) :=
    zeta_eqv_zetaC hj hs hS ⟨0, hk0⟩
  have z2 : Eqv ((s + -ofR (R.ofQ 1)) * zeta j s hj) (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * eta 1 S s hs hS) :=
    eqv_trans (mul_respects (eqv_refl _) z1) (eqv_trans (ge_alg _ _ _) (add_respects (mul_inv _ _) (eqv_refl _)))
  exact R.le_of_le_of_eqv lo (norm_respects z2)

/-- **The zone at `T₁`** for `|Re s − 1| ≤ 1/8`, `|Im s − T₁| ≤ 11/20`. -/
theorem zone_hi {T1 : Nat} (hT : 6 ≤ T1) {s : Cx} (hre : R.Le (R.abs (s.re + -R.ofQ 1)) (R.ofQ q18))
    (him : R.Le (R.abs (s.im + -R.ofQ (mq T1))) (R.ofQ qH)) : Zone T1 s := by
  have hy := abs_seq_le s.im 999
  have hy' : R.Le (R.abs (s.im + -R.ofQ (s.im.seq 999))) (R.ofQ (invSucc 999)) :=
    R.le_of_eqv_of_le (R.eqv_trans (R.abs_respects (RE.eqv [s.im, R.ofQ (s.im.seq 999)] (e1 := .add (.var 0) (.neg (.var 1)))
      (e2 := .neg (.add (.var 1) (.neg (.var 0)))) fun v => by qr2)) (R.abs_neg_eqv _)) hy
  have lo := lo_of_absQ him
  have hi := hi_of_absQ him
  have r1 : Q.Le (mq T1 + -qZ65) (s.im.seq 999) := by
    refine R.ofQ_le_reflect (R.le_trans (R.ofQ_le (show Q.Le (mq T1 + -qZ65) ((mq T1 + -qH) + -invSucc 999) by
      unfold Q.Le mq ofInt qZ65 qH invSucc; simp only [add_num, add_den, neg_num, neg_den]; push_cast; omega))
      (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const ((mq T1 + -qH) + -invSucc 999))
        (e2 := .add (.const (mq T1 + -qH)) (.neg (.const (invSucc 999)))) fun _ => Q.eqv_refl _))
        (R.le_trans (R.add_le_add lo (R.neg_le_neg (R.le_trans (R.le_abs_self' _) hy'))) (R.le_of_eqv (RE.eqv [s.im]
          (e1 := .add (.var 0) (.neg (.add (.var 0) (.neg (.const (s.im.seq 999)))))) (e2 := .const (s.im.seq 999))
          fun v => by qr2)))))
  have r2 : Q.Le (s.im.seq 999) (mq T1 + qZ65) := by
    refine R.ofQ_le_reflect (R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [s.im]
      (e1 := .const (s.im.seq 999)) (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.const (s.im.seq 999))))))
      fun v => by qr2)) (R.add_le_add hi (R.le_trans (R.neg_le_neg (R.neg_abs_le_self' _)) (R.le_of_eqv (RE.eqv [R.abs (s.im + -R.ofQ (s.im.seq 999))]
        (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun v => by qr2))))) (R.le_trans (R.add_le_add (R.le_refl _) hy')
      (R.le_trans (R.le_of_eqv R.ofQ_add) (R.ofQ_le (by
        unfold Q.Le mq ofInt qZ65 qH invSucc; simp only [add_num, add_den]; push_cast; omega)))))
  refine zone_of_w hT (σ0 := 1) (y0 := s.im.seq 999) (Q.le_refl 1) (by decide) r1 r2 ?_
  change R.Le (R.abs (s.re + -R.ofQ 1) + R.abs (s.im + -R.ofQ (s.im.seq 999))) _
  exact R.le_trans (R.add_le_add hre hy') (R.le_trans (R.le_of_eqv R.ofQ_add) (R.ofQ_le (by unfold q18 invSucc Q.Le; decide)))

theorem MmR16_mono (a b : Nat) {T T' : Nat} (h : T ≤ T') : MmR16 a b T ≤ MmR16 a b T' := by
  have := MmL_mono a b C0n (blen_mono (show 2 * T + 16 ≤ 2 * T' + 16 by omega))
  unfold MmR16 MmW; omega

theorem lamR_anti {M M' : Nat} (C : Nat) (h : M ≤ M') : Q.Le (lamR M' C) (lamR M C) := by
  have g : Q.Le (gMz M') (gMz M) :=
    Q.mul_le_mul (invSucc_nonneg _) (invSucc_anti (by omega)) (invSucc_nonneg 1) (Q.le_refl _)
  have g0 : Q.Le 0 (gMz M') := Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _)
  have t1 := Q.mul_le_mul g0 g (invSucc_nonneg 1) (Q.le_refl (invSucc 1))
  have t2 := Q.mul_le_mul (Q.mul_nonneg g0 (invSucc_nonneg 1)) t1 (invSucc_nonneg (2 * C)) (Q.le_refl _)
  exact Q.mul_le_mul (Q.mul_nonneg (Q.mul_nonneg g0 (invSucc_nonneg 1)) (invSucc_nonneg _)) t2 (invSucc_nonneg 1) (Q.le_refl _)

/-! ### The region -/

/-- The width at height `T`. -/
abbrev δU (a b T0 T : Nat) : Q := zδ (T0 + 2) * invSucc (MmR16 a b (T + 1) + zA T)

/-- **The region** `[1 − δ_U, 3] × [−T, T]`. -/
abbrev URg (a b T0 T : Nat) (s : Cx) : Prop :=
  (R.Le (R.ofQ (1 + -δU a b T0 T)) s.re ∧ R.Le s.re (R.ofQ (mq 3))) ∧ R.Le (R.abs s.im) (R.ofQ (mq T))

/-- The denominator of `λ` at the top line, and that of the bound right of the region. -/
abbrev KLm (a b T : Nat) : Nat := (2 * (MmR16 a b (T + 1) + 2) + 2) * 2 * 2 * (2 * (Cbd 34 + 1) + 1) * 2
abbrev Kr (a b T : Nat) : Nat := (2 * (4 * MmR16 a b (T + 1) + 3 + 2) + 2) * 2
/-- **The apartness constant.** -/
abbrev KU (a b T0 T : Nat) : Nat := zrK (T0 + 2) + KLm a b T + Kr a b T

theorem δU_le_inv (a b T0 T : Nat) : Q.Le (δU a b T0 T) (invSucc (MmR16 a b (T + 1) + zA T)) := by
  have h := Q.mul_le_mul (zδ_nonneg (T0 + 2)) (Q.le_trans (zδ_le_eighth (T0 + 2)) (invSucc_le_one 7))
    (invSucc_nonneg (MmR16 a b (T + 1) + zA T)) (Q.le_refl (invSucc (MmR16 a b (T + 1) + zA T)))
  refine Q.le_trans h (Q.le_of_eqv ?_)
  unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring

theorem δU_le_z (a b T0 T : Nat) : Q.Le (δU a b T0 T) (zδ (T0 + 2)) := by
  have h := Q.mul_le_mul (zδ_nonneg _) (Q.le_refl (zδ (T0 + 2))) (invSucc_nonneg _)
    (invSucc_le_one (MmR16 a b (T + 1) + zA T))
  refine Q.le_trans h (Q.le_of_eqv ?_)
  unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring

theorem δU_le_m (a b T0 T : Nat) : Q.Le (δU a b T0 T) (invSucc (MmR16 a b (T + 1))) :=
  Q.le_trans (δU_le_inv a b T0 T) (invSucc_anti (Nat.le_add_right _ _))

theorem δU_le_a (a b T0 T : Nat) : Q.Le (δU a b T0 T) (invSucc (zA T)) :=
  Q.le_trans (δU_le_inv a b T0 T) (invSucc_anti (Nat.le_add_left _ _))

theorem urg_re_lo {a b T0 T : Nat} {s : Cx} (h : URg a b T0 T s) (q : Q) (hq : Q.Le q (1 + -invSucc 7)) :
    R.Le (R.ofQ q) s.re :=
  R.le_trans (R.ofQ_le (Q.le_trans hq (Q.add_le_add (Q.le_refl _) (zqneg_le (Q.le_trans (δU_le_z a b T0 T)
    (zδ_le_eighth _)))))) h.1.1

theorem urg_edom {a b T0 T : Nat} {s : Cx} (h : URg a b T0 T s) : EDom 1 (T + 4) s := by
  have hre := urg_re_lo h (invSucc 1) (by unfold Q.Le invSucc; decide)
  refine ⟨hre, ?_⟩
  have h0 : R.Le (R.ofQ 0) s.re := R.le_trans (R.ofQ_le (invSucc_nonneg 1)) hre
  refine R.le_trans (R.add_le_add (R.le_trans (R.le_of_eqv (R.abs_of_nonneg h0)) h.1.2) h.2) ?_
  exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq 3)) (.const (mq T))) (e2 := .const (mq (3 + T)))
    fun v => by qr2)) (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (by omega))))

theorem urg_rhalf {a b T0 T : Nat} {s : Cx} (h : URg a b T0 T s) : RHalf 3 s :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc 1)) (.const (invSucc 3)))
    (e2 := .const (invSucc 1 + invSucc 3)) fun _ => Q.eqv_refl _))
    (urg_re_lo h _ (by unfold Q.Le invSucc; decide))

theorem urg_half {a b T0 T : Nat} {s : Cx} (h : URg a b T0 T s) : R.Le (R.ofQ (invSucc 1)) (norm s) :=
  R.le_trans (urg_re_lo h (invSucc 1) (by unfold Q.Le invSucc; decide))
    (R.le_trans (R.le_abs_self' _) (abs_re_le s))

theorem q_read1 (M : Nat) : Q.Le (1 + invSucc (2 * M + 1) + invSucc (8 * M + 8)) (1 + invSucc M) := by
  unfold Q.Le invSucc; simp only [add_num, add_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
  push_cast
  have h : (0 : Int) ≤ (M : Int) * M := Int.mul_nonneg (by omega) (by omega)
  have h3 : (0 : Int) ≤ (M : Int) * M * M := Int.mul_nonneg h (by omega)
  revert h h3; iring_nf; intro h h3; omega

theorem q_read2 (M : Nat) : Q.Le (1 + invSucc (4 * M + 3)) (1 + invSucc (2 * M + 1) + -invSucc (8 * M + 8)) := by
  unfold Q.Le invSucc; simp only [add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]
  push_cast
  have h : (0 : Int) ≤ (M : Int) * M := Int.mul_nonneg (by omega) (by omega)
  have h3 : (0 : Int) ≤ (M : Int) * M * M := Int.mul_nonneg h (by omega)
  revert h h3; iring_nf; intro h h3; omega

theorem lamR_ge (M C : Nat) : Q.Le (invSucc ((2 * (M + 2) + 2) * 2 * 2 * (2 * C + 1) * 2)) (lamR M C) := by
  unfold lamR gMz Q.Le invSucc; simp only [mul_num, mul_den]; push_cast; iring_nf; omega

theorem gR_ge (j : Nat) : Q.Le (invSucc ((2 * (j + 2) + 2) * 2)) (invSucc (2 * (j + 2) + 2 - 1) * invSucc 1) := by
  unfold Q.Le invSucc; simp only [mul_num, mul_den]; push_cast; iring_nf; omega

theorem Kr_mono {m1 m2 : Nat} (h : m1 ≤ m2) : (2 * (4 * m1 + 3 + 2) + 2) * 2 ≤ (2 * (4 * m2 + 3 + 2) + 2) * 2 := by omega

theorem MmR16_ge7 (a b T : Nat) : 7 ≤ MmR16 a b T := Nat.le_trans (by decide : 7 ≤ 27) (Nat.le_add_left 27 _)

theorem q_m18 {M : Nat} (h : 7 ≤ M) : Q.Le (1 + -q18) (1 + -invSucc M) ∧ Q.Le (1 + invSucc M) (1 + q18) := by
  constructor <;> (unfold Q.Le q18 invSucc; simp only [add_num, add_den, neg_num, neg_den,
    show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega)

set_option maxHeartbeats 4000000 in
/-- **`G` apart from `0` at the positive heights past the threshold.** -/
theorem urg_apart_pos (a b : Nat) (hdeg : ∀ S, bpD (S + 2) S ≤ a * blen (S + 2) + b) {T0 T : Nat} (hT0 : 6 ≤ T0)
    (hb0 : 2 * blen (4 * CcZ a b C0n) + 32 ≤ blen (T0 + 8))
    (hbW : 2 * blen (4 * CcW a b C0n (Cbd 34 + 1)) + 32 ≤ blen (T0 + 8)) {s : Cx} (h : URg a b T0 T s)
    (hpos : R.Le (R.ofQ (mq T0)) s.im) :
    R.Le (R.ofQ (invSucc (KLm a b T + Kr a b T)))
      (norm (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * eta 1 (T + 4) s (urg_edom h).1 (urg_edom h).2)) := by
  obtain ⟨g1, g2⟩ := round_near (by omega) hpos
  generalize rnd (s.im.seq 999) = T1 at g1 g2
  have him := abs_sub_le_Q g1 g2
  have hT01 : T0 ≤ T1 := by
    have q := R.ofQ_le_reflect (R.le_trans hpos g2)
    unfold Q.Le mq ofInt at q; simp only [qH, add_num, add_den] at q; push_cast at q; omega
  have hT1T : T1 ≤ T + 1 := by
    have q := R.ofQ_le_reflect (R.le_trans g1 (R.le_trans (R.le_abs_self' _) h.2))
    unfold Q.Le mq ofInt at q; simp only [qH, add_num, add_den, neg_num, neg_den] at q; push_cast at q; omega
  have hT1' : 6 ≤ T1 := Nat.le_trans hT0 hT01
  have hb0' : 2 * blen (4 * CcZ a b C0n) + 32 ≤ blen (T1 + 8) := Nat.le_trans hb0 (blen_mono (Nat.add_le_add_right hT01 8))
  have hbW' : 2 * blen (4 * CcW a b C0n (Cbd 34 + 1)) + 32 ≤ blen (T1 + 8) :=
    Nat.le_trans hbW (blen_mono (Nat.add_le_add_right hT01 8))
  have hMm := MmR16_mono a b hT1T
  have hM7 := MmR16_ge7 a b T1
  have hre1 : R.Le (R.ofQ (1 + -invSucc (MmR16 a b T1))) s.re :=
    R.le_trans (R.ofQ_le (Q.add_le_add (Q.le_refl 1) (zqneg_le (Q.le_trans (δU_le_m a b T0 T) (invSucc_anti hMm))))) h.1.1
  cases (inferInstance : Decidable (Q.Le (s.re.seq (8 * MmR16 a b T1 + 8)) (1 + invSucc (2 * MmR16 a b T1 + 1)))) with
  | isTrue hr =>
    have hre2 : R.Le s.re (σM (MmR16 a b T1)) :=
      R.le_trans (rhiN s.re _) (R.le_trans (R.ofQ_le (Q.le_trans (Q.add_le_add hr (Q.le_refl _)) (q_read1 _)))
        (R.le_of_eqv (R.eqv_symm R.ofQ_add)))
    have hq := q_m18 hM7
    have habs : R.Le (R.abs (s.re + -R.ofQ 1)) (R.ofQ q18) :=
      abs_sub_le_Q (R.le_trans (R.ofQ_le hq.1) hre1) (R.le_trans hre2 (R.le_trans (R.le_of_eqv R.ofQ_add) (R.ofQ_le hq.2)))
    have hz := zone_hi hT1' habs him
    have r := zeta_region_gen_w a b hdeg hT1' hb0' hbW' hz hre1 hre2 him
    have e := eta_eqv hz.hs hz.hS (urg_edom h).1 (urg_edom h).2 (eqv_refl s)
    refine R.le_trans (R.ofQ_le ?_) (R.le_of_le_of_eqv r (norm_respects (add_respects (eqv_refl _) (mul_respects (eqv_refl _) e))))
    exact Q.le_trans (invSucc_anti (Nat.le_add_right _ _)) (Q.le_trans (lamR_ge _ _) (lamR_anti _ hMm))
  | isFalse hr =>
    have hlt := Q.lt_of_not_le hr
    have hj : ZHalf (4 * MmR16 a b T1 + 3) s :=
      R.le_trans (R.le_of_eqv R.ofQ_add) (R.le_trans (R.ofQ_le (Q.le_trans (q_read2 _)
        (Q.add_le_add (Q.le_of_lt hlt) (Q.le_refl _)))) (rloN s.re _))
    have h1T : Q.Le 1 (mq T0) := by
      unfold Q.Le mq ofInt; simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega
    have hk : R.Le (R.ofQ 1) (norm (s + -ofR (R.ofQ 1))) := by
      refine R.le_trans (R.ofQ_le h1T) (R.le_trans hpos (R.le_trans (R.le_abs_self' _) ?_))
      refine R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [s.im] (e1 := .var 0) (e2 := .add (.var 0) (.neg (.const 0)))
        fun v => by qr2))) (norm_ge_im (s + -ofR (R.ofQ 1)))
    have r := G_right hj hk (urg_edom h).1 (urg_edom h).2
    refine R.le_trans (R.ofQ_le ?_) r
    exact Q.le_trans (invSucc_anti (Nat.le_add_left _ _)) (Q.le_trans (invSucc_anti (Kr_mono hMm)) (gR_ge _))

theorem abs_from_read {y : R} {q : Q} (h : Q.Le (Q.abs (y.seq 999)) q) : R.Le (R.abs y) (R.ofQ (q + invSucc 999)) := by
  have a := abs_seq_le y 999
  refine R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [y, R.ofQ (y.seq 999)] (e1 := .var 0)
    (e2 := .add (.var 1) (.neg (.add (.var 1) (.neg (.var 0))))) fun v => by qr2))) (R.le_trans (R.abs_add_le _ _)
    (R.le_trans (R.add_le_add (R.le_of_eqv_of_le (R.abs_ofQ_eqv _) (R.ofQ_le h)) (R.le_of_eqv_of_le (R.abs_neg_eqv _) a))
      (R.le_of_eqv R.ofQ_add)))

theorem le_kU {x y z : Nat} : y + z ≤ x + y + z := by omega

theorem urg_conj {a b T0 T : Nat} {s : Cx} (h : URg a b T0 T s) : URg a b T0 T (conj s) :=
  ⟨h.1, R.le_of_eqv_of_le (R.abs_neg_eqv _) h.2⟩

theorem q_read_hi {x : Q} {T0 : Nat} (h : ¬ Q.Le x (mq (T0 + 1))) : Q.Le (mq T0) (x + -invSucc 999) := by
  have := Q.lt_of_not_le h
  unfold Q.Lt Q.Le mq ofInt invSucc at *
  simp only [add_num, add_den, neg_num, neg_den] at *
  push_cast at *
  have hd := x.den_pos
  iring_nf at *; omega

theorem q_read_lo {x : Q} {T0 : Nat} (h : ¬ Q.Le (-mq (T0 + 1)) x) : Q.Le (x + invSucc 999) (-mq T0) := by
  have := Q.lt_of_not_le h
  unfold Q.Lt Q.Le mq ofInt invSucc at *
  simp only [add_num, add_den, neg_num, neg_den] at *
  push_cast at *
  have hd := x.den_pos
  iring_nf at *; omega

theorem q_read_mid {T0 : Nat} : Q.Le (mq (T0 + 1) + invSucc 999) (mq (T0 + 2)) := by
  unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den]; push_cast; omega

theorem zrK_le_KU (a b T0 T : Nat) : zrK (T0 + 2) ≤ KU a b T0 T :=
  Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)

set_option maxHeartbeats 4000000 in
/-- **`G` is apart from `0` on the region.** -/
theorem urg_apart (a b : Nat) (hdeg : ∀ S, bpD (S + 2) S ≤ a * blen (S + 2) + b) {T0 T : Nat} (hT0 : 6 ≤ T0)
    (hb0 : 2 * blen (4 * CcZ a b C0n) + 32 ≤ blen (T0 + 8))
    (hbW : 2 * blen (4 * CcW a b C0n (Cbd 34 + 1)) + 32 ≤ blen (T0 + 8)) (s : Cx) (h : URg a b T0 T s) :
    R.Le (R.ofQ (invSucc (KU a b T0 T)))
      (norm (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * eta 1 (T + 4) s (urg_edom h).1 (urg_edom h).2)) := by
  cases (inferInstance : Decidable (Q.Le (s.im.seq 999) (mq (T0 + 1)))) with
  | isFalse hA =>
    have hpos : R.Le (R.ofQ (mq T0)) s.im := R.le_trans (R.ofQ_le (q_read_hi hA)) (rlo s.im)
    exact R.le_trans (R.ofQ_le (invSucc_anti le_kU)) (urg_apart_pos a b hdeg hT0 hb0 hbW h hpos)
  | isTrue hA =>
    cases (inferInstance : Decidable (Q.Le (-mq (T0 + 1)) (s.im.seq 999))) with
    | isFalse hB =>
      have hc := urg_conj h
      have hpos : R.Le (R.ofQ (mq T0)) (conj s).im := by
        change R.Le _ (-s.im)
        exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq T0)) (e2 := .neg (.const (-mq T0))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [neg_num, neg_den]; iring))
          (R.neg_le_neg (R.le_trans (rhi s.im) (R.ofQ_le (q_read_lo hB))))
      have r := urg_apart_pos a b hdeg hT0 hb0 hbW hc hpos
      have e := G_conj_norm (urg_edom h).1 (urg_edom h).2 (urg_edom hc).1 (urg_edom hc).2
      exact R.le_trans (R.ofQ_le (invSucc_anti le_kU)) (R.le_of_le_of_eqv r e)
    | isTrue hB =>
      have him : R.Le (R.abs s.im) (R.ofQ (mq (T0 + 2))) :=
        abs_le_bothQ (R.le_trans (R.ofQ_le (Q.le_trans (Q.neg_le_neg' q_read_mid) (Q.le_of_eqv ?_)))
          (R.le_trans (R.ofQ_le (Q.add_le_add hB (Q.le_refl (-invSucc 999)))) (rlo s.im)))
          (R.le_trans (rhi s.im) (R.le_trans (R.ofQ_le (Q.add_le_add hA (Q.le_refl _))) (R.ofQ_le q_read_mid)))
      · have hZ : ZRg (T0 + 2) s := ⟨⟨R.le_trans (R.ofQ_le (Q.add_le_add (Q.le_refl 1) (zqneg_le (δU_le_z a b T0 T)))) h.1.1,
          h.1.2⟩, him⟩
        have w := zrg_apart (T0 + 2) s hZ
        have e := eta_eqv (zrg_edom (T0 + 2) hZ).1 (zrg_edom (T0 + 2) hZ).2 (urg_edom h).1 (urg_edom h).2 (eqv_refl s)
        exact R.le_trans (R.ofQ_le (invSucc_anti (zrK_le_KU a b T0 T)))
          (R.le_of_le_of_eqv w (norm_respects (add_respects (eqv_refl _) (mul_respects (eqv_refl _) e))))
      · unfold Q.Eqv invSucc; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring

/-- **The region `σ ≥ 1 − c/log T` as a Newman region.** -/
def uReg (a b T0 T : Nat) (hdeg : ∀ S, bpD (S + 2) S ≤ a * blen (S + 2) + b) (hT0 : 6 ≤ T0)
    (hb0 : 2 * blen (4 * CcZ a b C0n) + 32 ≤ blen (T0 + 8))
    (hbW : 2 * blen (4 * CcW a b C0n (Cbd 34 + 1)) + 32 ≤ blen (T0 + 8)) : NReg :=
  ⟨URg a b T0 T, T + 4, KU a b T0 T, fun _ h => urg_edom h, fun _ h => urg_rhalf h, fun _ h => urg_half h,
    fun s h => urg_apart a b hdeg hT0 hb0 hbW s h⟩

end Cx




end TDLean.Constructive

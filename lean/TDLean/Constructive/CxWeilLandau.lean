/-
  TDLean.Constructive.CxWeilLandau -- **W873: `ζ` bounds on Landau lines and their reflections, for the Weil contour**
  (move 7, stage 3, item 5).

  On a Landau line `Im s = y_s` (`Cx.top_line_full`, boxes `Cx.boxG_edom 3 W 0`) with `|ζ| ≥ 1/(c+1)` (`HLine`) and
  `2‖G′/G‖ ≤ B` on `1/2 ≤ Re s ≤ 9/8`:

  * `Cx.lineGT`: `|G(p)| ≥ 1/(cmW 1 (cmW 0 c) + 1)` (`G = (s − 1)ζ`, `|s − 1| ≥ 1`);
  * `Cx.lineZ`: at `p` on the line, `|ζ(p)| ≥ 1/(Kg+1)(T+5)` and `‖ζ′/ζ(p)‖ ≤ B + 2` (`Cx.zeta_from_GT`);
  * `Cx.lineZc`: the same at the conjugate point `p̄` (`Cx.GT_conj`, `Cx.conj_quot`);
  * `Cx.topB_le`, `Cx.kl_core`, `Cx.tbn_lin`: `TopB(2k+3) + 2 + ‖Λ‖ ≤ K (k+1)²` from `Cx.qLL_quad` (W872);
  * `Cx.zlowL`, `Cx.zldL`: on `1/2 ≤ Re s ≤ 9/8` from the line (and its reflection), on `9/8 ≤ Re s ≤ 3/2` from
    `Cx.zeta_lower` and `ζ′/ζ = −Λ` (`Cx.Lam_le`);
  * **`Cx.zside_exists`**: `∃ K, ∀ k ≥ 1, Nonempty (ZSide k K)` (W871): good heights for `ζ` in every unit interval;
  * **`Cx.weil_explicit`**: the unconditional Weil explicit formula along good heights:
    `∃ K, ∀ n, ∀ k ≥ kW n, ∃ G : WSide k (KZw K), ‖∮_{∂R_{y_G}} tfW ξ′/ξ − 2i·WArith‖ ≤ (8 + 16K_F + 4·CW·KZw K)/(n+1)`.

  Nothing here is progress on RH.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWeilBudget
import TDLean.Constructive.CxEFTopLine
import TDLean.Constructive.CxEFRightLogd
import TDLean.Constructive.CxEFPsiL
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

abbrev hwL (W : Nat) : Q.Le 0 (mq W) := ofInt_nonneg W
abbrev hbL (W : Nat) := boxG_edom 3 W 0

theorem ofQmulW (a b : Q) : R.Eqv (R.ofQ (a * b)) (R.ofQ a * R.ofQ b) :=
  RE.eqv [] (e1 := .const (a * b)) (e2 := .mul (.const a) (.const b)) fun _ => Q.eqv_refl _

theorem half_leW {a B : R} (ha : R.Le (R.ofQ 0) a) (h : R.Le (R.ofQ 2 * a) B) : R.Le a B :=
  R.le_trans (wp_le_add a ha) (R.le_trans (R.le_of_eqv (R.eqv_trans (RE.eqv [a] (e1 := .add (.var 0) (.var 0))
    (e2 := .mul (.const (mq 2)) (.var 0)) fun v => by qrc) (R.mul_respects (RE.eqv [] (e1 := .const (mq 2))
      (e2 := .const 2) fun v => by simp only [RE.ev]; decide) (R.eqv_refl a)))) h)

theorem conj_quot {A B A' B' : Cx} (hA : Eqv A' (conj A)) (hB : Eqv B' (conj B)) (aB : Apart0 B) (aB' : Apart0 B') :
    Eqv (A' * inv B' aB') (conj (A * inv B aB)) := by
  have hi : Eqv (inv B' aB') (conj (inv B aB)) :=
    inv_unique (mul_inv B' aB') (eqv_trans (mul_respects hB (eqv_refl _)) (eqv_trans (eqv_symm (cj_mul _ _))
      (eqv_trans (⟨(mul_inv B aB).1, R.neg_respects (mul_inv B aB).2⟩ : Eqv (conj (B * inv B aB)) (conj (ofR (R.ofQ 1))))
        ⟨R.eqv_refl _, RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by simp only [RE.ev]; decide⟩)))
  exact eqv_trans (mul_respects hA hi) (eqv_symm (cj_mul _ _))

section
variable {W T : Nat} (hW1 : 1 ≤ W) (hTW : T + 1 ≤ W)

include hW1 hTW in
theorem boxL {p : Cx} (hre1 : R.Le (R.ofQ (invSucc 1)) p.re) (hre2 : R.Le p.re (R.ofQ σc))
    (hyT : R.Le (R.abs p.im) (R.ofQ (mq (T + 1)))) : Box (x0G 3 W) (mq 0) (mq W) p :=
  boxG_abs hW1 hTW (R.le_trans (R.ofQ_le (by decide)) hre1) (R.le_trans hre2 (R.ofQ_le (by decide))) hyT

theorem pdomL {p : Cx} (hy1 : R.Le (R.ofQ 1) (R.abs p.im)) : PDom 0 p :=
  R.le_trans (R.ofQ_le (by decide)) (R.le_trans hy1 (R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [p.im]
    (e1 := .var 0) (e2 := .add (.var 0) (.neg (.const 0))) fun v => by qrc))) (abs_im_le _)))

theorem normL {p : Cx} (hre1 : R.Le (R.ofQ (invSucc 1)) p.re) (hre2 : R.Le p.re (R.ofQ σc))
    (hyT : R.Le (R.abs p.im) (R.ofQ (mq (T + 1)))) : R.Le (norm (p + -ofR (R.ofQ 1))) (R.ofQ (mq (T + 4))) := by
  have hr : R.Le (R.abs p.re) (R.ofQ (mq 2)) :=
    R.abs_le_of_both (R.le_trans hre2 (R.ofQ_le (by decide))) (R.le_trans (R.neg_le_neg hre1)
      (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (invSucc 1))) (e2 := .const (-invSucc 1)) fun v => by
        simp only [RE.ev]; decide)) (R.ofQ_le (by decide))))
  refine R.le_trans (bd_add (A := 2 + (T + 1)) (B := 1) (R.le_trans (R.add_le_add hr hyT) (R.le_of_eqv (mq_addR _ _)))
    one_bd1 |> fun h => R.le_trans (norm_respects (eqv_refl _) |> R.le_of_eqv) h) (mq_cast_le (by omega))

include hW1 hTW in
theorem lineGT {ys : Q} {c : Nat} (hL : HLine ys c) {p : Cx} (hpim : R.Eqv p.im (R.ofQ ys))
    (hre1 : R.Le (R.ofQ (invSucc 1)) p.re) (hre2 : R.Le p.re (R.ofQ σc))
    (hyT : R.Le (R.abs p.im) (R.ofQ (mq (T + 1)))) (hy1 : R.Le (R.ofQ 1) (R.abs p.im)) :
    R.Le (R.ofQ (invSucc (cmW 1 (cmW 0 c)))) (norm (GT (hwL W) (hbL W) p)) := by
  have hb := boxL hW1 hTW hre1 hre2 hyT
  have hP := pdomL hy1
  have e := GT_zeta (hwL W) (hbL W) hb ⟨0, hP⟩
  have hz := hL p hpim hre1 (R.le_trans hre2 (R.ofQ_le (by decide))) (hbL W p hb).1 (hbL W p hb).2 ⟨0, hP⟩
  have m := rmul_le2 hP hz (norm_nonneg _) (R.ofQ_le (invSucc_nonneg _))
  refine R.le_trans (R.ofQ_le (wcm_le (Q.le_refl _) (wcm_le (Q.le_refl _) (Q.le_refl _)))) (R.le_trans (R.le_of_eqv
    (ofQmulW _ _)) ?_)
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) (R.le_trans (R.le_of_eqv (ofQmulW _ _)) m))
    (R.le_trans (norm_mul_ge _ _) (R.le_of_eqv (norm_respects (eqv_symm e))))

include hW1 hTW in
/-- **`ζ` on the Landau line**: lower bound and `‖ζ′/ζ‖ ≤ B + 2`. -/
theorem lineZ {ys : Q} {c : Nat} (hL : HLine ys c) {B : R}
    (hG : ∀ s : Cx, R.Eqv s.im (R.ofQ ys) → R.Le (R.ofQ (invSucc 3)) s.re → R.Le s.re (R.ofQ σc) →
      ∀ aG : Apart0 (GT (hwL W) (hbL W) s), R.Le (R.ofQ 2 * norm (GTD (hwL W) (hbL W) s * inv _ aG)) B)
    {p : Cx} (hpim : R.Eqv p.im (R.ofQ ys)) (hre1 : R.Le (R.ofQ (invSucc 1)) p.re) (hre2 : R.Le p.re (R.ofQ σc))
    (hyT : R.Le (R.abs p.im) (R.ofQ (mq (T + 1)))) (hy1 : R.Le (R.ofQ 1) (R.abs p.im)) :
    (∀ {j' S' k' : Nat} (h : CDom j' S' k' p),
      R.Le (R.ofQ (invSucc ((cmW 1 (cmW 0 c) + 1) * (T + 4)))) (norm (zetaC j' S' p h.1.1 h.1.2 ⟨k', h.2⟩))) ∧
    (∀ {j' S' k' : Nat} (h : CDom j' S' k' p) (a : Apart0 (zetaC j' S' p h.1.1 h.1.2 ⟨k', h.2⟩)),
      R.Le (norm (zetaCD j' S' k' p h * inv _ a)) (B + R.ofQ (mq (2 * (0 + 1))))) :=
  zeta_from_GT (hwL W) (hbL W) (boxL hW1 hTW hre1 hre2 hyT) (normL hre1 hre2 hyT) (pdomL hy1)
    (lineGT hW1 hTW hL hpim hre1 hre2 hyT hy1)
    (fun aG => half_leW (norm_nonneg _) (hG p hpim (R.le_trans (R.ofQ_le (by decide)) hre1) hre2 aG))

theorem conj_im_abs (p : Cx) : R.Eqv (R.abs (conj p).im) (R.abs p.im) := R.abs_neg_eqv _

include hW1 hTW in
/-- **`ζ` at the reflection `p̄` of a point of the Landau line.** -/
theorem lineZc {ys : Q} {c : Nat} (hL : HLine ys c) {B : R}
    (hG : ∀ s : Cx, R.Eqv s.im (R.ofQ ys) → R.Le (R.ofQ (invSucc 3)) s.re → R.Le s.re (R.ofQ σc) →
      ∀ aG : Apart0 (GT (hwL W) (hbL W) s), R.Le (R.ofQ 2 * norm (GTD (hwL W) (hbL W) s * inv _ aG)) B)
    {p : Cx} (hpim : R.Eqv p.im (R.ofQ ys)) (hre1 : R.Le (R.ofQ (invSucc 1)) p.re) (hre2 : R.Le p.re (R.ofQ σc))
    (hyT : R.Le (R.abs p.im) (R.ofQ (mq (T + 1)))) (hy1 : R.Le (R.ofQ 1) (R.abs p.im)) :
    (∀ {j' S' k' : Nat} (h : CDom j' S' k' (conj p)),
      R.Le (R.ofQ (invSucc ((cmW 1 (cmW 0 c) + 1) * (T + 4)))) (norm (zetaC j' S' (conj p) h.1.1 h.1.2 ⟨k', h.2⟩))) ∧
    (∀ {j' S' k' : Nat} (h : CDom j' S' k' (conj p)) (a : Apart0 (zetaC j' S' (conj p) h.1.1 h.1.2 ⟨k', h.2⟩)),
      R.Le (norm (zetaCD j' S' k' (conj p) h * inv _ a)) (B + R.ofQ (mq (2 * (0 + 1))))) := by
  have hyT' : R.Le (R.abs (conj p).im) (R.ofQ (mq (T + 1))) := R.le_of_eqv_of_le (conj_im_abs p) hyT
  have hy1' : R.Le (R.ofQ 1) (R.abs (conj p).im) := R.le_trans hy1 (R.le_of_eqv (R.eqv_symm (conj_im_abs p)))
  have hb := boxL hW1 hTW hre1 hre2 hyT
  have hb' : Box (x0G 3 W) (mq 0) (mq W) (conj p) := boxL hW1 hTW hre1 hre2 hyT'
  have gc := GT_conj (hwL W) (hbL W) hb hb'
  have hg := R.le_trans (lineGT hW1 hTW hL hpim hre1 hre2 hyT hy1)
    (R.le_of_eqv (R.eqv_symm (R.eqv_trans (norm_respects gc.1) (norm_conj _))))
  refine zeta_from_GT (hwL W) (hbL W) hb' (normL (p := conj p) hre1 hre2 hyT') (pdomL hy1') hg (fun aG' => ?_)
  let aG : Apart0 (GT (hwL W) (hbL W) p) := ⟨aG'.k, R.le_of_le_of_eqv aG'.bound (R.eqv_trans (norm_respects gc.1) (norm_conj _))⟩
  have hq := conj_quot gc.2 gc.1 aG aG'
  exact R.le_of_eqv_of_le (R.eqv_trans (norm_respects hq) (norm_conj _))
    (half_leW (norm_nonneg _) (hG p hpim (R.le_trans (R.ofQ_le (by decide)) hre1) hre2 aG))

end

/-! ## The height and the points -/

/-- The Landau height `T + y₀ + iy/Sh` at `T = 2k + 3` (s-coordinates). -/
abbrev ysL (k iy : Nat) : Q := mq (2 * k + 3) + (y0c + mq iy * invSucc (ShL (2 * k + 3)))

theorem qq_lo (k iy : Nat) : Q.Le y0c (y0c + mq iy * invSucc (ShL (2 * k + 3))) := yl_lo _ iy

theorem qq_hi {k iy : Nat} (hiy : iy ≤ bpB (zK 7) (2 * k + 3 + 6)) :
    Q.Le (y0c + mq iy * invSucc (ShL (2 * k + 3))) (invSucc 3) := yl_hi hiy

theorem ylo_L {k : Nat} {qq : Q} (h : Q.Le y0c qq) : Q.Le (mq (k + 1)) ((mq (2 * k + 3) + qq) * invSucc 1) := by
  refine Q.le_trans ?_ (Q.mul_le_mul (by unfold Q.Le mq ofInt y0c; simp only [add_num, add_den,
      show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega)
    (Q.add_le_add (Q.le_refl _) h) (invSucc_nonneg 1) (Q.le_refl _))
  unfold Q.Le mq ofInt y0c invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast; omega

theorem yhi_L {k : Nat} {qq : Q} (h1 : Q.Le y0c qq) (h : Q.Le qq (invSucc 3)) :
    Q.Lt ((mq (2 * k + 3) + qq) * invSucc 1) (mq (k + 2)) := by
  refine Q.lt_of_le_of_lt (Q.mul_le_mul (Q.le_trans (by unfold Q.Le mq ofInt y0c; simp only [add_num, add_den,
      show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega) (Q.add_le_add (Q.le_refl _) h1))
    (Q.add_le_add (Q.le_refl _) h) (invSucc_nonneg 1) (Q.le_refl _)) ?_
  unfold Q.Lt mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast; omega

theorem ysL_abs {k : Nat} {qq : Q} (h1 : Q.Le y0c qq) (h2 : Q.Le qq (invSucc 3)) :
    R.Le (R.abs (R.ofQ (mq (2 * k + 3) + qq))) (R.ofQ (mq (2 * k + 3 + 1))) :=
  R.abs_ofQ_le (Q.abs_le_between (negmq_abs_le _) (mq_abs_le _)
    (Q.le_trans (by unfold Q.Le mq ofInt y0c; simp only [add_num, add_den, neg_num, neg_den]; push_cast; omega)
      (Q.add_le_add (Q.le_refl _) h1))
    (Q.le_trans (Q.add_le_add (Q.le_refl _) h2) (by unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den]; push_cast; omega)))

theorem ysL_one {k : Nat} {qq : Q} (h1 : Q.Le y0c qq) : R.Le (R.ofQ 1) (R.abs (R.ofQ (mq (2 * k + 3) + qq))) :=
  R.le_trans (R.ofQ_le (Q.le_trans (by unfold Q.Le mq ofInt y0c; simp only [add_num, add_den,
      show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega)
    (Q.add_le_add (Q.le_refl _) h1))) (R.le_abs_self' _)

theorem pt_true (x : R) (ys : Q) :
    Eqv ((⟨x, R.ofQ (ysg (ys * invSucc 1) true)⟩ : Cx) + ⟨x, R.ofQ (ysg (ys * invSucc 1) true)⟩) ⟨x + x, R.ofQ ys⟩ :=
  ⟨R.eqv_refl _, RE.eqv [] (e1 := .add (.const (ys * invSucc 1)) (.const (ys * invSucc 1))) (e2 := .const ys) fun v => by
    simp only [RE.ev]; generalize ys = a; unfold Q.Eqv invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring⟩

theorem pt_false (x : R) (ys : Q) :
    Eqv ((⟨x, R.ofQ (ysg (ys * invSucc 1) false)⟩ : Cx) + ⟨x, R.ofQ (ysg (ys * invSucc 1) false)⟩) (conj ⟨x + x, R.ofQ ys⟩) :=
  ⟨R.eqv_refl _, RE.eqv [] (e1 := .add (.const (-(ys * invSucc 1))) (.const (-(ys * invSucc 1)))) (e2 := .neg (.const ys))
    fun v => by
      simp only [RE.ev]; generalize ys = a; unfold Q.Eqv invSucc; simp only [add_num, add_den, mul_num, mul_den, neg_num,
        neg_den]; push_cast; iring⟩

theorem re2_of {x : R} (hx1 : R.Le (R.ofQ (invSucc 3)) x) : R.Le (R.ofQ (invSucc 1)) (x + x) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 1)) (e2 := .add (.const (invSucc 3)) (.const (invSucc 3)))
    fun v => by simp only [RE.ev]; decide)) (R.add_le_add hx1 hx1)

theorem zh7_of {s : Cx} (h : R.Le (R.ofQ 0) (s.re + -R.ofQ σc)) : ZHalf 7 s :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.const (invSucc 7))) (e2 := .const σc) fun v => by
    simp only [RE.ev]; decide)) (ge_of_sub_ge0 h)

/-- The bound of `Λ` at `ZHalf 7`. -/
abbrev LamBw : Nat := 2 * (8 * 7 + 8) * (2 * 7 + 1 + 2) + 2

/-! ## The size of `TopB` -/

/-- The constant part of `PsiB S N`. -/
abbrev PCw (N : Nat) : R :=
  R.ofQ (mq (2 * (1 * 2)) * mq (2 * (15 + 1)) * invSucc 0 * mq (NSt 1 + 1)) +
    (R.lnat (2 * 1 + 1) + R.ofQ 2 + (R.ofQ (mq 1) + R.ofQ (mq (2 * (2 * 1 + 1 + 1)))) + R.ofQ (mq 1)) +
    R.ofQ (mq (8 * N)) + R.ofQ (mq 2)

theorem psib_alg (C L l t a o c8 c2 : R) :
    R.Eqv (C + (L + l + t + a + o) + c8 + c2) ((C + (l + t + a + o) + c8 + c2) + L) :=
  RE.eqv [C, L, l, t, a, o, c8, c2]
    (e1 := .add (.add (.add (.var 0) (.add (.add (.add (.add (.var 1) (.var 2)) (.var 3)) (.var 4)) (.var 5))) (.var 6)) (.var 7))
    (e2 := .add (.add (.add (.add (.var 0) (.add (.add (.add (.var 2) (.var 3)) (.var 4)) (.var 5))) (.var 6)) (.var 7)) (.var 1))
    fun v => by qrc

theorem psib_le (S N : Nat) {b : Nat} (hb : R.Le (PCw N) (R.ofQ (mq b))) : R.Le (PsiB S N) (R.ofQ (mq (b + (S + N + 2)))) :=
  R.le_trans (R.le_of_eqv (psib_alg _ _ _ _ _ _ _ _)) (R.le_trans (R.add_le_add hb (R.lnat_le_nat _))
    (R.le_of_eqv (mq_addR _ _)))

theorem two_mq : R.Eqv (R.ofQ 2) (R.ofQ (mq 2)) :=
  RE.eqv [] (e1 := .const 2) (e2 := .const (mq 2)) fun v => by simp only [RE.ev]; decide

theorem tbW_alg (a b c d e f : Nat) :
    R.Eqv (R.ofQ (mq 2) * R.ofQ (mq a) + (R.ofQ (mq b) + R.ofQ (mq c) + (R.ofQ (mq b) + R.ofQ (mq d) +
      R.ofQ (mq 2) * ((R.ofQ (mq e) + R.ofQ (mq f)) + R.ofQ (mq a)))))
      (R.ofQ (mq (2 * a + (b + c + (b + d + 2 * ((e + f) + a)))))) :=
  RE.eqv [] (e1 := .add (.mul (.const (mq 2)) (.const (mq a))) (.add (.add (.const (mq b)) (.const (mq c)))
      (.add (.add (.const (mq b)) (.const (mq d))) (.mul (.const (mq 2)) (.add (.add (.const (mq e)) (.const (mq f)))
        (.const (mq a)))))))
    (e2 := .const (mq (2 * a + (b + c + (b + d + 2 * ((e + f) + a)))))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring

/-- **`TopB` as an integer**, with `‖log π‖ ≤ c` and the constant part of `PsiB` at most `b`. -/
theorem topB_le (T S0 N : Nat) {c b : Nat} (hc : R.Le (norm (ofR (R.ofQ 1) * ofR R.lpi)) (R.ofQ (mq c)))
    (hb : R.Le (PCw N) (R.ofQ (mq b))) :
    R.Le (TopB T S0 N) (R.ofQ (mq (2 * (2 * (0 + 1)) + (c + (b + (S0 + 1 + N + 2)) + (c + (b + (S0 + 2 + N + 2)) +
      2 * ((16 * (4 * (2 * (31 + 1)) + qLL T) + qLL T) + 2 * (0 + 1))))))) :=
  R.le_trans (R.add_le_add (R.le_of_eqv (R.mul_respects two_mq (R.eqv_refl _))) (R.add_le_add
    (R.add_le_add hc (psib_le _ _ hb)) (R.add_le_add (R.add_le_add hc (psib_le _ _ hb))
      (R.le_of_eqv (R.mul_respects two_mq (R.eqv_refl _)))))) (R.le_of_eqv (tbW_alg _ _ _ _ _ _))

theorem kl_core (A cQ q k L : Nat) (hQ : q ≤ cQ * ((2 * k + 3 + 8) * (2 * k + 3 + 8)))
    (hL : L ≤ A + 4 * (k + 1) + 34 * q) : L ≤ (A + 4 + 4114 * cQ) * (k + 1) * (k + 1) := by
  have h11 : (2 * k + 3 + 8) * (2 * k + 3 + 8) ≤ 121 * ((k + 1) * (k + 1)) := by
    have h : 2 * k + 3 + 8 ≤ 11 * (k + 1) := by omega
    refine Nat.le_trans (Nat.mul_le_mul h h) (Nat.le_of_eq ?_)
    iring
  have hX : cQ * ((2 * k + 3 + 8) * (2 * k + 3 + 8)) ≤ 121 * (cQ * ((k + 1) * (k + 1))) := by
    refine Nat.le_trans (Nat.mul_le_mul_left _ h11) (Nat.le_of_eq ?_); iring
  have hq1 : 1 ≤ (k + 1) * (k + 1) := Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k)
  have hq : k + 1 ≤ (k + 1) * (k + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
  have hA : A ≤ A * ((k + 1) * (k + 1)) := Nat.le_mul_of_pos_right _ hq1
  have e : (A + 4 + 4114 * cQ) * (k + 1) * (k + 1) =
      A * ((k + 1) * (k + 1)) + 4 * ((k + 1) * (k + 1)) + 4114 * (cQ * ((k + 1) * (k + 1))) := by iring
  rw [e]
  generalize cQ * ((2 * k + 3 + 8) * (2 * k + 3 + 8)) = P at hQ hX
  generalize cQ * ((k + 1) * (k + 1)) = X at hX
  generalize A * ((k + 1) * (k + 1)) = Aq at hA
  generalize (k + 1) * (k + 1) = q2 at hq hA ⊢
  omega

theorem tbn_lin (c b N q k : Nat) :
    2 * (2 * (0 + 1)) + (c + (b + (2 * k + 3 + 3 + 1 + N + 2)) + (c + (b + (2 * k + 3 + 3 + 2 + N + 2)) +
      2 * ((16 * (4 * (2 * (31 + 1)) + q) + q) + 2 * (0 + 1)))) + 2 * (0 + 1) + LamBw ≤
      (2 * c + 2 * b + 2 * N + 8223 + LamBw) + 4 * (k + 1) + 34 * q := by
  unfold LamBw; omega

/-! ## Good heights for `ζ` from Landau lines -/

/-- The lower-bound index on the Weil sides at height index `k`. -/
abbrev cZL (k : Nat) : Nat := (cmW 1 (cmW 0 (cLand (2 * k + 3))) + 1) * (2 * k + 3 + 4) + zK 7

section L
variable {k iy : Nat} (hiy : iy ≤ bpB (zK 7) (2 * k + 3 + 6)) (hL : HLine (ysL k iy) (cLand (2 * k + 3))) {B : R}
  (hG : ∀ s : Cx, R.Eqv s.im (R.ofQ (ysL k iy)) → R.Le (R.ofQ (invSucc 3)) s.re → R.Le s.re (R.ofQ σc) →
    ∀ aG : Apart0 (GT (hwL (2 * k + 5)) (hbL (2 * k + 5)) s),
      R.Le (R.ofQ 2 * norm (GTD (hwL (2 * k + 5)) (hbL (2 * k + 5)) s * inv _ aG)) B)

include hiy hL hG in
theorem zlowL (sg : Bool) (x : R) (hx1 : R.Le (R.ofQ (invSucc 3)) x) (hx2 : R.Le x (R.ofQ (invSucc 3 + invSucc 1)))
    {j S k' : Nat} (h : CDom j S k' ((⟨x, R.ofQ (ysg (ysL k iy * invSucc 1) sg)⟩ : Cx) +
      ⟨x, R.ofQ (ysg (ysL k iy * invSucc 1) sg)⟩)) :
    R.Le (R.ofQ (invSucc (cZL k))) (norm (zetaC j S _ h.1.1 h.1.2 ⟨k', h.2⟩)) := by
  refine R.le_cases (x + x + -R.ofQ σc) (fun h1 => ?_) (fun h2 => ?_)
  · have hre2 : R.Le (x + x) (R.ofQ σc) := le_of_sub_le0 h1
    have hre1 := re2_of hx1
    have hyT := ysL_abs (k := k) (qq_lo k iy) (qq_hi hiy)
    have hy1 := ysL_one (k := k) (qq_lo k iy)
    cases sg with
    | true =>
      have e := pt_true x (ysL k iy)
      have L := (lineZ (W := 2 * k + 5) (T := 2 * k + 3) (by omega) (by omega) hL hG
        (p := ⟨x + x, R.ofQ (ysL k iy)⟩) (R.eqv_refl _) hre1 hre2 hyT hy1).1 (CDom_respects e h)
      exact R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _)))
        (R.le_of_le_of_eqv L (norm_respects (zetaC_eqv2 (eqv_symm e) _ _ _ _ _ _)))
    | false =>
      have e := pt_false x (ysL k iy)
      have L := (lineZc (W := 2 * k + 5) (T := 2 * k + 3) (by omega) (by omega) hL hG
        (p := ⟨x + x, R.ofQ (ysL k iy)⟩) (R.eqv_refl _) hre1 hre2 hyT hy1).1 (CDom_respects e h)
      exact R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _)))
        (R.le_of_le_of_eqv L (norm_respects (zetaC_eqv2 (eqv_symm e) _ _ _ _ _ _)))
  · have hz : ZHalf 7 (((⟨x, R.ofQ (ysg (ysL k iy * invSucc 1) sg)⟩ : Cx) +
        ⟨x, R.ofQ (ysg (ysL k iy * invSucc 1) sg)⟩)) := zh7_of h2
    exact R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _)))
      (R.le_of_le_of_eqv (zeta_lower hz) (norm_respects (zeta_eqv_zetaC hz h.1.1 h.1.2 ⟨k', h.2⟩)))

theorem zld_fin {E : Nat} {B X : R} (hB : R.Le B (R.ofQ (mq E))) (h : R.Le X (B + R.ofQ (mq (2 * (0 + 1))))) :
    R.Le X (R.ofQ (mq (E + 2 * (0 + 1) + LamBw))) :=
  R.le_trans h (R.le_trans (R.add_le_add hB (R.le_refl _)) (R.le_trans (R.le_of_eqv (mq_addR _ _))
    (mq_cast_le (Nat.le_add_right _ _))))

include hiy hL hG in
theorem zldL {E : Nat} (hB : R.Le B (R.ofQ (mq E))) (sg : Bool) (x : R) (hx1 : R.Le (R.ofQ (invSucc 3)) x)
    (hx2 : R.Le x (R.ofQ (invSucc 3 + invSucc 1)))
    {j S k' : Nat} (h : CDom j S k' ((⟨x, R.ofQ (ysg (ysL k iy * invSucc 1) sg)⟩ : Cx) +
      ⟨x, R.ofQ (ysg (ysL k iy * invSucc 1) sg)⟩)) (a : Apart0 (zetaC j S _ h.1.1 h.1.2 ⟨k', h.2⟩)) :
    R.Le (norm (zetaCD j S k' _ h * inv _ a)) (R.ofQ (mq (E + 2 * (0 + 1) + LamBw))) := by
  refine R.le_cases (x + x + -R.ofQ σc) (fun h1 => ?_) (fun h2 => ?_)
  · have hre2 : R.Le (x + x) (R.ofQ σc) := le_of_sub_le0 h1
    have hre1 := re2_of hx1
    have hyT := ysL_abs (k := k) (qq_lo k iy) (qq_hi hiy)
    have hy1 := ysL_one (k := k) (qq_lo k iy)
    cases sg with
    | true =>
      have e := pt_true x (ysL k iy)
      have h' := CDom_respects e h
      have eZ := zetaC_eqv2 e h.1.1 h.1.2 ⟨k', h.2⟩ h'.1.1 h'.1.2 ⟨k', h'.2⟩
      have L := (lineZ (W := 2 * k + 5) (T := 2 * k + 3) (by omega) (by omega) hL hG
        (p := ⟨x + x, R.ofQ (ysL k iy)⟩) (R.eqv_refl _) hre1 hre2 hyT hy1).2 h' (a.congr eZ)
      exact zld_fin hB (R.le_of_eqv_of_le (norm_respects (mul_respects (zetaCD_gen e h h') (inv_resp eZ a (a.congr eZ))))
        L)
    | false =>
      have e := pt_false x (ysL k iy)
      have h' := CDom_respects e h
      have eZ := zetaC_eqv2 e h.1.1 h.1.2 ⟨k', h.2⟩ h'.1.1 h'.1.2 ⟨k', h'.2⟩
      have L := (lineZc (W := 2 * k + 5) (T := 2 * k + 3) (by omega) (by omega) hL hG
        (p := ⟨x + x, R.ofQ (ysL k iy)⟩) (R.eqv_refl _) hre1 hre2 hyT hy1).2 h' (a.congr eZ)
      exact zld_fin hB (R.le_of_eqv_of_le (norm_respects (mul_respects (zetaCD_gen e h h') (inv_resp eZ a (a.congr eZ))))
        L)
  · have hz : ZHalf 7 (((⟨x, R.ofQ (ysg (ysL k iy * invSucc 1) sg)⟩ : Cx) +
        ⟨x, R.ofQ (ysg (ysL k iy * invSucc 1) sg)⟩)) := zh7_of h2
    exact R.le_of_eqv_of_le (norm_respects (zlogd_lam hz h a)) (R.le_of_eqv_of_le (norm_neg _)
      (R.le_trans (Lam_le hz) (mq_cast_le (Nat.le_add_left _ _))))

end L

/-- **Good heights for `ζ` in every unit interval**, with the constants as parameters. -/
theorem zside_param (cQ c b N : Nat) (hQ : ∀ T, qLL T ≤ cQ * ((T + 8) * (T + 8)))
    (hc : R.Le (norm (ofR (R.ofQ 1) * ofR R.lpi)) (R.ofQ (mq c))) (hb : R.Le (PCw N) (R.ofQ (mq b)))
    (hN : Z0 + 1 ≤ N) (k : Nat) (hk : 1 ≤ k) : Nonempty (ZSide k ((2 * c + 2 * b + 2 * N + 8223 + LamBw) + 4 + 4114 * cQ)) := by
  obtain ⟨iy, hiy, hL, hG⟩ := top_line_full (T := 2 * k + 3) (X := 3) (S0 := 2 * k + 3 + 3) (N := N)
    (hwL (2 * k + 5)) (hbL (2 * k + 5)) (hT := by omega) (hN := hN) (hX := by decide) (hS0 := Nat.le_refl _)
    (hBoxL := fun v h1 h2 h3 => boxG_abs (by omega) (by omega) h1 h2 h3)
  have hB := topB_le (2 * k + 3) (2 * k + 3 + 3) N hc hb
  have hK := kl_core _ cQ (qLL (2 * k + 3)) k _ (hQ (2 * k + 3)) (tbn_lin c b N (qLL (2 * k + 3)) k)
  exact ⟨ZSide.mk (ysL k iy * invSucc 1) (cZL k) (ylo_L (qq_lo k iy)) (yhi_L (qq_lo k iy) (qq_hi hiy))
    (fun sg x hx1 hx2 => zlowL hiy hL hG sg x hx1 hx2)
    (fun sg x hx1 hx2 {_ _ _} h a => R.le_trans (zldL hiy hL hG hB sg x hx1 hx2 h a) (mq_cast_le hK))⟩

/-- **Good heights for `ζ` exist in every unit interval, with one constant.** -/
theorem zside_exists : ∃ K : Nat, ∀ k, 1 ≤ k → Nonempty (ZSide k K) :=
  ⟨_, zside_param qb_qLL.c (cxM (ofR (R.ofQ 1) * ofR R.lpi)) (R.bound (PCw (Z0 + 1))) (Z0 + 1) qLL_quad (norm_le_cxM _)
    (R.le_trans (R.le_abs_self' _) (R.abs_le_bound _)) (Nat.le_refl _)⟩

end Cx

end TDLean.Constructive

namespace TDLean.Constructive

open Q

namespace Cx

/-- **The Weil explicit formula, unconditionally**: there is one constant `K` such that for every precision `n` and
  every `k ≥ kW n` some symmetric rectangle `[−1/4, 3/4] × [−y, y]`, `y ∈ [k+1, k+2)`, has
  `‖∮ tfW ξ′/ξ dw − 2i·WArith‖ ≤ (8 + 16K_F + 4·CW·KZw K)/(n+1)`, i.e. `(1/2πi)∮ → WArith/π` along good heights. -/
theorem weil_explicit : ∃ K : Nat, ∀ n k, kW n ≤ k → ∃ G : WSide k (KZw K),
    R.Le (norm (windW G + -(cI * WArith + cI * WArith))) (R.ofQ (mq (8 + 16 * edgeF_dec.1 + 4 * (CW * KZw K)) * invSucc n)) :=
  match zside_exists with
  | ⟨K, hK⟩ => ⟨K, fun _ _ hk => windW_lim_z hK hk⟩

end Cx

end TDLean.Constructive

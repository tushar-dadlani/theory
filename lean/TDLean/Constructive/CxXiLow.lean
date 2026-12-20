/-
  TDLean.Constructive.CxXiLow -- **`ξ` bounded below on the right half of the contour**.

  On `Re w ≥ 1/4` (`s = 2w`, `Re s ≥ 1/2`), `ξ(2w) = 2w(w − ½) · e^{−w log π} · Γ(w) · ζ(2w)`
  (`Cx.Xi_strip`), and `|·|²` is multiplicative, so each factor's lower bound multiplies:
  * the polynomial factor, `|2w(w − ½)|² ≥ 1` (a hypothesis, discharged on each side);
  * `|e^{−w log π}|² = e^{−2 Re w log π} ≥ E₁^{−8K}` for `0 ≤ Re w ≤ K` (`log π ≤ 4`);
  * `|Γ(w)|² ≥ E₁^{−2K_Γ}` (`Cx.gam_low`);
  * `|ζ(2w)|² ≥ ½|ζ(2w)|²_{L¹} ≥ ½(cz+1)^{−2}` from a lower bound on `‖ζ(2w)‖`.
  * `Cx.xi_low_gen`: `‖ξ(2w)‖ ≥ 1/(xiC + 1)` with `xiC` explicit.
  * `Cx.xi_top`, `Cx.xi_bot`, `Cx.xi_right`: the three sides of the right half (`ζ` from the chosen line, its
    conjugate, and the Euler product on `Re s ≥ 9/8`).
  * **`Cx.bd_low`: `|ξ| ≥ 1/(c+1)` on all four sides** of `nRect x₂ y_T`. The left half follows from
    `ξ(1 − s) = ξ(s)`, splitting each point by `Re w ≤ 1/4` or `≥ 1/4` with `R.le_cases`, with no sign
    decision.
  * `Cx.piece_low`: `ζ` bounded below on every Backlund piece, through the clamp of `pzT`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaSide
import TDLean.Constructive.CxZetaLowMu
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace Cx

/-- `normSq` is nonnegative. -/
theorem normSq_nonneg' (z : Cx) : R.Le (R.ofQ 0) (normSq z) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun _ => by
    show Q.Eqv 0 (0 + 0); decide)) (R.add_le_add (R.mul_self_nonneg _) (R.mul_self_nonneg _))

/-- `|e^{−w log π}|² ≥ E₁^{−8K}` for `0 ≤ Re w ≤ K`. -/
theorem exp_lpi_low {K : Nat} {w : Cx} (h0 : R.Le (R.ofQ 0) w.re) (hK : R.Le w.re (R.ofQ (mq K))) :
    R.Le (R.ofQ (invSucc (E1 ^ (8 * K) - 1))) (normSq (exp (-(w * ofR R.lpi)))) := by
  refine R.le_trans (exp_neg_ge (8 * K)) (R.le_of_le_of_eqv (R.exp_mono ?_) (R.eqv_symm (normSq_exp _)))
  -- `Re(−w log π) = −Re w · log π ≥ −4K`
  have hp : R.Le (w.re * R.lpi) (R.ofQ (mq K) * R.ofQ (mq 4)) :=
    rmul_le2 hK R.lpi_le4 (R.ofQ_le (ofInt_nonneg _)) R.lpi_nonneg
  have e : R.Eqv ((-(w * ofR R.lpi)).re + (-(w * ofR R.lpi)).re) (-(w.re * R.lpi) + -(w.re * R.lpi)) :=
    RE.eqv [w.re, w.im, R.lpi] (e1 := .add (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0)))))
        (.neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0))))))
      (e2 := .add (.neg (.mul (.var 0) (.var 2))) (.neg (.mul (.var 0) (.var 2)))) fun v => by qringc
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm e))
  refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add (R.neg_le_neg hp) (R.neg_le_neg hp))
  exact RE.eqv [] (e1 := .neg (.const (mq (8 * K)))) (e2 := .add (.neg (.mul (.const (mq K)) (.const (mq 4))))
      (.neg (.mul (.const (mq K)) (.const (mq 4))))) fun v => by
    simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt]; push_cast; iring

/-- `1/(AB·2(c+1)²)` as a product of four reciprocals, generic in `A`, `B`. -/
theorem xinv4_eqv {A B c : Nat} (hA : 1 ≤ A) (hB : 1 ≤ B) :
    R.Eqv (R.ofQ (invSucc (A * B * (2 * ((c + 1) * (c + 1))) - 1)))
      (R.ofQ 1 * ((R.ofQ (invSucc (A - 1)) * R.ofQ (invSucc (B - 1))) * (R.ofQ (invSucc 1) * (R.ofQ (invSucc c) * R.ofQ (invSucc c))))) := by
  have hD : 1 ≤ A * B * (2 * ((c + 1) * (c + 1))) :=
    Nat.mul_pos (Nat.mul_pos hA hB) (Nat.mul_pos (by decide) (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)))
  refine RE.eqv [] (e1 := .const (invSucc (A * B * (2 * ((c + 1) * (c + 1))) - 1))) (e2 := .mul (.const 1) (.mul (.mul (.const (invSucc (A - 1)))
    (.const (invSucc (B - 1)))) (.mul (.const (invSucc 1)) (.mul (.const (invSucc c)) (.const (invSucc c)))))) fun v => ?_
  simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, invSucc, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast
  rw [Int.natCast_sub hD, Int.natCast_sub hA, Int.natCast_sub hB]; push_cast; iring

/-- The constant of `Cx.xi_low_gen`. -/
abbrev xiC (S K cz : Nat) : Nat := E1 ^ (8 * K) * E1 ^ (2 * gK2 1 S) * (2 * ((cz + 1) * (cz + 1))) - 1

/-- **`ξ` bounded below on `Re w ≥ 1/4`**, given the polynomial factor and `ζ(2w)`. -/
theorem xi_low_gen {S K cz kk : Nat} {w : Cx} (hre : R.Le (R.ofQ (invSucc 3)) w.re) (hreK : R.Le w.re (R.ofQ (mq K)))
    (hS : R.Le (norm w) (R.ofQ (mq S))) (hZ : R.Le (R.ofQ (mq Z0)) (norm w))
    (hk : R.Le (R.ofQ (invSucc kk)) (norm (w + -hf)))
    (hpoly : R.Le (R.ofQ 1) (normSq (ofR (R.ofQ 2) * (w * (w + -hf)))))
    (hz : ∀ {j S' : Nat} (hs : ZStrip j (w + w)) (hS' : R.Le (norm (w + w)) (R.ofQ (mq S')))
      (a : Apart (w + w) (ofR (R.ofQ 1))), R.Le (R.ofQ (invSucc cz)) (norm (zetaC j S' (w + w) hs hS' a))) :
    R.Le (R.ofQ (invSucc (xiC S K cz))) (norm (Xi w)) := by
  have hw : FD 3 S kk w := ⟨hre, hS, hk⟩
  have st := Xi_strip hw
  have hZb := hz (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨kk, (FD_cdom hw).2⟩
  have hG : R.Le (R.ofQ (invSucc (E1 ^ (2 * gK2 1 S) - 1))) (normSq (Gam 3 S w (FD_gd hw).1 (FD_gd hw).2)) :=
    gam_low (j := 1) hre hS hZ
  have h0 : R.Le (R.ofQ 0) w.re := R.le_trans (R.ofQ_le (invSucc_nonneg 3)) hre
  have hE := exp_lpi_low h0 hreK
  generalize zetaC 3 (S + S) (w + w) (FD_cdom hw).1.1 (FD_cdom hw).1.2 ⟨kk, (FD_cdom hw).2⟩ = Z at st hZb
  generalize Gam 3 S w (FD_gd hw).1 (FD_gd hw).2 = G at st hG
  generalize exp (-(w * ofR R.lpi)) = E at st hE
  generalize ofR (R.ofQ 2) * (w * (w + -hf)) = P at st hpoly
  have i0 : R.Le (R.ofQ 0) (R.ofQ (invSucc 1)) := R.ofQ_le (invSucc_nonneg 1)
  have ic : R.Le (R.ofQ 0) (R.ofQ (invSucc cz)) := R.ofQ_le (invSucc_nonneg cz)
  have nZ : R.Le (R.ofQ (invSucc 1) * (R.ofQ (invSucc cz) * R.ofQ (invSucc cz))) (normSq Z) :=
    R.le_trans (R.mul_le_mul_left' i0 (rmul_le2 hZb hZb (norm_nonneg Z) ic)) (normSq_ge_half Z)
  have inner1 := rmul_le2 hE hG (normSq_nonneg' E) (R.ofQ_le (invSucc_nonneg _))
  have inner2 := rmul_le2 inner1 nZ (R.mul_nonneg (normSq_nonneg' E) (normSq_nonneg' G))
    (R.mul_nonneg i0 (R.mul_nonneg ic ic))
  have outer := rmul_le2 hpoly inner2 (normSq_nonneg' P)
    (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (invSucc_nonneg _)) (R.ofQ_le (invSucc_nonneg _))) (R.mul_nonneg i0 (R.mul_nonneg ic ic)))
  have eqN : R.Eqv (normSq (Xi w)) (normSq P * ((normSq E * normSq G) * normSq Z)) :=
    R.eqv_trans (normSq_respects st) (R.eqv_trans (normSq_mul _ _) (R.mul_respects (R.eqv_refl _)
      (R.eqv_trans (normSq_mul _ _) (R.mul_respects (normSq_mul _ _) (R.eqv_refl _)))))
  refine norm_ge_of_normSq (R.le_trans (R.le_of_eqv ?_) (R.le_trans outer (R.le_of_eqv (R.eqv_symm eqN))))
  exact xinv4_eqv (Nat.pow_pos E1_pos) (Nat.pow_pos E1_pos)

/-! ## The polynomial factor and norms -/

theorem le_norm_im {z : Cx} {q : Q} (h : R.Le (R.ofQ q) z.im) : R.Le (R.ofQ q) (norm z) :=
  R.le_trans h (R.le_trans (R.le_abs_self' _) (abs_im_le z))

theorem le_norm_negim {z : Cx} {q : Q} (h : R.Le (R.ofQ q) (-z.im)) : R.Le (R.ofQ q) (norm z) :=
  R.le_trans h (R.le_trans (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _))) (abs_im_le z))

theorem le_norm_re {z : Cx} {q : Q} (h : R.Le (R.ofQ q) z.re) : R.Le (R.ofQ q) (norm z) :=
  R.le_trans h (R.le_trans (R.le_abs_self' _) (abs_re_le z))

/-- `‖z‖ ≥ 2` ⇒ `|z|² ≥ 2`. -/
theorem normSq_ge2 {z : Cx} (h : R.Le (R.ofQ (mq 2)) (norm z)) : R.Le (R.ofQ (mq 2)) (normSq z) := by
  refine R.le_trans ?_ (normSq_ge_half z)
  refine R.le_trans (R.le_of_eqv ?_) (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) (rmul_le2 h h (norm_nonneg z) (R.ofQ_le (ofInt_nonneg _))))
  exact RE.eqv [] (e1 := .const (mq 2)) (e2 := .mul (.const (invSucc 1)) (.mul (.const (mq 2)) (.const (mq 2)))) fun v => by
    show Q.Eqv (mq 2) (invSucc 1 * (mq 2 * mq 2)); decide

/-- **`|2w(w − ½)|² ≥ 1`** when `‖w‖ ≥ 2` and `‖w − ½‖ ≥ 2`. -/
theorem poly_low2 {w : Cx} (h1 : R.Le (R.ofQ (mq 2)) (norm w)) (h2 : R.Le (R.ofQ (mq 2)) (norm (w + -hf))) :
    R.Le (R.ofQ 1) (normSq (ofR (R.ofQ 2) * (w * (w + -hf)))) := by
  have a1 := normSq_ge2 h1
  have a2 := normSq_ge2 h2
  have hp := rmul_le2 a1 a2 (normSq_nonneg' _) (R.ofQ_le (ofInt_nonneg _))
  refine R.le_trans (cle (y := R.ofQ 2 * R.ofQ 2 * (R.ofQ (mq 2) * R.ofQ (mq 2))) (a := 1) (b := 2 * 2 * (mq 2 * mq 2)) (fun _ => rfl) (fun _ => rfl) (by unfold Q.Le mq ofInt; decide)) ?_
  refine R.le_trans (R.mul_le_mul_left' (R.mul_self_nonneg (R.ofQ 2)) hp) (R.le_of_eqv ?_)
  exact R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_symm (normSq_mul _ _))) (R.eqv_symm (normSq_ofR_mul _ _))

/-! ## Sides -/

theorem le_of_sub_le0 {x : R} {q : Q} (h : R.Le (x + -R.ofQ q) (R.ofQ 0)) : R.Le x (R.ofQ q) :=
  R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.const q))) (.const q)) fun v => by qringc))
    (R.le_trans (R.add_le_add h (R.le_refl _)) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 0) (.const q)) (e2 := .const q)
      fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; push_cast; iring)))

theorem ge_of_sub_ge0 {x : R} {q : Q} (h : R.Le (R.ofQ 0) (x + -R.ofQ q)) : R.Le (R.ofQ q) x :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const q) (e2 := .add (.const 0) (.const q)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; push_cast; iring))
    (R.le_trans (R.add_le_add h (R.le_refl _)) (R.le_of_eqv (RE.eqv [x] (e1 := .add (.add (.var 0) (.neg (.const q))) (.const q))
      (e2 := .var 0) fun v => by qringc)))

theorem Z0_ge8 : Q.Le (mq 8) (mq Z0) := mq_le_of (by unfold Z0; omega)

/-- `ζ` on the chosen line, all `Re s ≥ 1/2`: the line bound up to `17/10`, the Euler product beyond. -/
theorem zeta_full {Y : R} {cL : Nat}
    (HL : ∀ s : Cx, R.Eqv s.im Y → R.Le (R.ofQ (invSucc 1)) s.re → R.Le s.re (R.ofQ s17) →
      ∀ {j S : Nat} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S))) (a : Apart s (ofR (R.ofQ 1))),
        R.Le (R.ofQ (invSucc cL)) (norm (zetaC j S s hs hS a)))
    {s : Cx} (him : R.Eqv s.im Y) (hre : R.Le (R.ofQ (invSucc 1)) s.re) {j S : Nat} (hs : ZStrip j s)
    (hS : R.Le (norm s) (R.ofQ (mq S))) (a : Apart s (ofR (R.ofQ 1))) :
    R.Le (R.ofQ (invSucc (cL + zK 7))) (norm (zetaC j S s hs hS a)) :=
  R.le_cases (s.re + -R.ofQ s17)
    (fun h => R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _))) (HL s him hre (le_of_sub_le0 h) hs hS a))
    (fun h => R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _))) (zC_right (R.le_trans
      (cle (a := 1 + invSucc 7) (b := s17) (fun _ => rfl) (fun _ => rfl) (by unfold s17 Q.Le invSucc; decide)) (ge_of_sub_ge0 h)) hs hS a))

theorem im_double {w : Cx} {y : Q} (h : R.Eqv w.im (R.ofQ y)) : R.Eqv (w + w).im (R.ofQ (y + y)) :=
  R.eqv_trans (R.add_respects h h) (R.eqv_symm (ofQ_add' _ _))

theorem im_double_neg {w : Cx} {y : Q} (h : R.Eqv w.im (-R.ofQ y)) : R.Eqv (w + w).im (-R.ofQ (y + y)) :=
  R.eqv_trans (R.add_respects h h) (R.eqv_trans (RE.eqv [] (e1 := .add (.neg (.const y)) (.neg (.const y)))
    (e2 := .neg (.add (.const y) (.const y))) fun _ => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring)
    (R.neg_respects (R.eqv_refl _)))

theorem re_double {w : Cx} (h : R.Le (R.ofQ (invSucc 3)) w.re) : R.Le (R.ofQ (invSucc 1)) (w + w).re :=
  R.le_trans (cle (a := invSucc 1) (b := invSucc 3 + invSucc 3) (fun _ => rfl) (fun _ => rfl) (by unfold Q.Le invSucc; decide))
    (R.add_le_add h h)

/-- `|w| ≤ 2K` from `|Re w|, |Im w| ≤ K`. -/
theorem norm_le_KK {w : Cx} {K : Nat} (h1 : R.Le (R.abs w.re) (R.ofQ (mq K))) (h2 : R.Le (R.abs w.im) (R.ofQ (mq K))) :
    R.Le (norm w) (R.ofQ (mq (K + K))) :=
  R.le_trans (R.add_le_add h1 h2) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq K)) (.const (mq K))) (e2 := .const (mq (K + K)))
    fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mq, ofInt]; push_cast; iring))

theorem q_nonneg_of {q : Q} (h : Q.Le (mq Z0) q) : Q.Le (-mq 0) q :=
  Q.le_trans (show Q.Le (-mq 0) (mq 8) by unfold Q.Le mq ofInt; simp only [neg_num, neg_den]; decide) (Q.le_trans Z0_ge8 h)

/-- **`ξ` on the top side**, `Re w ≥ 1/4`. -/
theorem xi_top {yT x2 : Q} {K cL : Nat} (hZy : Q.Le (mq Z0) yT) (hZx : Q.Le (mq Z0) x2) (hyK : Q.Le yT (mq K))
    (hxK : Q.Le x2 (mq K))
    (HL : ∀ s : Cx, R.Eqv s.im (R.ofQ (yT + yT)) → R.Le (R.ofQ (invSucc 1)) s.re → R.Le s.re (R.ofQ s17) →
      ∀ {j S : Nat} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S))) (a : Apart s (ofR (R.ofQ 1))),
        R.Le (R.ofQ (invSucc cL)) (norm (zetaC j S s hs hS a)))
    {w : Cx} (him : R.Eqv w.im (R.ofQ yT)) (hre1 : R.Le (R.ofQ (invSucc 3)) w.re) (hre2 : R.Le w.re (R.ofQ x2)) :
    R.Le (R.ofQ (invSucc (xiC (K + K) K (cL + zK 7)))) (norm (Xi w)) := by
  have hy8 : Q.Le (mq 8) yT := Q.le_trans Z0_ge8 hZy
  have hyim : R.Le (R.ofQ (mq 8)) w.im := R.le_trans (R.ofQ_le hy8) (R.le_of_eqv (R.eqv_symm him))
  have hS : R.Le (norm w) (R.ofQ (mq (K + K))) := norm_le_KK
    (abs_btw hre1 hre2 (by unfold Q.Le invSucc mq ofInt; simp only [neg_num, neg_den]; push_cast; omega) hxK)
    (abs_btw (R.le_of_eqv (R.eqv_symm him)) (R.le_of_eqv him) (Q.le_trans (by unfold Q.Le mq ofInt; simp only [neg_num, neg_den]; push_cast; omega)
      (q_nonneg_of hZy)) hyK)
  have hdim : R.Le (R.ofQ (mq 8)) (w + -hf).im :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq 8)) (e2 := .add (.const (mq 8)) (.neg (.const 0))) fun _ => by
      show Q.Eqv (mq 8) (mq 8 + -0); decide)) (R.add_le_add hyim (R.le_refl _))
  refine xi_low_gen (kk := 0) hre1 (R.le_trans hre2 (R.ofQ_le hxK)) hS (le_norm_im (R.le_trans (R.ofQ_le hZy) (R.le_of_eqv (R.eqv_symm him))))
    (le_norm_im (R.le_trans (R.ofQ_le (by unfold Q.Le invSucc mq ofInt; decide)) hdim))
    (poly_low2 (le_norm_im (R.le_trans (mq_cast_le (by decide)) hyim)) (le_norm_im (R.le_trans (mq_cast_le (by decide)) hdim)))
    (fun hs hS' a => zeta_full HL (im_double him) (re_double hre1) hs hS' a)

theorem qneg_le {a c : Q} (h : Q.Le a c) : Q.Le (-c) (-a) := by
  unfold Q.Le at *; simp only [neg_num, neg_den]; rw [Int.neg_mul, Int.neg_mul]; omega

theorem q0_le_of {q : Q} (h : Q.Le (mq Z0) q) : Q.Le 0 q := Q.le_trans (ofInt_nonneg Z0) h

theorem neg_mq_le_neg (q : Q) {K : Nat} (h0 : Q.Le 0 q) : Q.Le (-q) (mq K) :=
  Q.le_trans (qneg_le h0) (Q.le_trans (show Q.Le (-0) 0 by decide) (ofInt_nonneg K))

theorem ofQ_neg_eqv (q : Q) : R.Eqv (-R.ofQ q) (R.ofQ (-q)) :=
  RE.eqv [] (e1 := .neg (.const q)) (e2 := .const (-q)) fun _ => Q.eqv_refl _

/-- **`ξ` on the bottom side**, `Re w ≥ 1/4`. -/
theorem xi_bot {yT x2 : Q} {K cL : Nat} (hZy : Q.Le (mq Z0) yT) (hyK : Q.Le yT (mq K)) (hxK : Q.Le x2 (mq K))
    (HLc : ∀ s : Cx, R.Eqv s.im (-R.ofQ (yT + yT)) → R.Le (R.ofQ (invSucc 1)) s.re → R.Le s.re (R.ofQ s17) →
      ∀ {j S : Nat} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S))) (a : Apart s (ofR (R.ofQ 1))),
        R.Le (R.ofQ (invSucc cL)) (norm (zetaC j S s hs hS a)))
    {w : Cx} (him : R.Eqv w.im (-R.ofQ yT)) (hre1 : R.Le (R.ofQ (invSucc 3)) w.re) (hre2 : R.Le w.re (R.ofQ x2)) :
    R.Le (R.ofQ (invSucc (xiC (K + K) K (cL + zK 7)))) (norm (Xi w)) := by
  have hy8 : Q.Le (mq 8) yT := Q.le_trans Z0_ge8 hZy
  have him' : R.Eqv w.im (R.ofQ (-yT)) := R.eqv_trans him (ofQ_neg_eqv yT)
  have hyim : R.Le (R.ofQ (mq 8)) (-w.im) :=
    R.le_trans (R.ofQ_le hy8) (R.le_of_eqv (R.eqv_symm (R.eqv_trans (R.neg_respects him)
      (RE.eqv [] (e1 := .neg (.neg (.const yT))) (e2 := .const yT) fun _ => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [neg_num, neg_den]; push_cast; iring))))
  have hS : R.Le (norm w) (R.ofQ (mq (K + K))) := norm_le_KK
    (abs_btw hre1 hre2 (by unfold Q.Le invSucc mq ofInt; simp only [neg_num, neg_den]; push_cast; omega) hxK)
    (abs_btw (R.le_of_eqv (R.eqv_symm him')) (R.le_of_eqv him') (qneg_le hyK) (neg_mq_le_neg yT (q0_le_of hZy)))
  have hdim : R.Le (R.ofQ (mq 8)) (-(w + -hf).im) :=
    R.le_trans hyim (R.le_of_eqv (RE.eqv [w.im] (e1 := .neg (.var 0)) (e2 := .neg (.add (.var 0) (.neg (.const 0)))) fun v => by qringc))
  have hyy : R.Eqv (-w.im) (R.ofQ yT) := R.eqv_trans (R.neg_respects him)
    (RE.eqv [] (e1 := .neg (.neg (.const yT))) (e2 := .const yT) fun _ => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [neg_num, neg_den]; push_cast; iring)
  have hZ : R.Le (R.ofQ (mq Z0)) (norm w) := le_norm_negim (R.le_trans (R.ofQ_le hZy) (R.le_of_eqv (R.eqv_symm hyy)))
  have hk : R.Le (R.ofQ (invSucc 0)) (norm (w + -hf)) :=
    le_norm_negim (R.le_trans (R.ofQ_le (show Q.Le (invSucc 0) (mq 8) by unfold Q.Le invSucc mq ofInt; decide)) hdim)
  have h2a : R.Le (R.ofQ (mq 2)) (norm w) := le_norm_negim (R.le_trans (mq_cast_le (show 2 ≤ 8 by decide)) hyim)
  have h2b : R.Le (R.ofQ (mq 2)) (norm (w + -hf)) := le_norm_negim (R.le_trans (mq_cast_le (show 2 ≤ 8 by decide)) hdim)
  have hreK : R.Le w.re (R.ofQ (mq K)) := R.le_trans hre2 (R.ofQ_le hxK)
  exact xi_low_gen (kk := 0) hre1 hreK hS hZ hk (poly_low2 h2a h2b)
    (fun hs hS' a => zeta_full HLc (im_double_neg him) (re_double hre1) hs hS' a)

/-- `Re(w − ½) ≥ 7` when `Re w = x₂ ≥ 8`. -/
theorem re_sub_half {w : Cx} {x2 : Q} (hre : R.Eqv w.re (R.ofQ x2)) (h8 : Q.Le (mq 8) x2) :
    R.Le (R.ofQ (mq 7)) (w + -hf).re := by
  refine R.le_trans ?_ (R.add_le_add (R.le_of_eqv (R.eqv_symm hre)) (R.le_refl (-R.ofQ (invSucc 1))))
  refine R.le_trans (R.ofQ_le (show Q.Le (mq 7) (x2 + -invSucc 1) from ?_)) (R.le_of_eqv (ofQ_sub' _ _))
  unfold Q.Le mq ofInt invSucc at *; simp only [add_num, add_den, neg_num, neg_den] at *; push_cast at *; omega

/-- **`ξ` on the right side** `Re w = x₂`, `|Im w| ≤ y_T`. -/
theorem xi_right {yT x2 : Q} {K cL : Nat} (hZy : Q.Le (mq Z0) yT) (hZx : Q.Le (mq Z0) x2) (hyK : Q.Le yT (mq K))
    (hxK : Q.Le x2 (mq K)) {w : Cx} (hre : R.Eqv w.re (R.ofQ x2)) (him : R.Le (R.abs w.im) (R.ofQ yT)) :
    R.Le (R.ofQ (invSucc (xiC (K + K) K (cL + zK 7)))) (norm (Xi w)) := by
  have hx8 : Q.Le (mq 8) x2 := Q.le_trans Z0_ge8 hZx
  have hre8 : R.Le (R.ofQ (mq 8)) w.re := R.le_trans (R.ofQ_le hx8) (R.le_of_eqv (R.eqv_symm hre))
  have hre1 : R.Le (R.ofQ (invSucc 3)) w.re := R.le_trans (R.ofQ_le (by unfold Q.Le invSucc mq ofInt; decide)) hre8
  have hS : R.Le (norm w) (R.ofQ (mq (K + K))) := norm_le_KK
    (R.le_trans (R.le_of_eqv (R.abs_respects hre)) (R.abs_ofQ_le (Q.le_of_eqv_of_le
      (Q.eqv_symm (show Q.Eqv (Q.abs x2) x2 from Q.abs_of_nonneg (q0_le_of hZx))) hxK)))
    (R.le_trans him (R.ofQ_le hyK))
  have hd := re_sub_half hre hx8
  have hZ : R.Le (R.ofQ (mq Z0)) (norm w) := le_norm_re (R.le_trans (R.ofQ_le hZx) (R.le_of_eqv (R.eqv_symm hre)))
  have hk : R.Le (R.ofQ (invSucc 0)) (norm (w + -hf)) :=
    le_norm_re (R.le_trans (R.ofQ_le (show Q.Le (invSucc 0) (mq 7) by unfold Q.Le invSucc mq ofInt; decide)) hd)
  have h2a : R.Le (R.ofQ (mq 2)) (norm w) := le_norm_re (R.le_trans (mq_cast_le (show 2 ≤ 8 by decide)) hre8)
  have h2b : R.Le (R.ofQ (mq 2)) (norm (w + -hf)) := le_norm_re (R.le_trans (mq_cast_le (show 2 ≤ 7 by decide)) hd)
  have hreK : R.Le w.re (R.ofQ (mq K)) := R.le_trans (R.le_of_eqv hre) (R.ofQ_le hxK)
  have hr2 : R.Le (R.ofQ 1 + R.ofQ (invSucc 7)) (w + w).re :=
    R.le_trans (cle (x := R.ofQ 1 + R.ofQ (invSucc 7)) (y := R.ofQ (mq 8) + R.ofQ (mq 8)) (a := 1 + invSucc 7) (b := mq 8 + mq 8)
      (fun _ => rfl) (fun _ => rfl) (by unfold Q.Le invSucc mq ofInt; decide)) (R.add_le_add hre8 hre8)
  exact xi_low_gen (kk := 0) hre1 hreK hS hZ hk (poly_low2 h2a h2b)
    (fun hs hS' a => R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _))) (zC_right hr2 hs hS' a))

/-! ## The whole contour -/

/-- The rectangle `[½ − x₂, x₂] × [−y_T, y_T]` in the `w`-plane (`s = 2w`). -/
def nRect (x2 yT : Q) (h1 : Q.Lt (invSucc 1 + -x2) x2) (h2 : Q.Lt (-yT) yT) : Rct := ⟨invSucc 1 + -x2, x2, -yT, yT, h1, h2⟩

theorem half_sub_eqv (x2 : Q) : R.Eqv (R.ofQ (invSucc 1) + -R.ofQ (invSucc 1 + -x2)) (R.ofQ x2) :=
  RE.eqv [] (e1 := .add (.const (invSucc 1)) (.neg (.const (invSucc 1 + -x2)))) (e2 := .const x2) fun _ => by
    simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring

/-- Reflection `w ↦ ½ − w` of a point left of `Re w = 1/4`: real part in `[1/4, x₂]`. -/
theorem refl_re {w : Cx} {x2 : Q} (h0 : R.Le (w.re + -R.ofQ (invSucc 3)) (R.ofQ 0)) (hlo : R.Le (R.ofQ (invSucc 1 + -x2)) w.re) :
    R.Le (R.ofQ (invSucc 3)) (hf + -w).re ∧ R.Le (hf + -w).re (R.ofQ x2) := by
  have h1 := le_of_sub_le0 h0
  refine ⟨R.le_trans (cle (x := R.ofQ (invSucc 3)) (y := R.ofQ (invSucc 1) + -R.ofQ (invSucc 3)) (a := invSucc 3)
    (b := invSucc 1 + -invSucc 3) (fun _ => rfl) (fun _ => rfl) (by unfold Q.Le invSucc; decide)) (R.add_le_add (R.le_refl _) (R.neg_le_neg h1)), ?_⟩
  exact R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg hlo)) (R.le_of_eqv (half_sub_eqv x2))

theorem refl_im (w : Cx) : R.Eqv (hf + -w).im (-w.im) :=
  RE.eqv [w.im] (e1 := .add (.const 0) (.neg (.var 0))) (e2 := .neg (.var 0)) fun v => by qringc

/-- **`|ξ| ≥ 1/(c+1)` on all four sides** of `nRect x₂ y_T`. -/
theorem bd_low {yT x2 : Q} {K cL : Nat} (hZy : Q.Le (mq Z0) yT) (hZx : Q.Le (mq Z0) x2) (hyK : Q.Le yT (mq K))
    (hxK : Q.Le x2 (mq K)) (h1 : Q.Lt (invSucc 1 + -x2) x2) (h2 : Q.Lt (-yT) yT)
    (HL : ∀ s : Cx, R.Eqv s.im (R.ofQ (yT + yT)) → R.Le (R.ofQ (invSucc 1)) s.re → R.Le s.re (R.ofQ s17) →
      ∀ {j S : Nat} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S))) (a : Apart s (ofR (R.ofQ 1))),
        R.Le (R.ofQ (invSucc cL)) (norm (zetaC j S s hs hS a)))
    (HLc : ∀ s : Cx, R.Eqv s.im (-R.ofQ (yT + yT)) → R.Le (R.ofQ (invSucc 1)) s.re → R.Le s.re (R.ofQ s17) →
      ∀ {j S : Nat} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S))) (a : Apart s (ofR (R.ofQ 1))),
        R.Le (R.ofQ (invSucc cL)) (norm (zetaC j S s hs hS a))) :
    BdLowF (nRect x2 yT h1 h2) Xi (xiC (K + K) K (cL + zK 7)) := by
  have hx12 : Q.Le (invSucc 1 + -x2) x2 := Q.le_of_lt h1
  have hy12 : Q.Le (-yT) yT := Q.le_of_lt h2
  have nyy : R.Eqv (-(-R.ofQ yT)) (R.ofQ yT) := RE.eqv [] (e1 := .neg (.neg (.const yT))) (e2 := .const yT) fun _ => by
    simp only [RE.ev]; unfold Q.Eqv; simp only [neg_num, neg_den]; push_cast; iring
  have symmX : ∀ w : Cx, R.Eqv (norm (Xi w)) (norm (Xi (hf + -w))) := fun w => norm_respects (eqv_symm (Xi_symm w))
  -- a horizontal side at height `y`, given the two half-bounds
  have horiz : ∀ (y : Q) (t : R),
      (∀ w : Cx, R.Eqv w.im (R.ofQ y) → R.Le (R.ofQ (invSucc 3)) w.re → R.Le w.re (R.ofQ x2) →
        R.Le (R.ofQ (invSucc (xiC (K + K) K (cL + zK 7)))) (norm (Xi w))) →
      (∀ w : Cx, R.Eqv w.im (-R.ofQ y) → R.Le (R.ofQ (invSucc 3)) w.re → R.Le w.re (R.ofQ x2) →
        R.Le (R.ofQ (invSucc (xiC (K + K) K (cL + zK 7)))) (norm (Xi w))) →
      R.Le (R.ofQ (invSucc (xiC (K + K) K (cL + zK 7)))) (norm (Xi (hp y (invSucc 1 + -x2) x2 t))) := by
    intro y t hdir hrefl
    refine R.le_cases ((hp y (invSucc 1 + -x2) x2 t).re + -R.ofQ (invSucc 3)) (fun h => ?_) (fun h => ?_)
    · obtain ⟨r1, r2⟩ := refl_re (x2 := x2) h (R.clampQ_lo _ _ t)
      exact R.le_of_le_of_eqv (hrefl (hf + -hp y (invSucc 1 + -x2) x2 t) (refl_im (hp y (invSucc 1 + -x2) x2 t)) r1 r2)
        (R.eqv_symm (symmX _))
    · exact hdir _ (R.eqv_refl _) (ge_of_sub_ge0 h) (R.clampQ_hi hx12 t)
  intro t
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- bottom, `Im w = −y_T`
    refine horiz (-yT) t (fun w him hr1 hr2 => xi_bot hZy hyK hxK HLc (R.eqv_trans him (R.eqv_symm (ofQ_neg_eqv yT))) hr1 hr2)
      (fun w him hr1 hr2 => xi_top hZy hZx hyK hxK HL (R.eqv_trans him (R.eqv_trans (R.neg_respects (R.eqv_symm (ofQ_neg_eqv yT))) nyy)) hr1 hr2)
  · -- top, `Im w = y_T`
    exact horiz yT t (fun w him hr1 hr2 => xi_top hZy hZx hyK hxK HL him hr1 hr2)
      (fun w him hr1 hr2 => xi_bot hZy hyK hxK HLc him hr1 hr2)
  · -- left, reflected to the right side
    have hab : R.Le (R.abs (vp (invSucc 1 + -x2) (-yT) yT t).im) (R.ofQ yT) :=
      abs_btw (R.clampQ_lo _ _ t) (R.clampQ_hi hy12 t) (Q.le_refl _) (Q.le_refl _)
    refine R.le_of_le_of_eqv (xi_right (cL := cL) (w := hf + -vp (invSucc 1 + -x2) (-yT) yT t) hZy hZx hyK hxK
      (half_sub_eqv x2) ?_) (R.eqv_symm (symmX _))
    exact R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects (refl_im (vp (invSucc 1 + -x2) (-yT) yT t))) (R.abs_neg_eqv _))) hab
  · -- right
    exact xi_right hZy hZx hyK hxK (R.eqv_refl _)
      (abs_btw (R.clampQ_lo _ _ t) (R.clampQ_hi hy12 t) (Q.le_refl _) (Q.le_refl _))

/-! ## The Backlund pieces -/

/-- **`ζ` on one Backlund piece**, through the clamp of `pzT`. -/
theorem piece_low {y x0 : Q} {Y : R} {ST cL : Nat} (hT : Q.Le (mq 2) (y + y) ∨ Q.Le (mq 2) (-(y + y)))
    (hTS : Q.Le (Q.abs (y + y)) (mq ST)) (hx1 : Q.Le (invSucc 1) x0) (hx2 : Q.Le x0 (mq ST))
    (ha : Q.Le (invSucc 1) (x0 + -pd 15)) (hY : R.Eqv (R.ofQ (y + y)) Y)
    (HL : ∀ s : Cx, R.Eqv s.im Y → R.Le (R.ofQ (invSucc 1)) s.re → R.Le s.re (R.ofQ s17) →
      ∀ {j S : Nat} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S))) (a : Apart s (ofR (R.ofQ 1))),
        R.Le (R.ofQ (invSucc cL)) (norm (zetaC j S s hs hS a))) (t : R) :
    R.Le (R.ofQ (invSucc (cL + zK 7))) (norm (pzT hT hTS hx1 hx2 (hp (y + y) (x0 + -pd 15) (x0 + pd 15) t))) := by
  have hpd : Q.Le (x0 + -pd 15) (x0 + pd 15) :=
    Q.add_le_add (Q.le_refl x0) (show Q.Le (-pd 15) (pd 15) by unfold pd Q.Le invSucc; simp only [neg_num, neg_den]; decide)
  have hlo := R.clampQ_lo (x0 + -pd 15) (x0 + pd 15) t
  have hhi := R.clampQ_hi hpd t
  have e1 : R.Eqv (R.ofQ (-pd 15)) (R.ofQ (x0 + -pd 15) + -R.ofQ x0) :=
    RE.eqv [] (e1 := .const (-pd 15)) (e2 := .add (.const (x0 + -pd 15)) (.neg (.const x0))) fun _ => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring
  have e2 : R.Eqv (R.ofQ (x0 + pd 15) + -R.ofQ x0) (R.ofQ (pd 15)) :=
    RE.eqv [] (e1 := .add (.const (x0 + pd 15)) (.neg (.const x0))) (e2 := .const (pd 15)) fun _ => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring
  have hbox : Box x0 (y + y) (invSucc 3) (hp (y + y) (x0 + -pd 15) (x0 + pd 15) t) :=
    ⟨abs_btw (R.le_trans (R.le_of_eqv e1) (R.add_le_add hlo (R.le_refl _)))
        (R.le_trans (R.add_le_add hhi (R.le_refl _)) (R.le_of_eqv e2))
        (by unfold pd Q.Le invSucc; simp only [neg_num, neg_den]; decide) (by unfold pd Q.Le invSucc; decide),
      R.le_trans (R.le_of_eqv (abs_self_sub (y + y))) (R.ofQ_le (invSucc_nonneg 3))⟩
  have hcs := clampSq_eqv hbox
  have him : R.Eqv (clampSq x0 (y + y) (invSucc 3) (hp (y + y) (x0 + -pd 15) (x0 + pd 15) t)).im Y := R.eqv_trans hcs.2 hY
  have hre : R.Le (R.ofQ (invSucc 1)) (clampSq x0 (y + y) (invSucc 3) (hp (y + y) (x0 + -pd 15) (x0 + pd 15) t)).re :=
    R.le_trans (R.le_trans (R.ofQ_le ha) hlo) (R.le_of_eqv (R.eqv_symm hcs.1))
  exact zeta_full (s := clampSq x0 (y + y) (invSucc 3) (hp (y + y) (x0 + -pd 15) (x0 + pd 15) t)) HL him hre _ _ _

end Cx

end TDLean.Constructive

/-
  TDLean.Constructive.CxRHMertens -- **W382: `M(x) = O(x^{1/2+ε})` implies the Riemann hypothesis**.

  W381 gave the right half (`Cx.mertensHalf_zfhp`: no zeros on `Re s > 1/2`, uniformly). The left half
  `0 < Re s < 1/2` follows without further hypotheses:
  * `|Im s| ≤ 7`: the kernel-checked tiles of the low box (`Cx.G_low_cert`, W315);
  * `|Im s| ≥ 4`: the functional equation as a lower bound (`Cx.refl_low`), from `ζ(1 − s)` on the right half;
  split by one reading of `Im s` (`Cx.left_G_low`). With the split of `Re s − 1/2` by sign (`Cx.re_split`):
  * **`Cx.zfhp_rhU`**: `ZeroFreeHalfPlaneU (1/2)` ⇒ `RiemannHypothesisU`;
  * **`Cx.mertensHalf_rh`**: `MertensHalf ⇒ RiemannHypothesisU ⇒ RiemannHypothesis`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxMertensG
import TDLean.Constructive.CxEFLowG
import TDLean.Constructive.CxEFRefl
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ### Splitting a real number apart from `0` by its sign -/

/-- `x ≥ −d` gives `|x| ≤ x + 2d`. -/
theorem abs_le_add2 {x : R} {d : Q} (hd : Q.Le 0 d) (h : R.Le (R.ofQ (-d)) x) : R.Le (R.abs x) (x + R.ofQ (d + d)) := by
  have hdd : Q.Le 0 (d + d) := Q.add_nonneg hd hd
  have hy : R.Le (R.ofQ 0) (x + x + R.ofQ (d + d)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.add (.const (-d)) (.const (-d))) (.const (d + d)))
      fun v => by qr2)) (R.add_le_add (R.add_le_add h h) (R.le_refl _))
  refine R.abs_le_of_both ?_ ?_
  · exact R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qr2))
      (R.add_le_add (R.le_refl _) (R.ofQ_le hdd))
  · refine R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .neg (.var 0))
      (e2 := .add (.add (.var 0) (.const (d + d))) (.neg (.add (.add (.var 0) (.var 0)) (.const (d + d))))) fun v => by qr2))
      (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg hy)) (R.le_of_eqv (RE.eqv [x]
        (e1 := .add (.add (.var 0) (.const (d + d))) (.neg (.const 0))) (e2 := .add (.var 0) (.const (d + d)))
        fun v => by qr2)))

theorem q_split (m : Nat) : Q.Le (invSucc (2 * m + 1)) (invSucc m + -(invSucc (4 * m + 3) + invSucc (4 * m + 3))) := by
  unfold Q.Le invSucc; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring_nf; omega

/-- **`|x| ≥ 1/(m+1)` splits by sign**: `x ≥ 1/(2m+2)` or `x ≤ −1/(2m+2)`. -/
theorem re_split {x : R} {m : Nat} (h : R.Le (R.ofQ (invSucc m)) (R.abs x)) :
    R.Le (R.ofQ (invSucc (2 * m + 1))) x ∨ R.Le x (R.ofQ (-invSucc (2 * m + 1))) := by
  have hd : Q.Le 0 (invSucc (4 * m + 3)) := invSucc_nonneg _
  have key : ∀ {y : R}, R.Le (R.ofQ (invSucc m)) (R.abs y) → R.Le (R.ofQ (-invSucc (4 * m + 3))) y →
      R.Le (R.ofQ (invSucc (2 * m + 1))) y := fun {y} hy hlo => by
    have a := R.le_trans hy (abs_le_add2 hd hlo)
    refine R.le_trans (R.ofQ_le (q_split m)) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc m + -(invSucc (4 * m + 3) + invSucc (4 * m + 3))))
      (e2 := .add (.const (invSucc m)) (.neg (.const (invSucc (4 * m + 3) + invSucc (4 * m + 3))))) fun _ => Q.eqv_refl _))
      (R.le_trans (R.add_le_add a (R.le_refl _)) (R.le_of_eqv ?_))
    exact RE.eqv [y] (e1 := .add (.add (.var 0) (.const (invSucc (4 * m + 3) + invSucc (4 * m + 3))))
      (.neg (.const (invSucc (4 * m + 3) + invSucc (4 * m + 3))))) (e2 := .var 0) fun v => by qr2
  cases (inferInstance : Decidable (Q.Le 0 (x.seq (4 * m + 3)))) with
  | isTrue h0 =>
    refine Or.inl (key h (R.le_trans (R.ofQ_le ?_) (rloN x (4 * m + 3))))
    refine Q.le_trans (Q.le_of_eqv ?_) (Q.add_le_add h0 (Q.le_refl _))
    unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl]; push_cast; iring
  | isFalse h0 =>
    have hn : R.Le (R.ofQ (invSucc m)) (R.abs (-x)) := R.le_trans h (R.le_of_eqv (R.eqv_symm (R.abs_neg_eqv x)))
    have hlo : R.Le (R.ofQ (-invSucc (4 * m + 3))) (-x) := by
      refine R.le_trans ?_ (R.neg_le_neg (rhiN x (4 * m + 3)))
      refine R.le_trans (R.ofQ_le ?_) (R.le_of_eqv (RE.eqv [] (e1 := .const (-(x.seq (4 * m + 3) + invSucc (4 * m + 3))))
        (e2 := .neg (.const (x.seq (4 * m + 3) + invSucc (4 * m + 3)))) fun _ => Q.eqv_refl _))
      refine Q.le_trans (Q.le_of_eqv ?_) (Q.neg_le_neg' (Q.add_le_add (Q.le_of_lt (Q.lt_of_not_le h0)) (Q.le_refl _)))
      unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; push_cast; iring
    have k := key hn hlo
    refine Or.inr (R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .var 0) (e2 := .neg (.neg (.var 0))) fun v => by qr2))
      (R.le_trans (R.neg_le_neg k) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (invSucc (2 * m + 1))))
        (e2 := .const (-invSucc (2 * m + 1))) fun _ => Q.eqv_refl _))))

/-! ### Readings of `Im s` at `5` -/

theorem im_hi7 {y : R} (h : Q.Le (Q.abs (y.seq 9)) (mq 5)) : R.Le (R.abs y) (R.ofQ (mq 7)) := by
  have h1 : Q.Le (y.seq 9 + invSucc 9) (mq 7) := by
    unfold Q.Le Q.abs invSucc mq ofInt at *; simp only [add_num, add_den] at *; omega
  have h2 : Q.Le (-(y.seq 9 + -invSucc 9)) (mq 7) := by
    unfold Q.Le Q.abs invSucc mq ofInt at *; simp only [add_num, add_den, neg_num, neg_den] at *; omega
  refine R.abs_le_of_both (R.le_trans (rhiN y 9) (R.ofQ_le h1)) ?_
  exact R.le_trans (R.neg_le_neg (rloN y 9)) (R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .neg (.const (y.seq 9 + -invSucc 9))) (e2 := .const (-(y.seq 9 + -invSucc 9))) fun _ => Q.eqv_refl _))
    (R.ofQ_le h2))

theorem im_lo4 {y : R} (h : ¬ Q.Le (Q.abs (y.seq 9)) (mq 5)) : R.Le (R.ofQ (mq (2 * 2))) (R.abs y) := by
  cases (inferInstance : Decidable (Q.Le 0 (y.seq 9))) with
  | isTrue h0 =>
    have h1 : Q.Le (mq (2 * 2)) (y.seq 9 + -invSucc 9) := by
      unfold Q.Le Q.abs invSucc mq ofInt at *; simp only [add_num, add_den, neg_num, neg_den,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at *; omega
    exact R.le_trans (R.ofQ_le h1) (R.le_trans (rloN y 9) (R.le_abs_self' y))
  | isFalse h0 =>
    have h1 : Q.Le (mq (2 * 2)) (-(y.seq 9 + invSucc 9)) := by
      unfold Q.Le Q.abs invSucc mq ofInt at *; simp only [add_num, add_den, neg_num, neg_den,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at *; omega
    refine R.le_trans (R.ofQ_le h1) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-(y.seq 9 + invSucc 9)))
      (e2 := .neg (.const (y.seq 9 + invSucc 9))) fun _ => Q.eqv_refl _)) (R.le_trans (R.neg_le_neg (rhiN y 9)) ?_))
    exact R.le_trans (R.le_abs_self' (-y)) (R.le_of_eqv (R.abs_neg_eqv y))

/-! ### The left half -/

theorem q_lc (k S : Nat) : Q.Le (invSucc ((k + 1) * (S + 2)) * mq (S + 1 + 1)) (invSucc k) := by
  unfold Q.Le invSucc mq ofInt; simp only [mul_num, mul_den]; push_cast; iring_nf; omega

theorem q_l2 (c : Nat) : Q.Le (invSucc (2 * c + 1) * mq (1 + 1)) (invSucc c) := by
  unfold Q.Le invSucc mq ofInt; simp only [mul_num, mul_den]; push_cast; iring_nf; omega

theorem q_hm (m : Nat) : Q.Le (invSucc 1 + -invSucc m) (invSucc 1) := by
  unfold Q.Le invSucc; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring_nf; omega

theorem norm_sub1_le {u : Cx} {S : Nat} (h : R.Le (norm u) (R.ofQ (mq S))) :
    R.Le (norm (u + -ofR (R.ofQ 1))) (R.ofQ (mq (S + 1))) :=
  R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add h (R.le_of_eqv (R.eqv_trans (norm_neg _) norm_ofR_one)))
    (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq S)) (.const 1)) (e2 := .const (mq (S + 1))) fun v => by qrpr)))

/-- **`ζ_C = inv(s − 1)·G`.** -/
theorem zetaC_inv_G {j S : Nat} {s : Cx} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S)))
    (a : Apart s (ofR (R.ofQ 1))) :
    Eqv (zetaC j S s hs hS a) (inv (s + -ofR (R.ofQ 1)) a * zeta1 j S s hs hS) := by
  have e := zeta1_eq hs hS a
  have hi : Eqv (inv (s + -ofR (R.ofQ 1)) a * (s + -ofR (R.ofQ 1))) (ofR (R.ofQ 1)) :=
    eqv_trans (mul_comm' _ _) (mul_inv _ a)
  refine eqv_trans (eqv_symm (one_mul_cx _)) (eqv_trans (mul_respects (eqv_symm hi) (eqv_refl _))
    (eqv_trans (assoc3' _ _ _) (mul_respects (eqv_refl _) e)))
where
  one_mul_cx (w : Cx) : Eqv (ofR (R.ofQ 1) * w) w :=
    ⟨RE.eqv [w.re, w.im] (e1 := .add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (e2 := .var 0)
        fun v => by qr2,
     RE.eqv [w.re, w.im] (e1 := .add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0))) (e2 := .var 1)
        fun v => by qr2⟩

/-- **The left half of the strip, from the right half**: under `ZeroFreeHalfPlaneU (1/2)`, `G` is apart from
  `0` on `1/(j₀+1) ≤ Re s ≤ 1/2 − 1/(m+1)`, `‖s‖ ≤ S`, uniformly. -/
theorem left_G_low (hz : ZeroFreeHalfPlaneU (R.ofQ (invSucc 1))) (m S j0 : Nat) :
    ∃ k, ∀ (j S' : Nat) (s : Cx) (hs : ZStrip j s) (hS' : R.Le (norm s) (R.ofQ (mq S'))),
      R.Le (norm s) (R.ofQ (mq S)) → R.Le (R.ofQ (invSucc j0)) s.re →
        R.Le s.re (R.ofQ (invSucc 1 + -invSucc m)) → R.Le (R.ofQ (invSucc k)) (norm (zeta1 j S' s hs hS')) := by
  obtain ⟨k1, hk1⟩ := hz m (S + 1)
  refine ⟨CGX S 9 + (2 * RC j0 S ((k1 + 1) * (S + 2)) + 1), ?_⟩
  intro j S' s hs hS' hS hj0 hre
  have hh : R.Le s.re (R.ofQ (invSucc 1)) := R.le_trans hre (R.ofQ_le (q_hm m))
  cases (inferInstance : Decidable (Q.Le (Q.abs (s.im.seq 9)) (mq 5))) with
  | isTrue hr =>
    exact R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _)))
      (G_low_cert (E := 1) hj0 (R.le_trans hh (R.ofQ_le (by unfold Q.Le invSucc; decide))) (im_hi7 hr) hS hs hS')
  | isFalse hr =>
    have hY := im_lo4 hr
    have ht1 : R.Le (R.ofQ 1) (R.abs s.im) := R.le_trans (R.ofQ_le (by unfold Q.Le mq ofInt; decide)) hY
    have hzC := refl_low (j := j0) (S := S) (c := (k1 + 1) * (S + 2)) hj0 hh hS hY
      (fun {j'} {S''} u hu hsu hSu au => by
        have hnu : R.Le (norm u) (R.ofQ (mq (S + 1))) :=
          R.le_of_eqv_of_le (norm_respects hu) (R.le_trans (norm_add_le _ _) (R.le_trans
            (R.add_le_add (R.le_of_eqv norm_ofR_one) (R.le_of_eqv_of_le (norm_neg _) hS)) (R.le_of_eqv (RE.eqv []
              (e1 := .add (.const 1) (.const (mq S))) (e2 := .const (mq (S + 1))) fun v => by qrpr))))
        have hreu : R.Le (R.ofQ (invSucc 1) + R.ofQ (invSucc m)) u.re := by
          refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm hu.1))
          refine R.le_trans ?_ (R.add_le_add (R.le_refl (R.ofQ 1)) (R.neg_le_neg hre))
          exact R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc 1)) (.const (invSucc m)))
            (e2 := .add (.const 1) (.neg (.const (invSucc 1 + -invSucc m)))) fun v => by qrpr)
        have g := hk1 j' S'' u hsu hSu hnu hreu
        have h2 : R.Le (norm (zeta1 j' S'' u hsu hSu)) (R.ofQ (mq (S + 1 + 1)) * norm (zetaC j' S'' u hsu hSu au)) :=
          R.le_of_eqv_of_le (norm_respects (eqv_symm (zeta1_eq hsu hSu au))) (R.le_trans (norm_mul_le _ _)
            (R.mul_le_mul_nonneg (norm_sub1_le hnu) (norm_nonneg _)))
        exact div_out1 (R.le_trans g h2) (q_lc k1 S)) hs hS' (apart1 ht1)
    have hz2 : R.Le (norm (zetaC j S' s hs hS' (apart1 ht1))) (R.ofQ (mq (1 + 1)) * norm (zeta1 j S' s hs hS')) :=
      R.le_of_eqv_of_le (norm_respects (zetaC_inv_G hs hS' (apart1 ht1))) (R.le_trans (norm_mul_le _ _)
        (R.mul_le_mul_nonneg (norm_inv_le _ _) (norm_nonneg _)))
    exact R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _))) (div_out1 (R.le_trans hzC hz2) (q_l2 _))

/-! ### Assembly -/

/-- **The uniform zero-free half-plane `Re s > 1/2` is the Riemann hypothesis** (uniform form): the left half of the
  strip follows from the right half (`Cx.left_G_low`). -/
theorem zfhp_rhU (hz : ZeroFreeHalfPlaneU (R.ofQ (invSucc 1))) : RiemannHypothesisU := fun m S j0 => by
  obtain ⟨kR, hR⟩ := hz (2 * m + 1) S
  obtain ⟨kL, hL⟩ := left_G_low hz (2 * m + 1) S j0
  refine ⟨kR + kL, fun j S' s hs hS' hS hj0 hm => ?_⟩
  rcases re_split hm with h | h
  · have hre : R.Le (R.ofQ (invSucc 1) + R.ofQ (invSucc (2 * m + 1))) s.re :=
      R.le_trans (R.add_le_add (R.le_refl _) h) (R.le_of_eqv (RE.eqv [s.re]
        (e1 := .add (.const (invSucc 1)) (.add (.var 0) (.neg (.const (invSucc 1))))) (e2 := .var 0) fun v => by qr2))
    exact R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _))) (hR j S' s hs hS' hS hre)
  · have hre : R.Le s.re (R.ofQ (invSucc 1 + -invSucc (2 * m + 1))) :=
      R.le_trans (R.le_of_eqv (RE.eqv [s.re] (e1 := .var 0)
        (e2 := .add (.add (.var 0) (.neg (.const (invSucc 1)))) (.const (invSucc 1))) fun v => by qr2))
        (R.le_trans (R.add_le_add h (R.le_refl _)) (R.le_of_eqv (RE.eqv []
          (e1 := .add (.const (-invSucc (2 * m + 1))) (.const (invSucc 1)))
          (e2 := .const (invSucc 1 + -invSucc (2 * m + 1))) fun v => by qrpr)))
    exact R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _))) (hL j S' s hs hS' hS hj0 hre)

/-- **`M(x) = O(x^{1/2+ε})` for every `ε` implies the Riemann hypothesis** (uniform form). -/
theorem mertensHalf_rhU (h : MertensHalf) : RiemannHypothesisU := zfhp_rhU (mertensHalf_zfhp h)

/-- **`M(x) = O(x^{1/2+ε})` for every `ε` implies the Riemann hypothesis.** -/
theorem mertensHalf_rh (h : MertensHalf) : RiemannHypothesis := rhU_rh (mertensHalf_rhU h)

end Cx

end TDLean.Constructive

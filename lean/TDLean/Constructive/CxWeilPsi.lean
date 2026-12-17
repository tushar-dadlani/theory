/-
  TDLean.Constructive.CxWeilPsi -- **W865: the digamma term of the Weil explicit formula as a line integral**
  (move 7, stage 3, item 2).

  On the right edge `w = rE t = 3/4 + it` the function `t ↦ tfW(rE t)·ψ(rE t)` (`Cx.psiRE`, W863, total in `t`) is

  * locally uniformly continuous (**`Cx.psiW_loc`**, the modulus as data): on `|t| ≤ A` it is the kernel integrand
    `wFh tfW ξ ξ′ (mX A + 1)(rE t)` (uniformly continuous on a rectangle, `Cx.ucs_wFh`) minus the pole, `log π` and
    prime terms (each locally uniformly continuous on all of `ℝ`), by the split `Cx.wFh_split` and the lower bound
    `Cx.xiE_low` (W864); the local-to-global step is `Cx.locuc_loc`;
  * of two-sided decay (**`Cx.psiW_dec`**): `|ψ(3/4 + it)| ≤ Cψ + |t|` (`Cx.psiE_bd`, from `Cx.psi_all`) and
    `‖tfW(3/4 + it)‖·(1 + |t|) ≤ 32C²/(n+1)²` for `|t| ≥ n` (`Cx.tfW_rE_bd3`, from `Cx.tfH_decay`).

  * **`Cx.wPsi`** `= ∫_ℝ tfW(3/4 + it)·ψ(3/4 + it) dt`, a named line integral (move 10 will enclose it).

  Also: `R.bound_le_abs` (`bound t ≤ |t| + 4`), `Cx.rE_sub_norm`, `Cx.locuc_rE_ent` (an entire function along the
  right edge), `Cx.polE_loc` (the pole terms are locally uniformly continuous and bounded by `16`).

  Nothing here is progress on RH.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWeilEdgeLow
import TDLean.Constructive.CxPoisson
import TDLean.Constructive.CxFE3
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-! ## `bound t ≤ |t| + 4` -/

theorem R.bound_q (t : R) : Q.Le (mq (R.bound t)) (Q.abs (t.seq 0) + mq 3) := by
  have hd := (t.seq 0).den_pos
  have h := Nat.div_mul_le_self ((t.seq 0).num.natAbs + (t.seq 0).den - 1) (t.seq 0).den
  unfold R.bound
  generalize ((t.seq 0).num.natAbs + (t.seq 0).den - 1) / (t.seq 0).den = q at h ⊢
  unfold Q.Le mq ofInt Q.abs
  simp only [add_num, add_den]
  generalize (t.seq 0).num.natAbs = x at h ⊢
  generalize (t.seq 0).den = d at h hd ⊢
  have h2 : q * d + 2 * d ≤ x + 3 * d := by omega
  have h3 : (q + 2) * d = q * d + 2 * d := Nat.add_mul q 2 d
  push_cast
  have h4 : ((q : Int) + 2) * (d : Int) ≤ (x : Int) + 3 * (d : Int) := by
    have := congrArg (fun n : Nat => (n : Int)) h3; push_cast at this; rw [this]; omega
  simpa [Int.mul_one] using h4

/-- **`bound t ≤ |t| + 4`.** -/
theorem R.bound_le_abs (t : R) : R.Le (R.ofQ (mq (R.bound t))) (R.abs t + R.ofQ (mq 4)) := by
  have l1 := R.lower_seq t 0
  have l2 := R.lower_seq (-t) 0
  have h1 : R.Le (R.ofQ (t.seq 0)) (R.abs t + R.ofQ 1) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (t.seq 0)] (e1 := .var 0)
      (e2 := .add (.add (.var 0) (.neg (.const (invSucc 0)))) (.const 1)) fun v => by qrc))
      (R.add_le_add (R.le_trans l1 (R.le_abs_self' t)) (R.le_refl _))
  have h2 : R.Le (-R.ofQ (t.seq 0)) (R.abs t + R.ofQ 1) := by
    have e : R.Eqv (-R.ofQ (t.seq 0)) (R.ofQ ((-t).seq 0) + -R.ofQ (invSucc 0) + R.ofQ 1) :=
      RE.eqv [R.ofQ (t.seq 0)] (e1 := .neg (.var 0))
        (e2 := .add (.add (.neg (.var 0)) (.neg (.const (invSucc 0)))) (.const 1)) fun v => by qrc
    exact R.le_trans (R.le_of_eqv e) (R.add_le_add (R.le_trans l2 (R.le_trans (R.le_abs_self' _)
      (R.le_of_eqv (R.abs_neg_eqv t)))) (R.le_refl _))
  have h3 : R.Le (R.ofQ (Q.abs (t.seq 0))) (R.abs t + R.ofQ 1) :=
    R.le_of_eqv_of_le (RE.eqv [] (e1 := .abs (.const (t.seq 0))) (e2 := .const (Q.abs (t.seq 0))) fun _ => Q.eqv_refl _)
    (R.abs_le_of_both h1 h2)
  refine R.le_trans (R.ofQ_le (R.bound_q t)) (R.le_trans (R.le_of_eqv (R.eqv_symm R.ofQ_add))
    (R.le_trans (R.add_le_add h3 (R.le_refl _)) (R.le_of_eqv ?_)))
  exact RE.eqv [R.abs t] (e1 := .add (.add (.var 0) (.const 1)) (.const (mq 3))) (e2 := .add (.var 0) (.const (mq 4)))
    fun v => by qrc

namespace Cx

/-! ## Local uniform continuity from local pieces -/

/-- **Local to global**: if on every `[−A, A]` the function is a uniformly continuous `g A` plus a fixed locally
  uniformly continuous `Q`, it is locally uniformly continuous. -/
theorem locuc_loc {f Qf : R → Cx} {ωQ : Nat → Nat → Nat} (hQ : LocUC Qf ωQ) {g : Nat → R → Cx}
    {ωg : Nat → Nat → Nat}
    (hg : ∀ A k x y, R.Le (R.abs x) (R.ofQ (mq A)) → R.Le (R.abs y) (R.ofQ (mq A)) →
      R.Le (R.abs (x + -y)) (R.ofQ (invSucc (ωg A k))) → R.Le (norm (g A x + -g A y)) (R.ofQ (invSucc k)))
    (he : ∀ A x, R.Le (R.abs x) (R.ofQ (mq A)) → Eqv (f x) (g A x + Qf x)) :
    LocUC f (fun A k => ωg A (2 * k + 1) + ωQ A (2 * k + 1)) :=
  fun A k x y hx hy hxy => R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (he A x hx)
    (neg_respects (he A y hy))) (add2_alg _ _ _ _)))
    (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add
      (hg A _ x y hx hy (R.le_trans hxy (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _)))))
      (hQ A _ x y hx hy (R.le_trans hxy (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _))))))
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc (2 * k + 1)))
        (.const (invSucc (2 * k + 1)))) (e2 := .const (invSucc k)) fun v => by
          simp only [RE.ev]; exact invSucc_double k))))

/-! ## The right edge as a line -/

theorem rE_sub_norm (x y : R) : R.Le (norm (rE x + -rE y)) (R.abs (x + -y)) := by
  show R.Le (R.abs (R.ofQ (invSucc 3 + invSucc 1) + -R.ofQ (invSucc 3 + invSucc 1)) + R.abs (x + -y)) _
  have h0 : R.Le (R.abs (R.ofQ (invSucc 3 + invSucc 1) + -R.ofQ (invSucc 3 + invSucc 1))) (R.ofQ 0) :=
    R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [] (e1 := .add (.const (invSucc 3 + invSucc 1))
      (.neg (.const (invSucc 3 + invSucc 1)))) (e2 := .const 0) fun v => by simp only [RE.ev]; decide))) (R.abs_ofQ_le (by decide))
  exact R.le_trans (R.add_le_add h0 (R.le_refl _)) (R.le_of_eqv (RE.eqv [R.abs (x + -y)]
    (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by qrc))

/-- **An entire function along the right edge** is locally uniformly continuous. -/
theorem locuc_rE_ent {F F' : Cx → Cx} (E : Ent F F') :
    LocUC (fun t => F (rE t)) (fun A k => E.ω (A + 1) 0 + (E.B' (A + 1) + 1) * (k + 1)) :=
  fun A k x y hx hy hxy => deriv_ucF (fun e ha => Ball_respects (A + 1) e ha) (E.der (A + 1))
    (fun z hz => E.bF' (A + 1) z hz) (fun e => E.eF e) k (rE x) (rE y) (rE_normA hx) (rE_normA hy)
    (R.le_trans (rE_sub_norm x y) hxy)

/-! ## The pole terms -/

theorem polE_bd (t : R) : R.Le (norm (polE t)) (R.ofQ (mq 16)) :=
  R.le_trans (bd_add (inv_bdK (K := 3) _ rfl) (inv_bdK (K := 3) _ rfl)) (mq_cast_le (by decide))

theorem hf_sub_alg (a b : Cx) : Eqv ((b + -hf) + -(a + -hf)) (b + -a) :=
  CE.eqv [a, b] (e1 := .add (.add (.var 1) (.neg (.const (invSucc 1)))) (.neg (.add (.var 0) (.neg (.const (invSucc 1))))))
    (e2 := .add (.var 1) (.neg (.var 0))) (fun v => by cering) (fun v => by cering)

theorem inv_lipW {a b : Cx} (ha : Apart0 a) (hb : Apart0 b) (h1 : ha.k = 3) (h2 : hb.k = 3) :
    R.Le (norm (inv a ha + -inv b hb)) (R.ofQ (mq 64) * norm (b + -a)) :=
  inv_diff_le (mul_inv a ha) (mul_inv b hb) (R.le_trans (bd_mul (inv_bdK ha h1) (inv_bdK hb h2))
    (mq_cast_le (by decide)))

theorem pole_lip_gen {a b : Cx} (a0 : Apart0 a) (b0 : Apart0 b) (a1 : Apart0 (a + -hf)) (b1 : Apart0 (b + -hf))
    (h0 : a0.k = 3) (h0' : b0.k = 3) (h1 : a1.k = 3) (h1' : b1.k = 3) {d : R} (hd : R.Le (norm (b + -a)) d) :
    R.Le (norm ((inv a a0 + inv (a + -hf) a1) + -(inv b b0 + inv (b + -hf) b1))) (R.ofQ (mq 128) * d) := by
  refine R.le_of_eqv_of_le (norm_respects (add2_alg _ _ _ _)) (R.le_trans (norm_add_le _ _) ?_)
  have l1 := R.le_trans (inv_lipW a0 b0 h0 h0') (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 64)) hd)
  have l2 := R.le_trans (inv_lipW a1 b1 h1 h1') (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 64))
    (R.le_of_eqv_of_le (norm_respects (hf_sub_alg a b)) hd))
  refine R.le_trans (R.add_le_add l1 l2) (R.le_of_eqv ?_)
  exact RE.eqv [d] (e1 := .add (.mul (.const (mq 64)) (.var 0)) (.mul (.const (mq 64)) (.var 0)))
    (e2 := .mul (.const (mq 128)) (.var 0)) fun v => by qrc

theorem rE_sub_norm' (x y : R) : R.Le (norm (rE y + -rE x)) (R.abs (x + -y)) :=
  R.le_trans (rE_sub_norm y x) (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqv [x, y]
    (e1 := .add (.var 1) (.neg (.var 0))) (e2 := .neg (.add (.var 0) (.neg (.var 1)))) fun v => by qrc))
    (R.abs_neg_eqv _)))

theorem polE_lip (x y : R) : R.Le (norm (polE x + -polE y)) (R.ofQ (mq 128) * R.abs (x + -y)) :=
  pole_lip_gen _ _ _ _ rfl rfl rfl rfl (rE_sub_norm' x y)

theorem polE_loc : LocUC polE (fun _ k => 128 * (k + 1)) := fun A k x y _ _ hxy =>
  R.le_trans (polE_lip x y) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 128)) hxy)
    (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 128)) (.const (invSucc (128 * (k + 1)))))
      (e2 := .const (ofInt ((128 : Nat) : Int) * invSucc (128 * (k + 1)))) fun _ => Q.eqv_refl _))
      (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _)))))

/-! ## The weight on the right edge -/

theorem tfW_rE_bd0 (t : R) : R.Le (norm (tfW (rE t))) (R.ofQ (mq CW)) :=
  R.le_trans (tfW_rE_bd (n := 0) (R.le_trans (R.ofQ_le (ofInt_nonneg 0)) (R.abs_nonneg t)))
    (R.le_of_eqv (RE.eqv [] (e1 := .const (mq CW * (invSucc 0 * invSucc 0))) (e2 := .const (mq CW)) fun v => by
      simp only [RE.ev]; generalize CW = c; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring))

theorem wp_le_add (x : R) {p : R} (hp : R.Le (R.ofQ 0) p) : R.Le x (x + p) :=
  R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qrc))
    (R.add_le_add (R.le_refl x) hp)

theorem nn_sq {c : Q} (hc : Q.Le 0 c) (x : R) : R.Le (R.ofQ 0) (R.ofQ c * (x * x)) :=
  R.mul_nonneg (R.ofQ_le hc) (R.mul_self_nonneg x)

/-- `(1 + a)² ≤ 2(1 + 4a²)`. -/
theorem sq1_le (a : R) :
    R.Le ((R.ofQ 1 + a) * (R.ofQ 1 + a)) (R.ofQ (mq 2) * (R.ofQ 1 + R.ofQ (mq 4) * (a * a))) := by
  have p := R.add_le_add (nn_sq (c := mq 1) (by decide) (R.ofQ 1 + -a)) (nn_sq (c := mq 6) (by decide) a)
  refine R.le_trans (wp_le_add _ (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0))
    fun v => by simp only [RE.ev]; decide)) p)) (R.le_of_eqv ?_)
  exact RE.eqv [a] (e1 := .add (.mul (.add (.const 1) (.var 0)) (.add (.const 1) (.var 0)))
      (.add (.mul (.const (mq 1)) (.mul (.add (.const 1) (.neg (.var 0))) (.add (.const 1) (.neg (.var 0)))))
        (.mul (.const (mq 6)) (.mul (.var 0) (.var 0)))))
    (e2 := .mul (.const (mq 2)) (.add (.const 1) (.mul (.const (mq 4)) (.mul (.var 0) (.var 0))))) fun v => by qrc

/-- `1 + a ≤ 2(1 + 4a²)`. -/
theorem lin1_le (a : R) : R.Le (R.ofQ 1 + a) (R.ofQ (mq 2) * (R.ofQ 1 + R.ofQ (mq 4) * (a * a))) := by
  have p := nn_sq (c := mq 8) (by decide) (a + -R.ofQ (invSucc 15))
  have p2 : R.Le (R.ofQ 0) (R.ofQ (mq 8) * ((a + -R.ofQ (invSucc 15)) * (a + -R.ofQ (invSucc 15))) +
      R.ofQ (mq 1 + -invSucc 31)) :=
    R.le_trans p (wp_le_add _ (R.ofQ_le (by decide)))
  refine R.le_trans (wp_le_add _ p2) (R.le_of_eqv ?_)
  exact RE.eqv [a] (e1 := .add (.add (.const 1) (.var 0))
      (.add (.mul (.const (mq 8)) (.mul (.add (.var 0) (.neg (.const (invSucc 15)))) (.add (.var 0) (.neg (.const (invSucc 15))))))
        (.const (mq 1 + -invSucc 31))))
    (e2 := .mul (.const (mq 2)) (.add (.const 1) (.mul (.const (mq 4)) (.mul (.var 0) (.var 0))))) fun v => by qrc

/-- **`‖tfW(3/4 + it)‖·(1 + |t|) ≤ 4·CW/(n+1)²`** for `|t| ≥ n`. -/
theorem tfW_rE_bd3 {t : R} {n : Nat} (hn : R.Le (R.ofQ (mq n)) (R.abs t)) :
    R.Le (norm (tfW (rE t)) * (R.ofQ 1 + R.abs t)) (R.ofQ (mq (4 * CW) * (invSucc n * invSucc n))) := by
  refine R.le_trans (R.mul_le_mul_nonneg (R.le_of_eqv (norm_respects (tfW_rE t)))
    (R.le_trans (R.ofQ_le (by decide)) (wp_le_add _ (R.abs_nonneg t)))) ?_
  generalize hz : (⟨R.ofQ (qr 2 0) * -t, R.ofQ (mq 1)⟩ : Cx) = z
  have hd := tfH_decay z
  have hzre : R.Eqv z.re (R.ofQ (qr 2 0) * -t) := by rw [← hz]; exact R.eqv_refl _
  have hzim : R.Eqv z.im (R.ofQ (mq 1)) := by rw [← hz]; exact R.eqv_refl _
  have hB : R.Le (R.ofQ (mq (tfC * tfC)) * R.exp (R.abs z.im + R.abs z.im)) (R.ofQ (mq CW)) := by
    refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_trans (R.le_of_eqv (R.exp_respects
      (R.add_respects (R.abs_respects hzim) (R.abs_respects hzim)))) e2_le8')) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .mul (.const (mq (tfC * tfC))) (.const (mq 8))) (e2 := .const (mq CW)) fun v => by
      simp only [RE.ev]; unfold CW; generalize tfC = c; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den,
        Int.natCast_mul]; push_cast; iring
  -- `1 + x² = 1 + 4a²`, `a = |t|`
  have eY : R.Eqv (R.ofQ 1 + z.re * z.re) (R.ofQ 1 + R.ofQ (mq 4) * (R.abs t * R.abs t)) := by
    refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.mul_respects hzre hzre)) ?_
    refine R.eqv_trans ?_ (R.add_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.eqv_symm (abs_sq_eqv t))))
    exact RE.eqv [t] (e1 := .add (.const 1) (.mul (.mul (.const (qr 2 0)) (.neg (.var 0))) (.mul (.const (qr 2 0)) (.neg (.var 0)))))
      (e2 := .add (.const 1) (.mul (.const (mq 4)) (.mul (.var 0) (.var 0)))) fun v => by qrc
  generalize R.abs t = a at hn eY ⊢
  generalize R.ofQ 1 + z.re * z.re = Y at hd eY
  have ha0 : R.Le (R.ofQ 0) a := R.le_trans (R.ofQ_le (ofInt_nonneg n)) hn
  have h1a : R.Le (R.ofQ 0) (R.ofQ 1 + a) := R.le_trans (R.ofQ_le (by decide)) (wp_le_add _ ha0)
  have s1 := R.le_trans (sq1_le a) (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.eqv_symm eY)))
  have s2 := R.le_trans (lin1_le a) (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.eqv_symm eY)))
  have h2Y : R.Le (R.ofQ 0) (R.ofQ (mq 2) * Y) := R.le_trans h1a s2
  have s3 := rmul_le2 s1 s2 h2Y h1a
  have s4 : R.Le (R.ofQ (mq (n + 1))) (R.ofQ 1 + a) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (n + 1))) (e2 := .add (.const 1) (.const (mq n))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; push_cast; iring))
      (R.add_le_add (R.le_refl _) hn)
  have hq0 : R.Le (R.ofQ 0) (R.ofQ (mq (n + 1))) := R.ofQ_le (ofInt_nonneg _)
  have s5 : R.Le ((R.ofQ 1 + a) * (R.ofQ (mq (n + 1)) * R.ofQ (mq (n + 1))))
      ((R.ofQ 1 + a) * ((R.ofQ 1 + a) * (R.ofQ 1 + a))) :=
    R.mul_le_mul_left' h1a (rmul_le2 s4 s4 h1a hq0)
  have hN := norm_nonneg (tfH z)
  have s6 : R.Le (norm (tfH z) * ((R.ofQ 1 + a) * (R.ofQ (mq (n + 1)) * R.ofQ (mq (n + 1)))))
      (R.ofQ (mq (4 * CW))) := by
    have e3 : R.Eqv ((R.ofQ 1 + a) * ((R.ofQ 1 + a) * (R.ofQ 1 + a))) ((R.ofQ 1 + a) * (R.ofQ 1 + a) * (R.ofQ 1 + a)) :=
      RE.eqv [R.ofQ 1 + a] (e1 := .mul (.var 0) (.mul (.var 0) (.var 0))) (e2 := .mul (.mul (.var 0) (.var 0)) (.var 0))
        fun v => by qrc
    refine R.le_trans (R.mul_le_mul_left' hN (R.le_trans s5 (R.le_of_eqv e3))) ?_
    refine R.le_trans (R.mul_le_mul_left' hN s3) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [norm (tfH z), Y] (e1 := .mul (.var 0) (.mul (.mul (.const (mq 2)) (.var 1))
      (.mul (.const (mq 2)) (.var 1)))) (e2 := .mul (.const (mq 4)) (.mul (.var 0) (.mul (.var 1) (.var 1)))) fun v => by qrc))
      (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (by decide)) (R.le_trans hd hB)) (R.le_of_eqv ?_))
    exact RE.eqv [] (e1 := .mul (.const (mq 4)) (.const (mq CW))) (e2 := .const (mq (4 * CW))) fun v => by
      simp only [RE.ev]; generalize CW = c; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring
  generalize norm (tfH z) = X at s6 hN ⊢
  have e : R.Eqv (X * (R.ofQ 1 + a))
      (X * ((R.ofQ 1 + a) * (R.ofQ (mq (n + 1)) * R.ofQ (mq (n + 1)))) * R.ofQ (invSucc n * invSucc n)) :=
    RE.eqv [X, a] (e1 := .mul (.var 0) (.add (.const 1) (.var 1)))
      (e2 := .mul (.mul (.var 0) (.mul (.add (.const 1) (.var 1)) (.mul (.const (mq (n + 1))) (.const (mq (n + 1))))))
      (.const (invSucc n * invSucc n))) fun v => by qrc
  refine R.le_trans (R.le_of_eqv e) (R.le_trans (R.mul_le_mul_nonneg s6 (R.ofQ_le (Q.mul_nonneg (invSucc_nonneg _)
    (invSucc_nonneg _)))) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const (mq (4 * CW))) (.const (invSucc n * invSucc n)))
    (e2 := .const (mq (4 * CW) * (invSucc n * invSucc n))) fun v => by qrc

/-! ## The kernel integrand on `|t| ≤ A` -/

/-- The rectangle `[1/2, 1] × [−(A+1), A+1]` around the right edge. -/
def rWA (A : Nat) : Rct := ⟨invSucc 1, 1, -mq (A + 1), mq (A + 1), by decide, negmq_lt_mq A⟩

theorem rWA_bd (A : Nat) : (rWA A).Bd (A + 1) :=
  ⟨Q.le_trans (by decide : Q.Le (Q.abs (invSucc 1)) (mq 1)) (mq_le_of (Nat.le_add_left _ _)),
   Q.le_trans (by decide : Q.Le (Q.abs 1) (mq 1)) (mq_le_of (Nat.le_add_left _ _)),
   negmq_abs_le (A + 1), mq_abs_le (A + 1)⟩

theorem rWA_in {A : Nat} {t : R} (ht : R.Le (R.abs t) (R.ofQ (mq A))) : (rWA A).In (rE t) := by
  have hA : R.Le (R.abs t) (R.ofQ (mq (A + 1))) := R.le_trans ht (mq_cast_le (Nat.le_succ A))
  refine ⟨⟨R.ofQ_le (show Q.Le (invSucc 1) (invSucc 3 + invSucc 1) by decide),
    R.ofQ_le (show Q.Le (invSucc 3 + invSucc 1) 1 by decide)⟩, ?_, R.le_trans (R.le_abs_self' t) hA⟩
  have h1 : R.Le (-t) (R.ofQ (mq (A + 1))) := R.le_trans (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv t))) hA
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.neg_le_neg h1) (R.le_of_eqv ?_))
  · exact RE.eqv [] (e1 := .const (-mq (A + 1))) (e2 := .neg (.const (mq (A + 1)))) fun v => by
      simp only [RE.ev]; exact Q.eqv_refl _
  · exact RE.eqv [t] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun v => by qrc

/-- The kernel index on `|t| ≤ A`. -/
abbrev mX (A : Nat) : Nat := 2 * (2 * cXE A + 1) + 1

/-- The kernel integrand `tfW·ξ′·kern(ξ)` at `rE t` is uniformly continuous on `|t| ≤ A`. -/
theorem P1_uc (A k : Nat) (x y : R) (hx : R.Le (R.abs x) (R.ofQ (mq A))) (hy : R.Le (R.abs y) (R.ofQ (mq A)))
    (hxy : R.Le (R.abs (x + -y)) (R.ofQ (invSucc ((ucs_wFh (tfWEnt.holo (rWA_bd A)) (xiHolo (rWA_bd A)) (mX A + 1)).1 k)))) :
    R.Le (norm (wFh tfW Xi Xid (mX A + 1) (rE x) + -wFh tfW Xi Xid (mX A + 1) (rE y))) (R.ofQ (invSucc k)) :=
  (ucs_wFh (tfWEnt.holo (rWA_bd A)) (xiHolo (rWA_bd A)) (mX A + 1)).2 k (rE x) (rE y) (rWA_in hx) (rWA_in hy)
    (R.le_trans (rE_sub_norm x y) hxy)

/-! ## The other terms -/

/-- `−tfW·(1/w + 1/(w − 1/2)) + log π·tfW + 2·tfW·L(2w)` on the right edge. -/
abbrev QfE (t : R) : Cx :=
  -(tfW (rE t) * polE t) + (ofR R.lpi * tfW (rE t) + ofR (R.ofQ 2) * (tfW (rE t) * lamE t))

def QfE_loc : (ω : Nat → Nat → Nat) ×' LocUC QfE ω :=
  have U3 := locuc_rE_ent tfWEnt
  have U2 := locuc_mul U3 polE_loc tfW_rE_bd0 polE_bd
  have U4 := locuc_congr wpF_sum (locuc_tsum (fun m => (wpF_loc m).2) wpF_tpb)
  ⟨_, locuc_add (locuc_negf U2) (locuc_add (locuc_cmul (ofR R.lpi) U3) (locuc_cmul (ofR (R.ofQ 2)) U4))⟩

theorem psw_alg (W P p L Z : Cx) :
    Eqv (W * P) (W * (p + (-L + P + -(ofR (R.ofQ 2) * Z))) + (-(W * p) + (L * W + ofR (R.ofQ 2) * (W * Z)))) :=
  CE.eqv [W, P, p, L, Z] (e1 := .mul (.var 0) (.var 1))
    (e2 := .add (.mul (.var 0) (.add (.var 2) (.add (.add (.neg (.var 3)) (.var 1)) (.neg (.mul (.const 2) (.var 4))))))
      (.add (.neg (.mul (.var 0) (.var 2))) (.add (.mul (.var 3) (.var 0)) (.mul (.const 2) (.mul (.var 0) (.var 4))))))
    (fun v => by cering) (fun v => by cering)

/-- On `|t| ≤ A`: `tfW·ψ = wFh tfW ξ ξ′ (mX A + 1) + QfE`. -/
theorem psiW_split {A : Nat} {t : R} (ht : R.Le (R.abs t) (R.ofQ (mq A))) :
    Eqv (tfW (rE t) * psiRE t) (wFh tfW Xi Xid (mX A + 1) (rE t) + QfE t) :=
  eqv_trans (psw_alg _ _ _ _ _) (add_respects (eqv_symm (wFh_split (Nat.le_refl _) t (xiE_low ht))) (eqv_refl _))

/-- **`t ↦ tfW(3/4 + it)·ψ(3/4 + it)` is locally uniformly continuous** (modulus as data). -/
def psiW_loc : (ω : Nat → Nat → Nat) ×' LocUC (fun t => tfW (rE t) * psiRE t) ω :=
  ⟨_, locuc_loc QfE_loc.2 (g := fun A t => wFh tfW Xi Xid (mX A + 1) (rE t)) P1_uc (fun _ _ hx => psiW_split hx)⟩

/-! ## The size of `ψ` on the right edge -/

/-- The constant of `Cx.psiRE_bd0`. -/
abbrev Cps : R :=
  R.ofQ (mq (R.bound (R.ofQ (invSucc 3 + invSucc 1)) + Z0 + 8)) +
    (R.ofQ (mq (2 * (1 * 2)) * mq (2 * (15 + 1)) * invSucc 0 * mq (NSt 1 + 1)) +
      (R.lnat (2 * 1 + 1) + R.ofQ 2 + (R.ofQ (mq 1) + R.ofQ (mq (2 * (2 * 1 + 1 + 1)))) + R.ofQ (mq 1)) +
      R.ofQ (mq (8 * (Z0 + 1))) + R.ofQ (mq (2 * (3 + 1))))

/-- Its integer bound. -/
abbrev Kps : Nat := R.bound Cps

theorem cps_alg (C M a l q r p c8 c2 : R) :
    R.Eqv (C + ((M + a) + l + q + r + p) + c8 + c2) (M + (C + (l + q + r + p) + c8 + c2) + a) :=
  RE.eqv [C, M, a, l, q, r, p, c8, c2]
    (e1 := .add (.add (.add (.var 0) (.add (.add (.add (.add (.add (.var 1) (.var 2)) (.var 3)) (.var 4)) (.var 5)) (.var 6)))
      (.var 7)) (.var 8))
    (e2 := .add (.add (.var 1) (.add (.add (.add (.var 0) (.add (.add (.add (.var 3) (.var 4)) (.var 5)) (.var 6))) (.var 7))
      (.var 8))) (.var 2)) fun v => by qrc

theorem psiRE_bd0 (t : R) : R.Le (norm (psiRE t)) (Cps + R.abs t) := by
  have hp := psi_all (j := 3) (S := SE t) (N := Z0 + 1) (Nat.le_refl _) (rE_fd t).1 (rE_fd t).2.1
    (gaA (rE_fd t).1 (rE_fd t).2.1)
  have hL : R.Le (R.lnat (SE t + (Z0 + 1) + 2))
      (R.ofQ (mq (R.bound (R.ofQ (invSucc 3 + invSucc 1)) + Z0 + 8)) + R.abs t) := by
    have e : SE t + (Z0 + 1) + 2 = R.bound t + (R.bound (R.ofQ (invSucc 3 + invSucc 1)) + Z0 + 4) := by
      show R.bound (R.ofQ (invSucc 3 + invSucc 1)) + R.bound t + 1 + (Z0 + 1) + 2 = _
      generalize R.bound (R.ofQ (invSucc 3 + invSucc 1)) = b0
      generalize R.bound t = bt
      generalize Z0 = z
      omega
    rw [e]
    refine R.le_trans (R.lnat_le_nat _) (R.le_trans (R.le_of_eqv (R.eqv_symm (mq_addR _ _)))
      (R.le_trans (R.add_le_add (R.bound_le_abs t) (R.le_refl _)) (R.le_of_eqv ?_)))
    generalize R.bound (R.ofQ (invSucc 3 + invSucc 1)) + Z0 = B
    exact RE.eqv [R.abs t] (e1 := .add (.add (.var 0) (.const (mq 4))) (.const (mq (B + 4))))
      (e2 := .add (.const (mq (B + 8))) (.var 0)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den]; push_cast; iring
  refine R.le_trans hp (R.le_trans (R.add_le_add (R.add_le_add (R.add_le_add (R.le_refl _) (R.add_le_add
    (R.add_le_add (R.add_le_add (R.add_le_add hL (R.le_refl _)) (R.le_refl _)) (R.le_refl _)) (R.le_refl _)))
    (R.le_refl _)) (R.le_refl _)) (R.le_of_eqv ?_))
  exact cps_alg _ _ _ _ _ _ _ _ _

/-- **`|ψ(3/4 + it)| ≤ Kψ + |t|`.** -/
theorem psiRE_bd (t : R) : R.Le (norm (psiRE t)) (R.ofQ (mq Kps) + R.abs t) :=
  R.le_trans (psiRE_bd0 t) (R.add_le_add (R.le_trans (R.le_abs_self' _) (R.abs_le_bound _)) (R.le_refl _))

/-- **The decay of `tfW·ψ` on the right edge.** -/
theorem psiW_bd {t : R} {n : Nat} (hn : R.Le (R.ofQ (mq n)) (R.abs t)) :
    R.Le (norm (tfW (rE t) * psiRE t)) (R.ofQ (mq ((Kps + 1) * (4 * CW)) * (invSucc n * invSucc n))) := by
  have hW := tfW_rE_bd3 hn
  have hP := psiRE_bd t
  have ha := R.abs_nonneg t
  have hN := norm_nonneg (tfW (rE t))
  refine R.le_trans (norm_mul_le _ _) ?_
  generalize R.abs t = a at hW hP ha
  generalize norm (tfW (rE t)) = X at hW hN ⊢
  have h1 : R.Le (R.ofQ (mq Kps) + a) (R.ofQ (mq (Kps + 1)) * (R.ofQ 1 + a)) := by
    refine R.le_trans (wp_le_add _ (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0))
      fun v => by simp only [RE.ev]; decide)) (R.add_le_add (R.ofQ_le (by decide : Q.Le 0 1))
        (R.mul_nonneg (R.ofQ_le (ofInt_nonneg Kps)) ha)))) (R.le_of_eqv ?_)
    generalize Kps = K
    exact RE.eqv [a] (e1 := .add (.add (.const (mq K)) (.var 0)) (.add (.const 1) (.mul (.const (mq K)) (.var 0))))
      (e2 := .mul (.const (mq (K + 1))) (.add (.const 1) (.var 0))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring
  refine R.le_trans (R.mul_le_mul_left' hN (R.le_trans hP h1)) ?_
  refine R.le_trans (R.le_of_eqv (RE.eqv [X, a] (e1 := .mul (.var 0) (.mul (.const (mq (Kps + 1))) (.add (.const 1) (.var 1))))
    (e2 := .mul (.const (mq (Kps + 1))) (.mul (.var 0) (.add (.const 1) (.var 1)))) fun v => by qrc))
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hW) (R.le_of_eqv ?_))
  generalize Kps = K
  generalize CW = c
  exact RE.eqv [] (e1 := .mul (.const (mq (K + 1))) (.const (mq (4 * c) * (invSucc n * invSucc n))))
    (e2 := .const (mq ((K + 1) * (4 * c)) * (invSucc n * invSucc n))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; iring

/-- **`t ↦ tfW(3/4 + it)·ψ(3/4 + it)` has two-sided decay.** -/
def psiW_dec : (K : Nat) ×' TDecay (fun t => tfW (rE t) * psiRE t) K :=
  ⟨(Kps + 1) * (4 * CW), fun n u hu => R.le_trans (psiW_bd hu) (R.le_of_eqv (R.eqv_trans
    (RE.eqv [] (e1 := .const (mq ((Kps + 1) * (4 * CW)) * (invSucc n * invSucc n)))
      (e2 := .mul (.const (mq ((Kps + 1) * (4 * CW)))) (.const (invSucc n * invSucc n))) fun v => by
        simp only [RE.ev]; exact Q.eqv_refl _)
    (R.mul_respects (R.eqv_refl _) (R.eqv_symm (r2_eqv n)))))⟩

/-- **The digamma term of the explicit formula**: `wPsi = ∫_ℝ tfW(3/4 + it)·ψ(3/4 + it) dt`. -/
def wPsi : Cx := LInt (fun t => tfW (rE t) * psiRE t) psiW_loc.2 psiW_dec.2

end Cx

end TDLean.Constructive

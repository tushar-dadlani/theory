/-
  TDLean.Constructive.CxMertensZero -- **a Mertens bound gives a zero-free half-plane**: under
  `|M(n+1)| ≤ C(n+1)^{σ₀}` with `σ₀ ≥ 0`, `ζ_C(s)·V(s) = 1` for every `s` with `Re s > σ₀`,
  `|Im s| ≥ 1`, so `ζ_C(s) ≠ 0` there, with `|ζ_C(s)| ≥ 1/B` for `‖V‖ ≤ B`. The zeros of
  `F = ζ_C V − 1` spread from `Re s ≥ 3/2` along a horizontal chain of disks at height `Im s`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxMertensId
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The horizontal path -/

theorem rr_end2 {d : Q} {I i : Nat} (hd : Q.Le 0 d) (hId : Q.Eqv (mq I * d) 2) (hi : I ≤ i) :
    rr d 2 i = 0 := by
  refine rr_zero (Q.le_trans (Q.add_le_add (Q.le_refl 2) (Q.neg_le_neg' (Q.le_trans (Q.le_of_eqv (Q.eqv_symm hId))
    (Q.le_of_eqv_of_le (Q.mul_comm _ _) (Q.le_of_le_of_eqv (Q.mul_le_mul_left' hd
      (ofInt_le (Int.ofNat_le.2 hi))) (Q.mul_comm _ _)))))) (Q.le_of_eqv ?_))
  unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, show (2 : Q).num = 2 from rfl,
    show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
  push_cast

theorem rr_two0 (d : Q) : Q.Le 2 (rr d 2 0) :=
  Q.le_trans (Q.le_of_eqv (by unfold Q.Eqv mq ofInt; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; push_cast; iring))
    (rr_ge d 2 0)

/-- **The path**: `(x + r(2, i), y)`, from `Re = x + 2` to `Re = x` at height `y`. -/
abbrev hPth (d x y : Q) (i : Nat) : Q × Q := (x + rr d 2 i, y)

theorem hPth_step {d x y : Q} (hd : Q.Le 0 d) (i : Nat) :
    R.Le (norm (ctr (hPth d x y (i + 1)).1 (hPth d x y (i + 1)).2 + -ctr (hPth d x y i).1 (hPth d x y i).2))
      (R.ofQ (d + d)) := by
  change R.Le (R.abs (R.ofQ (x + rr d 2 (i + 1)) + -R.ofQ (x + rr d 2 i)) +
    R.abs (R.ofQ y + -R.ofQ y)) _
  have hx : R.Le (R.abs (R.ofQ (x + rr d 2 (i + 1)) + -R.ofQ (x + rr d 2 i))) (R.ofQ d) :=
    R.le_of_eqv_of_le (R.abs_respects (RE.eqv [] (e1 := .add (.const (x + rr d 2 (i + 1)))
      (.neg (.const (x + rr d 2 i)))) (e2 := .add (.const (rr d 2 (i + 1)))
        (.neg (.const (rr d 2 i)))) fun v => by
          simp only [RE.ev]; generalize rr d 2 (i + 1) = a; generalize rr d 2 i = b
          unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring))
      (rr_step_R d _ hd i)
  have hy : R.Le (R.abs (R.ofQ y + -R.ofQ y)) (R.ofQ d) :=
    R.le_of_eqv_of_le (R.abs_respects (R.add_neg_eqv _) |> fun h => R.eqv_trans h R.abs_zero_eqv)
      (R.ofQ_le hd)
  exact R.le_trans (R.add_le_add hx hy) (R.le_of_eqv (R.eqv_symm (ofQ_add' _ _)))

/-! ## Boxes in the domain -/

/-- A **good centre**: `cx ≥ σ₀ + a`, `|cx| + |cy| ≤ S + 2 + e`, `|cy| ≥ 1 − e`. -/
abbrev GoodM (σ0 : R) (a : Q) (S : Nat) (e cx cy : Q) : Prop :=
  R.Le (σ0 + R.ofQ a) (R.ofQ cx) ∧
  R.Le (R.abs (R.ofQ cx) + R.abs (R.ofQ cy)) (R.ofQ (mq (S + 2) + e)) ∧
  R.Le (R.ofQ (1 + -e)) (R.abs (R.ofQ cy))

/-- **The box around a good centre, shifted by `t ∈ [0, t_m]`, lies in `MEDom`.** -/
theorem box_ME {σ0 : R} {a : Q} {S j S2 : Nat} {e cx cy wb tm : Q} (hG : GoodM σ0 a S e cx cy) {s : Cx}
    (hb : Box cx cy wb s) {t : R} (ht0 : R.Le (R.ofQ 0) t) (ht1 : R.Le t (R.ofQ tm))
    (hJ : Q.Le (invSucc j + invSucc (2 * j + 1)) (a + -wb))
    (hS : Q.Le (mq (S + 2) + e + (wb + tm) + wb) (mq S2))
    (hK : Q.Le (invSucc 1) (1 + -e + -wb)) :
    MEDom σ0 j S2 (s + ofR t) := by
  obtain ⟨g1, g2, g3⟩ := hG
  have ht := R.le_of_eqv_of_le (R.abs_of_nonneg ht0) ht1
  have hre : R.Le (R.abs (s.re + t + -R.ofQ cx)) (R.ofQ (wb + tm)) :=
    R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [s.re, t, R.ofQ cx]
      (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 2)))
      (e2 := .add (.add (.var 0) (.neg (.var 2))) (.var 1)) fun v => by qring)))
      (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hb.1 ht) (R.le_of_eqv (R.eqv_symm
        (ofQ_add' _ _)))))
  have him : R.Le (R.abs (s.im + R.ofQ 0 + -R.ofQ cy)) (R.ofQ wb) :=
    R.le_of_eqv_of_le (R.abs_respects (RE.eqv [s.im, R.ofQ cy]
      (e1 := .add (.add (.var 0) (.const 0)) (.neg (.var 1)))
      (e2 := .add (.var 0) (.neg (.var 1))) fun v => by qringc)) hb.2
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · -- `Re ≥ σ₀ + 1/(j+1) + 1/(2j+1)`
    show R.Le _ (s.re + t)
    have h1 : R.Le (R.ofQ cx + -s.re) (R.ofQ wb) :=
      R.le_trans (R.le_abs_self' _) (R.le_of_eqv_of_le (R.eqv_symm (R.abs_sub_comm' _ _)) hb.1)
    refine R.le_trans (R.le_of_eqv (RE.eqv [σ0] (e1 := .add (.add (.var 0) (.const (invSucc j)))
      (.const (invSucc (2 * j + 1)))) (e2 := .add (.var 0) (.const (invSucc j + invSucc (2 * j + 1))))
        fun v => by qringc)) (R.le_trans (R.add_le_add (R.le_refl σ0) (R.ofQ_le hJ)) ?_)
    refine R.le_trans (R.le_of_eqv (RE.eqv [σ0] (e1 := .add (.var 0) (.const (a + -wb)))
      (e2 := .add (.add (.var 0) (.const a)) (.neg (.const wb))) fun v => by qringc))
      (R.le_trans (R.add_le_add g1 (R.neg_le_neg h1)) ?_)
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ cx, s.re] (e1 := .add (.var 0) (.neg (.add (.var 0)
      (.neg (.var 1))))) (e2 := .add (.var 1) (.const 0)) fun v => by qringc))
      (R.add_le_add (R.le_refl _) ht0)
  · -- `‖·‖ ≤ S₂`
    show R.Le (R.abs (s.re + t) + R.abs (s.im + R.ofQ 0)) _
    have a1 : R.Le (R.abs (s.re + t)) (R.abs (R.ofQ cx) + R.ofQ (wb + tm)) :=
      R.le_trans (abs_up _ (R.ofQ cx)) (R.add_le_add (R.le_refl _) hre)
    have a2 : R.Le (R.abs (s.im + R.ofQ 0)) (R.abs (R.ofQ cy) + R.ofQ wb) :=
      R.le_trans (abs_up _ (R.ofQ cy)) (R.add_le_add (R.le_refl _) him)
    refine R.le_trans (R.add_le_add a1 a2) (R.le_trans ?_ (R.ofQ_le hS))
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.abs (R.ofQ cx), R.abs (R.ofQ cy)]
      (e1 := .add (.add (.var 0) (.const (wb + tm))) (.add (.var 1) (.const wb)))
      (e2 := .add (.add (.add (.var 0) (.var 1)) (.const (wb + tm))) (.const wb)) fun v => by qring))
      (R.le_trans (R.add_le_add (R.add_le_add g2 (R.le_refl _)) (R.le_refl _)) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.add (.const (mq (S + 2) + e)) (.const (wb + tm))) (.const wb))
        (e2 := .const (mq (S + 2) + e + (wb + tm) + wb)) fun _ => Q.eqv_refl _)))
  · -- `‖· − 1‖ ≥ 1/2`, from `|Im| ≥ 1 − e − wb`
    show R.Le _ (R.abs (s.re + t + -R.ofQ 1) + R.abs (s.im + R.ofQ 0 + -R.ofQ 0))
    have b2 := abs_down (s.im + R.ofQ 0 + -R.ofQ 0) (R.ofQ cy)
    have e2 : R.Eqv (R.abs (s.im + R.ofQ 0 + -R.ofQ 0 + -R.ofQ cy)) (R.abs (s.im + R.ofQ 0 + -R.ofQ cy)) :=
      R.abs_respects (RE.eqv [s.im, R.ofQ cy]
      (e1 := .add (.add (.add (.var 0) (.const 0)) (.neg (.const 0))) (.neg (.var 1)))
      (e2 := .add (.add (.var 0) (.const 0)) (.neg (.var 1))) fun v => by qringc)
    have c2 : R.Le (R.abs (R.ofQ cy) + -R.ofQ wb) (R.abs (s.im + R.ofQ 0 + -R.ofQ 0)) :=
      R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.le_of_eqv_of_le e2 him))) b2
    refine R.le_trans (R.ofQ_le hK) (R.le_trans (R.le_of_eqv (ofQ_sub _ _)) (R.le_trans
      (R.add_le_add (R.le_trans (R.le_of_eqv (ofQ_sub _ _)) (R.le_trans (R.add_le_add (R.le_refl _)
        (R.le_refl _)) (R.le_of_eqv (R.eqv_symm (ofQ_sub _ _))))) (R.le_refl _)) ?_))
    refine R.le_trans (R.add_le_add g3 (R.le_refl _)) (R.le_trans c2 ?_)
    exact R.le_trans (R.le_of_eqv (RE.eqv [R.abs (s.im + R.ofQ 0 + -R.ofQ 0)] (e1 := .var 0)
      (e2 := .add (.const 0) (.var 0)) fun v => by qringc))
      (R.add_le_add (R.abs_nonneg _) (R.le_refl _))

/-! ## Good centres from rational approximations -/

theorem path_goodM {σ0 : R} {L S : Nat} {d x y δ e : Q} {s : Cx}
    (hre : R.Le (σ0 + R.ofQ (invSucc L)) s.re) (hS : R.Le (norm s) (R.ofQ (mq S)))
    (him : R.Le (R.ofQ 1) (R.abs s.im))
    (ex : R.Le (R.abs (s.re + -R.ofQ x)) (R.ofQ δ)) (ey : R.Le (R.abs (s.im + -R.ofQ y)) (R.ofQ δ))
    (hδe : Q.Le (δ + δ) e) (hδ0 : Q.Le 0 δ) (hd : Q.Le 0 d) (i : Nat) :
    GoodM σ0 (invSucc L + -e) S e (hPth d x y i).1 (hPth d x y i).2 := by
  have hδ : Q.Le δ e := Q.le_trans (le_add_of_nonneg_right hδ0) hδe
  show GoodM σ0 (invSucc L + -e) S e (x + rr d 2 i) y
  have hr0 := rr_nonneg d 2 i
  have hr2 := rr_le hd (show Q.Le 0 2 by unfold Q.Le; decide) i
  generalize rr d 2 i = r at hr0 hr2
  have ecx : R.Eqv (R.ofQ (x + r)) (R.ofQ x + R.ofQ r) := ofQ_add' _ _
  have hx := lo_of_abs ex
  refine ⟨?_, ?_, ?_⟩
  · refine R.le_trans (R.le_of_eqv (RE.eqv [σ0] (e1 := .add (.var 0) (.const (invSucc L + -e)))
      (e2 := .add (.add (.var 0) (.const (invSucc L))) (.neg (.const e))) fun v => by qringc))
      (R.le_trans (R.add_le_add hre (R.neg_le_neg (R.ofQ_le hδ))) (R.le_trans hx ?_))
    refine R.le_of_le_of_eqv (R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ x] (e1 := .var 0)
      (e2 := .add (.var 0) (.const 0)) fun v => by qringc)) (R.add_le_add (R.le_refl _) (R.ofQ_le hr0)))
      (R.eqv_symm ecx)
  · have a0 : R.Le (R.abs (R.ofQ (x + r))) (R.abs (R.ofQ x) + R.ofQ 2) :=
      R.le_of_eqv_of_le (R.abs_respects (R.eqv_symm ecx) |> R.eqv_symm) (R.le_trans (R.abs_add_le _ _)
        (R.add_le_add (R.le_refl _) (R.le_of_eqv_of_le (R.abs_of_nonneg (R.ofQ_le hr0)) (R.ofQ_le hr2))))
    have a1 := R.le_trans (abs_up (R.ofQ x) s.re) (R.add_le_add (R.le_refl _)
      (R.le_of_eqv_of_le (R.abs_sub_comm' _ _) ex))
    have a2 := R.le_trans (abs_up (R.ofQ y) s.im) (R.add_le_add (R.le_refl _)
      (R.le_of_eqv_of_le (R.abs_sub_comm' _ _) ey))
    have hxy : R.Le (R.abs (R.ofQ x) + R.abs (R.ofQ y)) (R.ofQ (mq S + e)) := by
      refine R.le_trans (R.add_le_add a1 a2) (R.le_trans (R.le_of_eqv (RE.eqv [R.abs s.re, R.abs s.im]
        (e1 := .add (.add (.var 0) (.const δ)) (.add (.var 1) (.const δ)))
        (e2 := .add (.add (.var 0) (.var 1)) (.const (δ + δ))) fun v => by qring))
        (R.le_trans (R.add_le_add hS (R.ofQ_le hδe)) (R.le_of_eqv (R.eqv_symm (ofQ_add' _ _)))))
    refine R.le_trans (R.add_le_add a0 (R.le_refl _)) (R.le_trans (R.le_of_eqv (RE.eqv [R.abs (R.ofQ x),
      R.abs (R.ofQ y)] (e1 := .add (.add (.var 0) (.const 2)) (.var 1))
      (e2 := .add (.add (.var 0) (.var 1)) (.const 2)) fun v => by qr2)) (R.le_trans
        (R.add_le_add hxy (R.le_refl _)) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq S + e)) (.const 2))
          (e2 := .const (mq (S + 2) + e)) fun v => by
            simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den,
              show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; push_cast; iring))))
  · have b := abs_down (R.ofQ y) s.im
    have c := R.le_trans (R.add_le_add him (R.neg_le_neg (R.le_of_eqv_of_le (R.abs_sub_comm' _ _) ey))) b
    exact R.le_trans (R.le_of_eqv (ofQ_sub _ _)) (R.le_trans (R.add_le_add (R.le_refl _)
      (R.neg_le_neg (R.ofQ_le hδ))) c)

/-! ## The constants, in units of `u = 1/(m+1)`, `m = 64L + 63` -/

theorem q_L8 {L m : Nat} (hm : m = 64 * L + 63) : Q.Eqv (invSucc (2 * (4 * L + 3) + 1)) (invSucc m * mq 8) := by
  subst hm; unfold Q.Eqv invSucc mq ofInt; simp only [mul_num, mul_den]; push_cast; iring

theorem cJM {L m : Nat} (hm : m = 64 * L + 63) :
    Q.Le (invSucc (4 * L + 3) + invSucc (2 * (4 * L + 3) + 1))
      (invSucc L + -invSucc (16 * m + 15) + -(mq 4 * rho m)) := by
  refine Q.le_of_eqv_of_le (Q.eqv_symm (Q.add_respects (q_L16 hm) (q_L8 hm))) (Q.le_of_le_of_eqv ?_
    (Q.eqv_symm (Q.add_respects (Q.add_respects (q_L64 hm) (Q.neg_respects (q_mul 15 m))) (Q.eqv_refl _))))
  have hu : Q.Le 0 (invSucc m) := invSucc_nonneg m
  unfold rho; generalize invSucc m = u at hu ⊢
  refine Q.le_of_eqv_of_le (show Q.Eqv (u * mq 24) (u * mq 16 + u * mq 8) by
    unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring)
    (Q.le_of_le_of_eqv (Q.mul_le_mul_left' hu (show Q.Le (mq 24) (mq 64 + -invSucc 15 + -mq 4) by
      unfold Q.Le; decide)) ?_)
  unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]
  push_cast; iring

theorem cKM (m : Nat) (hm : 63 ≤ m) : Q.Le (invSucc 1) (1 + -invSucc (16 * m + 15) + -(mq 4 * rho m)) :=
  Q.le_trans (show Q.Le (invSucc 1) (1 + -invSucc 63 + -(mq 4 * invSucc 63)) by unfold Q.Le; decide)
    (Q.add_le_add (Q.add_le_add (Q.le_refl 1) (Q.neg_le_neg' (invSucc_anti (by omega))))
      (Q.neg_le_neg' (Q.mul_le_mul_left' (ofInt_nonneg 4) (invSucc_anti hm))))

theorem c0M (m : Nat) :
    Q.Le (1 + invSucc 1) (-invSucc (64 * m + 63) + 2 + -(rho (32 * m + 31) * mq 2)) := by
  have hu : Q.Le (rho (32 * m + 31)) (invSucc 31) := invSucc_anti (by omega)
  exact Q.le_trans (show Q.Le (1 + invSucc 1) (-invSucc 63 + 2 + -(invSucc 31 * mq 2)) by
    unfold Q.Le; decide) (Q.add_le_add (Q.add_le_add (Q.neg_le_neg' (invSucc_anti (by omega)))
      (Q.le_refl 2)) (Q.neg_le_neg' (Q.le_of_le_of_eqv (Q.le_of_eqv_of_le (Q.mul_comm _ _)
        (Q.mul_le_mul_left' (ofInt_nonneg 2) hu)) (Q.mul_comm _ _))))

theorem cId2 (m : Nat) : Q.Eqv (mq (32 * m + 32) * invSucc (16 * m + 15)) 2 := by
  unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, show (2 : Q).num = 2 from rfl,
    show (2 : Q).den = 1 from rfl]; push_cast; iring

theorem cδw (m : Nat) : Q.Le (invSucc (64 * m + 63)) (mq 4 * rho m) := by
  unfold Q.Le invSucc mq ofInt rho invSucc; simp only [mul_num, mul_den]; push_cast; omega

/-! ## The identity on the half-plane -/

/-- **`F = 0` on the start circle** (`Re ≥ 3/2`). -/
theorem start_zeroM {σ0 : R} {C : Nat} (hM : MertensBound σ0 C) (h0 : R.Le (R.ofQ 0) σ0) {j S m : Nat}
    {d x y : Q} (hx : Q.Le (-invSucc (64 * m + 63)) x) (t : R)
    (ht : MEDom σ0 j S (cpath (ctr (hPth d x y 0).1 (hPth d x y 0).2) (R.ofQ (rho (32 * m + 31))) t)) :
    Eqv (mF hM h0 j S _ ht) (ofR (R.ofQ 0)) := by
  refine mF_zero_right hM h0 (k := 1) ht ?_
  have hc := R.le_trans (abs_re_le _) (norm_cpath_sub (ctr (hPth d x y 0).1 (hPth d x y 0).2)
    (rho (32 * m + 31)) (invSucc_nonneg _) t)
  have lo := hi_of_abs hc
  exact R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_add' _ _))) (R.le_trans (R.ofQ_le (Q.le_trans (c0M m)
    (Q.add_le_add (Q.add_le_add hx (rr_two0 d)) (Q.le_refl _)))) (R.le_trans (R.le_of_eqv (ofQ_sub _ _)) lo))

/-- The target is in the domain. -/
theorem mE_of {σ0 : R} {L S : Nat} {s : Cx} (hre : R.Le (σ0 + R.ofQ (invSucc L)) s.re)
    (hS : R.Le (norm s) (R.ofQ (mq S))) (him : R.Le (R.ofQ 1) (R.abs s.im)) :
    MEDom σ0 (4 * L + 3) (S + 3) s := by
  have hJ : Q.Le (invSucc (4 * L + 3) + invSucc (2 * (4 * L + 3) + 1)) (invSucc L) :=
    Q.le_trans (cJM (m := 64 * L + 63) rfl) (Q.le_of_le_of_eqv (Q.add_le_add (Q.add_le_add (Q.le_refl _)
      (Q.neg_le_neg' (invSucc_nonneg _))) (Q.neg_le_neg' (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))))
      (by unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; push_cast; iring))
  refine ⟨⟨R.le_trans ?_ hre, R.le_mq_up hS (by omega)⟩, ?_⟩
  · refine R.le_trans (R.le_of_eqv (RE.eqv [σ0] (e1 := .add (.add (.var 0) (.const (invSucc (4 * L + 3))))
      (.const (invSucc (2 * (4 * L + 3) + 1))))
      (e2 := .add (.var 0) (.const (invSucc (4 * L + 3) + invSucc (2 * (4 * L + 3) + 1)))) fun v => by qringc))
      (R.add_le_add (R.le_refl _) (R.ofQ_le hJ))
  · show R.Le _ (R.abs (s.re + -R.ofQ 1) + R.abs (s.im + -R.ofQ 0))
    refine R.le_trans (R.ofQ_le (show Q.Le (invSucc 1) 1 by unfold Q.Le; decide)) (R.le_trans him ?_)
    exact R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [s.im] (e1 := .var 0)
      (e2 := .add (.var 0) (.neg (.const 0))) fun v => by qringc))) (R.le_trans (R.le_of_eqv
        (RE.eqv [R.abs (s.im + -R.ofQ 0)] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun v => by qringc))
        (R.add_le_add (R.abs_nonneg _) (R.le_refl _)))

/-- **`F = ζ_C V − 1 = 0`** for every `s` with `Re s ≥ σ₀ + 1/(L+1)`, `‖s‖ ≤ S`, `|Im s| ≥ 1`:
the zeros spread from `Re ≥ 3/2` along the horizontal chain at height `≈ Im s`. -/
theorem mertens_identity {σ0 : R} {C : Nat} (hM : MertensBound σ0 C) (h0 : R.Le (R.ofQ 0) σ0)
    {L S : Nat} {s : Cx} (hre : R.Le (σ0 + R.ofQ (invSucc L)) s.re) (hS : R.Le (norm s) (R.ofQ (mq S)))
    (him : R.Le (R.ofQ 1) (R.abs s.im)) (hs : MEDom σ0 (4 * L + 3) (S + 3) s) :
    Eqv (mF hM h0 (4 * L + 3) (S + 3) s hs) (ofR (R.ofQ 0)) := by
  obtain ⟨m, hm⟩ : ∃ m, m = 64 * L + 63 := ⟨_, rfl⟩
  have ex := R.abs_sub_seq s.re (64 * m + 63)
  have ey := R.abs_sub_seq s.im (64 * m + 63)
  generalize s.re.seq (64 * m + 63) = x at ex
  generalize s.im.seq (64 * m + 63) = y at ey
  have hd : Q.Le 0 (invSucc (16 * m + 15)) := invSucc_nonneg _
  have hδ0 : Q.Le 0 (invSucc (64 * m + 63)) := invSucc_nonneg _
  have good := path_goodM (d := invSucc (16 * m + 15)) hre hS him ex ey (cδ m) hδ0 hd
  have hx : Q.Le (-invSucc (64 * m + 63)) x := by
    have hre0 : R.Le (R.ofQ 0) s.re := R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0)
      (e2 := .add (.const 0) (.const 0)) fun v => by qr2)) (R.add_le_add h0 (R.ofQ_le (invSucc_nonneg L)))) hre
    refine R.ofQ_le_reflect (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-invSucc (64 * m + 63)))
      (e2 := .add (.const 0) (.neg (.const (invSucc (64 * m + 63))))) fun v => by qringc))
      (R.le_trans (R.add_le_add hre0 (R.le_refl _)) (lo_of_abs ex)))
  have hwb : Q.Le 0 (mq 4 * rho m) := Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)
  have hbox : ∀ i z, Box (hPth (invSucc (16 * m + 15)) x y i).1 (hPth (invSucc (16 * m + 15)) x y i).2
      (mq 4 * rho m) z → MEDom σ0 (4 * L + 3) (S + 3) z := fun i z hb =>
    mE_respects (eqv_symm (cz_eqv z)) (box_ME (good i) hb (t := R.ofQ 0) (R.le_refl _)
      (R.ofQ_le (invSucc_nonneg m)) (cJM hm) (cS hm S) (cKM m (by omega)))
  have hsh : ∀ i z, Box (hPth (invSucc (16 * m + 15)) x y i).1 (hPth (invSucc (16 * m + 15)) x y i).2
      (mq 4 * rho m) z → ∀ M, m ≤ M → MEDom σ0 (4 * L + 3) (S + 3) (z + ofR (R.ofQ (invSucc M))) :=
    fun i z hb M hM' => box_ME (good i) hb (R.ofQ_le (invSucc_nonneg M)) (R.ofQ_le (invSucc_anti hM'))
      (cJM hm) (cS hm S) (cKM m (by omega))
  have ch := chain_spread (E := MEDom σ0 (4 * L + 3) (S + 3)) (fun h ha => mE_respects h ha)
    (mF_resp hM h0 _ _) (mF_holo hM h0 _ _) (hPth (invSucc (16 * m + 15)) x y) hwb hbox hsh
    (m := m) (M := 32 * m + 31) (Q.le_refl _) (cM m) (add_nonneg hd hd) (fun i => hPth_step hd i)
    (fun t ht => start_zeroM hM h0 hx t ht)
  refine ch (32 * m + 32) s ?_ hs
  show R.Le (R.abs (s.re + -R.ofQ (x + rr (invSucc (16 * m + 15)) 2 (32 * m + 32))) +
    R.abs (s.im + -R.ofQ y)) _
  rw [rr_end2 hd (cId2 m) (Nat.le_refl _)]
  have e1 : R.Eqv (R.ofQ (x + 0)) (R.ofQ x) := R.ofQ_eqv (by
    unfold Q.Eqv; simp only [add_num, add_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl]; push_cast; iring)
  exact R.le_trans (R.add_le_add (R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.eqv_refl _)
    (R.neg_respects e1))) ex) ey) (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_add' _ _))) (R.ofQ_le (cδq m)))

/-- **A Mertens bound gives `ζ_C(s)·V(s) = 1`** on `Re s ≥ σ₀ + 1/(L+1)`, `|Im s| ≥ 1`. -/
theorem mertens_zeta_one {σ0 : R} {C : Nat} (hM : MertensBound σ0 C) (h0 : R.Le (R.ofQ 0) σ0)
    {L S : Nat} {s : Cx} (hre : R.Le (σ0 + R.ofQ (invSucc L)) s.re) (hS : R.Le (norm s) (R.ofQ (mq S)))
    (him : R.Le (R.ofQ 1) (R.abs s.im)) (hs : MEDom σ0 (4 * L + 3) (S + 3) s) :
    Eqv (zetaC (4 * L + 3) (S + 3) s (mE_cdom h0 hs).1.1 (mE_cdom h0 hs).1.2 ⟨1, (mE_cdom h0 hs).2⟩ *
      mSer hM hs.1.2 (mdom_re hs.1)) (ofR (R.ofQ 1)) :=
  mF_one hM h0 hs (mertens_identity hM h0 hre hS him hs)

/-- **The zero-free half-plane from a Mertens bound**: under `|M(n+1)| ≤ C(n+1)^{σ₀}`, `σ₀ ≥ 0`,
`|ζ_C(s)| ≥ 1/(B+1)` on `Re s ≥ σ₀ + 1/(L+1)`, `‖s‖ ≤ S`, `|Im s| ≥ 1`, `B` explicit. -/
theorem mertens_zeta_low {σ0 : R} {C : Nat} (hM : MertensBound σ0 C) (h0 : R.Le (R.ofQ 0) σ0)
    {L S : Nat} {s : Cx} (hre : R.Le (σ0 + R.ofQ (invSucc L)) s.re) (hS : R.Le (norm s) (R.ofQ (mq S)))
    (him : R.Le (R.ofQ 1) (R.abs s.im)) (hs : MEDom σ0 (4 * L + 3) (S + 3) s) :
    R.Le (R.ofQ (invSucc (C * dKm (S + 3) * (4 * L + 3 + 2) + 1)))
      (norm (zetaC (4 * L + 3) (S + 3) s (mE_cdom h0 hs).1.1 (mE_cdom h0 hs).1.2 ⟨1, (mE_cdom h0 hs).2⟩)) := by
  have e := mertens_zeta_one hM h0 hre hS him hs
  have hV : R.Le (norm (mSer hM hs.1.2 (mdom_re hs.1))) (R.ofQ (mq (C * dKm (S + 3) * (4 * L + 3 + 2) + 2))) :=
    dLim_bd _
  have h1 : R.Le (R.ofQ 1) (R.ofQ (mq (C * dKm (S + 3) * (4 * L + 3 + 2) + 1 + 1))
      * norm (zetaC (4 * L + 3) (S + 3) s (mE_cdom h0 hs).1.1 (mE_cdom h0 hs).1.2 ⟨1, (mE_cdom h0 hs).2⟩)) :=
    R.le_of_eqv_of_le (R.eqv_symm norm_ofR_one) (R.le_of_eqv_of_le (norm_respects (eqv_symm
      (eqv_trans (mul_comm' _ _) e))) (norm_mul_le_of hV))
  refine div_out1 h1 (Q.le_of_eqv ?_)
  generalize C * dKm (S + 3) * (4 * L + 3 + 2) = A
  unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast; iring

end Cx

end TDLean.Constructive

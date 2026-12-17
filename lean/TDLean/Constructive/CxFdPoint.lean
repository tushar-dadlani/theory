/-
  TDLean.Constructive.CxFdPoint -- **a large coefficient forces a large value nearby, found by
  search**: if `G(k)` is within `ε` of `Σ_{m<N} aₘ (kη)ᵐ` for `k ≤ n`, `|aₙ| ≥ θ`, `|aₘ| ≤ A`, and the
  step `η` is small, then `Δⁿ` kills `m < n` exactly, isolates `aₙ ηⁿ n!` and leaves a small tail, so
  `|ΔⁿG(0)| ≥ θ|η|ⁿ/2` (`Cx.fd_main`); since `|ΔⁿG(0)| ≤ 2ⁿ max_{k≤n} |G(k)|`, a decidable search finds
  `k ≤ n` with `|G(k)|` bounded below (`Cx.fd_search`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxCoefLow
import TDLean.Constructive.CxRescale
import TDLean.Constructive.CxGeom
import TDLean.Constructive.CxRootsUnity
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## A geometric tail -/

theorem two_mul_half {y x : Q} (hy : Q.Le 0 y) (hx : Q.Le x (invSucc 1)) : Q.Le (mq 2 * (y * x)) y :=
  Q.le_trans (Q.mul_le_mul_left' (ofInt_nonneg 2) (Q.mul_le_mul_left' hy hx)) (Q.le_of_eqv (by
    unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; first | iring | (push_cast; iring)))

theorem geom_tail {x : Q} (h0 : Q.Le 0 x) (h1 : Q.Le x (invSucc 1)) (c : Nat) : ∀ r,
    R.Le (R.fsum (fun t => R.ofQ (qpw x (c + t))) r + R.ofQ (mq 2 * qpw x (c + r))) (R.ofQ (mq 2 * qpw x c))
  | 0 => R.le_of_eqv (RE.eqv [] (e1 := .add (.const 0) (.const (mq 2 * qpw x c))) (e2 := .const (mq 2 * qpw x c))
      fun v => by qr2)
  | r + 1 => by
    have ih := geom_tail h0 h1 c r
    have hy := qpw_nonneg' h0 (c + r)
    have hs : Q.Le (mq 2 * (qpw x (c + r) * x)) (qpw x (c + r)) := two_mul_half hy h1
    refine R.le_trans ?_ ih
    show R.Le (R.fsum (fun t => R.ofQ (qpw x (c + t))) r + R.ofQ (qpw x (c + r)) +
      R.ofQ (mq 2 * (qpw x (c + r) * x))) _
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.ofQ_le hs)) (R.le_of_eqv ?_)
    exact RE.eqv [R.fsum (fun t => R.ofQ (qpw x (c + t))) r] (e1 := .add (.add (.var 0) (.const (qpw x (c + r))))
      (.const (qpw x (c + r)))) (e2 := .add (.var 0) (.const (mq 2 * qpw x (c + r)))) fun v => by
        simp only [RE.ev]; generalize qpw x (c + r) = y; generalize v 0 = z
        unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den]; first | iring | (push_cast; iring)

/-! ## The isolated coefficient -/

theorem pow_kη_alg (k : Nat) (η a : Cx) (m : Nat) :
    Eqv (pow (kN k * η) m * a) ((a * pow η m) * pwk m k) :=
  eqv_trans (mul_respects (pow_mul _ _ m) (eqv_refl _)) (eqv_trans (mul_comm' _ _)
    (eqv_trans (mul_respects (eqv_refl _) (mul_comm' _ _)) (eqv_symm (mul_assoc _ _ _))))

theorem norm_kN_le {k n : Nat} (h : k ≤ n) : R.Le (norm (kN k)) (R.ofQ (mq n)) :=
  R.le_of_eqv_of_le (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg _))))
    (R.ofQ_le (ofInt_le (Int.ofNat_le.2 h)))

/-- A tail term: `|aₘ ηᵐ Δⁿ(kᵐ)(0)| ≤ A 2ⁿ (n|η|)ᵐ`. -/
theorem tail_term {a : Nat → Cx} {η : Cx} {A : Nat} {ηn : Q} (hη0 : Q.Le 0 ηn)
    (ha : ∀ m, R.Le (norm (a m)) (R.ofQ (mq A))) (hη : R.Le (norm η) (R.ofQ ηn)) (n m : Nat) :
    R.Le (norm ((a m * pow η m) * fdn n (pwk m) 0)) (R.ofQ (mq A * mq (2 ^ n) * qpw (mq n * ηn) m)) := by
  have h1 : R.Le (norm (a m * pow η m)) (R.ofQ (mq A) * R.ofQ (qpw ηn m)) :=
    R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_nonneg (ha m) (norm_nonneg _))
      (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (pow_le_qpw hη0 hη m)))
  have h2 : R.Le (norm (fdn n (pwk m) 0)) (R.ofQ (mq (2 ^ n)) * R.ofQ (qpw (mq n) m)) :=
    fdn_bd (pwk m) n 0 fun k _ hk => pow_le_qpw (ofInt_nonneg _) (norm_kN_le (by omega)) m
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_nonneg h1 (norm_nonneg _))
    (R.le_trans (R.mul_le_mul_left' (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (qpw_nonneg' hη0 m))) h2)
      (R.le_of_eqv ?_)))
  refine R.eqv_trans (RE.eqv [] (e1 := .mul (.mul (.const (mq A)) (.const (qpw ηn m)))
    (.mul (.const (mq (2 ^ n))) (.const (qpw (mq n) m))))
    (e2 := .const (mq A * mq (2 ^ n) * (qpw (mq n) m * qpw ηn m))) fun v => by
      simp only [RE.ev]; generalize qpw ηn m = p; generalize qpw (mq n) m = q
      unfold Q.Eqv; simp only [mul_num, mul_den]; first | iring | (push_cast; iring)) (R.ofQ_eqv (Q.mul_respects (Q.eqv_refl _)
        (Q.eqv_symm (qpw_mul _ _ m))))

/-- A geometric tail of complex terms: `|Σ_{t<r} g(t)| + 2C xᶜ⁺ʳ ≤ 2C xᶜ` when `|g(t)| ≤ C x^{c+t}`. -/
theorem tail_sum {g : Nat → Cx} {C x : Q} (hC : Q.Le 0 C) (h0 : Q.Le 0 x) (h1 : Q.Le x (invSucc 1)) (c : Nat)
    (hg : ∀ t, R.Le (norm (g t)) (R.ofQ (C * qpw x (c + t)))) : ∀ r,
    R.Le (norm (esum g r) + R.ofQ (C * (mq 2 * qpw x (c + r)))) (R.ofQ (C * (mq 2 * qpw x c)))
  | 0 => R.le_trans (R.add_le_add norm_zero_le' (R.le_refl _)) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const 0) (.const (C * (mq 2 * qpw x c)))) (e2 := .const (C * (mq 2 * qpw x c))) fun v => by qr2))
  | r + 1 => by
    have ih := tail_sum hC h0 h1 c hg r
    have hy := qpw_nonneg' h0 (c + r)
    have hs : Q.Le (C * (mq 2 * (qpw x (c + r) * x))) (C * qpw x (c + r)) := Q.mul_le_mul_left' hC (two_mul_half hy h1)
    refine R.le_trans ?_ ih
    refine R.le_trans (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_refl _) (hg r))) (R.ofQ_le hs))
      (R.le_of_eqv ?_)
    exact RE.eqv [norm (esum g r)] (e1 := .add (.add (.var 0) (.const (C * qpw x (c + r)))) (.const (C * qpw x (c + r))))
      (e2 := .add (.var 0) (.const (C * (mq 2 * qpw x (c + r))))) fun v => by
        simp only [RE.ev]; generalize qpw x (c + r) = y; generalize v 0 = z
        unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den]; first | iring | (push_cast; iring)

theorem split4_alg (E0 fn T Er : Cx) : Eqv (fn + -(((E0 + fn) + T) + Er)) (-((E0 + T) + Er)) :=
  ⟨RE.eqv [E0.re, fn.re, T.re, Er.re] (e1 := .add (.var 1) (.neg (.add (.add (.add (.var 0) (.var 1)) (.var 2)) (.var 3))))
      (e2 := .neg (.add (.add (.var 0) (.var 2)) (.var 3))) fun v => by qring,
   RE.eqv [E0.im, fn.im, T.im, Er.im] (e1 := .add (.var 1) (.neg (.add (.add (.add (.var 0) (.var 1)) (.var 2)) (.var 3))))
      (e2 := .neg (.add (.add (.var 0) (.var 2)) (.var 3))) fun v => by qring⟩

theorem split_rep_alg (G P : Cx) : Eqv G (P + (G + -P)) :=
  ⟨RE.eqv [G.re, P.re] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) fun v => by qring,
   RE.eqv [G.im, P.im] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) fun v => by qring⟩

/-- **`Δⁿ` isolates the `n`-th coefficient**: `|ΔⁿG(0)| ≥ θ ηⁿ/2` under explicit smallness of the
tail and of the approximation error. -/
theorem fd_main {G : Nat → Cx} {a : Nat → Cx} {η : Cx} {n r A Θ : Nat} {ηn ε : Q} (hη0 : Q.Le 0 ηn)
    (ha : ∀ m, R.Le (norm (a m)) (R.ofQ (mq A))) (han : R.Le (R.ofQ (invSucc Θ)) (norm (a n)))
    (hη : R.Le (norm η) (R.ofQ ηn)) (hηlo : R.Le (norm (a n) * R.ofQ (qpw ηn n)) (norm (a n * pow η n)))
    (hrep : ∀ k, k ≤ n → R.Le (norm (G k + -esum (fun m => pow (kN k * η) m * a m) (n + 1 + r))) (R.ofQ ε))
    (hx : Q.Le (mq n * ηn) (invSucc 1))
    (hT : Q.Le (mq A * mq (2 ^ n) * (mq 2 * qpw (mq n * ηn) (n + 1))) (invSucc Θ * qpw ηn n * invSucc 3))
    (hE : Q.Le (mq (2 ^ n) * ε) (invSucc Θ * qpw ηn n * invSucc 3)) :
    R.Le (R.ofQ (invSucc Θ * qpw ηn n * invSucc 1)) (norm (fdn n G 0)) := by
  -- the pieces
  have e1 := fdn_congr n (fun k => split_rep_alg (G k) (esum (fun m => pow (kN k * η) m * a m) (n + 1 + r))) 0
  have e2 := fdn_add n (fun k => esum (fun m => pow (kN k * η) m * a m) (n + 1 + r))
    (fun k => G k + -esum (fun m => pow (kN k * η) m * a m) (n + 1 + r)) 0
  have e3 : Eqv (fdn n (fun k => esum (fun m => pow (kN k * η) m * a m) (n + 1 + r)) 0)
      (esum (fun m => (a m * pow η m) * fdn n (pwk m) 0) (n + 1 + r)) :=
    eqv_trans (fdn_congr n (fun k => esum_respects' (fun m _ => pow_kη_alg k η (a m) m)) 0)
      (eqv_trans (fdn_esum n (fun m k => (a m * pow η m) * pwk m k) 0 (n + 1 + r))
        (esum_respects' fun m _ => fdn_cmul n _ _ 0))
  have e4 := esum_add (fun m => (a m * pow η m) * fdn n (pwk m) 0) (n + 1) r
  have e5 : Eqv (esum (fun m => (a m * pow η m) * fdn n (pwk m) 0) n) (ofR (R.ofQ 0)) :=
    esum_zero_of fun j hj => eqv_trans (mul_respects (eqv_refl _) (fdn_pow_low hj 0)) (mul_zero_eqv _)
  -- the main term
  have hfn : R.Le (R.ofQ (invSucc Θ * qpw ηn n)) (norm ((a n * pow η n) * fdn n (pwk n) 0)) := by
    have hf1 := R.le_of_eqv (norm_respects (eqv_trans (mul_respects (eqv_refl (a n * pow η n)) (fdn_pow_top n 0))
      (mul_comm' _ _)))
    refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (norm_respects (eqv_trans (mul_respects (eqv_refl (a n * pow η n))
      (fdn_pow_top n 0)) (mul_comm' _ _)))))
    refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (norm_ofR_mul _ _)))
    have hfact : R.Le (R.ofQ 1) (R.abs (R.ofQ (mq (fact n)))) := R.le_trans (R.ofQ_le (ofInt_le
      (Int.ofNat_le.2 (fact_pos n)))) (R.le_abs_self' _)
    have hlo := R.le_trans (R.mul_le_mul_nonneg han (R.ofQ_le (qpw_nonneg' hη0 n))) hηlo
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc Θ * qpw ηn n))
      (e2 := .mul (.const 1) (.mul (.const (invSucc Θ)) (.const (qpw ηn n)))) fun v => by
        simp only [RE.ev]; generalize qpw ηn n = p; unfold Q.Eqv; simp only [mul_num, mul_den,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)))
      (R.le_trans (R.mul_le_mul_nonneg hfact (R.mul_nonneg (R.ofQ_le (invSucc_nonneg _)) (R.ofQ_le (qpw_nonneg' hη0 n))))
        (R.mul_le_mul_left' (R.abs_nonneg _) hlo))
  -- the tail
  have hx0 : Q.Le 0 (mq n * ηn) := Q.mul_nonneg (ofInt_nonneg _) hη0
  have hT' := tail_sum (g := fun t => (a (n + 1 + t) * pow η (n + 1 + t)) * fdn n (pwk (n + 1 + t)) 0)
    (Q.mul_nonneg (ofInt_nonneg _) (ofInt_nonneg _)) hx0 hx (n + 1)
    (fun t => tail_term hη0 ha hη n (n + 1 + t)) r
  have hTail : R.Le (norm (esum (fun t => (a (n + 1 + t) * pow η (n + 1 + t)) * fdn n (pwk (n + 1 + t)) 0) r))
      (R.ofQ (mq A * mq (2 ^ n) * (mq 2 * qpw (mq n * ηn) (n + 1)))) :=
    R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [norm (esum (fun t => (a (n + 1 + t) * pow η (n + 1 + t)) *
      fdn n (pwk (n + 1 + t)) 0) r)] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qr2))
      (R.add_le_add (R.le_refl _) (R.ofQ_le (Q.mul_nonneg (Q.mul_nonneg (ofInt_nonneg _) (ofInt_nonneg _))
        (Q.mul_nonneg (ofInt_nonneg _) (qpw_nonneg' hx0 _)))))) hT'
  -- the approximation error
  have hEr : R.Le (norm (fdn n (fun k => G k + -esum (fun m => pow (kN k * η) m * a m) (n + 1 + r)) 0))
      (R.ofQ (mq (2 ^ n)) * R.ofQ ε) := fdn_bd _ n 0 fun k _ hk => hrep k (by omega)
  -- assemble
  have hS : Eqv (fdn n G 0) (((esum (fun m => (a m * pow η m) * fdn n (pwk m) 0) n +
      (a n * pow η n) * fdn n (pwk n) 0) +
      esum (fun t => (a (n + 1 + t) * pow η (n + 1 + t)) * fdn n (pwk (n + 1 + t)) 0) r) +
      fdn n (fun k => G k + -esum (fun m => pow (kN k * η) m * a m) (n + 1 + r)) 0) :=
    eqv_trans e1 (eqv_trans e2 (add_respects (eqv_trans e3 e4) (eqv_refl _)))
  have hsplit := norm_split_le ((a n * pow η n) * fdn n (pwk n) 0) (fdn n G 0)
  have hdiff := R.le_of_eqv (norm_respects (eqv_trans (add_respects (eqv_refl _) (neg_respects hS))
    (split4_alg _ _ _ _)))
  have hE0 := R.le_of_eqv_of_le (norm_respects e5) norm_zero_le'
  have hrest := R.le_trans hdiff (R.le_of_eqv_of_le (norm_neg _) (R.le_trans (norm_add_le _ _)
    (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add hE0 hTail)) hEr)))
  have key := R.le_trans hfn (R.le_trans hsplit (R.add_le_add (R.le_refl _) hrest))
  have hc : R.Le (R.ofQ 0 + R.ofQ (mq A * mq (2 ^ n) * (mq 2 * qpw (mq n * ηn) (n + 1))) + R.ofQ (mq (2 ^ n)) * R.ofQ ε)
      (R.ofQ (invSucc Θ * qpw ηn n * invSucc 3 + invSucc Θ * qpw ηn n * invSucc 3)) :=
    R.le_trans (R.add_le_add (R.add_le_add (R.le_refl _) (R.ofQ_le hT)) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq (2 ^ n))) (.const ε)) (e2 := .const (mq (2 ^ n) * ε)) fun _ => Q.eqv_refl _))
      (R.ofQ_le hE))) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.add (.const 0) (.const (invSucc Θ * qpw ηn n * invSucc 3))) (.const (invSucc Θ * qpw ηn n * invSucc 3)))
        (e2 := .const (invSucc Θ * qpw ηn n * invSucc 3 + invSucc Θ * qpw ηn n * invSucc 3)) fun v => by qr2))
  have key2 := le_sub_of (R.le_trans key (R.add_le_add (R.le_refl _) hc))
  refine R.le_trans (R.le_of_eqv ?_) key2
  exact RE.eqv [] (e1 := .const (invSucc Θ * qpw ηn n * invSucc 1))
    (e2 := .add (.const (invSucc Θ * qpw ηn n)) (.neg (.const (invSucc Θ * qpw ηn n * invSucc 3 + invSucc Θ * qpw ηn n * invSucc 3))))
    fun v => by simp only [RE.ev]; generalize invSucc Θ * qpw ηn n = M; unfold Q.Eqv invSucc
                simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; first | iring | (push_cast; iring)

/-! ## Finding the point -/

/-- The index found: the first `k ≤ n` whose approximate `|G(k)|` is at least `2e`, `e = 1/(4Λ+4)`. -/
def fdIdx (G : Nat → Cx) (n Λ : Nat) : Nat :=
  firstIdx (fun k => decide (Q.Le (invSucc (4 * Λ + 3) + invSucc (4 * Λ + 3)) ((norm (G k)).seq (4 * Λ + 3)))) n

theorem inv_contra3 (Λ : Nat) : ¬ Q.Le (invSucc Λ) (invSucc (4 * Λ + 3) + invSucc (4 * Λ + 3) + invSucc (4 * Λ + 3)) := by
  unfold Q.Le invSucc; simp only [add_num, add_den]; push_cast; intro h; iring_nf at h
  have h2 : (0 : Int) ≤ (Λ : Int) ^ 2 := by have := Int.natCast_nonneg (Λ ^ 2); push_cast at this; exact this
  have h3 : (0 : Int) ≤ (Λ : Int) ^ 3 := by have := Int.natCast_nonneg (Λ ^ 3); push_cast at this; exact this
  omega

theorem pow2_inv (n : Nat) : Q.Eqv (invSucc (2 ^ n - 1) * mq (2 ^ n)) 1 := by
  have h := Nat.one_le_two_pow (n := n)
  unfold Q.Eqv invSucc mq ofInt; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]
  rw [Nat.sub_add_cancel h]; first | iring | (push_cast; iring)

/-- **`|ΔⁿG(0)| ≥ 2ⁿ/(Λ+1)` ⇒ the search finds `k ≤ n` with `|G(k)| ≥ 1/(4Λ+4)`.** -/
theorem fd_search {G : Nat → Cx} {n Λ : Nat}
    (hS : R.Le (R.ofQ (mq (2 ^ n)) * R.ofQ (invSucc Λ)) (norm (fdn n G 0))) :
    fdIdx G n Λ ≤ n ∧ R.Le (R.ofQ (invSucc (4 * Λ + 3))) (norm (G (fdIdx G n Λ))) := by
  refine ⟨firstIdx_le _ n, ?_⟩
  have hsp := firstIdx_spec (fun k => decide (Q.Le (invSucc (4 * Λ + 3) + invSucc (4 * Λ + 3))
    ((norm (G k)).seq (4 * Λ + 3)))) n (ex_of_not_all _ n fun hall => ?_)
  · have hq : Q.Le (invSucc (4 * Λ + 3) + invSucc (4 * Λ + 3)) ((norm (G (fdIdx G n Λ))).seq (4 * Λ + 3)) :=
      of_decide_eq_true hsp
    refine R.le_trans ?_ (hi_of_abs (R.abs_sub_seq (norm (G (fdIdx G n Λ))) (4 * Λ + 3)))
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (4 * Λ + 3)))
      (e2 := .add (.const (invSucc (4 * Λ + 3) + invSucc (4 * Λ + 3))) (.neg (.const (invSucc (4 * Λ + 3)))))
      fun v => by simp only [RE.ev]; generalize invSucc (4 * Λ + 3) = x; unfold Q.Eqv
                  simp only [add_num, add_den, neg_num, neg_den]; first | iring | (push_cast; iring)))
      (R.add_le_add (R.ofQ_le hq) (R.le_refl _))
  · have hsmall : ∀ k, 0 ≤ k → k ≤ 0 + n → R.Le (norm (G k))
        (R.ofQ (invSucc (4 * Λ + 3) + invSucc (4 * Λ + 3) + invSucc (4 * Λ + 3))) := fun k _ hk => by
      have hnq : ¬ Q.Le (invSucc (4 * Λ + 3) + invSucc (4 * Λ + 3)) ((norm (G k)).seq (4 * Λ + 3)) :=
        of_decide_eq_false (hall k (by omega))
      exact R.le_trans (aux_le (lo_of_abs (R.abs_sub_seq (norm (G k)) (4 * Λ + 3))))
        (R.le_trans (R.add_le_add (R.ofQ_le (Q.le_of_lt (Q.lt_of_not_le hnq))) (R.le_refl _))
          (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc (4 * Λ + 3) + invSucc (4 * Λ + 3)))
            (.const (invSucc (4 * Λ + 3)))) (e2 := .const (invSucc (4 * Λ + 3) + invSucc (4 * Λ + 3) + invSucc (4 * Λ + 3)))
            fun _ => Q.eqv_refl _)))
    have hb := R.le_trans hS (fdn_bd G n 0 hsmall)
    -- cancel `2ⁿ`
    have hc := R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg (2 ^ n - 1))) hb
    refine inv_contra3 Λ (R.ofQ_le_reflect (R.le_trans (R.le_of_eqv ?_) (R.le_trans hc (R.le_of_eqv ?_))))
    · exact R.eqv_trans (RE.eqv [] (e1 := .const (invSucc Λ))
        (e2 := .mul (.mul (.const (invSucc (2 ^ n - 1))) (.const (mq (2 ^ n)))) (.const (invSucc Λ))) fun v => by
          simp only [RE.ev]; exact Q.eqv_trans (Q.eqv_symm (Q.eqv_trans (Q.mul_respects (pow2_inv n) (Q.eqv_refl _))
            (by unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
              show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)))) (Q.eqv_refl _))
        (RE.eqv [] (e1 := .mul (.mul (.const (invSucc (2 ^ n - 1))) (.const (mq (2 ^ n)))) (.const (invSucc Λ)))
          (e2 := .mul (.const (invSucc (2 ^ n - 1))) (.mul (.const (mq (2 ^ n))) (.const (invSucc Λ))))
          fun v => by simp only [RE.ev]; exact Q.mul_assoc _ _ _)
    · refine R.eqv_trans (RE.eqv [] (e1 := .mul (.const (invSucc (2 ^ n - 1))) (.mul (.const (mq (2 ^ n)))
        (.const (invSucc (4 * Λ + 3) + invSucc (4 * Λ + 3) + invSucc (4 * Λ + 3)))))
        (e2 := .mul (.mul (.const (invSucc (2 ^ n - 1))) (.const (mq (2 ^ n))))
          (.const (invSucc (4 * Λ + 3) + invSucc (4 * Λ + 3) + invSucc (4 * Λ + 3))))
        fun v => by simp only [RE.ev]; exact Q.eqv_symm (Q.mul_assoc _ _ _)) ?_
      exact RE.eqv [] (e1 := .mul (.mul (.const (invSucc (2 ^ n - 1))) (.const (mq (2 ^ n))))
          (.const (invSucc (4 * Λ + 3) + invSucc (4 * Λ + 3) + invSucc (4 * Λ + 3))))
        (e2 := .const (invSucc (4 * Λ + 3) + invSucc (4 * Λ + 3) + invSucc (4 * Λ + 3))) fun v => by
          simp only [RE.ev]; exact Q.eqv_trans (Q.mul_respects (pow2_inv n) (Q.eqv_refl _))
            (by generalize invSucc (4 * Λ + 3) + invSucc (4 * Λ + 3) + invSucc (4 * Λ + 3) = y
                unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
                  show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring))

end Cx

end TDLean.Constructive

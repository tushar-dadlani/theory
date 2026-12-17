/-
  TDLean.Constructive.CxExactIVT -- **an exact intermediate value theorem, constructively**: the
  sign of `f` at a point cannot be decided in general, so the classical bisection is not available;
  but if `f` is **locally non-vanishing** (`Cx.LocNZ`: every interval has, in its middle half, a point
  where `|f| ≥ 1/(L+1)`, given as data), the sign there is decided from one rational approximation
  (`Cx.sign_pos`, `Cx.sign_neg`) and bisection runs (`Cx.bstep`). The intervals shrink by `3/4`
  per step, their left ends form a Cauchy sequence with an explicit modulus, and the limit is an
  **exact zero** (`Cx.exact_ivt`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxGridIVT
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Deciding the sign at a point where `f` is apart from `0` -/

theorem inv_not_le (L : Nat) : ¬ Q.Le (invSucc L) (invSucc (2 * L + 1)) := by
  unfold Q.Le invSucc; simp only; push_cast; omega

theorem sign_pos {x : R} {q : Q} {L : Nat} (hc : R.Le (R.ofQ (invSucc L)) (R.abs x))
    (hq : R.Le (R.abs (x + -R.ofQ q)) (R.ofQ (invSucc (2 * L + 1)))) (h0 : Q.Le 0 q) : R.Le (R.ofQ 0) x :=
  R.le_of_not_lt fun hlt => by
    have e := abs_of_nonpos' (R.le_of_lt hlt)
    have lo := hi_of_abs hq
    have h1 : R.Le (-x) (R.ofQ (invSucc (2 * L + 1))) :=
      R.le_trans (R.neg_le_neg lo) (R.le_trans (R.le_of_eqv (RE.eqv []
        (e1 := .neg (.add (.const q) (.neg (.const (invSucc (2 * L + 1))))))
        (e2 := .add (.const (invSucc (2 * L + 1))) (.neg (.const q))) fun v => by qr2))
        (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.ofQ_le h0))) (R.le_of_eqv (RE.eqv []
          (e1 := .add (.const (invSucc (2 * L + 1))) (.neg (.const 0))) (e2 := .const (invSucc (2 * L + 1)))
          fun v => by qr2))))
    exact inv_not_le L (R.ofQ_le_reflect (R.le_trans hc (R.le_of_eqv_of_le e h1)))

theorem sign_neg {x : R} {q : Q} {L : Nat} (hc : R.Le (R.ofQ (invSucc L)) (R.abs x))
    (hq : R.Le (R.abs (x + -R.ofQ q)) (R.ofQ (invSucc (2 * L + 1)))) (h0 : ¬ Q.Le 0 q) : R.Le x (R.ofQ 0) :=
  R.le_of_not_lt fun hlt => by
    have e := R.abs_of_nonneg (R.le_of_lt hlt)
    have hq0 : Q.Le q 0 := Q.le_of_lt (Q.lt_of_not_le h0)
    have h1 : R.Le x (R.ofQ (invSucc (2 * L + 1))) :=
      R.le_trans (aux_le (lo_of_abs hq)) (R.le_trans (R.add_le_add (R.ofQ_le hq0) (R.le_refl _))
        (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 0) (.const (invSucc (2 * L + 1))))
          (e2 := .const (invSucc (2 * L + 1))) fun v => by qr2)))
    exact inv_not_le L (R.ofQ_le_reflect (R.le_trans hc (R.le_of_eqv_of_le e h1)))

/-! ## Local non-vanishing and the bisection step -/

/-- **`f` is locally non-vanishing on `[a₀, b₀]`**: each interval `[a, b] ⊆ [a₀, b₀]` of positive
length has, in its middle half, a point `pt a b` with `|f| ≥ 1/(lev a b + 1)` -- as data. -/
structure LocNZ (f : R → R) (a0 b0 : Q) where
  pt : Q → Q → Q
  lev : Q → Q → Nat
  lo : ∀ a b, Q.Le a0 a → Q.Le b b0 → Q.Lt 0 (b + -a) → Q.Le (a + (b + -a) * invSucc 3) (pt a b)
  hi : ∀ a b, Q.Le a0 a → Q.Le b b0 → Q.Lt 0 (b + -a) → Q.Le (pt a b) (b + -((b + -a) * invSucc 3))
  apart : ∀ a b, Q.Le a0 a → Q.Le b b0 → Q.Lt 0 (b + -a) →
    R.Le (R.ofQ (invSucc (lev a b))) (R.abs (f (R.ofQ (pt a b))))

/-- One bisection step: keep the half on which the sign changes. -/
def bstep (f : R → R) {a0 b0 : Q} (H : LocNZ f a0 b0) (p : Q × Q) : Q × Q :=
  if Q.Le 0 ((f (R.ofQ (H.pt p.1 p.2))).seq (2 * H.lev p.1 p.2 + 1)) then (p.1, H.pt p.1 p.2)
  else (H.pt p.1 p.2, p.2)

/-- The `n`-th interval. -/
def biv (f : R → R) {a0 b0 : Q} (H : LocNZ f a0 b0) : Nat → Q × Q
  | 0 => (a0, b0)
  | n + 1 => bstep f H (biv f H n)

/-- `3/4`. -/
abbrev qtq : Q := ⟨3, 4, by decide⟩

/-- The invariant: positive length, `f ≤ 0` on the left, `≥ 0` on the right, inside `[a₀, b₀]`. -/
abbrev BInv (f : R → R) (a0 b0 : Q) (p : Q × Q) : Prop :=
  Q.Lt 0 (p.2 + -p.1) ∧ R.Le (f (R.ofQ p.1)) (R.ofQ 0) ∧ R.Le (R.ofQ 0) (f (R.ofQ p.2)) ∧
    Q.Le a0 p.1 ∧ Q.Le p.2 b0

theorem quarter_pos {l : Q} (h : Q.Lt 0 l) : Q.Lt 0 (l * invSucc 3) := by
  unfold Q.Lt at *; simp only [mul_num, mul_den, invSucc, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl] at *; push_cast at *; omega

theorem e_left (a b : Q) : Q.Eqv ((b + -a) * invSucc 3) (a + (b + -a) * invSucc 3 + -a) := by
  unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; first | iring | (push_cast; iring)

theorem e_right (a b : Q) : Q.Eqv ((b + -a) * invSucc 3) (b + -(b + -((b + -a) * invSucc 3))) := by
  unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; first | iring | (push_cast; iring)

theorem e_len_left (a b : Q) : Q.Eqv (b + -((b + -a) * invSucc 3) + -a) ((b + -a) * qtq) := by
  unfold Q.Eqv invSucc; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; first | iring | (push_cast; iring)

theorem e_len_right (a b : Q) : Q.Eqv (b + -(a + (b + -a) * invSucc 3)) ((b + -a) * qtq) := by
  unfold Q.Eqv invSucc; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; first | iring | (push_cast; iring)

theorem e_a0 (a : Q) : Q.Eqv a (a + 0) := by
  unfold Q.Eqv; simp only [add_num, add_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
  first | iring | (push_cast; iring)

theorem e_ay (a y : Q) : Q.Eqv (a + (y + -a)) y := by
  unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; first | iring | (push_cast; iring)

theorem ql_left {a b y : Q} (h : Q.Le (a + (b + -a) * invSucc 3) y) : Q.Le ((b + -a) * invSucc 3) (y + -a) :=
  Q.le_trans (Q.le_of_eqv (e_left a b)) (Q.add_le_add h (Q.le_refl (-a)))

theorem ql_right {a b y : Q} (h : Q.Le y (b + -((b + -a) * invSucc 3))) :
    Q.Le ((b + -a) * invSucc 3) (b + -y) :=
  Q.le_trans (Q.le_of_eqv (e_right a b)) (Q.add_le_add (Q.le_refl b) (Q.neg_le_neg' h))

theorem ql_len_left {a b y : Q} (h : Q.Le y (b + -((b + -a) * invSucc 3))) :
    Q.Le (y + -a) ((b + -a) * qtq) :=
  Q.le_trans (Q.add_le_add h (Q.le_refl _)) (Q.le_of_eqv (e_len_left a b))

theorem ql_len_right {a b y : Q} (h : Q.Le (a + (b + -a) * invSucc 3) y) :
    Q.Le (b + -y) ((b + -a) * qtq) :=
  Q.le_trans (Q.add_le_add (Q.le_refl b) (Q.neg_le_neg' h)) (Q.le_of_eqv (e_len_right a b))

theorem le_of_len {a y : Q} (h : Q.Lt 0 (y + -a)) : Q.Le a y :=
  Q.le_trans (Q.le_of_eqv (e_a0 a)) (Q.le_trans (Q.add_le_add (Q.le_refl a) (Q.le_of_lt h))
    (Q.le_of_eqv (e_ay a y)))

/-- **The step keeps the invariant, moves the ends inwards, and shrinks the length by `3/4`.** -/
theorem bstep_spec (f : R → R) {a0 b0 : Q} (H : LocNZ f a0 b0) {p : Q × Q} (hp : BInv f a0 b0 p) :
    BInv f a0 b0 (bstep f H p) ∧ Q.Le p.1 (bstep f H p).1 ∧ Q.Le (bstep f H p).2 p.2 ∧
      Q.Le ((bstep f H p).2 + -(bstep f H p).1) ((p.2 + -p.1) * qtq) := by
  obtain ⟨hl, hfa, hfb, ha0, hb0⟩ := hp
  have hlo := H.lo p.1 p.2 ha0 hb0 hl
  have hhi := H.hi p.1 p.2 ha0 hb0 hl
  have hap := H.apart p.1 p.2 ha0 hb0 hl
  have hq := R.abs_sub_seq (f (R.ofQ (H.pt p.1 p.2))) (2 * H.lev p.1 p.2 + 1)
  have hqp := quarter_pos hl
  have hL := Q.lt_of_lt_of_le hqp (ql_left hlo)
  have hR := Q.lt_of_lt_of_le hqp (ql_right hhi)
  have hay := le_of_len hL
  have hyb := le_of_len hR
  unfold bstep
  by_cases h : Q.Le 0 ((f (R.ofQ (H.pt p.1 p.2))).seq (2 * H.lev p.1 p.2 + 1))
  · rw [if_pos h]
    exact ⟨⟨hL, hfa, sign_pos hap hq h, ha0, Q.le_trans hyb hb0⟩, Q.le_refl _, hyb, ql_len_left hhi⟩
  · rw [if_neg h]
    exact ⟨⟨hR, sign_neg hap hq h, hfb, Q.le_trans ha0 hay, hb0⟩, hay, Q.le_refl _, ql_len_right hlo⟩

/-! ## The nested intervals -/

theorem biv_inv (f : R → R) {a0 b0 : Q} (H : LocNZ f a0 b0) (h0 : BInv f a0 b0 (a0, b0)) :
    ∀ n, BInv f a0 b0 (biv f H n)
  | 0 => h0
  | n + 1 => (bstep_spec f H (biv_inv f H h0 n)).1

theorem biv_mono (f : R → R) {a0 b0 : Q} (H : LocNZ f a0 b0) (h0 : BInv f a0 b0 (a0, b0)) (n : Nat) :
    ∀ d, Q.Le (biv f H n).1 (biv f H (n + d)).1 ∧ Q.Le (biv f H (n + d)).2 (biv f H n).2
  | 0 => ⟨Q.le_refl _, Q.le_refl _⟩
  | d + 1 => by
    obtain ⟨_, h1, h2, _⟩ := bstep_spec f H (biv_inv f H h0 (n + d))
    obtain ⟨i1, i2⟩ := biv_mono f H h0 n d
    exact ⟨Q.le_trans i1 h1, Q.le_trans h2 i2⟩

/-- `(3/4)ⁿ`. -/
abbrev pw34 (n : Nat) : Q := ⟨((3 ^ n : Nat) : Int), 4 ^ n, Nat.pow_pos (by decide)⟩

theorem pw34_succ (l : Q) (n : Nat) : Q.Eqv (l * pw34 n * qtq) (l * pw34 (n + 1)) := by
  unfold Q.Eqv; simp only [mul_num, mul_den, Nat.pow_succ]; first | iring | (push_cast; iring)

theorem e_pw0 (a0 b0 : Q) : Q.Eqv (b0 + -a0) ((b0 + -a0) * pw34 0) := by
  unfold Q.Eqv; simp only [mul_num, mul_den, add_num, add_den, neg_num, neg_den, Nat.pow_zero]; first | iring | (push_cast; iring)

theorem biv_len (f : R → R) {a0 b0 : Q} (H : LocNZ f a0 b0) (h0 : BInv f a0 b0 (a0, b0)) :
    ∀ n, Q.Le ((biv f H n).2 + -(biv f H n).1) ((b0 + -a0) * pw34 n)
  | 0 => Q.le_of_eqv (e_pw0 a0 b0)
  | n + 1 => by
    have hs := (bstep_spec f H (biv_inv f H h0 n)).2.2.2
    have ih := biv_len f H h0 n
    refine Q.le_trans hs (Q.le_trans (Q.le_of_eqv_of_le (Q.mul_comm _ _) (Q.le_of_le_of_eqv
      (Q.mul_le_mul_left' (by unfold Q.Le; decide) ih) (Q.mul_comm _ _))) (Q.le_of_eqv (pw34_succ _ n)))

theorem nat27 : ∀ m : Nat, 27 ^ m * (m + 1) ≤ 64 ^ m
  | 0 => by decide
  | m + 1 => by
    have ih := nat27 m
    have h1 : 27 ^ m * (m + 2) ≤ 2 * 64 ^ m :=
      calc 27 ^ m * (m + 2) ≤ 27 ^ m * (2 * (m + 1)) := Nat.mul_le_mul_left _ (by omega)
        _ = 2 * (27 ^ m * (m + 1)) := by iring
        _ ≤ 2 * 64 ^ m := Nat.mul_le_mul_left _ ih
    have h2 : 27 ^ (m + 1) * (m + 1 + 1) = 27 * (27 ^ m * (m + 2)) := by iring
    rw [h2, Nat.pow_succ]
    have h3 := Nat.mul_le_mul_left 27 h1
    generalize 64 ^ m = X at h3 ⊢
    omega

theorem pw34_3m (m : Nat) : Q.Le (pw34 (3 * m)) (invSucc m) := by
  have h : 3 ^ (3 * m) * (m + 1) ≤ 4 ^ (3 * m) := by
    rw [Nat.pow_mul, Nat.pow_mul]; exact nat27 m
  show ((3 ^ (3 * m) : Nat) : Int) * ((m + 1 : Nat) : Int) ≤ (1 : Int) * ((4 ^ (3 * m) : Nat) : Int)
  rw [Int.one_mul, ← Int.natCast_mul]
  exact Int.ofNat_le.2 h

/-- The modulus: `3(k(L+1) + L)` steps bring the length below `1/(k+1)` when `b₀ − a₀ ≤ L + 1`. -/
abbrev bμ (L : Nat) (k : Nat) : Nat := 3 * (k * (L + 1) + L)

theorem qKL (k L : Nat) : Q.Eqv (mq (L + 1) * invSucc (k * (L + 1) + L)) (invSucc k) := by
  unfold Q.Eqv invSucc mq ofInt; simp only [mul_num, mul_den]; first | iring | (push_cast; iring)

theorem len_mu (f : R → R) {a0 b0 : Q} (H : LocNZ f a0 b0) (h0 : BInv f a0 b0 (a0, b0)) {L : Nat}
    (hL : Q.Le (b0 + -a0) (mq (L + 1))) (k : Nat) :
    Q.Le ((biv f H (bμ L k)).2 + -(biv f H (bμ L k)).1) (invSucc k) := by
  have hpw : Q.Le 0 (pw34 (bμ L k)) := by
    unfold Q.Le; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
    generalize 3 ^ bμ L k = A; generalize 4 ^ bμ L k = B; push_cast; omega
  exact Q.le_trans (biv_len f H h0 _) (Q.le_trans (Q.le_of_le_of_eqv (Q.le_of_eqv_of_le (Q.mul_comm _ _)
    (Q.mul_le_mul_left' hpw hL)) (Q.mul_comm _ _)) (Q.le_trans (Q.mul_le_mul_left' (ofInt_nonneg _)
      (pw34_3m _)) (Q.le_of_eqv (qKL k L))))

theorem absdiff_le {lo hi x y : Q} (h1 : Q.Le lo x) (h2 : Q.Le x hi) (h3 : Q.Le lo y) (h4 : Q.Le y hi) :
    Q.Le (Q.abs (x - y)) (hi + -lo) := by
  have a := Q.add_le_add h2 (Q.neg_le_neg' h3)
  have b := Q.add_le_add h4 (Q.neg_le_neg' h1)
  refine Q.abs_le_of_two a (Q.nonneg_add_of_neg_le (Q.le_trans (Q.le_of_eqv ?_) b))
  unfold Q.Eqv; simp only [sub_def, add_num, add_den, neg_num, neg_den]; first | iring | (push_cast; iring)

/-- The left ends, as a Cauchy sequence. -/
def bseq (f : R → R) {a0 b0 : Q} (H : LocNZ f a0 b0) (h0 : BInv f a0 b0 (a0, b0)) {L : Nat}
    (hL : Q.Le (b0 + -a0) (mq (L + 1))) : _root_.TDLean.Constructive.CauchySeq where
  xs i := R.ofQ (biv f H i).1
  μ := bμ L
  cauchy k i j hi hj := fun n => by
    obtain ⟨i1, i2⟩ := biv_mono f H h0 (bμ L k) (i - bμ L k)
    obtain ⟨j1, j2⟩ := biv_mono f H h0 (bμ L k) (j - bμ L k)
    rw [Nat.add_sub_cancel' hi] at i1 i2
    rw [Nat.add_sub_cancel' hj] at j1 j2
    have ii := le_of_len (biv_inv f H h0 i).1
    have jj := le_of_len (biv_inv f H h0 j).1
    have hd := absdiff_le i1 (Q.le_trans ii i2) j1 (Q.le_trans jj j2)
    exact Q.le_trans hd (Q.le_trans (len_mu f H h0 hL k)
      (le_add_of_nonneg_right (add_nonneg (invSucc_nonneg _) (invSucc_nonneg _))))

/-- **The zero**: the limit of the left ends. -/
def exactZ (f : R → R) {a0 b0 : Q} (H : LocNZ f a0 b0) (h0 : BInv f a0 b0 (a0, b0)) {L : Nat}
    (hL : Q.Le (b0 + -a0) (mq (L + 1))) : R := _root_.TDLean.Constructive.CauchySeq.lim (bseq f H h0 hL)

/-! ## The limit is an exact zero -/

theorem one_mul_inv (n : Nat) : Q.Le (invSucc n) (ofInt ((1 : Nat) : Int) * invSucc n) :=
  Q.le_of_eqv (by unfold Q.Eqv ofInt invSucc; simp only [mul_num, mul_den]; first | iring | (push_cast; iring))

theorem absQ_le' {T : Nat} {a b x : Q} (hTa : Q.Le (-(mq T)) a) (hTb : Q.Le b (mq T)) (hx1 : Q.Le a x)
    (hx2 : Q.Le x b) : R.Le (R.abs (R.ofQ x)) (R.ofQ (mq T)) :=
  R.abs_le_of_both (R.ofQ_le (Q.le_trans hx2 hTb)) (R.le_trans (R.neg_le_neg (R.ofQ_le (Q.le_trans hTa hx1)))
    (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (-(mq T)))) (e2 := .const (mq T)) fun v => by qr2)))

theorem le_add_abs (x y : R) : R.Le x (y + R.abs (x + -y)) :=
  R.le_trans (R.le_of_eqv (RE.eqv [x, y] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1))))
    fun v => by qring)) (R.add_le_add (R.le_refl _) (R.le_abs_self' _))

/-- **Exact IVT**: for `f` locally non-vanishing and uniformly continuous on `|x| ≤ T + 1`, with
`f(a₀) ≤ 0 ≤ f(b₀)` on `[a₀, b₀] ⊆ [−T, T]`, the limit `t = exactZ …` of the bisection has
**`f(t) = 0`** and `a₀ ≤ t ≤ b₀`. -/
theorem exact_ivt (f : R → R) {a0 b0 : Q} (H : LocNZ f a0 b0) (h0 : BInv f a0 b0 (a0, b0)) {L : Nat}
    (hL : Q.Le (b0 + -a0) (mq (L + 1))) {T : Nat} (hTa : Q.Le (-(mq T)) a0) (hTb : Q.Le b0 (mq T))
    (ω : Nat → Nat)
    (hU : ∀ k x y, R.Le (R.abs x) (R.ofQ (mq (T + 1))) → R.Le (R.abs y) (R.ofQ (mq (T + 1))) →
      R.Le (R.abs (x + -y)) (R.ofQ (invSucc (ω k))) → R.Le (R.abs (f x + -f y)) (R.ofQ (invSucc k))) :
    R.Eqv (f (exactZ f H h0 hL)) (R.ofQ 0) ∧ R.Le (R.ofQ a0) (exactZ f H h0 hL) ∧
      R.Le (exactZ f H h0 hL) (R.ofQ b0) := by
  have near : ∀ k, R.Le (R.abs (R.ofQ (biv f H (bμ L k)).1 + -exactZ f H h0 hL)) (R.ofQ (invSucc k)) :=
    fun k => R.le_of_near (_root_.TDLean.Constructive.CauchySeq.lim_spec (bseq f H h0 hL) k (bμ L k) (Nat.le_refl _))
  have inb : ∀ i, Q.Le a0 (biv f H i).1 ∧ Q.Le (biv f H i).1 b0 ∧ Q.Le a0 (biv f H i).2 ∧ Q.Le (biv f H i).2 b0 :=
    fun i => by
      obtain ⟨hl, _, _, ha, hb⟩ := biv_inv f H h0 i
      have := le_of_len hl
      exact ⟨ha, Q.le_trans this hb, Q.le_trans ha this, hb⟩
  have hT1 : ∀ x : Q, Q.Le a0 x → Q.Le x b0 → R.Le (R.abs (R.ofQ x)) (R.ofQ (mq (T + 1))) := fun x h1 h2 =>
    R.le_trans (absQ_le' hTa hTb h1 h2) (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (Nat.le_succ _))))
  -- `|t| ≤ T + 1`
  have ht : R.Le (R.abs (exactZ f H h0 hL)) (R.ofQ (mq (T + 1))) := by
    have h1 := absQ_le' hTa hTb (inb (bμ L 0)).1 (inb (bμ L 0)).2.1
    refine R.le_trans (abs_up _ (R.ofQ (biv f H (bμ L 0)).1)) (R.le_trans (R.add_le_add h1
      (R.le_of_eqv_of_le (R.abs_sub_comm' _ _) (near 0))) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const (mq T)) (.const (invSucc 0))) (e2 := .const (mq (T + 1))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv invSucc mq ofInt; simp only [add_num, add_den]; first | iring | (push_cast; iring))))
  refine ⟨R.le_antisymm ?_ ?_, ?_, ?_⟩
  · -- `f(t) ≤ 0`, from the left ends
    refine R.le_of_le_add_small (c := 1) fun k => ?_
    have hn := near (2 * ω k + 1)
    obtain ⟨i1, i2, _, _⟩ := inb (bμ L (2 * ω k + 1))
    have hc := hU k _ _ ht (hT1 _ i1 i2) (R.le_trans (R.le_of_eqv_of_le (R.abs_sub_comm' _ _) hn)
      (R.ofQ_le (invSucc_anti (by omega))))
    have hfa := (biv_inv f H h0 (bμ L (2 * ω k + 1))).2.1
    exact R.le_trans (le_add_abs _ _) (R.le_trans (R.add_le_add hfa hc)
      (R.add_le_add (R.le_refl _) (R.ofQ_le (one_mul_inv k))))
  · -- `0 ≤ f(t)`, from the right ends
    refine R.le_of_le_add_small (c := 1) fun k => ?_
    have hn := near (2 * ω k + 1)
    obtain ⟨_, _, j1, j2⟩ := inb (bμ L (2 * ω k + 1))
    have hlen := len_mu f H h0 hL (2 * ω k + 1)
    have hl0 := Q.le_of_lt (biv_inv f H h0 (bμ L (2 * ω k + 1))).1
    have hfb := (biv_inv f H h0 (bμ L (2 * ω k + 1))).2.2.1
    generalize biv f H (bμ L (2 * ω k + 1)) = p at hn j1 j2 hlen hl0 hfb ⊢
    have hba : R.Le (R.abs (R.ofQ p.2 + -R.ofQ p.1)) (R.ofQ (invSucc (2 * ω k + 1))) :=
      R.le_of_eqv_of_le (R.eqv_trans (R.abs_respects (RE.eqv [] (e1 := .add (.const p.2) (.neg (.const p.1)))
        (e2 := .const (p.2 + -p.1)) fun _ => Q.eqv_refl _)) (R.abs_of_nonneg (R.ofQ_le hl0))) (R.ofQ_le hlen)
    have hbt : R.Le (R.abs (R.ofQ p.2 + -exactZ f H h0 hL)) (R.ofQ (invSucc (ω k))) := by
      refine R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [R.ofQ p.2, R.ofQ p.1, exactZ f H h0 hL]
        (e1 := .add (.var 0) (.neg (.var 2))) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.var 2))))
        fun v => by qring))) (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hba hn) ?_))
      exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc (2 * ω k + 1))) (.const (invSucc (2 * ω k + 1))))
        (e2 := .const (invSucc (2 * ω k + 1) + invSucc (2 * ω k + 1))) fun _ => Q.eqv_refl _))
        (R.ofQ_le (Q.le_of_eqv (two_inv (ω k))))
    have hc := hU k _ _ (hT1 _ j1 j2) ht hbt
    exact R.le_trans hfb (R.le_trans (le_add_abs _ (f (exactZ f H h0 hL)))
      (R.add_le_add (R.le_refl _) (R.le_trans hc (R.ofQ_le (one_mul_inv k)))))
  · refine R.le_of_le_add_small (c := 1) fun k => ?_
    obtain ⟨i1, _, _, _⟩ := inb (bμ L k)
    exact R.le_trans (R.ofQ_le i1) (R.le_trans (le_add_abs _ (exactZ f H h0 hL))
      (R.add_le_add (R.le_refl _) (R.le_trans (near k) (R.ofQ_le (one_mul_inv k)))))
  · refine R.le_of_le_add_small (c := 1) fun k => ?_
    obtain ⟨_, i2, _, _⟩ := inb (bμ L k)
    exact R.le_trans (le_add_abs _ (R.ofQ (biv f H (bμ L k)).1))
      (R.add_le_add (R.ofQ_le i2) (R.le_trans (R.le_of_eqv_of_le (R.abs_sub_comm' _ _) (near k))
        (R.ofQ_le (one_mul_inv k))))

end Cx

end TDLean.Constructive

/-
  TDLean.Constructive.CxLchPer -- **W1331: `L(s, a)` for periodic coefficient data on `Re s > 0`** (Dirichlet
  L-function layer, rung L1b).

  UNCONDITIONAL STATEMENTS ABOUT DIRICHLET SERIES WITH PERIODIC COEFFICIENT DATA. RH and GRH are open; nothing here is
  about zeros. A coefficient sequence `a : Nat → Cx` (`a n` the coefficient of `(n+1)^{−s}`) is `q`-periodic
  (`Cx.LchPer q a`: `a (q + n) = a n`); characters mod `q` are the main example, but no multiplicativity is used.
  * **`Cx.lch_esum_shift`**: `Σ_{k < q+n} a k = Σ_{k<n} a k + Σ_{k<q} a k`; with mean zero (`Σ_{k<q} a k = 0`) the
    partial sums are periodic (`Cx.lch_esum_mz`), so **`Cx.lch_per_bd`**: `‖Σ_{k<N} a k‖ ≤ q·B` for all `N` when
    `‖a k‖ ≤ B` for `k < q` (`0 < q`), i.e. **`Cx.lch_per_psb`**: `LchPSB a 0 (qB)`;
  * **`Cx.lchL0`**: for periodic `a` of mean zero, `L(s, a) = Σ A(n)Δₙ(s)` on `Re s ≥ 1/(j+1)`, `‖s‖ ≤ S`;
  * general period `p + 1`: the mean `m = (1/(p+1))·Σ_{k ≤ p} a k` (`Cx.lchMean`, `‖m‖ ≤ B`), the centred data
    `a − m` (`Cx.lchCen`: periodic, mean zero, `‖·‖ ≤ 2B`), and **`Cx.lchP`** `= m·ζ(s) + L(s, a − m)` on `Re s > 0`,
    `s` apart from `1` (`ζ = Cx.zetaC`, so the only pole is the one of `m·ζ`);
  * `Cx.lch_per_pt`: periodic data bounded on one period are bounded everywhere, and **`Cx.lchP_eq`**: on
    `Re s ≥ 1 + 1/(j'+1)`, `lchP = Σ a n (n+1)^{−s}` (`Cx.lchD`) — `lchP` continues the Dirichlet series.
  For a non-principal character mod `q` the mean is `0` and `lchL0` is `L(s, χ)` on `Re s > 0`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLchDef
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace Cx

/-- **`q`-periodic coefficient data**: `a (q + n) = a n`. -/
abbrev LchPer (q : Nat) (a : Nat → Cx) : Prop := ∀ n, Eqv (a (q + n)) (a n)

theorem lch_rc3 (X Y Z : Cx) : Eqv ((X + Y) + Z) ((X + Z) + Y) :=
  ⟨RE.eqv [X.re, Y.re, Z.re] (e1 := .add (.add (.var 0) (.var 1)) (.var 2))
      (e2 := .add (.add (.var 0) (.var 2)) (.var 1)) fun v => by qringc,
    RE.eqv [X.im, Y.im, Z.im] (e1 := .add (.add (.var 0) (.var 1)) (.var 2))
      (e2 := .add (.add (.var 0) (.var 2)) (.var 1)) fun v => by qringc⟩

/-- **`Σ_{k < q+n} a k = Σ_{k<n} a k + Σ_{k<q} a k`** for `q`-periodic `a`. -/
theorem lch_esum_shift {q : Nat} {a : Nat → Cx} (hP : LchPer q a) : ∀ n,
    Eqv (esum a (q + n)) (esum a n + esum a q)
  | 0 => eqv_symm (zero_add' _)
  | n + 1 => eqv_trans (add_respects (lch_esum_shift hP n) (hP n)) (lch_rc3 _ _ _)

/-- With mean zero the partial sums are `q`-periodic. -/
theorem lch_esum_mz {q : Nat} {a : Nat → Cx} (hP : LchPer q a) (hZ : Eqv (esum a q) (ofR (R.ofQ 0))) (n : Nat) :
    Eqv (esum a (q + n)) (esum a n) :=
  eqv_trans (lch_esum_shift hP n) (eqv_trans (add_respects (eqv_refl _) hZ) (eqv_symm (add_zero' _)))

theorem lch_mq_le {m n : Nat} (h : m ≤ n) : R.Le (R.ofQ (mq m)) (R.ofQ (mq n)) :=
  R.ofQ_le (ofInt_le (Int.ofNat_le.mpr h))

/-- `‖Σ_{k<r} a k‖ ≤ rB` from `‖a k‖ ≤ B` for `k < r`. -/
theorem lch_esum_le {a : Nat → Cx} {B : Nat} : ∀ r, (∀ k, k < r → R.Le (norm (a k)) (R.ofQ (mq B))) →
    R.Le (norm (esum a r)) (R.ofQ (mq (r * B)))
  | 0, _ => by
    rw [Nat.zero_mul]
    exact R.le_of_eqv (R.eqv_trans (norm_zero_eqv (eqv_refl _)) (R.ofQ_eqv (by unfold Q.Eqv mq ofInt; decide)))
  | r + 1, h => R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add
      (lch_esum_le r (fun k hk => h k (Nat.lt_succ_of_lt hk))) (h r (Nat.lt_succ_self r)))
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq (r * B))) (.const (mq B)))
        (e2 := .const (mq ((r + 1) * B))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mq, ofInt]; push_cast; iring)))

theorem lch_per_bd_aux {q B : Nat} {a : Nat → Cx} (hq : 0 < q) (hP : LchPer q a)
    (hZ : Eqv (esum a q) (ofR (R.ofQ 0))) (hB : ∀ k, k < q → R.Le (norm (a k)) (R.ofQ (mq B))) :
    ∀ M N, N ≤ M → R.Le (norm (esum a N)) (R.ofQ (mq (q * B)))
  | 0, N, hN => by
    rw [Nat.le_zero.mp hN]
    exact R.le_trans (lch_esum_le (B := B) 0 (fun k hk => absurd hk (Nat.not_lt_zero k))) (lch_mq_le (by rw [Nat.zero_mul]; exact Nat.zero_le _))
  | M + 1, N, hN => by
    cases Nat.decLt N q with
    | isTrue h =>
      exact R.le_trans (lch_esum_le N (fun k hk => hB k (Nat.lt_trans hk h)))
        (lch_mq_le (Nat.mul_le_mul_right B (Nat.le_of_lt h)))
    | isFalse h =>
      obtain ⟨d, rfl⟩ : ∃ d, N = q + d := ⟨N - q, by omega⟩
      exact R.le_of_eqv_of_le (norm_respects (lch_esum_mz hP hZ d))
        (lch_per_bd_aux hq hP hZ hB M d (by omega))

/-- **Periodic data of mean zero have bounded partial sums**: `‖Σ_{k<N} a k‖ ≤ q·B`. -/
theorem lch_per_bd {q B : Nat} {a : Nat → Cx} (hq : 0 < q) (hP : LchPer q a)
    (hZ : Eqv (esum a q) (ofR (R.ofQ 0))) (hB : ∀ k, k < q → R.Le (norm (a k)) (R.ofQ (mq B))) (N : Nat) :
    R.Le (norm (esum a N)) (R.ofQ (mq (q * B))) :=
  lch_per_bd_aux hq hP hZ hB N N (Nat.le_refl N)

theorem rpow_neg0_eqv (n : Nat) : R.Eqv (R.rpowNeg (-R.ofQ 0) n) (R.ofQ 1) :=
  R.eqv_trans (R.exp_respects (RE.eqv [R.lnat n] (e1 := .neg (.mul (.neg (.const 0)) (.var 0)))
    (e2 := .const 0) fun v => by qringc)) R.exp_zero

/-- **`LchPSB a 0 (qB)`** for periodic data of mean zero. -/
theorem lch_per_psb {q B : Nat} {a : Nat → Cx} (hq : 0 < q) (hP : LchPer q a)
    (hZ : Eqv (esum a q) (ofR (R.ofQ 0))) (hB : ∀ k, k < q → R.Le (norm (a k)) (R.ofQ (mq B))) :
    LchPSB a (R.ofQ 0) (q * B) := fun n =>
  R.le_of_le_of_eqv (lch_per_bd hq hP hZ hB (n + 1)) (R.eqv_trans (RE.eqv [] (e1 := .const (mq (q * B)))
    (e2 := .mul (.const (mq (q * B))) (.const 1)) fun v => by qringc)
      (R.mul_respects (R.eqv_refl _) (R.eqv_symm (rpow_neg0_eqv n))))

theorem lch_strip0 {j : Nat} {s : Cx} (hs : ZStrip j s) : R.Le (R.ofQ 0 + R.ofQ (invSucc j)) s.re :=
  R.le_of_eqv_of_le (RE.eqv [] (e1 := .add (.const 0) (.const (invSucc j))) (e2 := .const (invSucc j))
    fun v => by simp only [RE.ev]; exact Q.zero_add_eqv _) hs

/-- **`L(s, a)` for periodic data of mean zero** on `Re s ≥ 1/(j+1)`, `‖s‖ ≤ S` (e.g. a non-principal character). -/
def lchL0 {q B : Nat} {a : Nat → Cx} (hq : 0 < q) (hP : LchPer q a) (hZ : Eqv (esum a q) (ofR (R.ofQ 0)))
    (hB : ∀ k, k < q → R.Le (norm (a k)) (R.ofQ (mq B))) {S j : Nat} {s : Cx}
    (hS : R.Le (norm s) (R.ofQ (mq S))) (hs : ZStrip j s) : Cx :=
  lchL (lch_per_psb hq hP hZ hB) hS (lch_strip0 hs)

/-! ## Periodic data bounded on a period are bounded -/

theorem lch_per_pt_aux {q B : Nat} {a : Nat → Cx} (hq : 0 < q) (hP : LchPer q a)
    (hB : ∀ k, k < q → R.Le (norm (a k)) (R.ofQ (mq B))) :
    ∀ M n, n ≤ M → R.Le (norm (a n)) (R.ofQ (mq B))
  | 0, n, hn => hB n (by omega)
  | M + 1, n, hn => by
    cases Nat.decLt n q with
    | isTrue h => exact hB n h
    | isFalse h =>
      obtain ⟨d, rfl⟩ : ∃ d, n = q + d := ⟨n - q, by omega⟩
      exact R.le_of_eqv_of_le (norm_respects (hP d)) (lch_per_pt_aux hq hP hB M d (by omega))

/-- **Periodic data bounded on one period are bounded everywhere.** -/
theorem lch_per_pt {q B : Nat} {a : Nat → Cx} (hq : 0 < q) (hP : LchPer q a)
    (hB : ∀ k, k < q → R.Le (norm (a k)) (R.ofQ (mq B))) (n : Nat) : R.Le (norm (a n)) (R.ofQ (mq B)) :=
  lch_per_pt_aux hq hP hB n n (Nat.le_refl n)

/-! ## General periodic data: mean plus mean zero -/

/-- **The mean** `m = (1/(p+1))·Σ_{k ≤ p} a k` over a period `p + 1`. -/
def lchMean (p : Nat) (a : Nat → Cx) : Cx := ofR (R.ofQ (invSucc p)) * esum a (p + 1)

/-- **The centred data** `a − m`. -/
def lchCen (p : Nat) (a : Nat → Cx) (n : Nat) : Cx := a n + -lchMean p a

theorem lchCen_per {p : Nat} {a : Nat → Cx} (hP : LchPer (p + 1) a) : LchPer (p + 1) (lchCen p a) := fun n =>
  add_respects (hP n) (eqv_refl _)

theorem lch_cst_step (c : Cx) (N : Nat) :
    Eqv (ofR (R.ofQ (mq N)) * c + c) (ofR (R.ofQ (mq (N + 1))) * c) :=
  ⟨RE.eqv [c.re, c.im] (e1 := .add (.add (.mul (.const (mq N)) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
        (.var 0)) (e2 := .add (.mul (.const (mq (N + 1))) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
      fun v => by qringc,
    RE.eqv [c.re, c.im] (e1 := .add (.add (.mul (.const (mq N)) (.var 1)) (.mul (.const 0) (.var 0))) (.var 1))
      (e2 := .add (.mul (.const (mq (N + 1))) (.var 1)) (.mul (.const 0) (.var 0))) fun v => by qringc⟩

theorem lch_sub_step (E x Mc c : Cx) : Eqv ((E + -Mc) + (x + -c)) ((E + x) + -(Mc + c)) :=
  ⟨RE.eqv [E.re, x.re, Mc.re, c.re] (e1 := .add (.add (.var 0) (.neg (.var 2))) (.add (.var 1) (.neg (.var 3))))
      (e2 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 2) (.var 3)))) fun v => by qringc,
    RE.eqv [E.im, x.im, Mc.im, c.im] (e1 := .add (.add (.var 0) (.neg (.var 2))) (.add (.var 1) (.neg (.var 3))))
      (e2 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 2) (.var 3)))) fun v => by qringc⟩

theorem lch_zero_sub (c : Cx) : Eqv (ofR (R.ofQ 0)) (ofR (R.ofQ 0) + -(ofR (R.ofQ (mq 0)) * c)) :=
  ⟨RE.eqv [c.re, c.im] (e1 := .const 0)
      (e2 := .add (.const 0) (.neg (.add (.mul (.const (mq 0)) (.var 0)) (.neg (.mul (.const 0) (.var 1))))))
      fun v => by qringc,
    RE.eqv [c.re, c.im] (e1 := .const 0)
      (e2 := .add (.const 0) (.neg (.add (.mul (.const (mq 0)) (.var 1)) (.mul (.const 0) (.var 0)))))
      fun v => by qringc⟩

/-- `Σ_{k<N} (a k − c) = Σ_{k<N} a k − N c`. -/
theorem lch_esum_sub (a : Nat → Cx) (c : Cx) : ∀ N,
    Eqv (esum (fun n => a n + -c) N) (esum a N + -(ofR (R.ofQ (mq N)) * c))
  | 0 => lch_zero_sub c
  | N + 1 => eqv_trans (add_respects (lch_esum_sub a c N) (eqv_refl _)) (eqv_trans (lch_sub_step _ _ _ _)
      (add_respects (eqv_refl _) (neg_respects (lch_cst_step c N))))

theorem lch_mean_cancel (p : Nat) (E : Cx) :
    Eqv (E + -(ofR (R.ofQ (mq (p + 1))) * (ofR (R.ofQ (invSucc p)) * E))) (ofR (R.ofQ 0)) :=
  ⟨RE.eqv [E.re, E.im] (e1 := .add (.var 0) (.neg (.add (.mul (.const (mq (p + 1)))
        (.add (.mul (.const (invSucc p)) (.var 0)) (.neg (.mul (.const 0) (.var 1)))))
        (.neg (.mul (.const 0) (.add (.mul (.const (invSucc p)) (.var 1)) (.mul (.const 0) (.var 0))))))))
      (e2 := .const 0) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq,
          ofInt, invSucc, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring,
    RE.eqv [E.re, E.im] (e1 := .add (.var 1) (.neg (.add (.mul (.const (mq (p + 1)))
        (.add (.mul (.const (invSucc p)) (.var 1)) (.mul (.const 0) (.var 0))))
        (.mul (.const 0) (.add (.mul (.const (invSucc p)) (.var 0)) (.neg (.mul (.const 0) (.var 1))))))))
      (e2 := .const 0) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq,
          ofInt, invSucc, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring⟩

/-- **The centred data have mean zero.** -/
theorem lchCen_mz (p : Nat) (a : Nat → Cx) : Eqv (esum (lchCen p a) (p + 1)) (ofR (R.ofQ 0)) :=
  eqv_trans (lch_esum_sub a (lchMean p a) (p + 1)) (lch_mean_cancel p _)

theorem norm_ofQ_invS (p : Nat) : R.Le (norm (ofR (R.ofQ (invSucc p)))) (R.ofQ (invSucc p)) :=
  R.le_of_eqv (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg p))))

/-- **`‖m‖ ≤ B`.** -/
theorem lchMean_le {p B : Nat} {a : Nat → Cx} (hB : ∀ k, k < p + 1 → R.Le (norm (a k)) (R.ofQ (mq B))) :
    R.Le (norm (lchMean p a)) (R.ofQ (mq B)) :=
  R.le_trans (norm_mul_le_of (norm_ofQ_invS p)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg p))
    (lch_esum_le (p + 1) hB)) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (invSucc p)) (.const (mq ((p + 1) * B))))
      (e2 := .const (mq B)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring)))

/-- **`‖a k − m‖ ≤ 2B`.** -/
theorem lchCen_le {p B : Nat} {a : Nat → Cx} (hB : ∀ k, k < p + 1 → R.Le (norm (a k)) (R.ofQ (mq B))) (k : Nat)
    (hk : k < p + 1) : R.Le (norm (lchCen p a k)) (R.ofQ (mq (2 * B))) :=
  R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (hB k hk) (R.le_of_eqv_of_le (norm_neg _)
    (lchMean_le hB))) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq B)) (.const (mq B)))
      (e2 := .const (mq (2 * B))) fun v => by qringc)))

/-- **`L(s, a) = m·ζ(s) + L(s, a − m)`** for data of period `p + 1`, on `Re s ≥ 1/(j+1)`, `‖s‖ ≤ S`, `s` apart
  from `1`. -/
def lchP {p B : Nat} {a : Nat → Cx} (hP : LchPer (p + 1) a)
    (hB : ∀ k, k < p + 1 → R.Le (norm (a k)) (R.ofQ (mq B))) {S j : Nat} {s : Cx}
    (hS : R.Le (norm s) (R.ofQ (mq S))) (hs : ZStrip j s) (h1 : Apart s (ofR (R.ofQ 1))) : Cx :=
  lchMean p a * zetaC j S s hs hS h1 + lchL0 (Nat.succ_pos p) (lchCen_per hP) (lchCen_mz p a) (lchCen_le hB) hS hs

/-! ## Agreement with the Dirichlet series on `Re s > 1` -/

theorem lch_split_alg (x m P : Cx) : Eqv (x * P) (m * P + (x + -m) * P) :=
  ⟨RE.eqv [x.re, x.im, m.re, m.im, P.re, P.im]
      (e1 := .add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))
      (e2 := .add (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))
        (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 4)) (.neg (.mul (.add (.var 1) (.neg (.var 3))) (.var 5)))))
      fun v => by qringc,
    RE.eqv [x.re, x.im, m.re, m.im, P.re, P.im]
      (e1 := .add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))
      (e2 := .add (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))
        (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 5)) (.mul (.add (.var 1) (.neg (.var 3))) (.var 4))))
      fun v => by qringc⟩

theorem lch_dbound_cmul (c : Cx) {f : Nat → Cx} {K j : Nat} (hf : DBound f K j) :
    DBound (fun n => c * f n) (cxM c * K) j := fun n =>
  R.le_trans (norm_mul_le_of (norm_le_cxM c)) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (hf n))
    (R.le_of_eqv (RE.eqv [R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) n]
      (e1 := .mul (.const (mq (cxM c))) (.mul (.const (mq K)) (.var 0)))
      (e2 := .mul (.const (mq (cxM c * K))) (.var 0)) fun v => by qringc)))

/-- **`lchP` continues the Dirichlet series**: on `Re s ≥ 1 + 1/(j'+1)`, `lchP = Σ a n (n+1)^{−s}`. -/
theorem lchP_eq {p B : Nat} {a : Nat → Cx} (hP : LchPer (p + 1) a)
    (hB : ∀ k, k < p + 1 → R.Le (norm (a k)) (R.ofQ (mq B))) {S j j' : Nat} {s : Cx}
    (hS : R.Le (norm s) (R.ofQ (mq S))) (hs : ZStrip j s) (h1 : Apart s (ofR (R.ofQ 1))) (hs' : ZHalf j' s) :
    Eqv (lchP hP hB hS hs h1) (lchD (lch_per_pt (Nat.succ_pos p) hP hB) hs') := by
  have ha := lch_per_pt (Nat.succ_pos p) hP hB
  have hcB : ∀ n, R.Le (norm (lchCen p a n)) (R.ofQ (mq (2 * B))) :=
    lch_per_pt (Nat.succ_pos p) (lchCen_per hP) (lchCen_le hB)
  have hsplit : ∀ n, Eqv (lchT a s n) (lchMean p a * npow s n + lchT (lchCen p a) s n) := fun n =>
    lch_split_alg (a n) (lchMean p a) (npow s n)
  have hfg : DBound (fun n => lchMean p a * npow s n + lchT (lchCen p a) s n) (B * 2) j' := fun n =>
    R.le_of_eqv_of_le (norm_respects (eqv_symm (hsplit n))) (lchT_dbound ha hs' n)
  have e1 : Eqv (lchD ha hs') (dLim _ hfg) := dLim_congr _ _ hsplit
  have e2 := dLim_add (lch_dbound_cmul (lchMean p a) (npow_dbound hs')) (lchT_dbound hcB hs') hfg
  have e3 := dLim_cmul (lchMean p a) (npow_dbound hs') (lch_dbound_cmul (lchMean p a) (npow_dbound hs'))
  have e4 := dLim_zeta hs'
  have e5 := zeta_eqv_zetaC hs' hs hS h1
  have e6 := lchL_eq (lch_per_psb (Nat.succ_pos p) (lchCen_per hP) (lchCen_mz p a) (lchCen_le hB)) hcB hS
    (lch_strip0 hs) hs'
  refine eqv_symm (eqv_trans e1 (eqv_trans e2 (add_respects (eqv_trans e3 (mul_respects (eqv_refl _)
    (eqv_trans e4 e5))) (eqv_symm e6))))

end Cx

end TDLean.Constructive

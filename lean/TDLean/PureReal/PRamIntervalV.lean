/-
  TDLean.PureReal.PRamIntervalV -- **H477: the interval PSD checker for real matrices and REAL vectors, with no axioms
  at all** (move 10 of `docs/rh_status.md`).

  **`Ram.boxG_psd_realv`**: if the Gershgorin interval certificate passes (`Ram.certG`) and every interval endpoint is
  at most `B` in absolute value (`Ram.boundChk`), then every real matrix `X` in the box has `vᵀXv ≥ 0` for every real
  vector `v` of length `n`. Proof by rational approximation with an explicit modulus: with `r = (v_i.seq k)_i`,
  `|v_i v_j x − r_i r_j x| ≤ B(2V+1)/(k+1)` (`Ram.term_apx`, `|v_i| ≤ V`), so
  `vᵀXv ≥ rᵀXr − n²B(2V+1)/(k+1) ≥ −n²B(2V+1)/(k+1)` for every `k` (`Ram.boxG_psd_real` for rational `r`), hence
  `≥ 0` (`Ram.le0_of_approx`).

  Guards: `TDLean/Audit/PureRealWave577.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.PRamIntervalG

set_option autoImplicit false

namespace TDLean.PureReal

namespace Ram

open R (qn)

/-! ## Small real facts (transferred from the rationals) -/

theorem rv_abs_nonneg (x : R) : R.Le (R.ofQ 0) (R.abs x) :=
  RE.le [x] (e1 := .const 0) (e2 := .abs (.var 0)) fun v => Q.abs_nonneg (v 0)

theorem rv_le_abs (x : R) : R.Le x (R.abs x) :=
  RE.le [x] (e1 := .var 0) (e2 := .abs (.var 0)) fun v => Q.le_abs_self (v 0)

theorem rv_neg_le_abs (x : R) : R.Le (-x) (R.abs x) :=
  RE.le [x] (e1 := .neg (.var 0)) (e2 := .abs (.var 0)) fun v =>
    Q.le_of_le_of_eqv (Q.le_abs_self (-v 0)) (Q.abs_neg (v 0))

theorem rv_abs_mul (a b : R) : R.Eqv (R.abs (a * b)) (R.abs a * R.abs b) :=
  RE.eqv [a, b] (e1 := .abs (.mul (.var 0) (.var 1))) (e2 := .mul (.abs (.var 0)) (.abs (.var 1))) fun v =>
    show Q.Eqv (Q.abs (v 0 * v 1)) (Q.abs (v 0) * Q.abs (v 1)) from Q.abs_mul _ _

theorem rv_abs_add (a b : R) : R.Le (R.abs (a + b)) (R.abs a + R.abs b) :=
  RE.le [a, b] (e1 := .abs (.add (.var 0) (.var 1))) (e2 := .add (.abs (.var 0)) (.abs (.var 1))) fun v =>
    Q.abs_add_le (v 0) (v 1)

theorem rv_abs_both {x c : R} (h1 : R.Le x c) (h2 : R.Le (-x) c) : R.Le (R.abs x) c := fun n => by
  show Q.Le (Q.abs (x.seq n)) (c.seq n + (Q.invSucc n + Q.invSucc n))
  have a := h1 n
  have b : Q.Le (-x.seq n) (c.seq n + (Q.invSucc n + Q.invSucc n)) := h2 n
  have u : Q.Le (x.seq n) (0 + (c.seq n + (Q.invSucc n + Q.invSucc n))) :=
    Q.le_of_le_of_eqv a (by generalize c.seq n = y; generalize Q.invSucc n = i; pring)
  have l : Q.Le 0 (x.seq n + (c.seq n + (Q.invSucc n + Q.invSucc n))) :=
    Q.le_of_eqv_of_le (show Q.Eqv (x.seq n + -x.seq n) 0 by generalize x.seq n = y; pring)
      (Q.add_le_add (Q.le_refl _) b)
  exact Q.le_of_eqv_of_le (Q.abs_respects (show Q.Eqv (x.seq n - 0) (x.seq n) by generalize x.seq n = y; pring))
    (Q.abs_sub_le_of (a := x.seq n) (b := 0) (c := c.seq n + (Q.invSucc n + Q.invSucc n)) u l)

/-- `|z − z_k| ≤ 1/(k+1)` for the `k`-th reading. -/
theorem rv_reading (z : R) (k : Nat) : R.Le (R.abs (z + -R.ofQ (z.seq k))) (R.ofQ (Q.invSucc k)) := fun m => by
  show Q.Le (Q.abs (z.seq (2 * m + 1) + -z.seq k)) (Q.invSucc k + (Q.invSucc m + Q.invSucc m))
  exact Q.le_trans (z.reg (2 * m + 1) k) (Q.le_of_le_of_eqv (Q.add_le_add
    (Q.le_trans (Q.invSucc_anti (Nat.le_succ_of_le (two_mul_ge m))) (Q.le_add_of_nonneg_right (Q.invSucc_nonneg m)))
    (Q.le_refl _)) (by generalize Q.invSucc m = a; generalize Q.invSucc k = b; pring))
where
  two_mul_ge : ∀ m : Nat, m ≤ 2 * m
    | 0 => Nat.le_refl 0
    | m + 1 => Nat.succ_le_succ (Nat.le_succ_of_le (two_mul_ge m))

/-- `|a|·|b| ≤ A·B` from `|a| ≤ A`, `|b| ≤ B`. -/
theorem rv_mul_bd {a b : R} {A B : Q} (hA : R.Le (R.abs a) (R.ofQ A)) (hB : R.Le (R.abs b) (R.ofQ B)) (hB0 : Q.Le 0 B) :
    R.Le (R.abs a * R.abs b) (R.ofQ (A * B)) := by
  refine R.le_trans (R.mul_le_mul_left (rv_abs_nonneg a) hB) ?_
  refine R.le_of_eqv_of_le (R.mul_comm _ _) (R.le_trans (R.mul_le_mul_ofQ hB0 hA) (R.le_of_eqv (R.ofQ_mulE _ _))) |>
    fun h => R.le_of_le_of_eqv h (R.ofQ_eqv (Q.mul_comm _ _))

/-- **One term of the approximation**: `a(bx) ≥ a′(b′x) − B(Ve + (V+e)e)`. -/
theorem term_apx {x a b : R} {a' b' B V e : Q} (hx : R.Le (R.abs x) (R.ofQ B)) (ha : R.Le (R.abs a) (R.ofQ V))
    (hb : R.Le (R.abs b) (R.ofQ V)) (hae : R.Le (R.abs (a + -R.ofQ a')) (R.ofQ e))
    (hbe : R.Le (R.abs (b + -R.ofQ b')) (R.ofQ e)) (hV0 : Q.Le 0 V) (he0 : Q.Le 0 e) :
    R.Le (R.ofQ a' * (R.ofQ b' * x) + -R.ofQ (B * (V * e + (V + e) * e))) (a * (b * x)) := by
  -- `|b′| ≤ V + e`
  have hb' : R.Le (R.abs (R.ofQ b')) (R.ofQ (V + e)) := by
    have t : R.Le (R.abs (R.ofQ b')) (R.abs (b + -R.ofQ b') + R.abs b) :=
      R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [b, R.ofQ b'] (e1 := .var 1)
        (e2 := .add (.neg (.add (.var 0) (.neg (.var 1)))) (.var 0)) fun v => by
          show Q.Eqv (v 1) (-(v 0 + -v 1) + v 0); generalize v 0 = A0; generalize v 1 = B0; pring)))
        (R.le_trans (rv_abs_add _ _) (R.add_le_add (R.le_of_eqv (RE.eqv [b, R.ofQ b']
          (e1 := .abs (.neg (.add (.var 0) (.neg (.var 1))))) (e2 := .abs (.add (.var 0) (.neg (.var 1))))
          fun v => Q.abs_neg _)) (R.le_refl _)))
    exact R.le_trans t (R.le_trans (R.add_le_add hbe hb) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const e) (.const V))
      (e2 := .const (V + e)) fun _ => by show Q.Eqv (e + V) (V + e); generalize e = E0; generalize V = V0; pring)))
  -- `|a(b − b′) + b′(a − a′)| ≤ Ve + (V+e)e`
  have hS : R.Le (R.abs (a * (b + -R.ofQ b') + R.ofQ b' * (a + -R.ofQ a'))) (R.ofQ (V * e + (V + e) * e)) := by
    refine R.le_trans (rv_abs_add _ _) (R.le_trans (R.add_le_add (R.le_of_eqv (rv_abs_mul _ _))
      (R.le_of_eqv (rv_abs_mul _ _))) ?_)
    refine R.le_trans (R.add_le_add (rv_mul_bd ha hbe he0) (rv_mul_bd hb' hae he0)) ?_
    exact R.le_of_eqv (RE.eqv [] (e1 := .add (.const (V * e)) (.const ((V + e) * e))) (e2 := .const (V * e + (V + e) * e))
      fun _ => Q.eqv_refl' _)
  have hD : R.Le (R.abs (a * (b * x) + -(R.ofQ a' * (R.ofQ b' * x)))) (R.ofQ (B * (V * e + (V + e) * e))) := by
    have e1 : R.Eqv (a * (b * x) + -(R.ofQ a' * (R.ofQ b' * x)))
        (x * (a * (b + -R.ofQ b') + R.ofQ b' * (a + -R.ofQ a'))) :=
      RE.eqv [x, a, b] (e1 := .add (.mul (.var 1) (.mul (.var 2) (.var 0))) (.neg (.mul (.const a') (.mul (.const b') (.var 0)))))
        (e2 := .mul (.var 0) (.add (.mul (.var 1) (.add (.var 2) (.neg (.const b')))) (.mul (.const b') (.add (.var 1) (.neg (.const a'))))))
        fun v => by
          show Q.Eqv (v 1 * (v 2 * v 0) + -(a' * (b' * v 0))) (v 0 * (v 1 * (v 2 + -b') + b' * (v 1 + -a')))
          generalize v 0 = X0; generalize v 1 = A0; generalize v 2 = B0; pring
    refine R.le_trans (R.le_of_eqv (R.abs_respects e1)) (R.le_trans (R.le_of_eqv (rv_abs_mul _ _)) ?_)
    have hS0 : Q.Le 0 (V * e + (V + e) * e) :=
      Q.add_nonneg (q_mul_nonneg hV0 he0) (q_mul_nonneg (Q.add_nonneg hV0 he0) he0)
    exact rv_mul_bd hx hS hS0
  -- conclude
  have hn := R.le_trans (rv_neg_le_abs _) hD
  refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg hn)) (R.le_of_eqv ?_)
  exact RE.eqv [a * (b * x), R.ofQ a' * (R.ofQ b' * x)]
    (e1 := .add (.var 1) (.neg (.neg (.add (.var 0) (.neg (.var 1)))))) (e2 := .var 0) fun v => by
      show Q.Eqv (v 1 + -(-(v 0 + -v 1))) (v 0); generalize v 0 = A0; generalize v 1 = B0; pring

/-! ## Real vectors -/

def innerRR : List R → List R → R
  | [], _ => R.ofQ 0
  | _ :: _, [] => R.ofQ 0
  | x :: r, b :: v => b * x + innerRR r v

/-- **`Σᵢ uᵢ (Xᵢ · v)` for a real matrix and real vectors.** -/
def qfRR : List (List R) → List R → List R → R
  | [], _, _ => R.ofQ 0
  | _ :: _, _, [] => R.ofQ 0
  | r :: rs, v, a :: u => a * innerRR r v + qfRR rs v u

/-- The `k`-th rational readings. -/
def apx (k : Nat) (v : List R) : List Q := v.map (fun z => z.seq k)

def AllAbs (B : Q) : List R → Prop
  | [] => True
  | x :: xs => R.Le (R.abs x) (R.ofQ B) ∧ AllAbs B xs

theorem apx_len (k : Nat) (v : List R) : (apx k v).length = v.length := map_len _ v

/-- **A row**: `a·(x·v) ≥ a′·(x·r) − len·c`. -/
theorem row_apx {a : R} {a' B V : Q} (k : Nat) (ha : R.Le (R.abs a) (R.ofQ V))
    (hae : R.Le (R.abs (a + -R.ofQ a')) (R.ofQ (Q.invSucc k))) (hV0 : Q.Le 0 V) (hB0 : Q.Le 0 B) :
    ∀ (xs v : List R), AllAbs B xs → AllAbs V v →
      R.Le (R.ofQ a' * innerR xs (apx k v) + -R.ofQ (zq (Z.ofNat xs.length) *
          (B * (V * Q.invSucc k + (V + Q.invSucc k) * Q.invSucc k)))) (a * innerRR xs v)
  | [], v, _, _ => by
    show R.Le (R.ofQ a' * innerR [] (apx k v) + -R.ofQ (zq (Z.ofNat 0) * _)) (a * R.ofQ 0)
    exact R.le_of_eqv (RE.eqv [a] (e1 := .add (.mul (.const a') (.const 0)) (.neg (.const (zq (Z.ofNat 0) *
      (B * (V * Q.invSucc k + (V + Q.invSucc k) * Q.invSucc k)))))) (e2 := .mul (.var 0) (.const 0)) fun v => by
        show Q.Eqv (a' * 0 + -(Q.ofZ (Z.ofNat 0) * (B * (V * Q.invSucc k + (V + Q.invSucc k) * Q.invSucc k)))) (v 0 * 0)
        generalize v 0 = A0; generalize B * (V * Q.invSucc k + (V + Q.invSucc k) * Q.invSucc k) = C0; pring)
  | x :: xs, [], hx, _ => by
    show R.Le (R.ofQ a' * R.ofQ 0 + -R.ofQ (zq (Z.ofNat (xs.length + 1)) * (B * (V * Q.invSucc k + (V + Q.invSucc k) * Q.invSucc k))))
      (a * R.ofQ 0)
    have hc : Q.Le 0 (zq (Z.ofNat (xs.length + 1)) * (B * (V * Q.invSucc k + (V + Q.invSucc k) * Q.invSucc k))) :=
      q_mul_nonneg (Q.ofNat_nonneg _) (q_mul_nonneg hB0 (Q.add_nonneg (q_mul_nonneg hV0 (Q.invSucc_nonneg k))
        (q_mul_nonneg (Q.add_nonneg hV0 (Q.invSucc_nonneg k)) (Q.invSucc_nonneg k))))
    generalize zq (Z.ofNat (xs.length + 1)) * (B * (V * Q.invSucc k + (V + Q.invSucc k) * Q.invSucc k)) = C0 at hc ⊢
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.ofQ_le hc))) (R.le_of_eqv ?_)
    exact RE.eqv [a] (e1 := .add (.mul (.const a') (.const 0)) (.neg (.const 0))) (e2 := .mul (.var 0) (.const 0))
      fun v => by show Q.Eqv (a' * 0 + -0) (v 0 * 0); generalize v 0 = A0; pring
  | x :: xs, b :: v, hx, hv => by
    have t := term_apx (a' := a') (b' := b.seq k) hx.1 ha hv.1 hae (rv_reading b k) hV0 (Q.invSucc_nonneg k)
    have ih := row_apx k ha hae hV0 hB0 xs v hx.2 hv.2
    show R.Le (R.ofQ a' * (R.ofQ (b.seq k) * x + innerR xs (apx k v)) +
      -R.ofQ (zq (Z.ofNat (xs.length + 1)) * (B * (V * Q.invSucc k + (V + Q.invSucc k) * Q.invSucc k))))
      (a * (b * x + innerRR xs v))
    have hs := zq_succ xs.length
    generalize B * (V * Q.invSucc k + (V + Q.invSucc k) * Q.invSucc k) = c at t ih ⊢
    refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.add_le_add t ih) (R.le_of_eqv ?_))
    · refine RE.eqv [R.ofQ (b.seq k) * x, innerR xs (apx k v)]
        (e1 := .add (.mul (.const a') (.add (.var 0) (.var 1))) (.neg (.const (zq (Z.ofNat (xs.length + 1)) * c))))
        (e2 := .add (.add (.mul (.const a') (.var 0)) (.neg (.const c)))
          (.add (.mul (.const a') (.var 1)) (.neg (.const (zq (Z.ofNat xs.length) * c))))) fun w => ?_
      show Q.Eqv (a' * (w 0 + w 1) + -(zq (Z.ofNat (xs.length + 1)) * c))
        ((a' * w 0 + -c) + (a' * w 1 + -(zq (Z.ofNat xs.length) * c)))
      refine Q.eqv_trans' (Q.add_respects (Q.eqv_refl' _) (Q.neg_respects (Q.mul_respects hs (Q.eqv_refl' c)))) ?_
      generalize w 0 = A0; generalize w 1 = B0; generalize zq (Z.ofNat xs.length) = L; generalize a' = A1; pring
    · exact RE.eqv [a, b * x, innerRR xs v] (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))
        (e2 := .mul (.var 0) (.add (.var 1) (.var 2))) fun w => by
          show Q.Eqv (w 0 * w 1 + w 0 * w 2) (w 0 * (w 1 + w 2)); generalize w 0 = A0; generalize w 1 = B0
          generalize w 2 = C0; pring

/-- `Σ_rows zq(len)·c` (along the outer vector). -/
def penR (c : Q) : List (List R) → List R → Q
  | [], _ => 0
  | _ :: _, [] => 0
  | r :: rs, _ :: u => zq (Z.ofNat r.length) * c + penR c rs u

def AllRows (B : Q) (n : Nat) : List (List R) → Prop
  | [] => True
  | x :: xs => AllAbs B x ∧ x.length = n ∧ AllRows B n xs

/-- **The matrix**: `uᵀXv ≥ rᵀ_u X r_v − penalty`. -/
theorem mat_apx {B V : Q} (k : Nat) (hV0 : Q.Le 0 V) (hB0 : Q.Le 0 B) {n : Nat} (v : List R) (hv : AllAbs V v) :
    ∀ (X : List (List R)) (u : List R), AllRows B n X → AllAbs V u →
      R.Le (qfRA X (apx k v) (apx k u) + -R.ofQ (penR (B * (V * Q.invSucc k + (V + Q.invSucc k) * Q.invSucc k)) X u))
        (qfRR X v u)
  | [], u, _, _ => by
    show R.Le (qfRA [] (apx k v) (apx k u) + -R.ofQ 0) (R.ofQ 0)
    exact R.le_of_eqv (RE.eqv [] (e1 := .add (.const 0) (.neg (.const 0))) (e2 := .const 0) fun _ => by
      show Q.Eqv (0 + -0) 0; pring)
  | _ :: _, [], _, _ => R.le_of_eqv (RE.eqv [] (e1 := .add (.const 0) (.neg (.const 0))) (e2 := .const 0) fun _ => by
      show Q.Eqv (0 + -0) 0; pring)
  | x :: X, a :: u, hX, hu => by
    have hr := row_apx (a' := a.seq k) k hu.1 (rv_reading a k) hV0 hB0 x v hX.1 hv
    have ih := mat_apx k hV0 hB0 v hv X u hX.2.2 hu.2
    show R.Le (R.ofQ (a.seq k) * innerR x (apx k v) + qfRA X (apx k v) (apx k u) +
      -R.ofQ (zq (Z.ofNat x.length) * (B * (V * Q.invSucc k + (V + Q.invSucc k) * Q.invSucc k)) +
        penR (B * (V * Q.invSucc k + (V + Q.invSucc k) * Q.invSucc k)) X u))
      (a * innerRR x v + qfRR X v u)
    generalize zq (Z.ofNat x.length) * (B * (V * Q.invSucc k + (V + Q.invSucc k) * Q.invSucc k)) = P1 at hr ⊢
    generalize penR (B * (V * Q.invSucc k + (V + Q.invSucc k) * Q.invSucc k)) X u = P2 at ih ⊢
    refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add hr ih)
    exact RE.eqv [R.ofQ (a.seq k) * innerR x (apx k v), qfRA X (apx k v) (apx k u)]
      (e1 := .add (.add (.var 0) (.var 1)) (.neg (.const (P1 + P2))))
      (e2 := .add (.add (.var 0) (.neg (.const P1))) (.add (.var 1) (.neg (.const P2)))) fun w => by
        show Q.Eqv (w 0 + w 1 + -(P1 + P2)) ((w 0 + -P1) + (w 1 + -P2)); generalize w 0 = A0; generalize w 1 = B0; pring

theorem penR_eq (c : Q) {n : Nat} {B : Q} : ∀ (X : List (List R)) (u : List R), AllRows B n X → u.length = X.length →
    Q.Eqv (penR c X u) (zq (Z.ofNat X.length) * (zq (Z.ofNat n) * c))
  | [], [], _, _ => by show Q.Eqv 0 (zq (Z.ofNat 0) * _); unfold zq; generalize Q.ofZ (Z.ofNat n) * c = A0; pring
  | _ :: _, [], _, h => nomatch h
  | [], _ :: _, _, h => nomatch h
  | x :: X, _ :: u, hX, h => by
    show Q.Eqv (zq (Z.ofNat x.length) * c + penR c X u) (zq (Z.ofNat (X.length + 1)) * (zq (Z.ofNat n) * c))
    rw [hX.2.1]
    refine Q.eqv_trans' (Q.add_respects (Q.eqv_refl' _) (penR_eq c X u hX.2.2 (Nat.succ.inj h))) ?_
    refine Q.eqv_trans' ?_ (Q.mul_respects (Q.eqv_symm' (zq_succ _)) (Q.eqv_refl' _))
    generalize zq (Z.ofNat n) = N0; generalize zq (Z.ofNat X.length) = L; generalize c = C0; pring

/-- **`y ≥ −C/(k+1)` for every `k` gives `y ≥ 0`.** -/
theorem le0_of_approx {y : R} {C : Nat} (h : ∀ k, R.Le (R.ofQ (-(qn C * Q.invSucc k))) y) : R.Le (R.ofQ 0) y := fun m => by
  show Q.Le 0 (y.seq m + (Q.invSucc m + Q.invSucc m))
  refine Q.le_of_forall_le_add_frac fun j => ?_
  have hk : Q.Le (-(qn C * Q.invSucc (C * (j + 1)))) (y.seq m + (Q.invSucc m + Q.invSucc m)) := h (C * (j + 1)) m
  have h1 : Q.Le (qn C * Q.invSucc (C * (j + 1))) (Q.frac 6 j) :=
    Q.le_trans (Q.ofNat_mul_invSucc_le (Nat.le_succ _)) (Q.frac_le_frac (show Z.Le 1 6 by decide) j)
  have h2 := Q.add_le_add hk h1
  refine Q.le_of_eqv_of_le ?_ (Q.le_of_le_of_eqv h2 (Q.eqv_refl' _)) |> fun h3 => Q.le_trans h3 (Q.add_le_add (Q.le_refl _) (Q.le_refl _))
  generalize qn C * Q.invSucc (C * (j + 1)) = A0; pring

/-! ## Bounds from the certificate -/

/-- Every interval endpoint is at most `B` in absolute value. -/
def boundChk (B : Nat) : List (List Q) → List (List Q) → Bool
  | [], [] => true
  | l :: lo, h :: hi => rowB l h && boundChk B lo hi
  | [], _ :: _ => false
  | _ :: _, [] => false
where
  rowB : List Q → List Q → Bool
    | [], [] => true
    | l :: lo, h :: hi => qleb (Q.abs l) (qn B) && qleb (Q.abs h) (qn B) && rowB lo hi
    | [], _ :: _ => false
    | _ :: _, [] => false

theorem boxRowG_len {D : Q} : ∀ (k r : List Z) (lo hi : List Q), boxRowG D k r lo hi = true → lo.length = k.length
  | [], [], [], [], _ => rfl
  | _ :: ks, _ :: rs, _ :: lo, _ :: hi, h => congrArg Nat.succ (boxRowG_len ks rs lo hi (band h).2)
  | [], [], [], _ :: _, h => nomatch h
  | [], [], _ :: _, _, h => nomatch h
  | [], _ :: _, _, _, h => nomatch h
  | _ :: _, [], _, _, h => nomatch h
  | _ :: _, _ :: _, [], _, h => nomatch h
  | _ :: _, _ :: _, _ :: _, [], h => nomatch h

theorem entry_bd {l h : Q} {x : R} {B : Nat} (h1 : R.Le (R.ofQ l) x) (h2 : R.Le x (R.ofQ h))
    (bl : Q.Le (Q.abs l) (qn B)) (bh : Q.Le (Q.abs h) (qn B)) : R.Le (R.abs x) (R.ofQ (qn B)) := by
  refine rv_abs_both (R.le_trans h2 (R.ofQ_le (Q.le_trans (Q.le_abs_self h) bh))) ?_
  refine R.le_trans (R.neg_le_neg h1) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const l)) (e2 := .const (-l))
    fun _ => Q.eqv_refl' _)) (R.ofQ_le (Q.le_trans (Q.le_of_le_of_eqv (Q.le_abs_self (-l)) (Q.abs_neg l)) bl)))

theorem row_bd {D : Q} {B : Nat} : ∀ (k r : List Z) (lo hi : List Q) (x : List R), InBoxRowR lo hi x →
    boxRowG D k r lo hi = true → boundChk.rowB B lo hi = true → AllAbs (qn B) x ∧ x.length = lo.length
  | [], [], [], [], [], _, _, _ => ⟨trivial, rfl⟩
  | [], [], [], [], _ :: _, h, _, _ => h.elim
  | _ :: ks, _ :: rs, l :: lo, h :: hi, x :: xs, hb, hc, hd => by
    have r := row_bd ks rs lo hi xs hb.2.2 (band hc).2 (band hd).2
    have d1 := band (band hd).1
    exact ⟨⟨entry_bd hb.1 hb.2.1 (qleb_sound d1.1) (qleb_sound d1.2), r.1⟩, congrArg Nat.succ r.2⟩
  | _ :: _, _ :: _, _ :: _, _ :: _, [], hb, _, _ => hb.elim
  | [], [], [], _ :: _, _, _, h, _ => nomatch h
  | [], [], _ :: _, _, _, _, h, _ => nomatch h
  | [], _ :: _, _, _, _, _, h, _ => nomatch h
  | _ :: _, [], _, _, _, _, h, _ => nomatch h
  | _ :: _, _ :: _, [], _, _, _, h, _ => nomatch h
  | _ :: _, _ :: _, _ :: _, [], _, _, h, _ => nomatch h

theorem rows_bd {D : Q} {B n : Nat} : ∀ (K Rs : List (List Z)) (lo hi : List (List Q)) (X : List (List R)),
    InBoxR lo hi X → boxChkG D n K Rs lo hi = true → boundChk B lo hi = true → AllRows (qn B) n X ∧ X.length = K.length
  | [], [], [], [], [], _, _, _ => ⟨trivial, rfl⟩
  | [], [], [], [], _ :: _, h, _, _ => h.elim
  | k :: ks, r :: rs, l :: lo, h :: hi, x :: X, hb, hc, hd => by
    have c1 := band hc
    have c2 := band c1.1
    have c3 := band c2.1
    have rb := row_bd k r l h x hb.1 c2.2 (band hd).1
    have ih := rows_bd ks rs lo hi X hb.2 c1.2 (band hd).2
    have hk : k.length = n := Nat.eq_of_beq_eq_true c3.1
    refine ⟨⟨rb.1, ?_, ih.1⟩, congrArg Nat.succ ih.2⟩
    rw [rb.2, boxRowG_len k r l h c2.2, hk]
  | _ :: _, _ :: _, _ :: _, _ :: _, [], hb, _, _ => hb.elim
  | [], [], [], _ :: _, _, _, h, _ => nomatch h
  | [], [], _ :: _, _, _, _, h, _ => nomatch h
  | [], _ :: _, _, _, _, _, h, _ => nomatch h
  | _ :: _, [], _, _, _, _, h, _ => nomatch h
  | _ :: _, _ :: _, [], _, _, _, h, _ => nomatch h
  | _ :: _, _ :: _, _ :: _, [], _, _, h, _ => nomatch h

/-- A bound for every entry of a real vector. -/
def vb : List R → Nat
  | [] => 0
  | x :: v => R.bound x + vb v

theorem vb_ok : ∀ v : List R, AllAbs (qn (vb v)) v
  | [] => trivial
  | x :: v => ⟨R.le_trans (R.abs_le_bound x) (R.ofQ_le (zq_le_nat' (Nat.le_add_right _ _))),
      allAbs_mono (zq_le_nat' (Nat.le_add_left _ _)) v (vb_ok v)⟩
where
  zq_le_nat' {a b : Nat} (h : a ≤ b) : Q.Le (qn a) (qn b) :=
    Q.ofZ_le (show a + 0 ≤ b + 0 by rw [Nat.add_zero, Nat.add_zero]; exact h)
  allAbs_mono {A A' : Q} (h : Q.Le A A') : ∀ v : List R, AllAbs A v → AllAbs A' v
    | [], _ => trivial
    | x :: v, hv => ⟨R.le_trans hv.1 (R.ofQ_le h), allAbs_mono h v hv.2⟩

/-! ## The theorem -/

theorem zqmn (x y : Nat) : Q.Eqv (zq (Z.ofNat (x * y))) (zq (Z.ofNat x) * zq (Z.ofNat y)) :=
  Q.eqv_trans' (zq_eqv (Z.ofNat_mul x y)) (zq_mul _ _)

/-- **Soundness for real matrices and real vectors.** -/
theorem boxG_psd_realv {n : Nat} {D : Q} {d B : Nat} {K Rs : List (List Z)} {lo hi : List (List Q)}
    (hc : certG n D d K Rs lo hi = true) (hbd : boundChk B lo hi = true) (X : List (List R)) (hX : InBoxR lo hi X)
    (v : List R) (hv : v.length = n) : R.Le (R.ofQ 0) (qfRR X v v) := by
  have c1 := band hc
  have c2 := band c1.1
  have c3 := band c2.1
  have c4 := band c3.1
  have c5 := band c4.1
  have hKn : K.length = n := Nat.eq_of_beq_eq_true c5.2
  have hr := rows_bd K Rs lo hi X hX c5.1 hbd
  have hXn : X.length = n := by rw [hr.2, hKn]
  have hV := vb_ok v
  have hV0 : Q.Le 0 (qn (vb v)) := Q.ofNat_nonneg _
  have hB0 : Q.Le 0 (qn B) := Q.ofNat_nonneg _
  refine le0_of_approx (C := n * n * (B * (2 * vb v + 1))) fun k => ?_
  have hm := mat_apx k hV0 hB0 v hV X v hr.1 hV
  have hp : R.Le (R.ofQ 0) (qfRA X (apx k v) (apx k v)) :=
    boxG_psd_real hc X hX (apx k v) (by rw [apx_len, hv])
  have pe := penR_eq (qn B * (qn (vb v) * Q.invSucc k + (qn (vb v) + Q.invSucc k) * Q.invSucc k)) X v hr.1
    (by rw [hv, hXn])
  rw [hXn] at pe
  -- the penalty is at most `C/(k+1)`
  have hpen : Q.Le (penR (qn B * (qn (vb v) * Q.invSucc k + (qn (vb v) + Q.invSucc k) * Q.invSucc k)) X v)
      (qn (n * n * (B * (2 * vb v + 1))) * Q.invSucc k) := by
    refine Q.le_of_eqv_of_le (Q.eqv_symm' pe) ?_
    have a1 : Q.Eqv (qn (n * n * (B * (2 * vb v + 1)))) (qn (n * n) * qn (B * (2 * vb v + 1))) := zqmn _ _
    have a2 : Q.Eqv (qn (n * n)) (qn n * qn n) := zqmn n n
    have a3 : Q.Eqv (qn (B * (2 * vb v + 1))) (qn B * qn (2 * vb v + 1)) := zqmn _ _
    have a4 : Q.Eqv (qn (2 * vb v + 1)) (qn (2 * vb v) + 1) := zq_succ _
    have a5 : Q.Eqv (qn (2 * vb v)) (qn (vb v) + qn (vb v)) := by
      rw [show 2 * vb v = vb v + vb v by nring]
      exact Q.eqv_trans' (zq_eqv (Z.ofNat_add _ _)) (Q.eqv_symm' (Q.ofZ_add _ _))
    have e1 : Q.Eqv (qn (n * n * (B * (2 * vb v + 1))) * Q.invSucc k)
        (qn n * (qn n * (qn B * ((qn (vb v) + qn (vb v) + 1) * Q.invSucc k)))) := by
      refine Q.eqv_trans' (Q.mul_respects (Q.eqv_trans' a1 (Q.mul_respects a2 (Q.eqv_trans' a3
        (Q.mul_respects (Q.eqv_refl' _) (Q.eqv_trans' a4 (Q.add_respects a5 (Q.eqv_refl' 1))))))) (Q.eqv_refl' _)) ?_
      generalize qn n = N0; generalize qn B = B0; generalize qn (vb v) = V0; generalize Q.invSucc k = E0; pring
    refine Q.le_of_le_of_eqv ?_ (Q.eqv_symm' e1)
    have hn0 : Q.Le 0 (qn n) := Q.ofNat_nonneg n
    refine mulL hn0 (mulL hn0 (mulL hB0 ?_))
    -- `V e + (V + e) e ≤ (2V + 1) e` as `e ≤ 1`
    have he1 : Q.Le (Q.invSucc k * Q.invSucc k) (1 * Q.invSucc k) :=
      Q.mul_le_mul (Q.invSucc_nonneg k) (Q.invSucc_le_one k) (Q.invSucc_nonneg k) (Q.le_refl _)
    refine Q.le_of_eqv_of_le ?_ (Q.le_of_le_of_eqv (Q.add_le_add (Q.le_refl ((qn (vb v) + qn (vb v)) * Q.invSucc k)) he1) ?_)
    · generalize qn (vb v) = V0; generalize Q.invSucc k = E0; pring
    · generalize qn (vb v) = V0; generalize Q.invSucc k = E0; pring
  refine R.le_trans ?_ (R.le_trans (R.add_le_add hp (R.le_refl _)) hm)
  refine R.le_trans (R.ofQ_le (Q.le_trans (nlQ hpen) (Q.le_refl _))) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .const (-(penR (qn B * (qn (vb v) * Q.invSucc k + (qn (vb v) + Q.invSucc k) * Q.invSucc k)) X v)))
    (e2 := .add (.const 0) (.neg (.const (penR (qn B * (qn (vb v) * Q.invSucc k + (qn (vb v) + Q.invSucc k) * Q.invSucc k)) X v))))
    fun _ => by
      generalize penR (qn B * (qn (vb v) * Q.invSucc k + (qn (vb v) + Q.invSucc k) * Q.invSucc k)) X v = P0
      show Q.Eqv (-P0) (0 + -P0); pring
where
  nlQ {a b : Q} (h : Q.Le a b) : Q.Le (-b) (-a) := by
    have := Q.add_le_add h (Q.le_refl (-a + -b))
    exact Q.le_of_eqv_of_le (by generalize a = A0; generalize b = B0; pring)
      (Q.le_of_le_of_eqv this (by generalize a = A0; generalize b = B0; pring))

end Ram

end TDLean.PureReal

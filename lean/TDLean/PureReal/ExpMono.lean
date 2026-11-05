/-
  TDLean.PureReal.ExpMono -- **C5: products of nonnegative reals, and `exp` strictly increasing with
  witnesses, with no axioms at all.**

  * `Q.invSucc_le_of_pos`: a positive rational is at least `1/(|den| + 1)` (the bound as data);
  * **`R.mul_nonneg`**: `0 ≤ x`, `0 ≤ y` give `0 ≤ xy` (at the product's read index the readings are
    `≥ −ε` and bounded by `B`, and `ab + Bε ≥ 0`: `a(b + ε) + (B − a)ε` if `a ≥ 0`, symmetrically, or
    `(−a)(−b)`); `R.mul_le_mul_left`;
  * **`R.lt_of_add_le`**: `x + 1/(d+1) ≤ y` gives the witness `x < y`;
  * `exp q ≥ 1 + q` for rational `q ≥ 0` (`R.exp_ge_one_add`), the lower bound of `exp` as `≤`;
  * **`R.exp_lt`**: for rationals `p < q`, `exp p < exp q` **with its witness** — `exp q = exp p · exp (q−p)`
    and `exp (q − p) − 1 ≥ q − p`, so `exp q − exp p ≥ ℓ(q − p)` with `ℓ` the lower bound of `exp p`;
  * `R.le_of_not_lt`: `¬(y < x)` gives `x ≤ y` (each comparison is a decidable rational one).

  Guards: `TDLean/Audit/PureRealWave13.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.Rotation

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace Q

theorem sub_nonneg_of_le {a b : Q} (h : Le a b) : Le 0 (b - a) :=
  le_of_add_le_add_right (le_of_eqv_of_le (show Eqv a (0 + a) by pring)
    (le_of_le_of_eqv h (show Eqv b ((b - a) + a) by pring)))

theorem le_of_sub_nonneg {a b : Q} (h : Le 0 (b - a)) : Le a b :=
  le_of_eqv_of_le (show Eqv (0 + a) a by pring) (le_of_le_of_eqv (add_le_add h (le_refl a))
    (show Eqv ((b - a) + a) b by pring))

/-- **A positive rational is at least `1/(|den| + 1)`**, the bound as data. -/
theorem invSucc_le_of_pos {r : Q} (h : Lt 0 r) : Le (invSucc (Z.natAbs r.den)) r := by
  have h1 : Z.Lt 0 r.num := Z.lt_respects (by pring) (by pring) h
  have n1 := one_le_of_pos h1
  have hq : Z.Eqv (Z.ofNat (Z.natAbs r.den)) r.den := Z.absZ_of_nonneg (Z.le_of_lt' r.pos)
  show Z.Le (1 * r.den) (r.num * Z.ofNat (Z.natAbs r.den + 1))
  generalize Z.natAbs r.den = d at hq
  generalize r.num = a at n1
  generalize r.den = b at hq
  -- `b ≈ d ≤ d + 1 ≤ a(d + 1)`
  have s1 : Z.Le (1 * Z.ofNat (d + 1)) (a * Z.ofNat (d + 1)) :=
    Z.mul_le_mul_nonneg_right n1 (Z.ofNat_nonneg _)
  have s0 : Z.Le (1 * b) (1 * Z.ofNat (d + 1)) :=
    Z.le_of_sum (A := 0) (B := Z.ofNat 1) (Z.ofNat_nonneg 1)
      (Z.eqv_trans (show Z.Eqv (1 * Z.ofNat (d + 1) + 0) (Z.ofNat d + 1) by pring)
        (Z.eqv_trans (Z.add_respects hq (Z.eqv_refl 1)) (by pring)))
  exact Z.le_trans s0 s1

/-- The rational core of `0 ≤ xy`: `a, b ≥ −ε`, `|a|, |b| ≤ B` give `0 ≤ ab + Bε`. -/
theorem prod_ge {a b ε B : Q} (hε : Le 0 ε) (ha : Le 0 (a + ε)) (hb : Le 0 (b + ε))
    (haB : Le (abs a) B) (hbB : Le (abs b) B) : Le 0 (a * b + B * ε) :=
  match decLe 0 a with
  | isTrue h0 =>
    -- `ab + Bε = a(b + ε) + (B − a)ε`
    le_of_le_of_eqv (add_nonneg (mul_nonneg h0 hb) (mul_nonneg (sub_nonneg_of_le (le_trans (le_abs_self a) haB)) hε))
      (by pring)
  | isFalse h0 =>
    match decLe 0 b with
    | isTrue h1 =>
      le_of_le_of_eqv (add_nonneg (mul_nonneg h1 ha) (mul_nonneg (sub_nonneg_of_le (le_trans (le_abs_self b) hbB)) hε))
        (by pring)
    | isFalse h1 =>
      have hB : Le 0 B := le_trans (abs_nonneg a) haB
      le_of_le_of_eqv (add_nonneg (mul_nonneg (neg_nonneg_of_not h0) (neg_nonneg_of_not h1)) (mul_nonneg hB hε))
        (by pring)

end Q

/-! ### Products of nonnegative reals -/

/-- **`0 ≤ x` and `0 ≤ y` give `0 ≤ xy`.** -/
theorem R.mul_nonneg {x y : R} (hx : R.Le (R.ofQ 0) x) (hy : R.Le (R.ofQ 0) y) : R.Le (R.ofQ 0) (x * y) := fun n => by
  show Q.Le 0 (x.seq (R.midx (R.bound x + R.bound y) n) * y.seq (R.midx (R.bound x + R.bound y) n) + (invSucc n + invSucc n))
  have hxB : ∀ k, Q.Le (Q.abs (x.seq k)) (qn (R.bound x + R.bound y)) := fun k =>
    Q.le_trans (R.bound_spec x k) (Q.ofZ_le (Z.ofNat_le (Nat.le_add_right _ _)))
  have hyB : ∀ k, Q.Le (Q.abs (y.seq k)) (qn (R.bound x + R.bound y)) := fun k =>
    Q.le_trans (R.bound_spec y k) (Q.ofZ_le (Z.ofNat_le (Nat.le_add_left _ _)))
  generalize R.bound x + R.bound y = B at hxB hyB
  have hk := hx (R.midx B n)
  have hk' := hy (R.midx B n)
  generalize hK : R.midx B n = k at hk hk'
  have ha : Q.Le 0 (x.seq k + (invSucc k + invSucc k)) := Q.le_of_le_of_eqv hk (by pring)
  have hb : Q.Le 0 (y.seq k + (invSucc k + invSucc k)) := Q.le_of_le_of_eqv hk' (by pring)
  have core := Q.prod_ge (Q.add_nonneg (Q.invSucc_nonneg k) (Q.invSucc_nonneg k)) ha hb (hxB k) (hyB k)
  -- `B · 2/(k+1) ≤ 2/(n+1)`, `k = 2B(n+1)`
  have hBk : Q.Le (qn (2 * B) * invSucc k) (invSucc n) :=
    Q.ofNat_mul_invSucc_le (by rw [← hK]; exact Nat.le_succ _)
  have hBk' : Q.Le (qn B * (invSucc k + invSucc k)) (invSucc n + invSucc n) :=
    Q.le_trans (Q.le_of_eqv_of_le (show Q.Eqv (qn (2 * B) * invSucc k) (qn B * (invSucc k + invSucc k)) by pring) hBk)
      (Q.le_add_of_nonneg_right (Q.invSucc_nonneg n))
  exact Q.le_trans core (Q.add_le_add (Q.le_refl _) hBk')

/-- `0 ≤ X` and `A ≤ B` give `XA ≤ XB`. -/
theorem R.mul_le_mul_left {X A B : R} (hX : R.Le (R.ofQ 0) X) (h : R.Le A B) : R.Le (X * A) (X * B) := by
  have d : R.Le (R.ofQ 0) (B + -A) :=
    R.le_of_eqv_of_le (R.eqv_symm (R.add_neg A)) (R.add_le_add h (R.le_refl (-A)))
  have p := R.mul_nonneg hX d
  have e1 := RE.eqv [X, A, B] (e1 := .add (.mul (.var 0) (.var 1)) (.const 0))
    (e2 := .mul (.var 0) (.var 1)) fun _ => by pring
  have e2 := RE.eqv [X, A, B] (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.add (.var 2) (.neg (.var 1)))))
    (e2 := .mul (.var 0) (.var 2)) fun _ => by pring
  exact R.le_of_eqv_of_le (R.eqv_symm e1) (R.le_of_le_of_eqv (R.add_le_add (R.le_refl (X * A)) p) e2)

/-! ### Strict order from a rational margin -/

theorem Q.mul_pos {a b : Q} (ha : Q.Lt 0 a) (hb : Q.Lt 0 b) : Q.Lt 0 (a * b) := by
  have h1 : Z.Lt 0 a.num := Z.lt_respects (by pring) (by pring) ha
  have h2 : Z.Lt 0 b.num := Z.lt_respects (by pring) (by pring) hb
  exact Z.lt_respects (by pring) (by pring) (Z.mul_pos h1 h2)

/-- **`x + 1/(d+1) ≤ y` gives the witness `x < y`**, at index `6d + 5`. -/
def R.lt_of_add_le {x y : R} {d : Nat} (h : R.Le (x + R.ofQ (invSucc d)) y) : R.Lt x y where
  n := 6 * d + 5
  witness := by
    have a1 := Q.le_add_of_abs_sub_le (x.reg (6 * d + 5) (2 * (6 * d + 5) + 1))
    have a2 : Q.Le (x.seq (2 * (6 * d + 5) + 1) + invSucc d) (y.seq (6 * d + 5) + (invSucc (6 * d + 5) + invSucc (6 * d + 5))) :=
      h (6 * d + 5)
    generalize x.seq (6 * d + 5) = X at a1 ⊢
    generalize x.seq (2 * (6 * d + 5) + 1) = X' at a1 a2
    generalize y.seq (6 * d + 5) = Y at a2 ⊢
    have i' : Q.Lt (invSucc (2 * (6 * d + 5) + 1)) (invSucc (6 * d + 5)) :=
      invSucc_lt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.succ_le_succ (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))))
    generalize invSucc (2 * (6 * d + 5) + 1) = j at a1 i'
    have hδ : Q.Eqv (invSucc d) (invSucc (6 * d + 5) + invSucc (6 * d + 5) + invSucc (6 * d + 5) +
        (invSucc (6 * d + 5) + invSucc (6 * d + 5) + invSucc (6 * d + 5))) := by pring
    generalize invSucc d = δ at a2 hδ
    generalize invSucc (6 * d + 5) = i at a1 a2 hδ i' ⊢
    have s : Q.Le (X + (i + i) + δ) (Y + ((i + i) + (i + j) + (i + i))) :=
      Q.le_trans (Q.le_of_le_of_eqv (Q.add_le_add (Q.add_le_add a1 (Q.le_refl (i + i))) (Q.le_refl δ))
        (show Q.Eqv (X' + (i + j) + (i + i) + δ) ((X' + δ) + ((i + j) + (i + i))) by pring))
        (Q.le_of_le_of_eqv (Q.add_le_add a2 (Q.le_refl _)) (by pring))
    have t : Q.Lt (Y + ((i + i) + (i + j) + (i + i))) (Y + δ) :=
      Q.lt_of_lt_of_le (Q.lt_of_le_of_lt (Q.le_of_eqv (show Q.Eqv (Y + ((i + i) + (i + j) + (i + i))) (j + (Y + (i + i + i + i + i))) by pring))
        (Q.add_lt_add_of_lt_of_le i' (Q.le_refl _)))
        (Q.le_of_eqv (Q.eqv_trans' (show Q.Eqv (i + (Y + (i + i + i + i + i))) (Y + (i + i + i + (i + i + i))) by pring)
          (Q.add_respects (Q.eqv_refl' Y) (Q.eqv_symm' hδ))))
    exact Q.lt_of_add_lt_add_right (Q.lt_of_le_of_lt s t)

/-- **`¬(y < x)` gives `x ≤ y`**: each comparison is a decidable rational one. -/
theorem R.le_of_not_lt {x y : R} (h : R.Lt y x → False) : R.Le x y := fun n =>
  match Q.decLe (x.seq n) (y.seq n + (invSucc n + invSucc n)) with
  | isTrue hle => hle
  | isFalse hle => (h ⟨n, Q.lt_of_not_le hle⟩).elim

/-! ### `exp` is strictly increasing -/

theorem one_add_le_tay {q : Q} (hq : Q.Le 0 q) : ∀ K, Q.Le (1 + q) (tay q (K + 1))
  | 0 => Q.le_of_eqv (show Q.Eqv (1 + q) (1 + tm q (0 + 1)) by show Q.Eqv (1 + q) (1 + 1 * q * invSucc 0); pring)
  | K + 1 => Q.le_trans (one_add_le_tay hq K) (Q.le_add_of_nonneg_right (tm_nonneg_of hq _))

/-- **`exp q ≥ 1 + q`** for rational `q ≥ 0`. -/
theorem R.exp_ge_one_add {q : Q} (hq : Q.Le 0 q) : R.Le (R.ofQ (1 + q)) (R.exp (R.ofQ q)) := fun n => by
  show Q.Le (1 + q) (tay q (deg (R.bound (R.ofQ q)) n) + (invSucc n + invSucc n))
  have h1 : 1 ≤ deg (R.bound (R.ofQ q)) n :=
    Nat.le_trans (Nat.le_trans (R.one_le_bound _) (Nat.le_mul_of_pos_left _ (by decide : 0 < 2))) (le_deg _ n)
  have w := TDLean.Factor.Pure.add_sub_of_le' h1
  generalize deg (R.bound (R.ofQ q)) n - 1 = K at w
  rw [← w, Nat.add_comm 1 K]
  exact Q.le_trans (one_add_le_tay hq K) (Q.le_add_of_nonneg_right (Q.add_nonneg (Q.invSucc_nonneg n) (Q.invSucc_nonneg n)))

/-- A lower bound as `≤`. -/
theorem R.le_of_posBound {x : R} (hx : R.PosBound x) : R.Le (R.ofQ (invSucc hx.c)) x :=
  R.le_of_eventually _ _ (fun _ => hx.K) fun j m hm =>
    Q.le_trans (hx.bound m hm) (Q.le_add_of_nonneg_right (Q.invSucc_nonneg j))

/-- **`exp` is strictly increasing, with its witness**: for rationals `p < q`, `exp p < exp q`. -/
def R.exp_lt {p q : Q} (h : Q.Lt p q) : R.Lt (R.exp (R.ofQ p)) (R.exp (R.ofQ q)) :=
  have hg : Q.Lt 0 (q - p) := Q.lt_of_le_of_lt (Q.le_of_eqv (show Q.Eqv 0 (p - p) by pring))
    (Q.lt_of_lt_of_le (Q.add_lt_add_of_lt_of_le h (Q.le_refl (-p))) (Q.le_refl _))
  have hl := Q.invSucc_pos (R.expPosBound (R.ofQ p)).c
  have hgl := Q.mul_pos hg hl
  R.lt_of_add_le (d := Z.natAbs ((q - p) * invSucc (R.expPosBound (R.ofQ p)).c).den) <| by
    have hE := R.le_of_posBound (R.expPosBound (R.ofQ p))
    generalize (R.expPosBound (R.ofQ p)).c = c at hE hl hgl
    have hE0 : R.Le (R.ofQ 0) (R.exp (R.ofQ p)) := R.le_trans (R.ofQ_le (Q.invSucc_nonneg c)) hE
    have hF := R.exp_ge_one_add (Q.le_of_lt hg)
    have hq : R.Eqv (R.exp (R.ofQ q)) (R.exp (R.ofQ p) * R.exp (R.ofQ (q - p))) :=
      R.eqv_trans (R.exp_respects (RE.eqv [] (e1 := .const q) (e2 := .add (.const p) (.const (q - p))) fun _ => show Q.Eqv q (p + (q - p)) by pring))
        (R.exp_add _ _)
    have m1 := R.mul_le_mul_left hE0 hF
    have e1 : R.Eqv (R.exp (R.ofQ p) * R.ofQ (1 + (q - p))) (R.exp (R.ofQ p) + R.ofQ (q - p) * R.exp (R.ofQ p)) :=
      RE.eqv [R.exp (R.ofQ p)] (e1 := .mul (.var 0) (.const (1 + (q - p))))
        (e2 := .add (.var 0) (.mul (.const (q - p)) (.var 0))) fun v =>
          show Q.Eqv (v 0 * (1 + (q - p))) (v 0 + (q - p) * v 0) by pring
    have m2 := R.mul_le_mul_ofQ (Q.le_of_lt hg) hE
    have lo : R.Le (R.exp (R.ofQ p) + R.ofQ ((q - p) * invSucc c)) (R.exp (R.ofQ q)) :=
      R.le_of_le_of_eqv (R.le_trans (R.le_of_eqv_of_le (R.add_respects (R.eqv_refl _) (R.eqv_symm (R.ofQ_mulE _ _)))
        (R.le_trans (R.add_le_add (R.le_refl _) m2) (R.le_of_eqv_of_le (R.eqv_symm e1) m1))) (R.le_refl _)) (R.eqv_symm hq)
    exact R.le_trans (R.add_le_add (R.le_refl _) (R.ofQ_le (Q.invSucc_le_of_pos hgl))) lo

end TDLean.PureReal

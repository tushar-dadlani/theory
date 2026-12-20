/-
  TDLean.Constructive.CxLaguerreZ -- **under RH, `Ξ′` cannot vanish at both ends of an interval on which `Ξ` stays
  apart from `0`** (a consequence of RH; RH stays open).

  The classical argument: the Laguerre inequality `Ξ′² − ΞΞ″ ≥ cΞ²` says that `Ξ′/Ξ` decreases with slope at most
  `−c` wherever `Ξ ≠ 0`, so `Ξ′` has at most one zero between two consecutive zeros of `Ξ`; with Rolle's theorem,
  exactly one. Here the argument is made on a grid and without dividing by `Ξ`:

  * **`Cx.lag_step`** (generic): one grid step. With `F′ = F1`, `F1′ = F2` at rational points (`Cx.RolleQ.Der`),
    `|F|, |F1| ≤ B`, `c·F² ≤ F1² − F·F2` and `F ≥ δ ≥ 0` at `x`:
    `F1(x+h)·F(x) − F1(x)·F(x+h) ≤ (2B/(k+1) − cδ²)·h`.
  * **`Cx.lag_walk`** (generic): if `F1(a) ≤ 0` and `F ≥ 1/(m+1)` at the grid points `a + jh`, `j ≤ N`, then
    `F1(a + jh) ≤ −jκh·F(a + jh)` for `j ≤ N`, for every `κ ≥ 0` with `κB² ≤ c/(m+1)² − 2B/(k+1)`. The step cancels
    the positive factor `F(a + jh)` (`R.le_of_mul_le_mul_pos`); no division appears in the statement.
  * **`Cx.lag_no_two`** (generic): so `F1(a) = 0` and `F1(a + Nh) = 0` with `N ≥ 1`, `h > 0`, `κ > 0` is impossible.
  * **`Cx.lagK`**, **`Cx.lagκ`**, **`Cx.lag_params`**: explicit `k = 768·B·(m+1)²` and `κ = 1/(384·B²·(m+1)² + 1)`
    satisfy the condition for `c = 1/192`.
  * **`Cx.rh_xid_not_two`**, **`Cx.rh_xid_not_two_neg`** (under RH): on a grid `a + jh`, `j ≤ N`, `N ≥ 1`, `h > 0`,
    in `[−T, T]`, with step `h ≤ 1/(xdω T k + xddω T k + 1)` for `k = lagK B m`, `B = XB (T+1) + XB' (T+1)`: if
    `Ξ ≥ 1/(m+1)` at every grid point (resp. `Ξ ≤ −1/(m+1)`), then `Ξ′(a) = 0` and `Ξ′(a + Nh) = 0` cannot both hold.

  Scope. The hypothesis on `Ξ` is made at the grid points only; the step is small enough for the derivative
  estimates, but nothing is said between grid points. What this gives, under RH: two zeros of `Ξ′` with `Ξ` apart from
  `0` at a fine grid between them do not exist; together with Rolle this is the classical "exactly one zero of `Ξ′`
  between consecutive zeros of `Ξ`", here in a grid form. Not progress on RH: the hypothesis RH is used.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLaguerreT
import TDLean.Constructive.ComplexLog
import TDLean.Constructive.CxThetaDeriv

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- push_cast-free copy (core `push_cast` loops here). -/
local macro "qeqN" : tactic =>
  `(tactic| (unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt, invSucc, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl, show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl, show (4 : Q).num = 4 from rfl, show (4 : Q).den = 1 from rfl]; iring))


/-! ## One grid step -/

/-- **One step**: `F1(x+h)·F(x) − F1(x)·F(x+h) ≤ (2B/(k+1) − cδ²)·h`. -/
theorem lag_step {F F1 F2 : R → R} {T : Nat} {ω1 ω2 : Nat → Nat}
    (hD1 : RolleQ.Der F F1 T ω1) (hD2 : RolleQ.Der F1 F2 T ω2) (k : Nat) {x h : Q}
    (h1 : Q.Le (Q.abs x) (mq T)) (h2 : Q.Le (Q.abs (x + h)) (mq T)) (h3 : Q.Le 0 h)
    (h4 : Q.Le h (invSucc (ω1 k))) (h5 : Q.Le h (invSucc (ω2 k))) {B : Nat}
    (hBF : R.Le (R.abs (F (R.ofQ x))) (R.ofQ (mq B))) (hBF1 : R.Le (R.abs (F1 (R.ofQ x))) (R.ofQ (mq B)))
    {c δ : Q} (hc : Q.Le 0 c)
    (hL : R.Le (R.ofQ c * (F (R.ofQ x) * F (R.ofQ x)))
      (F1 (R.ofQ x) * F1 (R.ofQ x) + -(F (R.ofQ x) * F2 (R.ofQ x))))
    (hδ0 : Q.Le 0 δ) (hδ : R.Le (R.ofQ δ) (F (R.ofQ x))) :
    R.Le (F1 (R.ofQ (x + h)) * F (R.ofQ x) + -(F1 (R.ofQ x) * F (R.ofQ (x + h))))
      (R.ofQ ((mq (B + B) * invSucc k + -(c * (δ * δ))) * h)) := by
  have D1 := hD1 k x h h1 h2 h3 h4
  have D2 := hD2 k x h h1 h2 h3 h5
  generalize F (R.ofQ x) = u at *
  generalize F1 (R.ofQ x) = v at *
  generalize F2 (R.ofQ x) = w at *
  generalize F (R.ofQ (x + h)) = U at *
  generalize F1 (R.ofQ (x + h)) = V at *
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le hδ0) hδ
  have hH : R.Le (R.ofQ 0) (R.ofQ h) := R.ofQ_le h3
  -- `δ² ≤ u²`, then `uw − v² ≤ −cδ²`
  have hsq : R.Le (R.ofQ δ * R.ofQ δ) (u * u) :=
    R.le_trans (R.mul_le_mul_left' (R.ofQ_le hδ0) hδ) (R.mul_le_mul_nonneg hδ hu0)
  have hlag : R.Le (u * w + -(v * v)) (-(R.ofQ c * (R.ofQ δ * R.ofQ δ))) :=
    R.le_trans (R.le_of_eqv (RE.eqv [u, v, w] (e1 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 1))))
      (e2 := .neg (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.var 0) (.var 2))))) fun v => by qrh2))
      (R.le_trans (R.neg_le_neg hL) (R.neg_le_neg (R.mul_le_mul_ofQ hc hsq)))
  have T1 : R.Le (R.ofQ h * (u * w + -(v * v))) (R.ofQ h * -(R.ofQ c * (R.ofQ δ * R.ofQ δ))) :=
    R.mul_le_mul_left' hH hlag
  have T2 : R.Le (u * (V + -v + -(w * R.ofQ h))) (R.ofQ (mq B) * R.ofQ (invSucc k * h)) :=
    R.le_trans (R.le_abs_self' _) (R.le_trans (R.abs_mul_le_of (ofInt_nonneg B) hBF)
      (R.mul_le_mul_ofQ (ofInt_nonneg B) D2))
  have T3 : R.Le (-(v * (U + -u + -(v * R.ofQ h)))) (R.ofQ (mq B) * R.ofQ (invSucc k * h)) :=
    R.le_trans (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _)))
      (R.le_trans (R.abs_mul_le_of (ofInt_nonneg B) hBF1) (R.mul_le_mul_ofQ (ofInt_nonneg B) D1))
  refine R.le_trans (R.le_of_eqv (RE.eqv [u, v, w, U, V]
    (e1 := .add (.mul (.var 4) (.var 0)) (.neg (.mul (.var 1) (.var 3))))
    (e2 := .add (.mul (.const h) (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 1)))))
      (.add (.mul (.var 0) (.add (.add (.var 4) (.neg (.var 1))) (.neg (.mul (.var 2) (.const h)))))
        (.neg (.mul (.var 1) (.add (.add (.var 3) (.neg (.var 0))) (.neg (.mul (.var 1) (.const h))))))))
    fun v => by qrh2)) (R.le_trans (R.add_le_add T1 (R.add_le_add T2 T3)) (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .add (.mul (.const h) (.neg (.mul (.const c) (.mul (.const δ) (.const δ)))))
      (.add (.mul (.const (mq B)) (.const (invSucc k * h))) (.mul (.const (mq B)) (.const (invSucc k * h)))))
    (e2 := .const ((mq (B + B) * invSucc k + -(c * (δ * δ))) * h)) fun v => by simp only [RE.ev]; qeq

/-! ## The walk along the grid -/

theorem lag_abs_succ {a h : Q} {T j : Nat} (hg : Q.Le (Q.abs (a + mq (j + 1) * h)) (mq T)) :
    Q.Le (Q.abs (a + mq j * h + h)) (mq T) :=
  Q.le_of_eqv_of_le (abs_respects (RolleQ.grid_succ a h j)) hg

/-- **The walk**: from `F1(a) ≤ 0`, `F1(a + jh) ≤ −jκh·F(a + jh)` along the grid. -/
theorem lag_walk {F F1 F2 : R → R} {T : Nat} {ω1 ω2 : Nat → Nat}
    (hD1 : RolleQ.Der F F1 T ω1) (hD2 : RolleQ.Der F1 F2 T ω2)
    (hF : ∀ t t', R.Eqv t t' → R.Eqv (F t) (F t')) (hF1 : ∀ t t', R.Eqv t t' → R.Eqv (F1 t) (F1 t'))
    (k : Nat) {a h κ c : Q} {B m N : Nat}
    (hgrid : ∀ j, j ≤ N → Q.Le (Q.abs (a + mq j * h)) (mq T))
    (h3 : Q.Le 0 h) (h4 : Q.Le h (invSucc (ω1 k))) (h5 : Q.Le h (invSucc (ω2 k)))
    (hB : ∀ x : Q, Q.Le (Q.abs x) (mq T) →
      R.Le (R.abs (F (R.ofQ x))) (R.ofQ (mq B)) ∧ R.Le (R.abs (F1 (R.ofQ x))) (R.ofQ (mq B)))
    (hc : Q.Le 0 c)
    (hL : ∀ x : Q, Q.Le (Q.abs x) (mq T) → R.Le (R.ofQ c * (F (R.ofQ x) * F (R.ofQ x)))
      (F1 (R.ofQ x) * F1 (R.ofQ x) + -(F (R.ofQ x) * F2 (R.ofQ x))))
    (hpos : ∀ j, j ≤ N → R.Le (R.ofQ (invSucc m)) (F (R.ofQ (a + mq j * h))))
    (hκ0 : Q.Le 0 κ) (hκ : Q.Le (κ * mq B * mq B) (c * (invSucc m * invSucc m) + -(mq (B + B) * invSucc k)))
    (h0 : R.Le (F1 (R.ofQ a)) (R.ofQ 0)) :
    ∀ j, j ≤ N → R.Le (F1 (R.ofQ (a + mq j * h))) (R.ofQ (-(mq j * κ * h)) * F (R.ofQ (a + mq j * h))) := by
  intro j
  induction j with
  | zero =>
    intro _
    refine R.le_trans (R.le_of_eqv (hF1 _ _ (R.ofQ_eqv (show Q.Eqv (a + mq 0 * h) a by qeq))))
      (R.le_trans h0 (R.le_of_eqv ?_))
    exact RE.eqv [F (R.ofQ (a + mq 0 * h))] (e1 := .const 0) (e2 := .mul (.const (-(mq 0 * κ * h))) (.var 0))
      fun v => by simp only [RE.ev]; qeq
  | succ j ih =>
    intro hj
    have hj' : j ≤ N := Nat.le_trans (Nat.le_succ j) hj
    have IH := ih hj'
    have hx := hgrid j hj'
    have hx' := lag_abs_succ (hgrid (j + 1) hj)
    have e' : R.Eqv (R.ofQ (a + mq j * h + h)) (R.ofQ (a + mq (j + 1) * h)) :=
      R.ofQ_eqv (Q.eqv_symm (RolleQ.grid_succ a h j))
    have hS := lag_step hD1 hD2 k hx hx' h3 h4 h5 (hB _ hx).1 (hB _ hx).2 hc (hL _ hx) (invSucc_nonneg m)
      (hpos j hj')
    -- transport `x + h` to the grid point `a + (j+1)h`
    have hU := hF _ _ e'
    have hV := hF1 _ _ e'
    have hpos' := hpos (j + 1) hj
    have hBU : R.Le (F (R.ofQ (a + mq (j + 1) * h))) (R.ofQ (mq B)) :=
      R.le_trans (R.le_abs_self' _) (hB _ (hgrid (j + 1) hj)).1
    have hBu : R.Le (F (R.ofQ (a + mq j * h))) (R.ofQ (mq B)) := R.le_trans (R.le_abs_self' _) (hB _ hx).1
    have hpj := hpos j hj'
    generalize F (R.ofQ (a + mq j * h)) = u at *
    generalize F1 (R.ofQ (a + mq j * h)) = v at *
    generalize F (R.ofQ (a + mq j * h + h)) = U0 at *
    generalize F1 (R.ofQ (a + mq j * h + h)) = V0 at *
    generalize F (R.ofQ (a + mq (j + 1) * h)) = U at *
    generalize F1 (R.ofQ (a + mq (j + 1) * h)) = V at *
    have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le (invSucc_nonneg m)) hpj
    have hU0 : R.Le (R.ofQ 0) U := R.le_trans (R.ofQ_le (invSucc_nonneg m)) hpos'
    -- the step at the grid point: `V·u − v·U ≤ s·h`
    have hS' : R.Le (V * u + -(v * U)) (R.ofQ ((mq (B + B) * invSucc k + -(c * (invSucc m * invSucc m))) * h)) :=
      R.le_of_eqv_of_le (R.add_respects (R.mul_respects (R.eqv_symm hV) (R.eqv_refl _))
        (R.neg_respects (R.mul_respects (R.eqv_refl _) (R.eqv_symm hU)))) hS
    -- `v·U ≤ −jκh·u·U`
    have hvU : R.Le (v * U) (R.ofQ (-(mq j * κ * h)) * u * U) := R.mul_le_mul_nonneg IH hU0
    -- `κh·u·U ≤ κh·B²`, and `κB² ≤ c/(m+1)² − 2B/(k+1)`
    have huU : R.Le (u * U) (R.ofQ (mq B) * R.ofQ (mq B)) :=
      R.le_trans (R.mul_le_mul_nonneg hBu hU0) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg B)) hBU)
    have hgap : R.Le (R.ofQ ((mq (B + B) * invSucc k + -(c * (invSucc m * invSucc m))) * h))
        (R.ofQ (-(κ * h)) * (u * U)) := by
      have A : R.Le (R.ofQ (κ * h) * (u * U)) (R.ofQ (κ * h) * (R.ofQ (mq B) * R.ofQ (mq B))) :=
        R.mul_le_mul_ofQ (Q.mul_nonneg hκ0 h3) huU
      have Bq : Q.Le (κ * h * (mq B * mq B))
          ((c * (invSucc m * invSucc m) + -(mq (B + B) * invSucc k)) * h) :=
        Q.le_of_eqv_of_le (show Q.Eqv (κ * mq B * mq B * h) (κ * h * (mq B * mq B)) by qeq)
          (Q.mul_le_mul (Q.mul_nonneg (Q.mul_nonneg hκ0 (ofInt_nonneg B)) (ofInt_nonneg B)) hκ h3 (Q.le_refl h))
      have C : R.Le (R.ofQ (κ * h) * (u * U))
          (R.ofQ ((c * (invSucc m * invSucc m) + -(mq (B + B) * invSucc k)) * h)) :=
        R.le_trans A (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (κ * h)) (.mul (.const (mq B)) (.const (mq B))))
          (e2 := .const (κ * h * (mq B * mq B))) fun v => by simp only [RE.ev]; exact Q.eqv_refl _)) (R.ofQ_le Bq))
      refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.neg_le_neg C) (R.le_of_eqv ?_))
      · exact RE.eqv [] (e1 := .const ((mq (B + B) * invSucc k + -(c * (invSucc m * invSucc m))) * h))
          (e2 := .neg (.const ((c * (invSucc m * invSucc m) + -(mq (B + B) * invSucc k)) * h)))
          fun v => by simp only [RE.ev]; qeq
      · exact RE.eqv [u * U] (e1 := .neg (.mul (.const (κ * h)) (.var 0))) (e2 := .mul (.const (-(κ * h))) (.var 0))
          fun v => by simp only [RE.ev]; qeq
    -- `u·V ≤ u·(−(j+1)κh·U)`
    have hmain : R.Le (u * V) (u * (R.ofQ (-(mq (j + 1) * κ * h)) * U)) := by
      have S1 : R.Le (V * u) (v * U + R.ofQ ((mq (B + B) * invSucc k + -(c * (invSucc m * invSucc m))) * h)) :=
        R.le_trans (R.le_of_eqv (RE.eqv [V * u, v * U] (e1 := .var 0)
          (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) fun v => by simp only [RE.ev]; qeq))
          (R.add_le_add (R.le_refl _) hS')
      refine R.le_trans (R.le_of_eqv (R.mul_comm _ _)) (R.le_trans S1 (R.le_trans (R.add_le_add hvU hgap)
        (R.le_of_eqv ?_)))
      exact RE.eqv [u, U] (e1 := .add (.mul (.mul (.const (-(mq j * κ * h))) (.var 0)) (.var 1))
          (.mul (.const (-(κ * h))) (.mul (.var 0) (.var 1))))
        (e2 := .mul (.var 0) (.mul (.const (-(mq (j + 1) * κ * h))) (.var 1))) fun v => by simp only [RE.ev]; qeq
    exact R.le_of_mul_le_mul_pos (R.posBound_of_ge m hpj) hmain

/-! ## Two zeros of `F1` are impossible -/

theorem lag_qpos {N : Nat} {κ h δ : Q} (hN : 1 ≤ N) (hκ : Q.Lt 0 κ) (hh : Q.Lt 0 h) (hδ : Q.Lt 0 δ) :
    Q.Lt 0 (mq N * κ * h * δ) := by
  unfold Q.Lt at *
  simp only [mul_num, mul_den, mq, ofInt, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at *
  push_cast at *
  simp only [Int.zero_mul, Int.mul_one] at *
  exact Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega) hκ) hh) hδ

/-- **`F1` cannot vanish at both ends of the grid** when `F ≥ 1/(m+1)` at every grid point. -/
theorem lag_no_two {F F1 F2 : R → R} {T : Nat} {ω1 ω2 : Nat → Nat}
    (hD1 : RolleQ.Der F F1 T ω1) (hD2 : RolleQ.Der F1 F2 T ω2)
    (hF : ∀ t t', R.Eqv t t' → R.Eqv (F t) (F t')) (hF1 : ∀ t t', R.Eqv t t' → R.Eqv (F1 t) (F1 t'))
    (k : Nat) {a h κ c : Q} {B m N : Nat} (hN : 1 ≤ N) (hh : Q.Lt 0 h)
    (hgrid : ∀ j, j ≤ N → Q.Le (Q.abs (a + mq j * h)) (mq T))
    (h4 : Q.Le h (invSucc (ω1 k))) (h5 : Q.Le h (invSucc (ω2 k)))
    (hB : ∀ x : Q, Q.Le (Q.abs x) (mq T) →
      R.Le (R.abs (F (R.ofQ x))) (R.ofQ (mq B)) ∧ R.Le (R.abs (F1 (R.ofQ x))) (R.ofQ (mq B)))
    (hc : Q.Le 0 c)
    (hL : ∀ x : Q, Q.Le (Q.abs x) (mq T) → R.Le (R.ofQ c * (F (R.ofQ x) * F (R.ofQ x)))
      (F1 (R.ofQ x) * F1 (R.ofQ x) + -(F (R.ofQ x) * F2 (R.ofQ x))))
    (hpos : ∀ j, j ≤ N → R.Le (R.ofQ (invSucc m)) (F (R.ofQ (a + mq j * h))))
    (hκpos : Q.Lt 0 κ) (hκ : Q.Le (κ * mq B * mq B) (c * (invSucc m * invSucc m) + -(mq (B + B) * invSucc k)))
    (h0a : R.Eqv (F1 (R.ofQ a)) (R.ofQ 0)) (h0b : R.Eqv (F1 (R.ofQ (a + mq N * h))) (R.ofQ 0)) : False := by
  have hh0 : Q.Le 0 h := Q.le_of_lt hh
  have W := lag_walk hD1 hD2 hF hF1 k hgrid hh0 h4 h5 hB hc hL hpos (Q.le_of_lt hκpos) hκ (R.le_of_eqv h0a) N
    (Nat.le_refl N)
  have hp := hpos N (Nat.le_refl N)
  have hneg : R.Le (R.ofQ (-(mq N * κ * h)) * F (R.ofQ (a + mq N * h))) (R.ofQ (-(mq N * κ * h * invSucc m))) := by
    have A := R.mul_le_mul_ofQ (Q.le_of_lt (lag_qpos (δ := 1) hN hκpos hh (by decide))) hp
    refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.neg_le_neg A) (R.le_of_eqv ?_))
    · exact RE.eqv [F (R.ofQ (a + mq N * h))] (e1 := .mul (.const (-(mq N * κ * h))) (.var 0))
        (e2 := .neg (.mul (.const (mq N * κ * h * 1)) (.var 0))) fun v => by simp only [RE.ev]; qeq
    · exact RE.eqv [] (e1 := .neg (.mul (.const (mq N * κ * h * 1)) (.const (invSucc m))))
        (e2 := .const (-(mq N * κ * h * invSucc m))) fun v => by simp only [RE.ev]; qeq
  have H := R.ofQ_le_reflect (R.le_trans (R.le_of_eqv (R.eqv_symm h0b)) (R.le_trans W hneg))
  have P := lag_qpos hN hκpos hh (invSucc_pos' m)
  revert H P
  generalize mq N * κ * h * invSucc m = X
  intro H P
  unfold Q.Le Q.Lt at *
  simp only [neg_num, neg_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at *
  omega

/-! ## The constants -/

/-- The precision index for the bound `B` and the margin `1/(m+1)`. -/
abbrev lagK (B m : Nat) : Nat := 768 * B * ((m + 1) * (m + 1))

/-- The slope. -/
abbrev lagκ (B m : Nat) : Q := invSucc (384 * (B * B) * ((m + 1) * (m + 1)))

theorem lag_params (B m : Nat) :
    Q.Le (lagκ B m * mq B * mq B) (invSucc 191 * (invSucc m * invSucc m) + -(mq (B + B) * invSucc (lagK B m))) := by
  have I1 : Q.Eqv (invSucc 383 * (invSucc m * invSucc m))
      (lagκ B m * mq B * mq B + invSucc 383 * (invSucc m * invSucc m) * lagκ B m) := by qeqN
  have I2 : Q.Eqv (invSucc 383 * (invSucc m * invSucc m) + invSucc 383 * (invSucc m * invSucc m) * invSucc (lagK B m))
      (invSucc 191 * (invSucc m * invSucc m) + -(mq (B + B) * invSucc (lagK B m))) := by qeqN
  have n1 : Q.Le 0 (invSucc 383 * (invSucc m * invSucc m) * lagκ B m) :=
    Q.mul_nonneg (Q.mul_nonneg (invSucc_nonneg _) (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _)))
      (invSucc_nonneg _)
  have n2 : Q.Le 0 (invSucc 383 * (invSucc m * invSucc m) * invSucc (lagK B m)) :=
    Q.mul_nonneg (Q.mul_nonneg (invSucc_nonneg _) (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _)))
      (invSucc_nonneg _)
  exact Q.le_trans (Q.le_of_le_of_eqv (Q.le_add_of_nonneg_right n1) (Q.eqv_symm I1))
    (Q.le_of_le_of_eqv (Q.le_add_of_nonneg_right n2) I2)

/-! ## Under RH, for `Ξ` -/

/-- The bound of `Ξ` and `Ξ′` on `[−T, T]`. -/
abbrev lagB (T : Nat) : Nat := XB (T + 1) + XB' (T + 1)

theorem lag_bounds (T : Nat) (x : Q) (hx : Q.Le (Q.abs x) (mq T)) :
    R.Le (R.abs (RXi (R.ofQ x))) (R.ofQ (mq (lagB T))) ∧ R.Le (R.abs (RXd (R.ofQ x))) (R.ofQ (mq (lagB T))) := by
  have hb := wLine_ball (R.abs_ofQ_le hx)
  refine ⟨R.le_trans (abs_re_le _) (R.le_trans (Xi_bd hb) (mq_mono (Nat.le_add_right _ _))), ?_⟩
  refine R.le_trans (R.le_of_eqv (R.abs_neg_eqv _)) (R.le_trans (abs_half_le _)
    (R.le_trans (abs_im_le _) (R.le_trans (Xid_bd hb) (mq_mono (Nat.le_add_left _ _)))))

theorem lag_step_le {ω1 ω2 : Nat → Nat} {k : Nat} {h : Q} (hs : Q.Le h (invSucc (ω1 k + ω2 k))) :
    Q.Le h (invSucc (ω1 k)) ∧ Q.Le h (invSucc (ω2 k)) :=
  ⟨Q.le_trans hs (invSucc_anti (Nat.le_add_right _ _)), Q.le_trans hs (invSucc_anti (Nat.le_add_left _ _))⟩

/-- **Under RH, `Ξ′` cannot vanish at both ends of a fine grid on which `Ξ ≥ 1/(m+1)`.** A consequence of RH. -/
theorem rh_xid_not_two (hRH : RiemannHypothesis) {T m N : Nat} {a h : Q} (hN : 1 ≤ N) (hh : Q.Lt 0 h)
    (hgrid : ∀ j, j ≤ N → Q.Le (Q.abs (a + mq j * h)) (mq T))
    (hs : Q.Le h (invSucc (xdω T (lagK (lagB T) m) + xddω T (lagK (lagB T) m))))
    (hpos : ∀ j, j ≤ N → R.Le (R.ofQ (invSucc m)) (RXi (R.ofQ (a + mq j * h))))
    (h0a : R.Eqv (RXd (R.ofQ a)) (R.ofQ 0)) (h0b : R.Eqv (RXd (R.ofQ (a + mq N * h))) (R.ofQ 0)) : False :=
  lag_no_two (RXi_der T) (RXd_der T) (fun _ _ e => RXi_respects e) (fun _ _ e => RXd_respects e)
    (lagK (lagB T) m) hN hh hgrid (lag_step_le hs).1 (lag_step_le hs).2 (lag_bounds T) (invSucc_nonneg 191)
    (fun x _ => rh_laguerre_t hRH (R.ofQ x)) hpos (invSucc_pos' _) (lag_params (lagB T) m) h0a h0b

/-- The Laguerre inequality for `−Ξ`, `−Ξ′`, `−Ξ″`. -/
theorem lag_neg {c u v w : R} (h : R.Le (c * (u * u)) (v * v + -(u * w))) :
    R.Le (c * (-u * -u)) (-v * -v + -(-u * -w)) :=
  R.le_of_eqv_of_le (RE.eqv [c, u] (e1 := .mul (.var 0) (.mul (.neg (.var 1)) (.neg (.var 1))))
      (e2 := .mul (.var 0) (.mul (.var 1) (.var 1))) fun v => by qrh2)
    (R.le_of_le_of_eqv h (RE.eqv [u, v, w] (e1 := .add (.mul (.var 1) (.var 1)) (.neg (.mul (.var 0) (.var 2))))
      (e2 := .add (.mul (.neg (.var 1)) (.neg (.var 1))) (.neg (.mul (.neg (.var 0)) (.neg (.var 2)))))
      fun v => by qrh2))

/-- **Under RH, the same where `Ξ ≤ −1/(m+1)`.** A consequence of RH. -/
theorem rh_xid_not_two_neg (hRH : RiemannHypothesis) {T m N : Nat} {a h : Q} (hN : 1 ≤ N) (hh : Q.Lt 0 h)
    (hgrid : ∀ j, j ≤ N → Q.Le (Q.abs (a + mq j * h)) (mq T))
    (hs : Q.Le h (invSucc (xdω T (lagK (lagB T) m) + xddω T (lagK (lagB T) m))))
    (hneg : ∀ j, j ≤ N → R.Le (R.ofQ (invSucc m)) (-RXi (R.ofQ (a + mq j * h))))
    (h0a : R.Eqv (RXd (R.ofQ a)) (R.ofQ 0)) (h0b : R.Eqv (RXd (R.ofQ (a + mq N * h))) (R.ofQ 0)) : False :=
  lag_no_two (F := fun t => -RXi t) (F1 := fun t => -RXd t) (F2 := fun t => -RXdd t)
    (RXi_der T).neg (RXd_der T).neg (fun _ _ e => R.neg_respects (RXi_respects e))
    (fun _ _ e => R.neg_respects (RXd_respects e))
    (lagK (lagB T) m) hN hh hgrid (lag_step_le hs).1 (lag_step_le hs).2
    (fun x hx => ⟨R.le_trans (R.le_of_eqv (R.abs_neg_eqv _)) (lag_bounds T x hx).1,
      R.le_trans (R.le_of_eqv (R.abs_neg_eqv _)) (lag_bounds T x hx).2⟩) (invSucc_nonneg 191)
    (fun x _ => lag_neg (rh_laguerre_t hRH (R.ofQ x))) hneg (invSucc_pos' _) (lag_params (lagB T) m)
    (R.eqv_trans (R.neg_respects h0a) (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by
      simp only [RE.ev]; decide))
    (R.eqv_trans (R.neg_respects h0b) (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by
      simp only [RE.ev]; decide))

end Cx

end TDLean.Constructive

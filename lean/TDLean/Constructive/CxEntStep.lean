/-
  TDLean.Constructive.CxEntStep -- **lower bounds of an entire function travel**: the Taylor
  representation, one step and a chain of steps, for any entire function given as data (`Cx.Ent`).

  This is `CxXiTaylor`, `CxXiStep` and the chain of `CxXiChain` with `ξ` replaced by a function `F` that
  carries its own moduli (`E : Cx.Ent F F'`). Nothing about `ζ` is used.

  * `Cx.Ent.rep`: the Taylor representation of `F` at `z₀` on `‖z − z₀‖ ≤ 1/4`, with coefficients
    `Cx.Ent.tc` bounded by `4·B` (`Cx.Ent.tc_bd`).
  * `Cx.Ent.step`: **one step**. If `|F(p)| ≥ 1/(K+1)` at a point `p` with `‖p − z₀‖ ≤ 1/4`, and `e` is
    an axis direction, the explicit point `Cx.Ent.sPt` on the ray from `z₀` in the direction `e` is within
    `1/8` of `z₀` and has `|F| ≥ 1/(sLev + 1)`, with `sLev` explicit.
  * `Cx.Ent.chain_inv`: **a chain of steps** along any sequence of centres `c₀, c₁, …` with
    `‖cⱼ − cⱼ₊₁‖ ≤ 1/8`: a lower bound for `|F|` within `1/4` of `c₀` gives, for every `j`, an explicit
    point within `1/4` of `cⱼ` with an explicit lower bound for `|F|`.

  The constants grow very fast and are never evaluated; they are data that the statements name.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEntire
import TDLean.Constructive.CxXiChain

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The constants of one step, for a bound `B` of the function -/

abbrev nD (B K : Nat) : Nat := 128 * B * (2 * K + 2)
abbrev nΘ (B K : Nat) : Nat := cP K (nD B K)
abbrev nHh (B K n X : Nat) : Nat := 8 * (4 * B) * 2 ^ n * n ^ (n + 1) * (nΘ B K + 1) + 8 * n + 8 + X
abbrev nH (B K n c0 X : Nat) : Nat := kprod (nHh B K n X) c0
abbrev nE (B K n c0 X : Nat) : Nat := 4 * 2 ^ n * (nΘ B K + 1) * (nH B K n c0 X + 1) ^ n
abbrev nR (B K n c0 X : Nat) : Nat := 128 * B * (nE B K n c0 X + 1)
abbrev nΛ (B K n c0 X : Nat) : Nat := 2 * 2 ^ n * (nΘ B K + 1) * (nH B K n c0 X + 1) ^ n
/-- The step `η = e/(Hh+1)`. -/
abbrev nη (B K n X : Nat) (e : Cx) : Cx := ofR (R.ofQ (invSucc (nHh B K n X))) * e

theorem nHh_ge_n (B K n : Nat) {c0 X : Nat} : 8 * n + 8 ≤ nH B K n c0 X := by
  have := kprod_ge (nHh B K n X) c0
  have h2 : 8 * n + 8 ≤ nHh B K n X :=
    Nat.le_trans (Nat.add_le_add_right (Nat.le_add_left (8 * n) _) 8) (Nat.le_add_right _ X)
  exact Nat.le_trans h2 this

theorem nHh_ge_T (B K n c0 X : Nat) :
    8 * (4 * B) * 2 ^ n * n ^ (n + 1) * (nΘ B K + 1) ≤ nH B K n c0 X + 1 :=
  Nat.le_succ_of_le (Nat.le_trans (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ (8 * n)) (Nat.le_add_right _ 8))
    (Nat.le_add_right _ X)) (kprod_ge (nHh B K n X) c0))

theorem nHh_ge_X (B K n X : Nat) : X ≤ nHh B K n X := Nat.le_add_left _ _

namespace Ent

variable {F F' : Cx → Cx} (E : Ent F F')

/-! ## The Taylor representation -/

theorem uc_ds {T0 : Nat} {z0 : Cx} (h0 : Ball T0 z0) :
    ∀ k z w, DS z0 0 z → DS z0 0 w → R.Le (norm (z + -w)) (R.ofQ (invSucc (E.ωu (T0 + 4) k))) →
      R.Le (norm (F z + -F w)) (R.ofQ (invSucc k)) := fun k z w hz hw h =>
  E.uc (T0 + 4) k z w (ball_of_near h0 (ds_le4 hz)) (ball_of_near h0 (ds_le4 hw)) h

theorem bd_ds {T0 : Nat} {z0 : Cx} (h0 : Ball T0 z0) :
    ∀ w, DS z0 0 w → R.Le (norm (F w)) (R.ofQ (mq (E.B (T0 + 4)))) := fun w hw =>
  E.bF (T0 + 4) w (ball_of_near h0 (ds_le4 hw))

/-- **The Taylor coefficients of `F` at `z₀`.** -/
abbrev tc (T0 : Nat) (z0 : Cx) (h0 : Ball T0 z0) : Nat → Cx := tcoef (E.uc_ds h0) (E.bd_ds h0)

theorem tc_bd (T0 : Nat) (z0 : Cx) (h0 : Ball T0 z0) (n : Nat) :
    R.Le (norm (E.tc T0 z0 h0 n)) (R.ofQ (mq (4 * E.B (T0 + 4)))) := by
  have h := tcoef_bound (F := F) (z0 := z0) (m := 0) (ωu := E.ωu (T0 + 4)) (BS := E.B (T0 + 4))
    (E.uc_ds h0) (E.bd_ds h0) n
  exact R.le_trans h (R.ofQ_le (tb_gen (E.B (T0 + 4)) n))

/-- **The Taylor representation of `F` at `z₀`** on `‖z − z₀‖ ≤ 1/4`. -/
theorem rep (T0 : Nat) (z0 : Cx) (h0 : Ball T0 z0) {z : Cx} (hz : R.Le (norm (z + -z0)) (R.ofQ (invSucc 3)))
    (N : Nat) :
    R.Le (norm (F z + -esum (fun n => pow (z + -z0) n * E.tc T0 z0 h0 n) N))
      (R.ofQ (cR 0 (E.B (T0 + 4)) N + cR 0 (E.B (T0 + 4)) N)) := by
  have h := taylor_rep (m := 0) (F := F) (F' := F') (ωu := E.ωu (T0 + 4))
    (BF := E.B (T0 + 4)) (BF' := E.B' (T0 + 4)) (BS := E.B (T0 + 4)) hz
    (fun n a h ha hah hh => E.der (T0 + 4) n a h (ball_of_near h0 (db_le4 ha))
      (ball_of_near h0 (db_le4 hah)) hh) (fun e => E.eF e)
    (fun e => E.eF' e) (fun w hw => E.bF (T0 + 4) w (ball_of_near h0 (db_le4 hw)))
    (fun w hw => E.bF' (T0 + 4) w (ball_of_near h0 (db_le4 hw))) (E.uc_ds h0) (E.bd_ds h0) N
  exact h

/-! ## One step -/

/-- The coefficient index. -/
def sN (T0 : Nat) (z0 : Cx) (h0 : Ball T0 z0) (K : Nat) : Nat :=
  cIdx (E.tc T0 z0 h0) K (nD (E.B (T0 + 4)) K)

/-- The multiple `k` found. -/
def sKx (T0 : Nat) (z0 : Cx) (h0 : Ball T0 z0) (K : Nat) (e : Cx) (c0 X : Nat) : Nat :=
  fdIdx (fun k => F (z0 + kN k * nη (E.B (T0 + 4)) K (E.sN T0 z0 h0 K) X e)) (E.sN T0 z0 h0 K)
    (nΛ (E.B (T0 + 4)) K (E.sN T0 z0 h0 K) c0 X)

/-- **The new point.** -/
def sPt (T0 : Nat) (z0 : Cx) (h0 : Ball T0 z0) (K : Nat) (e : Cx) (c0 X : Nat) : Cx :=
  z0 + kN (E.sKx T0 z0 h0 K e c0 X) * nη (E.B (T0 + 4)) K (E.sN T0 z0 h0 K) X e

/-- **Its level.** -/
def sLev (T0 : Nat) (z0 : Cx) (h0 : Ball T0 z0) (K : Nat) (c0 X : Nat) : Nat :=
  4 * nΛ (E.B (T0 + 4)) K (E.sN T0 z0 h0 K) c0 X + 3

/-- **One step**: `|F(p)| ≥ 1/(K+1)` at `‖p − z₀‖ ≤ 1/4`, `e` an axis direction with `|e| = 1/(c₀+1)`
⇒ the explicit point `sPt` is within `1/8` of `z₀` and `|F(sPt)| ≥ 1/(sLev + 1)`. -/
theorem step (T0 : Nat) (z0 : Cx) (h0 : Ball T0 z0) {K : Nat} {p : Cx}
    (hp : R.Le (norm (p + -z0)) (R.ofQ (invSucc 3))) (hK : R.Le (R.ofQ (invSucc K)) (norm (F p)))
    (e : Cx) (c0 X : Nat) (he : R.Eqv (norm e) (R.ofQ (invSucc c0)))
    (haxis : ∀ (z : Cx) (h : Q) (m : Nat), Q.Le 0 h →
      R.Le (norm z * R.ofQ (qpw (h * invSucc c0) m)) (norm (z * pow (ofR (R.ofQ h) * e) m))) :
    E.sKx T0 z0 h0 K e c0 X ≤ nD (E.B (T0 + 4)) K ∧
      R.Le (norm (E.sPt T0 z0 h0 K e c0 X + -z0)) (R.ofQ (invSucc 7)) ∧
      R.Le (R.ofQ (invSucc (E.sLev T0 z0 h0 K c0 X))) (norm (F (E.sPt T0 z0 h0 K e c0 X))) := by
  -- the coefficient
  have hu : R.Le (norm (p + -z0)) (R.ofQ 1) := R.le_trans hp (R.ofQ_le (invSucc_le_one _))
  have hrep0 : R.Le (norm (F p + -esum (fun n => pow (p + -z0) n * E.tc T0 z0 h0 n) (nD (E.B (T0 + 4)) K + 1)))
      (R.ofQ (invSucc (2 * K + 1))) :=
    R.le_trans (E.rep T0 z0 h0 hp (nD (E.B (T0 + 4)) K + 1)) (R.ofQ_le (Q.le_trans (cR_le _ _)
      (frac_leN (Nat.le_add_right (nD (E.B (T0 + 4)) K) 2))))
  obtain ⟨hn, han⟩ := coef_low hu hK hrep0
  -- name the constants
  have hsN : E.sN T0 z0 h0 K = cIdx (E.tc T0 z0 h0) K (nD (E.B (T0 + 4)) K) := rfl
  rw [← hsN] at hn han
  generalize hnn : E.sN T0 z0 h0 K = n at hn han
  generalize hBB : E.B (T0 + 4) = B at hn han
  have htc : ∀ m, R.Le (norm (E.tc T0 z0 h0 m)) (R.ofQ (mq (4 * B))) := fun m => hBB ▸ E.tc_bd T0 z0 h0 m
  have hrepB : ∀ {z : Cx}, R.Le (norm (z + -z0)) (R.ofQ (invSucc 3)) → ∀ N,
      R.Le (norm (F z + -esum (fun n => pow (z + -z0) n * E.tc T0 z0 h0 n) N)) (R.ofQ (cR 0 B N + cR 0 B N)) :=
    fun hz N => hBB ▸ E.rep T0 z0 h0 hz N
  have hHh : nHh B K n X ≤ nH B K n c0 X := kprod_ge _ _
  have hη : R.Le (norm (nη B K n X e)) (R.ofQ (invSucc (nH B K n c0 X))) := R.le_of_eqv (norm_sη he)
  have hηlo : R.Le (norm (E.tc T0 z0 h0 n) * R.ofQ (qpw (invSucc (nH B K n c0 X)) n))
      (norm (E.tc T0 z0 h0 n * pow (nη B K n X e) n)) :=
    R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (R.ofQ_eqv (qpw_respects
      (Q.eqv_symm (inv_mul_eqv (nHh B K n X) c0)) n)))) (haxis _ _ n (invSucc_nonneg _))
  -- the representation along the step
  have hrep : ∀ k, k ≤ n → R.Le (norm (F (z0 + kN k * nη B K n X e) +
      -esum (fun m => pow (kN k * nη B K n X e) m * E.tc T0 z0 h0 m) (n + 1 + nR B K n c0 X)))
      (R.ofQ (invSucc (nE B K n c0 X))) := fun k hk => by
    have hz : R.Le (norm ((z0 + kN k * nη B K n X e) + -z0)) (R.ofQ (invSucc 3)) :=
      R.le_of_eqv_of_le (norm_respects (sub_kη _ _)) (norm_kη_le hη (k_mul_le hk (nHh_ge_n B K n) (by decide)))
    have r := hrepB hz (n + 1 + nR B K n c0 X)
    refine R.le_trans (R.le_of_eqv (norm_respects (add_respects (eqv_refl _) (neg_respects
      (esum_respects' fun m _ => mul_respects (pow_respects (eqv_symm (sub_kη z0 _)) m) (eqv_refl _))))))
      (R.le_trans r (R.ofQ_le (Q.le_trans (cR_le _ _) (frac_leN ?_))))
    show 128 * B * (nE B K n c0 X + 1) ≤ n + 1 + nR B K n c0 X + 1
    exact Nat.le_succ_of_le (Nat.le_add_left _ _)
  -- the finite difference
  have hmain := fd_main (G := fun k => F (z0 + kN k * nη B K n X e)) (a := E.tc T0 z0 h0) (η := nη B K n X e)
    (n := n) (r := nR B K n c0 X) (A := 4 * B) (Θ := nΘ B K) (ηn := invSucc (nH B K n c0 X))
    (ε := invSucc (nE B K n c0 X)) (invSucc_nonneg _) htc han hη hηlo hrep
    (frac_leN (k_mul_le (Nat.le_refl n) (nHh_ge_n B K n) (by decide)))
    (hT_of (nHh_ge_T B K n c0 X))
    (hE_of (Nat.le_succ _))
  have hS : R.Le (R.ofQ (mq (2 ^ n)) * R.ofQ (invSucc (nΛ B K n c0 X)))
      (norm (fdn n (fun k => F (z0 + kN k * nη B K n X e)) 0)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (2 ^ n))) (.const (invSucc (nΛ B K n c0 X))))
      (e2 := .const (mq (2 ^ n) * invSucc (nΛ B K n c0 X))) fun _ => Q.eqv_refl _))
      (R.le_trans (R.ofQ_le (hΛ_of (Nat.le_succ _))) hmain)
  obtain ⟨hk, hval⟩ := fd_search hS
  -- the point
  have hkx : E.sKx T0 z0 h0 K e c0 X = fdIdx (fun k => F (z0 + kN k * nη B K n X e)) n (nΛ B K n c0 X) := by
    unfold sKx; rw [hnn, hBB]
  have hpt : E.sPt T0 z0 h0 K e c0 X = z0 + kN (fdIdx (fun k => F (z0 + kN k * nη B K n X e)) n (nΛ B K n c0 X)) *
      nη B K n X e := by unfold sPt sKx; rw [hnn, hBB]
  have hlev : E.sLev T0 z0 h0 K c0 X = 4 * nΛ B K n c0 X + 3 := by unfold sLev; rw [hnn, hBB]
  rw [hpt, hlev, hkx]
  exact ⟨Nat.le_trans hk hn, R.le_of_eqv_of_le (norm_respects (sub_kη _ _)) (norm_kη_le hη (k_mul_le hk (nHh_ge_n B K n) (by decide))),
    hval⟩

/-! ## A chain of steps -/

/-- **The chain**: points and levels along centres `c j` of `‖c j‖ ≤ T0 j`, from a point `q0` with level `K0`.
Each step looks to the left of the centre. -/
def chPt (c : Nat → Cx) (T0 : Nat → Nat) (hb : ∀ j, Ball (T0 j) (c j)) (q0 : Cx) (K0 : Nat) : Nat → Cx × Nat
  | 0 => (q0, K0)
  | j + 1 => (E.sPt (T0 j) (c j) (hb j) (chPt c T0 hb q0 K0 j).2 dirL 0 0,
      E.sLev (T0 j) (c j) (hb j) (chPt c T0 hb q0 K0 j).2 0 0)

/-- **The chain invariant**: within `1/4` of the `j`-th centre, `|F|` bounded below. -/
theorem chain_inv (c : Nat → Cx) (T0 : Nat → Nat) (hb : ∀ j, Ball (T0 j) (c j))
    (hs : ∀ j, R.Le (norm (c j + -c (j + 1))) (R.ofQ (invSucc 7))) {q0 : Cx} {K0 : Nat}
    (hq0 : R.Le (norm (q0 + -c 0)) (R.ofQ (invSucc 3))) (hK0 : R.Le (R.ofQ (invSucc K0)) (norm (F q0))) :
    ∀ j, R.Le (norm ((E.chPt c T0 hb q0 K0 j).1 + -c j)) (R.ofQ (invSucc 3)) ∧
      R.Le (R.ofQ (invSucc (E.chPt c T0 hb q0 K0 j).2)) (norm (F (E.chPt c T0 hb q0 K0 j).1))
  | 0 => ⟨hq0, hK0⟩
  | j + 1 => by
    obtain ⟨hp, hK⟩ := chain_inv c T0 hb hs hq0 hK0 j
    obtain ⟨_, hd, hv⟩ := E.step (T0 j) (c j) (hb j) hp hK dirL 0 0 norm_dirL axis_dirL
    exact ⟨R.le_trans (tri_le hd (hs j)) (R.ofQ_le (Q.le_of_eqv two_eighths)), hv⟩

end Ent

end Cx

end TDLean.Constructive


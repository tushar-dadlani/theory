/-
  TDLean.Constructive.CxLExpl16 -- **W1384: the bottom edge of the explicit formula is bounded** (move 21, explicit
  formula, step E5e).

  UNCONDITIONAL.
  * `Cx.edgeBot_bd` (generic): if along the bottom edge `|F| ≥ 1/(c+1)` and `(L/64)‖F′/F‖ ≤ M`, and `|h| ≤ H` on
    the rectangle, then **`‖∫_{bottom} h F′/F‖ ≤ 2·H·(64/L)·M·|x₂ − x₁|`** (`Cx.intI_bound`, with the kernel equal
    to `1/F` there, `Cx.kern0_inv`);
  * `Cx.goodBotE`/`Cx.goodBotO`: "the height `i` is good" (the conclusion of `Cx.lam_good_bot`) as a predicate, with
    `Cx.good_bot_ex`/`Cx.good_botO_ex` (`∃ i ≤ B` good);
  * **`Cx.expl_of_good`**, **`Cx.expl_of_goodO`**: for a good height `i`, on every admissible rectangle with bottom
    edge at `y₁(i)`: the explicit formula `2πi Σ h(ρ) = 2·(bottom + right)` **and** the bound of the bottom edge,
    for the same `i`.
  So the zero side equals twice the right edge up to an explicitly bounded error; the right edge is arithmetic
  pointwise (`Cx.wFh_arith`). Nothing about where the zeros are.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLExpl15
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem kap_inv_r (Lp : Nat) (N : R) :
    R.Eqv N (R.ofQ (kapQ Lp) * (R.ofQ (invSucc (16 * 3 + 15) * mq (Lp + 1)) * N)) :=
  RE.eqv [N] (e1 := .var 0) (e2 := .mul (.const (kapQ Lp)) (.mul (.const (invSucc (16 * 3 + 15) * mq (Lp + 1)))
    (.var 0))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv kapQ
      simp only [mul_num, mul_den, mq, ofInt, invSucc]; push_cast; iring

/-- **The bottom edge is bounded** by `2·H·(64/L)·M·|x₂ − x₁|` when `|F| ≥ 1/(c+1)` and `(L/64)‖F′/F‖ ≤ M` along
it and `|h| ≤ H` on the rectangle. -/
theorem edgeBot_bd {h h' F F' : Cx → Cx} (E : Ent h h') (G : Ent F F') {r : Rct} {M c : Nat} (hM : r.Bd M)
    {Lp : Nat} {Mq : Q} (hMq : Q.Le 0 Mq)
    (hlow : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (F (hp r.y1 r.x1 r.x2 t))))
    (hlog : ∀ t (a : Apart0 (F (hp r.y1 r.x1 r.x2 t))),
      R.Le (R.ofQ (invSucc (16 * 3 + 15) * mq (Lp + 1)) * norm (F' (hp r.y1 r.x1 r.x2 t) * inv _ a)) (R.ofQ Mq)) :
    R.Le (norm (edgeBot E G hM (2 * (2 * c + 1) + 1 + 1)))
      (R.ofQ (mq (E.B (M + M)) * (kapQ Lp * Mq) * Q.abs (r.x2 - r.x1) +
        mq (E.B (M + M)) * (kapQ Lp * Mq) * Q.abs (r.x2 - r.x1))) := by
  refine intI_bound _ _ _ (Q.mul_nonneg (ofInt_nonneg _) (Q.mul_nonneg (kap_nonneg Lp) hMq)) fun y _ => ?_
  have hk := kern0_inv (Nat.le_refl (2 * (2 * c + 1) + 1)) (hlow y)
  have hW : R.Le (norm (F' (hp r.y1 r.x1 r.x2 y) * kern 0 0 (2 * (2 * c + 1) + 1 + 1) (F (hp r.y1 r.x1 r.x2 y))))
      (R.ofQ (kapQ Lp * Mq)) :=
    R.le_of_eqv_of_le (norm_respects (mul_respects (eqv_refl _) hk)) (R.le_of_eqv_of_le (kap_inv_r Lp _)
      (R.le_of_le_of_eqv (R.mul_le_mul_ofQ (kap_nonneg Lp) (hlog y _)) (ofQ_mulE _ _)))
  have hH : R.Le (norm (h (hp r.y1 r.x1 r.x2 y))) (R.ofQ (mq (E.B (M + M)))) :=
    E.bF (M + M) _ (in_norm_le hM (hp_in r (Q.le_refl _) (Q.le_of_lt r.hy) y))
  exact R.le_trans (norm_mul_le_of hH) (R.le_of_le_of_eqv (R.mul_le_mul_ofQ (ofInt_nonneg _) hW) (ofQ_mulE _ _))

section Chi

variable (P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1)
  (h0 : v 0 = 0) (hz : chIsum (fun r => vN P v (r + 1)) P = 0)
  (hev : ∀ r, r < P → v (P - r) = v (r + 1))
  (hfib : ∀ m, m < P + 1 → ∀ t, t < P + 1 → fibZ v (fun r => (m * r) % (P + 1)) (P + 1) t = v m * v t)
  (hneg : ∀ m, m < P + 1 → v ((P * m) % (P + 1)) = v m)
  (hcm : LchCM (aN P v)) (h1 : Eqv (aN P v 0) (ofR (R.ofQ 1))) (hε : Eqv (epsT P v) (ofR (R.ofQ 1)))

/-- **The height `i` is good** (even `χ`): along every admissible bottom edge at `y₁(i)`, `|Λ| ≥ 1/A` and
`(L/64)‖Λ′/Λ‖ ≤ M`. -/
def goodBotE {j S : Nat} {a0 b0 : Q} (hw : LDr j (S + 1) (⟨R.ofQ a0, R.ofQ b0⟩ : Cx)) (Lp Sh i : Nat) : Prop :=
  ∀ x1 x2 : Q, Q.Le x1 x2 →
    Q.Le (kapQ Lp * a0 + -(kapQ Lp * x1)) q310 → Q.Le (kapQ Lp * x2 + -(kapQ Lp * a0)) q310 → ∀ t : R,
      R.Le (R.ofQ (invSucc (lamAg P v hb h0 hz hev hfib hneg hcm h1 hw (Lp + 1) Sh)))
        (norm (LamE P v hb (hp (b0 + mq (Lp + 1) * (invSucc (16 * 3 + 15) * (0 + mq i * invSucc Sh))) x1 x2 t))) ∧
      ∀ a : Apart0 (LamE P v hb (hp (b0 + mq (Lp + 1) * (invSucc (16 * 3 + 15) * (0 + mq i * invSucc Sh))) x1 x2 t)),
        R.Le (R.ofQ (invSucc (16 * 3 + 15) * mq (Lp + 1)) *
            norm (LamE' P v hb (hp (b0 + mq (Lp + 1) * (invSucc (16 * 3 + 15) * (0 + mq i * invSucc Sh))) x1 x2 t) *
              inv _ a))
          (lamMg P v hb h0 hz hev hfib hneg hcm h1 hw (Lp + 1) Sh)

include h0 hz hev hfib hneg hcm h1 in
theorem good_bot_ex {j S : Nat} {a0 b0 : Q} (hw : LDr j (S + 1) (⟨R.ofQ a0, R.ofQ b0⟩ : Cx)) (Lp Sh : Nat)
    (hSh : Q.Le (mq (lamB P v hb h0 hz hev hfib hneg hcm h1 hw (Lp + 1)) * invSucc Sh) q310) :
    ∃ i, i ≤ lamB P v hb h0 hz hev hfib hneg hcm h1 hw (Lp + 1) ∧
      goodBotE P v hb h0 hz hev hfib hneg hcm h1 hw Lp Sh i :=
  lam_good_bot P v hb h0 hz hev hfib hneg hcm h1 hw Lp Sh hSh

include hε in
/-- **The explicit formula with its bottom edge bounded** (even `χ`), for a good height `i`. -/
theorem expl_of_good {h h' : Cx → Cx} (E : Ent h h') (hh : ∀ z, Eqv (h (hf + -z)) (h z)) {j S : Nat} {a0 b0 : Q}
    {hw : LDr j (S + 1) (⟨R.ofQ a0, R.ofQ b0⟩ : Cx)} {Lp Sh i : Nat}
    (hG : goodBotE P v hb h0 hz hev hfib hneg hcm h1 hw Lp Sh i) (r : Rct)
    (hy1 : Q.Eqv (b0 + mq (Lp + 1) * (invSucc (16 * 3 + 15) * (0 + mq i * invSucc Sh))) r.y1)
    (hxs : Q.Eqv (invSucc 1 - r.x2) r.x1) (hxs' : Q.Eqv (invSucc 1 - r.x1) r.x2)
    (hys : Q.Eqv (0 - r.y2) r.y1) (hys' : Q.Eqv (0 - r.y1) r.y2) (hx2 : Q.Le (sigP j + invSucc (2 * j + 1)) r.x2)
    (hre1 : Q.Le (kapQ Lp * a0 + -(kapQ Lp * r.x1)) q310) (hre2 : Q.Le (kapQ Lp * r.x2 + -(kapQ Lp * a0)) q310)
    {M c : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) (hc1 : lamKu P j (cxM hf + (M + M)) ≤ c)
    (hc2 : lamAg P v hb h0 hz hev hfib hneg hcm h1 hw (Lp + 1) Sh ≤ c)
    {x0 y0 : Q} {K : Nat} (hin : ∀ z, r.In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (K + 1) * invSucc 3)))
    {A : Nat} (n : Nat) {MB : Nat} (hMB : (bigSq x0 y0 (4 * pw32 n K - 1)).Bd MB)
    (zs : Nat → ZPt r M) (h0s : ∀ k, k < n → Eqv (LamE P v hb (zs k).z) (ofR (R.ofQ 0)))
    (hap : ∀ k l, k < n → l < n → k ≠ l → R.Le (R.ofQ (invSucc A)) (norm ((zs k).z + -(zs l).z)))
    (hn : Eqv (windI ((lamEnt P v hb).holo hM) (2 * (2 * c + 1) + 1 + 1) hM) (c2pi * ofR (R.ofQ (mq n))))
    {Mq : Q} (hMq0 : Q.Le 0 Mq) (hMq : R.Le (lamMg P v hb h0 hz hev hfib hneg hcm h1 hw (Lp + 1) Sh) (R.ofQ Mq)) :
    Eqv (c2pi * sumW h zs n)
        ((edgeBot E (lamEnt P v hb) hM (2 * (2 * c + 1) + 1 + 1) +
            edgeRt E (lamEnt P v hb) hM (2 * (2 * c + 1) + 1 + 1)) +
         (edgeBot E (lamEnt P v hb) hM (2 * (2 * c + 1) + 1 + 1) +
            edgeRt E (lamEnt P v hb) hM (2 * (2 * c + 1) + 1 + 1))) ∧
      R.Le (norm (edgeBot E (lamEnt P v hb) hM (2 * (2 * c + 1) + 1 + 1)))
        (R.ofQ (mq (E.B (M + M)) * (kapQ Lp * Mq) * Q.abs (r.x2 - r.x1) +
          mq (E.B (M + M)) * (kapQ Lp * Mq) * Q.abs (r.x2 - r.x1))) := by
  have e : ∀ t, Eqv (hp r.y1 r.x1 r.x2 t)
      (hp (b0 + mq (Lp + 1) * (invSucc (16 * 3 + 15) * (0 + mq i * invSucc Sh))) r.x1 r.x2 t) :=
    fun t => ⟨R.eqv_refl _, R.ofQ_eqv (Q.eqv_symm hy1)⟩
  have hlowA : ∀ t, R.Le (R.ofQ (invSucc (lamAg P v hb h0 hz hev hfib hneg hcm h1 hw (Lp + 1) Sh)))
      (norm (LamE P v hb (hp r.y1 r.x1 r.x2 t))) := fun t =>
    R.le_of_le_of_eqv (hG r.x1 r.x2 (Q.le_of_lt r.hx) hre1 hre2 t).1
      (norm_respects ((lamEnt P v hb).eF (eqv_symm (e t))))
  have hbot : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (LamE P v hb (hp r.y1 r.x1 r.x2 t))) := fun t =>
    R.le_trans (R.ofQ_le (invSucc_anti hc2)) (hlowA t)
  refine ⟨expl_rect_lam P v hb hε E hh hxs hxs' hys hys' hM hM1 hin n hMB zs h0s hap
    (bdlow_lam_bot P v hb h0 hz hev hfib hneg hcm h1 hε hM hxs hxs' hys hx2 hc1 hbot) hn, ?_⟩
  refine edgeBot_bd E (lamEnt P v hb) hM hMq0 hbot fun t a => ?_
  have h2 := (hG r.x1 r.x2 (Q.le_of_lt r.hx) hre1 hre2 t).2 (a.congr ((lamEnt P v hb).eF (e t)))
  exact R.le_trans (R.le_of_eqv_of_le (R.mul_respects (R.eqv_refl _) (norm_respects (mul_respects
    ((lamEnt P v hb).eF' (e t)) (inv_respects ((lamEnt P v hb).eF (e t)) _ _)))) h2) hMq

end Chi

section ChiO

variable (P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1)
  (h0 : v 0 = 0) (hodd : ∀ r, r < P → v (P - r) = -v (r + 1))
  (hfib : ∀ m, m < P + 1 → ∀ t, t < P + 1 → fibZ v (fun r => (m * r) % (P + 1)) (P + 1) t = v m * v t)
  (hnegO : ∀ m, m < P + 1 → v ((P * m) % (P + 1)) = -v m)
  (hcm : LchCM (aN P v)) (h1 : Eqv (aN P v 0) (ofR (R.ofQ 1))) (hε : Eqv (epsO P v) (ofR (R.ofQ 1)))

/-- **The height `i` is good** (odd `χ`): along every admissible bottom edge at `y₁(i)`, `|Λ| ≥ 1/A` and
`(L/64)‖Λ′/Λ‖ ≤ M`. -/
def goodBotO {j S : Nat} {a0 b0 : Q} (hw : LDo j (S + 1) (⟨R.ofQ a0, R.ofQ b0⟩ : Cx)) (Lp Sh i : Nat) : Prop :=
  ∀ x1 x2 : Q, Q.Le x1 x2 →
    Q.Le (kapQ Lp * a0 + -(kapQ Lp * x1)) q310 → Q.Le (kapQ Lp * x2 + -(kapQ Lp * a0)) q310 → ∀ t : R,
      R.Le (R.ofQ (invSucc (lamAgO P v hb h0 hodd hfib hnegO hcm h1 hw (Lp + 1) Sh)))
        (norm (LamOE P v hb (hp (b0 + mq (Lp + 1) * (invSucc (16 * 3 + 15) * (0 + mq i * invSucc Sh))) x1 x2 t))) ∧
      ∀ a : Apart0 (LamOE P v hb (hp (b0 + mq (Lp + 1) * (invSucc (16 * 3 + 15) * (0 + mq i * invSucc Sh))) x1 x2 t)),
        R.Le (R.ofQ (invSucc (16 * 3 + 15) * mq (Lp + 1)) *
            norm (LamOE' P v hb (hp (b0 + mq (Lp + 1) * (invSucc (16 * 3 + 15) * (0 + mq i * invSucc Sh))) x1 x2 t) *
              inv _ a))
          (lamMgO P v hb h0 hodd hfib hnegO hcm h1 hw (Lp + 1) Sh)

include h0 hodd hfib hnegO hcm h1 in
theorem good_botO_ex {j S : Nat} {a0 b0 : Q} (hw : LDo j (S + 1) (⟨R.ofQ a0, R.ofQ b0⟩ : Cx)) (Lp Sh : Nat)
    (hSh : Q.Le (mq (lamOB P v hb h0 hodd hfib hnegO hcm h1 hw (Lp + 1)) * invSucc Sh) q310) :
    ∃ i, i ≤ lamOB P v hb h0 hodd hfib hnegO hcm h1 hw (Lp + 1) ∧
      goodBotO P v hb h0 hodd hfib hnegO hcm h1 hw Lp Sh i :=
  lamO_good_bot P v hb h0 hodd hfib hnegO hcm h1 hw Lp Sh hSh

include hε in
/-- **The explicit formula with its bottom edge bounded** (odd `χ`), for a good height `i`. -/
theorem expl_of_goodO {h h' : Cx → Cx} (E : Ent h h') (hh : ∀ z, Eqv (h (hf3 + -z)) (h z)) {j S : Nat} {a0 b0 : Q}
    {hw : LDo j (S + 1) (⟨R.ofQ a0, R.ofQ b0⟩ : Cx)} {Lp Sh i : Nat}
    (hG : goodBotO P v hb h0 hodd hfib hnegO hcm h1 hw Lp Sh i) (r : Rct)
    (hy1 : Q.Eqv (b0 + mq (Lp + 1) * (invSucc (16 * 3 + 15) * (0 + mq i * invSucc Sh))) r.y1)
    (hxs : Q.Eqv (mq 3 * invSucc 1 - r.x2) r.x1) (hxs' : Q.Eqv (mq 3 * invSucc 1 - r.x1) r.x2)
    (hys : Q.Eqv (0 - r.y2) r.y1) (hys' : Q.Eqv (0 - r.y1) r.y2) (hx2 : Q.Le (SigO j) r.x2)
    (hre1 : Q.Le (kapQ Lp * a0 + -(kapQ Lp * r.x1)) q310) (hre2 : Q.Le (kapQ Lp * r.x2 + -(kapQ Lp * a0)) q310)
    {M c : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) (hc1 : lamKu P j (cxM hf3 + (M + M)) ≤ c)
    (hc2 : lamAgO P v hb h0 hodd hfib hnegO hcm h1 hw (Lp + 1) Sh ≤ c)
    {x0 y0 : Q} {K : Nat} (hin : ∀ z, r.In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (K + 1) * invSucc 3)))
    {A : Nat} (n : Nat) {MB : Nat} (hMB : (bigSq x0 y0 (4 * pw32 n K - 1)).Bd MB)
    (zs : Nat → ZPt r M) (h0s : ∀ k, k < n → Eqv (LamOE P v hb (zs k).z) (ofR (R.ofQ 0)))
    (hap : ∀ k l, k < n → l < n → k ≠ l → R.Le (R.ofQ (invSucc A)) (norm ((zs k).z + -(zs l).z)))
    (hn : Eqv (windI ((lamOEnt P v hb).holo hM) (2 * (2 * c + 1) + 1 + 1) hM) (c2pi * ofR (R.ofQ (mq n))))
    {Mq : Q} (hMq0 : Q.Le 0 Mq) (hMq : R.Le (lamMgO P v hb h0 hodd hfib hnegO hcm h1 hw (Lp + 1) Sh) (R.ofQ Mq)) :
    Eqv (c2pi * sumW h zs n)
        ((edgeBot E (lamOEnt P v hb) hM (2 * (2 * c + 1) + 1 + 1) +
            edgeRt E (lamOEnt P v hb) hM (2 * (2 * c + 1) + 1 + 1)) +
         (edgeBot E (lamOEnt P v hb) hM (2 * (2 * c + 1) + 1 + 1) +
            edgeRt E (lamOEnt P v hb) hM (2 * (2 * c + 1) + 1 + 1))) ∧
      R.Le (norm (edgeBot E (lamOEnt P v hb) hM (2 * (2 * c + 1) + 1 + 1)))
        (R.ofQ (mq (E.B (M + M)) * (kapQ Lp * Mq) * Q.abs (r.x2 - r.x1) +
          mq (E.B (M + M)) * (kapQ Lp * Mq) * Q.abs (r.x2 - r.x1))) := by
  have e : ∀ t, Eqv (hp r.y1 r.x1 r.x2 t)
      (hp (b0 + mq (Lp + 1) * (invSucc (16 * 3 + 15) * (0 + mq i * invSucc Sh))) r.x1 r.x2 t) :=
    fun t => ⟨R.eqv_refl _, R.ofQ_eqv (Q.eqv_symm hy1)⟩
  have hlowA : ∀ t, R.Le (R.ofQ (invSucc (lamAgO P v hb h0 hodd hfib hnegO hcm h1 hw (Lp + 1) Sh)))
      (norm (LamOE P v hb (hp r.y1 r.x1 r.x2 t))) := fun t =>
    R.le_of_le_of_eqv (hG r.x1 r.x2 (Q.le_of_lt r.hx) hre1 hre2 t).1
      (norm_respects ((lamOEnt P v hb).eF (eqv_symm (e t))))
  have hbot : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (LamOE P v hb (hp r.y1 r.x1 r.x2 t))) := fun t =>
    R.le_trans (R.ofQ_le (invSucc_anti hc2)) (hlowA t)
  refine ⟨expl_rect_lamO P v hb hε E hh hxs hxs' hys hys' hM hM1 hin n hMB zs h0s hap
    (bdlow_lamO_bot P v hb h0 hodd hfib hnegO hcm h1 hε hM hxs hxs' hys hx2 hc1 hbot) hn, ?_⟩
  refine edgeBot_bd E (lamOEnt P v hb) hM hMq0 hbot fun t a => ?_
  have h2 := (hG r.x1 r.x2 (Q.le_of_lt r.hx) hre1 hre2 t).2 (a.congr ((lamOEnt P v hb).eF (e t)))
  exact R.le_trans (R.le_of_eqv_of_le (R.mul_respects (R.eqv_refl _) (norm_respects (mul_respects
    ((lamOEnt P v hb).eF' (e t)) (inv_respects ((lamOEnt P v hb).eF (e t)) _ _)))) h2) hMq

end ChiO

end Cx

end TDLean.Constructive

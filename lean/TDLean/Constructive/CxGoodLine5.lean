/-
  TDLean.Constructive.CxGoodLine5 -- **W1378: good lines for `Λ(s, χ)`** (move 21, explicit formula, step E6d-ii:
  good heights for the completed L-function of a real character).

  UNCONDITIONAL. `Cx.ent_logd_line` (W1377) for the entire data of `Λ(·, χ)` (`Cx.lamEnt`, `Cx.lamOEnt`, W1364),
  centred at a point `w₀` of the half-plane of absolute convergence, where `Λ(w₀)` is apart from `0` with an explicit
  rate (`Cx.lamE_apart`, `Cx.lamOE_apart`, W1369-W1370), and stretched by `L`:
  * `Cx.logd_unscale`: the rescaled bound `‖G′/G‖ ≤ M` is `(L/64)·‖Λ′/Λ(s)‖ ≤ M` at `s = w₀ + L·x/64`;
  * **`Cx.lam_good_line`** (even `χ`, `Re w₀ ≥ 1/2 + δ`) and **`Cx.lamO_good_line`** (odd `χ`, `Re w₀ ≥ 1 + δ`):
    `∃ i ≤ B` such that along the whole line `Im x = y₀ + i/(S+1)` of the window `‖x‖ ≤ 9/10`,
    **`|Λ(s)| ≥ 1/A`** and **`(L/64)·‖Λ′/Λ(s)‖ ≤ 2(32 + q) + q`**, with `B`, `A`, `q` explicit in the rate at
    `w₀`, the bound of `Λ` on `‖w‖ ≤ ‖w₀‖ + 2L + 1` and `S`.
  With `L` large, one window `|s − w₀| ≤ 9L/640` covers the whole horizontal edge of an explicit-formula contour at a
  single height. The budget `B` grows with the height (the rate at `w₀` carries the decay of `Γ`), so this is
  `O(T)` zeros per unit height rather than the classical `O(log T)`; the explicit formula only needs some good height
  in every unit interval, which this gives.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxGoodLine4
import TDLean.Constructive.CxLExpl10

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem ofR_mul_c (a b : R) : Eqv (ofR a * ofR b) (ofR (a * b)) :=
  ⟨RE.eqv [a, b] (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.const 0))))
      (e2 := .mul (.var 0) (.var 1)) fun v => by qrc,
   RE.eqv [a, b] (e1 := .add (.mul (.var 0) (.const 0)) (.mul (.const 0) (.var 1)))
      (e2 := .const 0) fun v => by qrc⟩

/-- The scale `L/64` as a complex constant. -/
theorem scale_c (L : Nat) : Eqv (ofR (R.ofQ (invSucc (16 * 3 + 15))) * ofR (R.ofQ (mq L)))
    (ofR (R.ofQ (invSucc (16 * 3 + 15) * mq L))) :=
  eqv_trans (ofR_mul_c _ _) ⟨ofQ_mulE _ _, R.eqv_refl _⟩

/-- **Unscaling**: the rescaled bound `‖G′/G‖ ≤ M` is `(L/64)·‖F′/F(s)‖ ≤ M`. -/
theorem logd_unscale {F F' : Cx → Cx} (z0 : Cx) (L : Nat) (x : Cx)
    (a : Apart0 (F (z0 + ofR (R.ofQ (mq L)) * (ofR (R.ofQ 0) + ofR (R.ofQ (invSucc (16 * 3 + 15))) * x)))) {M : R}
    (h : R.Le (norm (hGv' (fun u => ofR (R.ofQ (mq L)) * F' (z0 + ofR (R.ofQ (mq L)) * u)) (ofR (R.ofQ 0)) 3 x *
      inv (hGv (fun u => F (z0 + ofR (R.ofQ (mq L)) * u)) (ofR (R.ofQ 0)) 3 x) a)) M) :
    R.Le (R.ofQ (invSucc (16 * 3 + 15) * mq L) *
      norm (F' (z0 + ofR (R.ofQ (mq L)) * (ofR (R.ofQ 0) + ofR (R.ofQ (invSucc (16 * 3 + 15))) * x)) *
        inv (F (z0 + ofR (R.ofQ (mq L)) * (ofR (R.ofQ 0) + ofR (R.ofQ (invSucc (16 * 3 + 15))) * x))) a)) M := by
  have E : Eqv (ofR (R.ofQ (invSucc (16 * 3 + 15))) * (ofR (R.ofQ (mq L)) *
      F' (z0 + ofR (R.ofQ (mq L)) * (ofR (R.ofQ 0) + ofR (R.ofQ (invSucc (16 * 3 + 15))) * x))) *
      inv (F (z0 + ofR (R.ofQ (mq L)) * (ofR (R.ofQ 0) + ofR (R.ofQ (invSucc (16 * 3 + 15))) * x))) a)
      (ofR (R.ofQ (invSucc (16 * 3 + 15) * mq L)) *
        (F' (z0 + ofR (R.ofQ (mq L)) * (ofR (R.ofQ 0) + ofR (R.ofQ (invSucc (16 * 3 + 15))) * x)) *
          inv (F (z0 + ofR (R.ofQ (mq L)) * (ofR (R.ofQ 0) + ofR (R.ofQ (invSucc (16 * 3 + 15))) * x))) a)) := by
    refine eqv_trans (CE.eqv [ofR (R.ofQ (invSucc (16 * 3 + 15))), ofR (R.ofQ (mq L)),
        F' (z0 + ofR (R.ofQ (mq L)) * (ofR (R.ofQ 0) + ofR (R.ofQ (invSucc (16 * 3 + 15))) * x)),
        inv (F (z0 + ofR (R.ofQ (mq L)) * (ofR (R.ofQ 0) + ofR (R.ofQ (invSucc (16 * 3 + 15))) * x))) a]
      (e1 := .mul (.mul (.var 0) (.mul (.var 1) (.var 2))) (.var 3))
      (e2 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3))) (fun v => by cering) (fun v => by cering)) ?_
    exact mul_respects (scale_c L) (eqv_refl _)
  refine R.le_of_eqv_of_le ?_ h
  refine R.eqv_symm (R.eqv_trans (norm_respects E) (R.eqv_trans (norm_ofR_mulE _ _)
    (R.mul_respects (R.abs_of_nonneg (R.ofQ_le (Q.mul_nonneg (invSucc_nonneg _) (ofInt_nonneg _)))) (R.eqv_refl _))))

section Chi

variable (P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1)
  (h0 : v 0 = 0) (hz : chIsum (fun r => vN P v (r + 1)) P = 0)
  (hev : ∀ r, r < P → v (P - r) = v (r + 1))
  (hfib : ∀ m, m < P + 1 → ∀ t, t < P + 1 → fibZ v (fun r => (m * r) % (P + 1)) (P + 1) t = v m * v t)
  (hneg : ∀ m, m < P + 1 → v ((P * m) % (P + 1)) = v m)
  (hcm : LchCM (aN P v)) (h1 : Eqv (aN P v 0) (ofR (R.ofQ 1)))

/-- The zero budget of the good line for `Λ(·, χ)` (even `χ`). -/
abbrev lamB {j S : Nat} {w0 : Cx} (hw : LDr j (S + 1) w0) (L : Nat) : Nat :=
  hbB (lamE_apart P v hb h0 hz hev hfib hneg hcm h1 hw).k (((lamEnt P v hb).aff w0 hw.2 L).B (0 + 1) + 1)

include h0 hz hev hfib hneg hcm h1 in
set_option maxHeartbeats 2000000 in
/-- **A good line for `Λ(s, χ)`**, even real `χ`: `|Λ(s)| ≥ 1/A` and `(L/64)‖Λ′/Λ(s)‖ ≤ 2(32 + q) + q` along the
whole line, `s = w₀ + L·x/64`. -/
theorem lam_good_line {j S : Nat} {w0 : Cx} (hw : LDr j (S + 1) w0) (L Sh : Nat) (y0 : Q) :
    ∃ i, i ≤ lamB P v hb h0 hz hev hfib hneg hcm h1 hw L ∧ ∀ x : Cx, R.Eqv x.im (R.ofQ (y0 + mq i * invSucc Sh)) →
      R.Le (norm x) (R.ofQ q910 * R.ofQ 1) →
      R.Le (R.ofQ (mq 2) * normSq x) (R.ofQ q910 * R.ofQ q910 * R.ofQ cfc) →
      R.Le (R.ofQ (invSucc (hbA (4 * Sh + 3) (lamE_apart P v hb h0 hz hev hfib hneg hcm h1 hw).k
          (((lamEnt P v hb).aff w0 hw.2 L).B (0 + 1) + 1) 3 - 1)))
        (norm (LamE P v hb (w0 + ofR (R.ofQ (mq L)) * (ofR (R.ofQ 0) + ofR (R.ofQ (invSucc (16 * 3 + 15))) * x)))) ∧
      ∀ a : Apart0 (LamE P v hb (w0 + ofR (R.ofQ (mq L)) * (ofR (R.ofQ 0) + ofR (R.ofQ (invSucc (16 * 3 + 15))) * x))),
        R.Le (R.ofQ (invSucc (16 * 3 + 15) * mq L) *
            norm (LamE' P v hb (w0 + ofR (R.ofQ (mq L)) * (ofR (R.ofQ 0) + ofR (R.ofQ (invSucc (16 * 3 + 15))) * x)) *
              inv (LamE P v hb (w0 + ofR (R.ofQ (mq L)) * (ofR (R.ofQ 0) + ofR (R.ofQ (invSucc (16 * 3 + 15))) * x))) a))
          (R.ofQ (mq (eHL Sh (lamE_apart P v hb h0 hz hev hfib hneg hcm h1 hw).k
              (((lamEnt P v hb).aff w0 hw.2 L).B (0 + 1) + 1) 3)) +
            R.ofQ (mq (qHL Sh (lamE_apart P v hb h0 hz hev hfib hneg hcm h1 hw).k
              (((lamEnt P v hb).aff w0 hw.2 L).B (0 + 1) + 1) 3))) := by
  obtain ⟨i, hi, H⟩ := ent_logd_line (lamEnt P v hb) w0 hw.2 L
    (lamE_apart P v hb h0 hz hev hfib hneg hcm h1 hw).bound Sh y0
  exact ⟨i, hi, fun x hxi hxn hxs => ⟨(H x hxi hxn hxs).1, fun a => logd_unscale w0 L x a ((H x hxi hxn hxs).2 a)⟩⟩

end Chi

section ChiO

variable (P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1)
  (h0 : v 0 = 0) (hodd : ∀ r, r < P → v (P - r) = -v (r + 1))
  (hfib : ∀ m, m < P + 1 → ∀ t, t < P + 1 → fibZ v (fun r => (m * r) % (P + 1)) (P + 1) t = v m * v t)
  (hnegO : ∀ m, m < P + 1 → v ((P * m) % (P + 1)) = -v m)
  (hcm : LchCM (aN P v)) (h1 : Eqv (aN P v 0) (ofR (R.ofQ 1)))

/-- The zero budget of the good line for `Λ(·, χ)` (odd `χ`). -/
abbrev lamOB {j S : Nat} {w0 : Cx} (hw : LDo j (S + 1) w0) (L : Nat) : Nat :=
  hbB (lamOE_apart P v hb h0 hodd hfib hnegO hcm h1 hw).k (((lamOEnt P v hb).aff w0 hw.2 L).B (0 + 1) + 1)

include h0 hodd hfib hnegO hcm h1 in
set_option maxHeartbeats 2000000 in
/-- **A good line for `Λ(s, χ)`**, odd real `χ`. -/
theorem lamO_good_line {j S : Nat} {w0 : Cx} (hw : LDo j (S + 1) w0) (L Sh : Nat) (y0 : Q) :
    ∃ i, i ≤ lamOB P v hb h0 hodd hfib hnegO hcm h1 hw L ∧ ∀ x : Cx, R.Eqv x.im (R.ofQ (y0 + mq i * invSucc Sh)) →
      R.Le (norm x) (R.ofQ q910 * R.ofQ 1) →
      R.Le (R.ofQ (mq 2) * normSq x) (R.ofQ q910 * R.ofQ q910 * R.ofQ cfc) →
      R.Le (R.ofQ (invSucc (hbA (4 * Sh + 3) (lamOE_apart P v hb h0 hodd hfib hnegO hcm h1 hw).k
          (((lamOEnt P v hb).aff w0 hw.2 L).B (0 + 1) + 1) 3 - 1)))
        (norm (LamOE P v hb (w0 + ofR (R.ofQ (mq L)) * (ofR (R.ofQ 0) + ofR (R.ofQ (invSucc (16 * 3 + 15))) * x)))) ∧
      ∀ a : Apart0 (LamOE P v hb (w0 + ofR (R.ofQ (mq L)) * (ofR (R.ofQ 0) + ofR (R.ofQ (invSucc (16 * 3 + 15))) * x))),
        R.Le (R.ofQ (invSucc (16 * 3 + 15) * mq L) *
            norm (LamOE' P v hb (w0 + ofR (R.ofQ (mq L)) * (ofR (R.ofQ 0) + ofR (R.ofQ (invSucc (16 * 3 + 15))) * x)) *
              inv (LamOE P v hb (w0 + ofR (R.ofQ (mq L)) * (ofR (R.ofQ 0) + ofR (R.ofQ (invSucc (16 * 3 + 15))) * x))) a))
          (R.ofQ (mq (eHL Sh (lamOE_apart P v hb h0 hodd hfib hnegO hcm h1 hw).k
              (((lamOEnt P v hb).aff w0 hw.2 L).B (0 + 1) + 1) 3)) +
            R.ofQ (mq (qHL Sh (lamOE_apart P v hb h0 hodd hfib hnegO hcm h1 hw).k
              (((lamOEnt P v hb).aff w0 hw.2 L).B (0 + 1) + 1) 3))) := by
  obtain ⟨i, hi, H⟩ := ent_logd_line (lamOEnt P v hb) w0 hw.2 L
    (lamOE_apart P v hb h0 hodd hfib hnegO hcm h1 hw).bound Sh y0
  exact ⟨i, hi, fun x hxi hxn hxs => ⟨(H x hxi hxn hxs).1, fun a => logd_unscale w0 L x a ((H x hxi hxn hxs).2 a)⟩⟩

end ChiO

end Cx

end TDLean.Constructive

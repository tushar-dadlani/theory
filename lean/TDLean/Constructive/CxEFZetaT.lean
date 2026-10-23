/-
  TDLean.Constructive.CxEFZetaT -- **EF6c: the residue formula for `ζ` on the box at height `T`, with no lower-bound
  hypothesis**.

  `Cx.box_zeta` at the model centred at `9/8 + i(T+1)`, on the box `[1/(X+1), 9/8] × [y₁, y₂]` whose horizontal
  edges lie on lines where `|ζ| ≥ 1/(c+1)` for `1/2 ≤ Re s ≤ 17/10` (`Cx.HLine`, as `Cx.zC_line` gives at `T` and
  `T+2`): the neighbourhood of the box is the margin `Cx.Fat` of width `8/(16X+16) = 1/(2X+2)`, the clamp box of `η`
  is `Cx.boxT_edom`, and `|G| ≥ 1/(k+1)` on `∂r` is `Cx.GT_onBdT`. What remains are the rational conditions on the
  model precision `z`, the separation `1/(m₀+1)`, the reading precision `n` and the target `e` (**`Cx.box_zeta_T`**).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEFGT

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem mu_q (X : Nat) : Q.Le (mq 8 * rho (16 * X + 15)) (invSucc (2 * X + 1)) := by
  simp only [rho]; qfx

set_option maxHeartbeats 4000000 in
/-- **The residue formula for `ζ` on the box at height `T`**: zeros as readings of the model roots inside. -/
theorem box_zeta_T {r0 : Rct} {F F' : Cx → Cx} (H : HoloR r0 F F') {M : Nat} (hM1 : 1 ≤ M)
    {X T c : Nat} {y1 y2 : Q} (hy : Q.Lt y1 y2) (sub : ∀ z, (boxT X y1 y2 hy).In z → r0.In z)
    (hM : (boxT X y1 y2 hy).Bd M) (hX1 : 1 ≤ X) (hXL : 4 * zXT (T + 3) + 3 ≤ X) (hT : 2 ≤ T)
    (hL1 : HLine y1 c) (hL2 : HLine y2 c) (hZy : Q.Le (mq (2 * (Z0 + 1))) y1)
    (hy1 : Q.Le (mq T + -invSucc 3) y1) (hy2 : Q.Le y2 (mq (T + 2) + invSucc 3))
    (z : Nat) {m0 n mG : Nat} {e : Q}
    (hρω : Q.Le (invSucc m0) (invSucc (ωGT (2 * X + 1) (T + 8) (T + 1 + 6 + 1) 0)))
    (hρD : Q.Le (invSucc m0) (mq 8 * rho (16 * X + 15)))
    (hsepc : Q.Lt (mq (BDZ (2 * X + 1) (T + 8) (T + 1) + 1) * invSucc m0 + eM z (T + 1)) (invSucc (kgT X T c)))
    (hε : Q.Le (eM z (T + 1) + invSucc (2 * kgT X T c + 1)) (invSucc (kgT X T c)))
    (hmG : Q.Le (invSucc 0) (mq (mG * mG) * (invSucc (kgT X T c) * invSucc (kgT X T c) * invSucc 1)))
    (he0 : Q.Le 0 e) (he : 0 < (invSucc (kgT X T c) * e).num)
    (hcond : Q.Le (mq 4 * ((εZ z (T + 1) (16 * X + 15) +
        qZ (2 * X + 1) (T + 8) (T + 1) z (16 * X + 15) (kgT X T c) * eM z (T + 1)) *
        (εZ z (T + 1) (16 * X + 15) + qZ (2 * X + 1) (T + 8) (T + 1) z (16 * X + 15) (kgT X T c) * eM z (T + 1))))
      ((invSucc (kgT X T c) * e) * (invSucc (kgT X T c) * e)))
    (hn : 8 * m0 + 7 ≤ n) {ω : Nat → Nat}
    (hH : UCS (boxT X y1 y2 hy).In
      (fun s => F s * wF (GT mq2_nonneg (boxT_edom X T)) (GTD mq2_nonneg (boxT_edom X T)) mG s) ω) :
    R.Le (norm (rint (fun s => F s * wF (GT mq2_nonneg (boxT_edom X T)) (GTD mq2_nonneg (boxT_edom X T)) mG s)
        (boxT X y1 y2 hy) hH hM +
        -(c2pi * fSum F ((((pfactor (DM z (T + 1) + 3) (zpT z (T + 1)) (zpT_len3 z (T + 1)) (zpT_lead3 z (T + 1))).1.map
          (fun a => zcT (T + 1) + a)).map (rqa n)).filter (inB (boxT X y1 y2 hy) (4 * m0 + 3))))))
      (R.ofQ 4 * ((R.ofQ (mq H.B) * (R.ofQ e + R.ofQ (mq ((pfactor (DM z (T + 1) + 3) (zpT z (T + 1))
        (zpT_len3 z (T + 1)) (zpT_lead3 z (T + 1))).1.map (fun a => zcT (T + 1) + a)).length *
          (mq (kL (4 * m0 + 3 + 1) (M + (CZ z (T + 1) + 1))) * (invSucc n + invSucc n))))) *
            (R.ofQ (Q.abs ((boxT X y1 y2 hy).x2 - (boxT X y1 y2 hy).x1)) +
              R.ofQ (Q.abs ((boxT X y1 y2 hy).y2 - (boxT X y1 y2 hy).y1))))) :=
  box_zeta H hM1 (boxT X y1 y2 hy) sub hM z (T + 1) mq2_nonneg (boxT_edom X T)
    (D := Fat (boxT X y1 y2 hy) (mq 8 * rho (16 * X + 15))) (fun h ha => Fat_respects h ha)
    (fun s hs => fatT_zone hT (mu_q X) hy1 hy2 hs) (fun s hs => fatT_box (mu_q X) hy1 hy2 hs)
    (m := 16 * X + 15) (fun x hx v hv => fat_of_near hx hv) (kg := kgT X T c) (GT_onBdT hX1 hXL hL1 hL2 hZy hy1 hy2)
    hρω hρD hsepc hε hmG he0 he hcond hn hH

end Cx

end TDLean.Constructive

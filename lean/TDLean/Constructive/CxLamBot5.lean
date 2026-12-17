/-
  TDLean.Constructive.CxLamBot5 -- **W1405: the bottom edge of the explicit formula for `L(s, χ₅)`, bounded by a
  number** (move 21, explicit formula, step E7c-ii-9).

  UNCONDITIONAL. W1404 left the bottom edge `∫_{bottom} h Λ′/Λ` (`Im s = −16.75`) as an explicit integral. Here it
  is bounded by a rational for the Gaussian weight `h(w) = exp(8(w − ¼)²)`:
  * **`Cx.logd_bd`**, **`Cx.edgeBot_ld`** (generic, any entire `F` and weight `h` on any rectangle): the bottom
    edge is at most `2·H_b·(D·2(c₀+1))·|x₂ − x₁|` when `|h| ≤ H_b`, `|F′| ≤ D` and `|F| ≥ 1/(c₀+1)` along it,
    with `c₀` independent of the kernel index `c` of the contour integral (so the sharp boundary bound `c₀ = 4·10⁶`
    of W1403 is used while `c ≥ lamKu` stays abstract). This replaces the per-instance log-derivative arguments
    of W1383–W1384 by one lemma with the two bounds as plain hypotheses;
  * `Cx.lam5_dbd`: `|Λ′(w)| ≤ 6·10⁶⁰` for `‖w‖ ≤ 18`, from `Λ′(w) = I′(w) − ε I′(½ − w)`, `ε = 1`, and the
    bound of `I′` on balls (`Cx.IvC'_bd`, W1349), evaluated once by the kernel (`Cx.ivB_DL`). The bound is crude
    (no use of the polynomial models, which hold only on `−½ ≤ Re w ≤ 1` and so cannot give Cauchy discs at the
    corners); the Gaussian absorbs it;
  * `Cx.gau8_bot`: `|h| ≤ 2·2⁻⁵¹²` on the bottom edge, since `8·((3/4)² − (67/8)²) ≤ −512` (`Cx.gau_bot`, W1388);
  * **`Cx.lam5_bot`**: `‖∫_{bottom} h Λ′/Λ‖ ≤ botQ ≤ 10⁻⁸⁰` (`Cx.botQ_le`);
  * **`Cx.lam5_gauss`**: for every `k` and `N ≥ dμ(k)`,
    `‖2πi Σ_{i<8} h(ρᵢ) − 2·(∫ gRt − Σ_{d ≤ N} ∫ h·2χ₅(d+1)Λ(d+1)(d+1)^{−2w} i dt)‖ ≤ 2·(botQ + 2·C_k·(67/4))`,
    the sum over all eight zeros of `Λ(s, χ₅)` with `|Im s| ≤ 16.75` (W1403–W1404). No integral over the bottom
    edge is left: the zero side is the `Γ` integral minus the prime sum up to `10⁻⁸⁰` and the tail `C_k → 0`.
  The weight is narrow (`h(¼ + iy) = e^{−8y²}`, so `h(ρ₀) ≈ e^{−88}`), as the crude `Λ′` bound forces; the error
  `10⁻⁸⁰` is still far below every term of the zero side.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLamExpl5
import TDLean.Constructive.CxLExpl21
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false
-- `2 ^ 512` appears in the bound of the Gaussian.
set_option exponentiation.threshold 600

namespace Cx

/-! ## Generic: the bottom edge from a lower bound and a derivative bound -/

/-- `‖u′/u‖ ≤ D·2(c₀+1)` when `|u′| ≤ D` and `|u| ≥ 1/(c₀+1)`, for any witness of apartness. -/
theorem logd_bd {u u' : Cx} {c0 : Nat} {D : Q} (hD0 : Q.Le 0 D) (hl : R.Le (R.ofQ (invSucc c0)) (norm u))
    (hD : R.Le (norm u') (R.ofQ D)) (a : Apart0 u) :
    R.Le (norm (u' * inv u a)) (R.ofQ (D * mq (2 * (c0 + 1)))) := by
  have hi : R.Le (norm (inv u a)) (R.ofQ (mq (2 * (c0 + 1)))) :=
    R.le_of_eqv_of_le (norm_respects (inv_respects (eqv_refl u) a ⟨c0, hl⟩)) (norm_inv_le u ⟨c0, hl⟩)
  exact R.le_trans (norm_mul_le_of hD) (R.le_of_le_of_eqv (R.mul_le_mul_ofQ hD0 hi) (ofQ_mulE _ _))

theorem kap63_one (x : R) : R.Eqv (R.ofQ (invSucc (16 * 3 + 15) * mq (63 + 1)) * x) x :=
  R.eqv_trans (R.mul_respects (R.ofQ_eqv (show Q.Eqv (invSucc (16 * 3 + 15) * mq (63 + 1)) 1 by decide))
    (R.eqv_refl _)) (RE.eqv [x] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by
      simp only [RE.ev]; unfold Q.Eqv
      simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
      push_cast; iring)

/-- **The bottom edge from two pointwise bounds** (generic): `2·H_b·(D·2(c₀+1))·|x₂ − x₁|` when `|h| ≤ H_b`,
`|F′| ≤ D` and `|F| ≥ 1/(c₀+1)` along the bottom edge; the kernel index `c` only needs `|F| ≥ 1/(c+1)`. -/
theorem edgeBot_ld {h h' F F' : Cx → Cx} (E : Ent h h') (G : Ent F F') {r : Rct} {M c c0 : Nat} (hM : r.Bd M)
    {Hb D : Q} (hHb0 : Q.Le 0 Hb) (hD0 : Q.Le 0 D)
    (hHb : ∀ t, R.Le (norm (h (hp r.y1 r.x1 r.x2 t))) (R.ofQ Hb))
    (hlow : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (F (hp r.y1 r.x1 r.x2 t))))
    (hlow0 : ∀ t, R.Le (R.ofQ (invSucc c0)) (norm (F (hp r.y1 r.x1 r.x2 t))))
    (hD : ∀ t, R.Le (norm (F' (hp r.y1 r.x1 r.x2 t))) (R.ofQ D)) :
    R.Le (norm (edgeBot E G hM (2 * (2 * c + 1) + 1 + 1)))
      (R.ofQ (Hb * (kapQ 63 * (D * mq (2 * (c0 + 1)))) * Q.abs (r.x2 - r.x1) +
        Hb * (kapQ 63 * (D * mq (2 * (c0 + 1)))) * Q.abs (r.x2 - r.x1))) :=
  edgeBot_bdH E G hM (Lp := 63) (Q.mul_nonneg hD0 (ofInt_nonneg _)) hHb0 hHb hlow fun t a =>
    R.le_of_eqv_of_le (kap63_one _) (logd_bd hD0 (hlow0 t) (hD t) a)

/-! ## `|Λ′|` on the rectangle -/

/-- The bound of `Λ′(s, χ₅)` on `‖w‖ ≤ 18`. -/
abbrev DL : Nat := 6 * 10 ^ 60

/-- The kernel evaluates the `I′` bounds of W1349 once. -/
theorem ivB_DL : IvB' 4 18 + 1 * (IvB' 4 (1 + 18) * 1) ≤ DL := by decide +kernel

/-- **`|Λ′(w)| ≤ 6·10⁶⁰` for `‖w‖ ≤ 18`**, from `Λ′(w) = I′(w) − ε I′(½ − w)` with `ε = 1`. -/
theorem lam5_dbd {w : Cx} (hw : R.Le (norm w) (R.ofQ (mq 18))) :
    R.Le (norm (LamE' 4 chi5v chi5_bd w)) (R.ofQ (mq DL)) :=
  R.le_mq_up (bd_add (IvC'_bd (vN 4 chi5v) (vN_bd' 4 chi5v chi5_bd) 4 hw)
    (bd_mul (R.le_of_eqv_of_le (norm_respects eps_one_chi5') norm_one_le)
      (bd_mul (IvC'_bd (vN 4 chi5v) (vN_bd' 4 chi5v chi5_bd) 4 (norm_hfw hw)) norm_m11))) ivB_DL

theorem rL_bot_n (t : R) : R.Le (norm (hp rL.y1 rL.x1 rL.x2 t)) (R.ofQ (mq 18)) :=
  in_norm_le rL_bd (hp_in rL (Q.le_refl _) (Q.le_of_lt rL.hy) t)

/-! ## The Gaussian on the bottom edge -/

theorem hd8 : Q.Le (Q.abs (mq 8)) (mq 8) := by decide

/-- `2⁵¹² − 1`. -/
abbrev Mh5 : Nat := 2 ^ 512 - 1

/-- **`|exp(8(w − ¼)²)| ≤ 2·2⁻⁵¹²` on the bottom edge** `Im w = −67/8`, `−½ ≤ Re w ≤ 1`. -/
theorem gau8_bot (t : R) : R.Le (norm (gauF4 (mq 8) (hp rL.y1 rL.x1 rL.x2 t))) (R.ofQ (mq 2 * invSucc Mh5)) :=
  gau_bot (X := ⟨3, 4, by decide⟩) (t := 512) (by decide) (by decide) (by decide) (by decide)
    (Nat.le_of_eq (Nat.sub_add_cancel Nat.one_le_two_pow)) (by decide +kernel) t

/-- The bound of the bottom edge. -/
abbrev botQ : Q :=
  mq 2 * invSucc Mh5 * (kapQ 63 * (mq DL * mq (2 * (eLam + 1)))) * Q.abs (rL.x2 - rL.x1) +
    mq 2 * invSucc Mh5 * (kapQ 63 * (mq DL * mq (2 * (eLam + 1)))) * Q.abs (rL.x2 - rL.x1)

/-- **`botQ ≤ 10⁻⁸⁰`.** -/
theorem botQ_le : Q.Le botQ ⟨1, 10 ^ 80, by decide⟩ := by decide +kernel

/-! ## The explicit formula with a numerical bottom edge -/

section Const

variable {c : Nat} (hc1 : eLam ≤ c)

include hc1 in
/-- **The bottom edge is at most `10⁻⁸⁰`** for `h(w) = exp(8(w − ¼)²)`, at every admissible constant `c`. -/
theorem lam5_bot :
    R.Le (norm (edgeBot (gauE4 (mq 8) hd8) (lamEnt 4 chi5v chi5_bd) rL_bd (2 * (2 * c + 1) + 1 + 1))) (R.ofQ botQ) :=
  edgeBot_ld (gauE4 (mq 8) hd8) (lamEnt 4 chi5v chi5_bd) rL_bd (c0 := eLam) (by decide +kernel) (ofInt_nonneg _)
    gau8_bot (fun t => (lam_bdlowC hc1 t).1) (fun t => (lam_bdlow t).1) fun t => lam5_dbd (rL_bot_n t)

include hc1 in
/-- **The explicit formula for `L(s, χ₅)` with the bottom edge bounded**, at any admissible constant `c`. -/
theorem lam5_gaussC (hc2 : lamKu 4 1 (cxM hf + (9 + 9)) ≤ c)
    (k N : Nat) (hN : dμ (2 * (8 * 1 + 8)) (2 * 1 + 1) k ≤ N) :
    ∃ ω, ∃ ug : UCI (gRt 4 (gauF4 (mq 8)) rL_bd rL_x2_arith) 9 ω,
      R.Le (norm (c2pi * sumW (gauF4 (mq 8)) zsL5 8 +
          -((intI _ ug rL_bd.y1 rL_bd.y2 + -dsum (fun d => intI _ (tRtU (a := aN 4 chi5v) (gauE4 (mq 8) hd8) rL
                (fun w => w + w) rL_bd (cEv (aN 4 chi5v)) (fun d w => tE_lam (aN 4 chi5v) w d) d).2 rL_bd.y1 rL_bd.y2) N) +
            (intI _ ug rL_bd.y1 rL_bd.y2 + -dsum (fun d => intI _ (tRtU (a := aN 4 chi5v) (gauE4 (mq 8) hd8) rL
                (fun w => w + w) rL_bd (cEv (aN 4 chi5v)) (fun d w => tE_lam (aN 4 chi5v) w d) d).2 rL_bd.y1 rL_bd.y2) N))))
        ((R.ofQ botQ + (R.ofQ (rtC ((gauE4 (mq 8) hd8).B (9 + 9)) k) * R.ofQ (Q.abs (rL.y2 - rL.y1)) +
            R.ofQ (rtC ((gauE4 (mq 8) hd8).B (9 + 9)) k) * R.ofQ (Q.abs (rL.y2 - rL.y1)))) +
          (R.ofQ botQ + (R.ofQ (rtC ((gauE4 (mq 8) hd8).B (9 + 9)) k) * R.ofQ (Q.abs (rL.y2 - rL.y1)) +
            R.ofQ (rtC ((gauE4 (mq 8) hd8).B (9 + 9)) k) * R.ofQ (Q.abs (rL.y2 - rL.y1))))) := by
  obtain ⟨ω, ug, hr⟩ := rt_arith 4 chi5v chi5_bd chi5_h0 chi5_hz chi5_hev chi5_gauss chi5_even chi5_cm chi5_one
    (gauE4 (mq 8) hd8) rL_bd rL_x2_arith hc2 k N hN
  exact ⟨ω, ug, explc_bd (lam5_zero_side hc1 (gauE4 (mq 8) hd8) (fun z => gau_symE _ z)) (lam5_bot hc1) hr⟩

end Const

/-- **The explicit formula for `L(s, χ₅)` over all its zeros with `|Im s| ≤ 16.75`, no edge integral left.** With
`h(w) = exp(8(w − ¼)²)`, `w = s/2`: there is a boundary constant `c` such that for every `k` and `N ≥ dμ(k)`,
`‖2πi Σ_{i<8} h(ρᵢ) − 2·(∫ gRt − Σ_{d ≤ N} ∫ h·2χ₅(d+1)Λ(d+1)(d+1)^{−2w} i dt)‖ ≤ 2·(botQ + 2·C_k·(67/4))`,
`botQ ≤ 10⁻⁸⁰` (`botQ_le`), `C_k → 0`; `ρ₀ … ρ₇` (`zsL5`) are all the zeros in the rectangle (`zsL5_all`). -/
theorem lam5_gauss : ∃ c : Nat, eLam ≤ c ∧ ∀ (k N : Nat) (_ : dμ (2 * (8 * 1 + 8)) (2 * 1 + 1) k ≤ N),
    ∃ ω, ∃ ug : UCI (gRt 4 (gauF4 (mq 8)) rL_bd rL_x2_arith) 9 ω,
      R.Le (norm (c2pi * sumW (gauF4 (mq 8)) zsL5 8 +
          -((intI _ ug rL_bd.y1 rL_bd.y2 + -dsum (fun d => intI _ (tRtU (a := aN 4 chi5v) (gauE4 (mq 8) hd8) rL
                (fun w => w + w) rL_bd (cEv (aN 4 chi5v)) (fun d w => tE_lam (aN 4 chi5v) w d) d).2 rL_bd.y1 rL_bd.y2) N) +
            (intI _ ug rL_bd.y1 rL_bd.y2 + -dsum (fun d => intI _ (tRtU (a := aN 4 chi5v) (gauE4 (mq 8) hd8) rL
                (fun w => w + w) rL_bd (cEv (aN 4 chi5v)) (fun d w => tE_lam (aN 4 chi5v) w d) d).2 rL_bd.y1 rL_bd.y2) N))))
        ((R.ofQ botQ + (R.ofQ (rtC ((gauE4 (mq 8) hd8).B (9 + 9)) k) * R.ofQ (Q.abs (rL.y2 - rL.y1)) +
            R.ofQ (rtC ((gauE4 (mq 8) hd8).B (9 + 9)) k) * R.ofQ (Q.abs (rL.y2 - rL.y1)))) +
          (R.ofQ botQ + (R.ofQ (rtC ((gauE4 (mq 8) hd8).B (9 + 9)) k) * R.ofQ (Q.abs (rL.y2 - rL.y1)) +
            R.ofQ (rtC ((gauE4 (mq 8) hd8).B (9 + 9)) k) * R.ofQ (Q.abs (rL.y2 - rL.y1))))) :=
  ⟨eLam + lamKu 4 1 (cxM hf + (9 + 9)), Nat.le_add_right _ _, fun k N hN =>
    lam5_gaussC (Nat.le_add_right _ _) (Nat.le_add_left _ _) k N hN⟩

end Cx

end TDLean.Constructive

/-
  TDLean.Constructive.CxRolle515 -- **W775: the Rolle box conditions for `ξ` at height `51.5`, reduced by
  symmetry to one half-edge and one half-side; the count `N′ = 21` of `ξ′` under these two conditions.**

  The rectangle is `r₅₁₅ = [−1/2, 1] × [−103/4, 103/4]` (`w = s/2`), with `N = 20` zeros of `ξ` (W576). The Rolle
  box lemma (W774) needs `ξ′/ξ` to point outwards on the four sides. By the two symmetries `ξ(w̄) = conj ξ(w)` and
  `ξ(1/2 − w) = ξ(w)` this is reduced to two conditions:

  * `Cx.RQ515`: `Re ξ′/ξ(1 + iy) ≥ 1/64` for `0 ≤ y ≤ 103/4` (upper half of the right edge);
  * `Cx.TQ515`: `Im ξ′/ξ(x + 103i/4) ≥ 1/64` for `1/4 ≤ x ≤ 1` (right half of the top side).

  Results:

  * `Cx.ratio_conj`, `Cx.ratio_neg`: quotients under conjugation and under a sign change;
  * `Cx.qd_cj_re`, `Cx.qd_cj_im`, `Cx.qd_rf_re`, `Cx.qd_rf_nim`: the pointwise condition `Cx.QdPt` for `ξ`
    transported by `w ↦ w̄` and by `w ↦ 1/2 − w`;
  * `Cx.right_all`, `Cx.top_all`: the whole right edge and the whole top side from the two half conditions (the
    case split on a real coordinate is made under a double negation, the conclusion being `≤`);
  * **`Cx.bdqd_515`**: `RQ515 → TQ515 → BdQd r₅₁₅ ξ ξ′`;
  * `Cx.xid_low515`: `|ξ′| ≥ 1/(c+1)` on `∂r₅₁₅`; **`Cx.xid_count515`**: the winding number of `ξ′` is `2πi·21`;
  * `Cx.cdXid515`: count data `CData xidEnt r₅₁₅` with `N′ = 21`; `Cx.rolle_515`, `Cx.xid_deficit515`: the Rolle
    sample has at most `21` sign changes, and its deficit is `2`.

  **Everything after `bdqd_515` is conditional on `RQ515` and `TQ515`, which are not proved here.** In floating
  point (not a proof) the two quantities are `≥ 0.138` and `≥ 1.31`; a proof needs certified values of `ζ′/ζ` and
  of the digamma function off the Stirling region, which this development does not have yet. Nothing here is
  progress on RH.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRolleBox
import TDLean.Constructive.CxRolleCount51
import TDLean.Constructive.CxXiSym
import TDLean.Constructive.CxXiFirst
import TDLean.Constructive.CxHardyTB

namespace TDLean.Constructive

open Q
open TDLean.PureReal (Sg SV.V SV.cnt)

/-- A case split on two reals, under a double negation. -/
theorem R.le_total_nn (a y : R) (h : R.Le a y → False) (h' : R.Le y a → False) : False :=
  h (R.le_of_not_lt fun hlt => h' (R.le_of_lt hlt))

namespace Cx

/-! ## Quotients under the two symmetries -/

theorem neg_neg_cx (w : Cx) : Eqv w (-(-w)) := ⟨R.eqv_symm (R.neg_neg_eqv _), R.eqv_symm (R.neg_neg_eqv _)⟩

/-- `d′/f′ = conj (d/f)` when `f′ = conj f` and `d′ = conj d`. -/
theorem ratio_conj {f d f' d' : Cx} (hf : Eqv f' (conj f)) (hd : Eqv d' (conj d)) (a : Apart0 f) (a' : Apart0 f') :
    Eqv (d' * inv f' a') (conj (d * inv f a)) :=
  eqv_trans (mul_respects hd (eqv_trans (inv_respects hf a' (a'.congr hf)) (eqv_symm (cj_inv f a _))))
    (eqv_symm (cj_mul _ _))

/-- `d′/f′ = −(d/f)` when `f′ = f` and `d′ = −d`. -/
theorem ratio_neg {f d f' d' : Cx} (hf : Eqv f' f) (hd : Eqv d' (-d)) (a : Apart0 f) (a' : Apart0 f') :
    Eqv (d' * inv f' a') (-(d * inv f a)) :=
  eqv_trans (mul_respects hd (inv_respects hf a' a)) (neg_mul_alg _ _)

/-- Transport of the pointwise condition `QdPt` between two points. -/
theorem qd_tr {φ φ' : Cx → R} {F F' : Cx → Cx} {c0 a : Nat} {z z' : Cx} (hn : R.Eqv (norm (F z)) (norm (F z')))
    (he : ∀ (a1 : Apart0 (F z)) (a2 : Apart0 (F z')), R.Eqv (φ (F' z * inv (F z) a1)) (φ' (F' z' * inv (F z') a2)))
    (h : QdPt φ F F' c0 a z) : QdPt φ' F F' c0 a z' :=
  match h with
  | ⟨hf, hle⟩ => ⟨R.le_of_le_of_eqv hf hn, R.le_of_le_of_eqv hle (he _ _)⟩

/-- `QdPt` is stable under double negation once the lower bound of `|F|` is known. -/
theorem qd_stable {φ : Cx → R} {F F' : Cx → Cx} {c0 a : Nat} {z : Cx} (hf : R.Le (R.ofQ (invSucc c0)) (norm (F z)))
    (h : (QdPt φ F F' c0 a z → False) → False) : QdPt φ F F' c0 a z :=
  ⟨hf, R.le_of_not_lt fun hlt => h fun q => match q with | ⟨_, hle⟩ => R.not_lt_of_le hle hlt⟩

theorem xi_cj {z z' : Cx} (h : Eqv z' (conj z)) : Eqv (Xi z') (conj (Xi z)) :=
  eqv_trans (Xi_respects h) (eqv_symm (cj_Xi z))

theorem xid_cj {z z' : Cx} (h : Eqv z' (conj z)) : Eqv (Xid z') (conj (Xid z)) :=
  eqv_trans (Xid_respects h) (eqv_symm (cj_Xid z))

theorem xi_rf {z z' : Cx} (h : Eqv (hf + -z') z) : Eqv (Xi z') (Xi z) :=
  eqv_trans (eqv_symm (Xi_symm z')) (Xi_respects h)

theorem xid_rf {z z' : Cx} (h : Eqv (hf + -z') z) : Eqv (Xid z') (-(Xid z)) :=
  eqv_trans (neg_neg_cx _) (neg_respects (eqv_trans (eqv_symm (Xid_symm z')) (Xid_respects h)))

/-- `Re ξ′/ξ` is even under `w ↦ w̄`. -/
theorem qd_cj_re {c0 a : Nat} {z z' : Cx} (h : Eqv z' (conj z)) (q : QdPt (fun q => q.re) Xi Xid c0 a z) :
    QdPt (fun q => q.re) Xi Xid c0 a z' :=
  qd_tr (φ := fun q => q.re) (φ' := fun q => q.re) (z := z) (z' := z')
    (R.eqv_symm (R.eqv_trans (norm_respects (xi_cj h)) (norm_conj _)))
    (fun a1 a2 => R.eqv_symm (ratio_conj (xi_cj h) (xid_cj h) a1 a2).1) q

/-- `Im ξ′/ξ` is odd under `w ↦ w̄`. -/
theorem qd_cj_im {c0 a : Nat} {z z' : Cx} (h : Eqv z' (conj z)) (q : QdPt (fun q => q.im) Xi Xid c0 a z) :
    QdPt (fun q => -q.im) Xi Xid c0 a z' :=
  qd_tr (φ := fun q => q.im) (φ' := fun q => -q.im) (z := z) (z' := z')
    (R.eqv_symm (R.eqv_trans (norm_respects (xi_cj h)) (norm_conj _)))
    (fun a1 a2 => R.eqv_symm (R.eqv_trans (R.neg_respects (ratio_conj (xi_cj h) (xid_cj h) a1 a2).2)
      (R.neg_neg_eqv _))) q

/-- `Re ξ′/ξ` is odd under `w ↦ 1/2 − w`. -/
theorem qd_rf_re {c0 a : Nat} {z z' : Cx} (h : Eqv (hf + -z') z) (q : QdPt (fun q => q.re) Xi Xid c0 a z) :
    QdPt (fun q => -q.re) Xi Xid c0 a z' :=
  qd_tr (φ := fun q => q.re) (φ' := fun q => -q.re) (z := z) (z' := z') (R.eqv_symm (norm_respects (xi_rf h)))
    (fun a1 a2 => R.eqv_symm (R.eqv_trans (R.neg_respects (ratio_neg (xi_rf h) (xid_rf h) a1 a2).1)
      (R.neg_neg_eqv _))) q

/-- `Im ξ′/ξ` is odd under `w ↦ 1/2 − w`. -/
theorem qd_rf_nim {c0 a : Nat} {z z' : Cx} (h : Eqv (hf + -z') z) (q : QdPt (fun q => -q.im) Xi Xid c0 a z) :
    QdPt (fun q => q.im) Xi Xid c0 a z' :=
  qd_tr (φ := fun q => -q.im) (φ' := fun q => q.im) (z := z) (z' := z') (R.eqv_symm (norm_respects (xi_rf h)))
    (fun a1 a2 => R.eqv_symm (ratio_neg (xi_rf h) (xid_rf h) a1 a2).2) q

/-! ## The rectangle `r₅₁₅` -/

-- The lower-bound index of `|ξ|` on `∂r₅₁₅` (W576), and that of `|ξ′|` under the two conditions. Notations, so
-- that every occurrence is the same term: the kernel must never evaluate `GLA`.
local notation "c515x" => 2048 * (GLA (26 + 26) + 1)
local notation "cd515" => (2 * (2048 * (GLA (26 + 26) + 1)) + 2) * (63 + 1)

/-- **The right-edge condition**: `Re ξ′/ξ(1 + iy) ≥ 1/64` for `0 ≤ y ≤ 103/4`. -/
abbrev RQ515 : Prop :=
  ∀ y : R, R.Le (R.ofQ 0) y → R.Le y (R.ofQ r515.y2) → QdPt (fun q => q.re) Xi Xid c515x 63 ⟨R.ofQ r515.x2, y⟩

/-- **The top-side condition**: `Im ξ′/ξ(x + 103i/4) ≥ 1/64` for `1/4 ≤ x ≤ 1`. -/
abbrev TQ515 : Prop :=
  ∀ x : R, R.Le (R.ofQ (invSucc 3)) x → R.Le x (R.ofQ r515.x2) → QdPt (fun q => q.im) Xi Xid c515x 63 ⟨x, R.ofQ r515.y2⟩

theorem rlow515 {y : R} (h1 : R.Le (R.ofQ r515.y1) y) (h2 : R.Le y (R.ofQ r515.y2)) :
    R.Le (R.ofQ (invSucc c515x)) (norm (Xi ⟨R.ofQ r515.x2, y⟩)) :=
  R.le_of_le_of_eqv (right_low515 y) (norm_respects (Xi_respects ⟨R.eqv_refl _, R.clampQ_eqv h1 h2⟩))

/-- The whole right edge, from its upper half by conjugation. -/
theorem right_all (hR : RQ515) {y : R} (h1 : R.Le (R.ofQ r515.y1) y) (h2 : R.Le y (R.ofQ r515.y2)) :
    QdPt (fun q => q.re) Xi Xid c515x 63 ⟨R.ofQ r515.x2, y⟩ :=
  qd_stable (rlow515 h1 h2) fun hn => R.le_total_nn (R.ofQ 0) y (fun h0 => hn (hR y h0 h2)) fun h0 =>
    hn (qd_cj_re (z := ⟨R.ofQ r515.x2, -y⟩) ⟨R.eqv_refl _, R.eqv_symm (R.neg_neg_eqv y)⟩
      (hR (-y) (le_neg_ofQ (a := 0) (R.le_trans h0 (R.ofQ_le (by decide))))
        (neg_ofQ_le (a := r515.y2) (R.le_trans (R.ofQ_le (by decide)) h1))))

/-- The whole top side, from its right half by `w ↦ 1/2 − w̄`. -/
theorem top_all (hT : TQ515) {x : R} (h1 : R.Le (R.ofQ r515.x1) x) (h2 : R.Le x (R.ofQ r515.x2)) :
    QdPt (fun q => q.im) Xi Xid c515x 63 ⟨x, R.ofQ r515.y2⟩ :=
  qd_stable (top_low_all h1 h2) fun hn => R.le_total_nn (R.ofQ (invSucc 3)) x (fun h0 => hn (hT x h0 h2)) fun h0 =>
    hn (qd_rf_nim (z := conj ⟨R.ofQ (invSucc 1) + -x, R.ofQ r515.y2⟩)
      ⟨R.eqv_refl _, RE.eqv [R.ofQ r515.y2] (e1 := .add (.const 0) (.neg (.var 0))) (e2 := .neg (.var 0))
        fun v => by qringc⟩
      (qd_cj_im (eqv_refl _) (hT (R.ofQ (invSucc 1) + -x)
        (R.le_trans (q_sub_low (by decide)) (R.add_le_add (R.le_refl _) (R.neg_le_neg h0)))
        (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg h1))
          (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc 1)) (.neg (.const ⟨-1, 2, by decide⟩))) (e2 := .const 1)
            fun v => by simp only [RE.ev]; decide))))))

/-- **The Rolle box conditions for `ξ` on `r₅₁₅`**, from the two half conditions. -/
theorem bdqd_515 (hR : RQ515) (hT : TQ515) : BdQd r515 Xi Xid c515x 63 := fun t =>
  have top := top_all hT (R.clampQ_lo r515.x1 r515.x2 t) (R.clampQ_hi (by decide) t)
  ⟨qd_cj_im (bot_conj t) top, top,
   qd_rf_re (left_refl515 t) (right_all hR (y := -R.clampQ r515.y1 r515.y2 t)
     (le_neg_ofQ (a := r515.y1) (R.le_trans (R.clampQ_hi (by decide) t) (R.ofQ_le (by decide))))
     (neg_ofQ_le (a := r515.y2) (R.le_trans (R.ofQ_le (by decide)) (R.clampQ_lo r515.y1 r515.y2 t)))),
   right_all hR (R.clampQ_lo r515.y1 r515.y2 t) (R.clampQ_hi (by decide) t)⟩

/-! ## The count of `ξ′` under the two conditions -/

/-- `|ξ′| ≥ 1/(c+1)` on `∂r₅₁₅`, from the end `s = 1` of the homotopy. -/
theorem xid_low515 (hS : BdQd r515 Xi Xid c515x 63) : BdLowF r515 Xid cd515 := fun t =>
  have hL := qd_hom (r := r515) (px := invSucc 3) (py := 0) (E0 := 63) (by decide) (by decide) (by decide) (by decide)
    (c := cd515) (Nat.le_add_right _ 1) hS 1 (by decide) (Q.le_refl _) t
  ⟨R.le_trans hL.1 (R.le_of_eqv (norm_respects (rh1one _ _))),
   R.le_trans hL.2.1 (R.le_of_eqv (norm_respects (rh1one _ _))),
   R.le_trans hL.2.2.1 (R.le_of_eqv (norm_respects (rh1one _ _))),
   R.le_trans hL.2.2.2 (R.le_of_eqv (norm_respects (rh1one _ _)))⟩

/-- **`N′ = 21`**: the winding number of `ξ′` round `∂r₅₁₅` is `2πi·21`, under the box conditions. -/
theorem xid_count515 (hS : BdQd r515 Xi Xid c515x 63) :
    Eqv (xidCount r515_bd cd515) (c2pi * ofR (R.ofQ (mq 21))) :=
  rolle_box_count r515_bd (px := invSucc 3) (py := 0) (E0 := 63) (by decide) (by decide) (by decide) (by decide)
    (xiHolo r515_bd) (xidHolo r515_bd) (c := cd515) (Nat.le_add_right _ 1) (by decide) (by decide) (by decide) hS count_515

/-- **Count data for `ξ′` at height `51.5`** (`N′ = 21`), conditional on the two half conditions. -/
def cdXid515 (hR : RQ515) (hT : TQ515) : CData xidEnt r515 where
  M := 26
  hM := r515_bd
  hM1 := by decide
  x0 := invSucc 3
  y0 := 0
  K := 105
  hin := hin515
  B0 := 1
  hx0 := by decide
  hy0 := by decide
  hx1 := by decide
  hx2 := by decide
  c := cd515
  hlow := xid_low515 (bdqd_515 hR hT)
  N := 21
  hcount := xid_count515 (bdqd_515 hR hT)

/-- Under the two conditions the Rolle sample of `Ξ′` below `51.5` has at most `21` sign changes. -/
theorem rolle_515 (hR : RQ515) (hT : TQ515) : SV.V sample51.dsigns ≤ 21 :=
  sample51.rolle_count (cdXid515 hR hT)

/-- Under the two conditions the deficit of the Rolle sample is `2`: `D′ + 19 = 21`. -/
theorem xid_deficit515 (hR : RQ515) (hT : TQ515) : sample51.ddeficit (cdXid515 hR hT) + 19 = 21 :=
  xid_deficit51 (cdXid515 hR hT)

end Cx

end TDLean.Constructive

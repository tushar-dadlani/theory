/-
  TDLean.Constructive.CxLExpl14 -- **W1382: the good-line window on the bottom edge** (move 21, explicit formula,
  step E5c-iii).

  UNCONDITIONAL. The good lines of W1378 live in the stretched coordinate `s = w₀ + (L/64)·x`; here they are placed
  on the bottom edge `[x₁, x₂] + i y₁` of an explicit-formula rectangle. For `w₀ = a₀ + i b₀` with rational
  coordinates and `κ = 64/L`, a bottom-edge point `z` has `x = κ(z − w₀)` (`Cx.bwin_eqv`), with
  `Im x = η` at the height `y₁ = b₀ + (L/64)η` (`Cx.bwin_im`) and `Re x = κ(Re z − a₀)` (`Cx.bwin_re`); when
  `κ|x − a₀| ≤ 3/10` on `[x₁, x₂]` and `0 ≤ η ≤ 3/10`, `‖x‖ ≤ 6/10` (`Cx.bwin_norm`, the norm being `|Re| + |Im|`)
  and both window conditions of the good line hold (`Cx.bwin_ok`). Hence:
  * **`Cx.lam_good_bot`** (even `χ`) and **`Cx.lamO_good_bot`** (odd `χ`): if `B/(Sh+1) ≤ 3/10`, then
    `∃ i ≤ B` such that **along the whole edge `[x₁, x₂] + i y₁`, `y₁ = b₀ + (L/64)·i/(Sh+1)`, `|Λ| ≥ 1/A` and
    `(L/64)‖Λ′/Λ‖ ≤ M`** (`Cx.lamAg`, `Cx.lamMg`).
  With W1380-W1381 this discharges the boundary hypothesis of the explicit formula on the symmetric rectangle with
  that bottom edge.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLExpl13
import TDLean.Constructive.CxGoodLine5
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The inverse scale `64/L`, `L = Lp + 1`. -/
abbrev kapQ (Lp : Nat) : Q := mq 64 * invSucc Lp

/-- `3/10`. -/
def q310 : Q := ⟨3, 10, by decide⟩

theorem kap_one (Lp : Nat) : Q.Eqv (mq (Lp + 1) * (invSucc (16 * 3 + 15) * kapQ Lp)) 1 := by
  unfold Q.Eqv kapQ; simp only [mul_num, mul_den, mq, ofInt, invSucc, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; push_cast; iring

theorem kap_nonneg (Lp : Nat) : Q.Le 0 (kapQ Lp) := by
  unfold Q.Le kapQ; simp only [mul_num, mul_den, mq, ofInt, invSucc, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl]; push_cast; omega

/-- **The stretched coordinate inverts**: `w₀ + L·(0 + (1/64)·(κ(z − w₀))) = z`, `κ = 64/L`. -/
theorem bwin_eqv (w0 z : Cx) (Lp : Nat) :
    Eqv (w0 + ofR (R.ofQ (mq (Lp + 1))) * (ofR (R.ofQ 0) + ofR (R.ofQ (invSucc (16 * 3 + 15))) *
      (ofR (R.ofQ (kapQ Lp)) * (z + -w0)))) z := by
  have h1 := CE.eqv [w0, z, ofR (R.ofQ (mq (Lp + 1))), ofR (R.ofQ (invSucc (16 * 3 + 15))), ofR (R.ofQ (kapQ Lp))]
    (e1 := .add (.var 0) (.mul (.var 2) (.add (.const 0) (.mul (.var 3) (.mul (.var 4) (.add (.var 1) (.neg (.var 0))))))))
    (e2 := .add (.var 0) (.mul (.mul (.var 2) (.mul (.var 3) (.var 4))) (.add (.var 1) (.neg (.var 0)))))
    (fun v => by cering) (fun v => by cering)
  have h2 : Eqv (ofR (R.ofQ (mq (Lp + 1))) * (ofR (R.ofQ (invSucc (16 * 3 + 15))) * ofR (R.ofQ (kapQ Lp))))
      (ofR (R.ofQ 1)) :=
    eqv_trans (mul_respects (eqv_refl _) (ofR_mul_c _ _)) (eqv_trans (ofR_mul_c _ _)
      ⟨R.eqv_trans (R.mul_respects (R.eqv_refl _) (ofQ_mulE _ _)) (R.eqv_trans (ofQ_mulE _ _)
        (R.ofQ_eqv (kap_one Lp))), R.eqv_refl _⟩)
  have h3 := CE.eqv [w0, z] (e1 := .add (.var 0) (.mul (.const 1) (.add (.var 1) (.neg (.var 0)))))
    (e2 := .var 1) (fun v => by cering) (fun v => by cering)
  exact eqv_trans h1 (eqv_trans (add_respects (eqv_refl _) (mul_respects h2 (eqv_refl _))) h3)

/-- The imaginary part of the stretched coordinate of a bottom-edge point at height `b₀ + (L/64)η`. -/
theorem bwin_im (a0 b0 x1 x2 : Q) (Lp : Nat) (η : Q) (t : R) :
    R.Eqv (ofR (R.ofQ (kapQ Lp)) * (hp (b0 + mq (Lp + 1) * (invSucc (16 * 3 + 15) * η)) x1 x2 t +
      -(⟨R.ofQ a0, R.ofQ b0⟩ : Cx))).im (R.ofQ η) :=
  RE.eqv [R.clampQ x1 x2 t]
    (e1 := .add (.mul (.const (kapQ Lp)) (.add (.const (b0 + mq (Lp + 1) * (invSucc (16 * 3 + 15) * η)))
      (.neg (.const b0)))) (.mul (.const 0) (.add (.var 0) (.neg (.const a0)))))
    (e2 := .const η) fun v => by
      simp only [RE.ev]; unfold Q.Eqv kapQ
      simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den, mq, ofInt, invSucc,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring

/-- The real part of the stretched coordinate: `κ·ct − κ·a₀`. -/
theorem bwin_re (a0 b0 x1 x2 y1 : Q) (Lp : Nat) (t : R) :
    R.Eqv (ofR (R.ofQ (kapQ Lp)) * (hp y1 x1 x2 t + -(⟨R.ofQ a0, R.ofQ b0⟩ : Cx))).re
      (R.ofQ (kapQ Lp) * R.clampQ x1 x2 t + -R.ofQ (kapQ Lp * a0)) :=
  RE.eqv [R.clampQ x1 x2 t]
    (e1 := .add (.mul (.const (kapQ Lp)) (.add (.var 0) (.neg (.const a0))))
      (.neg (.mul (.const 0) (.add (.const y1) (.neg (.const b0))))))
    (e2 := .add (.mul (.const (kapQ Lp)) (.var 0)) (.neg (.const (kapQ Lp * a0)))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv
      simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring

theorem ofQ_addneg (a b : Q) : R.Eqv (R.ofQ a + -R.ofQ b) (R.ofQ (a + -b)) :=
  RE.eqv [] (e1 := .add (.const a) (.neg (.const b))) (e2 := .const (a + -b)) fun _ => Q.eqv_refl _

theorem negsub_r (A B : R) : R.Eqv (-(A + -B)) (B + -A) :=
  RE.eqv [A, B] (e1 := .neg (.add (.var 0) (.neg (.var 1)))) (e2 := .add (.var 1) (.neg (.var 0))) fun v => by qr2

theorem zaddQ (X : Q) : Q.Eqv X (0 + X) := by
  unfold Q.Eqv; simp only [add_num, add_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
  push_cast; iring

theorem neg0_le310 : R.Le (-R.ofQ 0) (R.ofQ q310) :=
  R.le_of_eqv_of_le (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun _ => by
    simp only [RE.ev]; unfold Q.Eqv; decide) (R.ofQ_le (by unfold q310 Q.Le; decide))

set_option maxHeartbeats 1000000 in
/-- **The stretched coordinate of a bottom-edge point is in `‖x‖ ≤ 6/10`.** -/
theorem bwin_norm {a0 b0 x1 x2 : Q} (Lp : Nat) {η : Q} (hx12 : Q.Le x1 x2)
    (hre1 : Q.Le (kapQ Lp * a0 + -(kapQ Lp * x1)) q310) (hre2 : Q.Le (kapQ Lp * x2 + -(kapQ Lp * a0)) q310)
    (hη0 : Q.Le 0 η) (hη1 : Q.Le η q310) (t : R) :
    R.Le (norm (ofR (R.ofQ (kapQ Lp)) * (hp (b0 + mq (Lp + 1) * (invSucc (16 * 3 + 15) * η)) x1 x2 t +
      -(⟨R.ofQ a0, R.ofQ b0⟩ : Cx)))) (R.ofQ (q310 + q310)) := by
  have hre : R.Le (R.abs (ofR (R.ofQ (kapQ Lp)) * (hp (b0 + mq (Lp + 1) * (invSucc (16 * 3 + 15) * η)) x1 x2 t +
      -(⟨R.ofQ a0, R.ofQ b0⟩ : Cx))).re) (R.ofQ q310) := by
    have e := bwin_re a0 b0 x1 x2 (b0 + mq (Lp + 1) * (invSucc (16 * 3 + 15) * η)) Lp t
    refine R.le_of_eqv_of_le (R.abs_respects e) (R.abs_le_of_both ?_ ?_)
    · exact R.le_trans (R.add_le_add (R.le_trans (R.mul_le_mul_ofQ (kap_nonneg Lp) (R.clampQ_hi hx12 t))
        (R.le_of_eqv (ofQ_mulE _ _))) (R.le_refl _)) (R.le_trans (R.le_of_eqv (ofQ_addneg _ _)) (R.ofQ_le hre2))
    · refine R.le_trans (R.le_of_eqv (negsub_r _ _)) ?_
      exact R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.le_trans (R.le_of_eqv (R.eqv_symm
        (ofQ_mulE _ _))) (R.mul_le_mul_ofQ (kap_nonneg Lp) (R.clampQ_lo _ _ t)))))
        (R.le_trans (R.le_of_eqv (ofQ_addneg _ _)) (R.ofQ_le hre1))
  have him : R.Le (R.abs (ofR (R.ofQ (kapQ Lp)) * (hp (b0 + mq (Lp + 1) * (invSucc (16 * 3 + 15) * η)) x1 x2 t +
      -(⟨R.ofQ a0, R.ofQ b0⟩ : Cx))).im) (R.ofQ q310) :=
    have e := bwin_im a0 b0 x1 x2 Lp η t
    R.le_of_eqv_of_le (R.abs_respects e)
      (R.abs_le_of_both (R.ofQ_le hη1) (R.le_trans (R.neg_le_neg (R.ofQ_le hη0)) neg0_le310))
  change R.Le (R.abs _ + R.abs _) _
  exact R.le_trans (R.add_le_add hre him) (R.le_of_eqv (R.eqv_symm (ofQ_add' _ _)))

/-- **The window conditions of the good line** from `‖x‖ ≤ 6/10`. -/
theorem bwin_ok {x : Cx} (h : R.Le (norm x) (R.ofQ (q310 + q310))) :
    R.Le (norm x) (R.ofQ q910 * R.ofQ 1) ∧
      R.Le (R.ofQ (mq 2) * normSq x) (R.ofQ q910 * R.ofQ q910 * R.ofQ cfc) :=
  ⟨R.le_trans h (R.le_of_le_of_eqv (R.ofQ_le (by unfold q310 q910 Q.Le; decide)) (R.eqv_symm (ofQ_mulE _ _))),
   R.le_trans (R.mul_le_mul_ofQ (by unfold Q.Le mq ofInt; decide) (normSq_le_of_norm h))
    (R.le_of_eqv_of_le (RE.eqv [] (e1 := .mul (.const (mq 2)) (.mul (.const (q310 + q310)) (.const (q310 + q310))))
      (e2 := .const (mq 2 * ((q310 + q310) * (q310 + q310)))) fun _ => Q.eqv_refl _)
      (R.le_of_le_of_eqv (R.ofQ_le (by unfold q310 q910 cfc Q.Le mq ofInt; decide))
        (RE.eqv [] (e1 := .const (q910 * q910 * cfc)) (e2 := .mul (.mul (.const q910) (.const q910)) (.const cfc))
          fun _ => Q.eqv_refl _)))⟩

theorem eta_nonneg (i Sh : Nat) : Q.Le 0 (0 + mq i * invSucc Sh) := by
  unfold Q.Le; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc,
    show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; omega

theorem eta_le {i B Sh : Nat} (hi : i ≤ B) (hSh : Q.Le (mq B * invSucc Sh) q310) :
    Q.Le (0 + mq i * invSucc Sh) q310 :=
  Q.le_trans (Q.le_of_eqv_of_le (zaddQ _) (Q.mul_le_mul (ofInt_nonneg _)
    (by unfold Q.Le mq ofInt; push_cast; omega) (invSucc_nonneg _) (Q.le_refl _))) hSh

section Chi

variable (P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1)
  (h0 : v 0 = 0) (hz : chIsum (fun r => vN P v (r + 1)) P = 0)
  (hev : ∀ r, r < P → v (P - r) = v (r + 1))
  (hfib : ∀ m, m < P + 1 → ∀ t, t < P + 1 → fibZ v (fun r => (m * r) % (P + 1)) (P + 1) t = v m * v t)
  (hneg : ∀ m, m < P + 1 → v ((P * m) % (P + 1)) = v m)
  (hcm : LchCM (aN P v)) (h1 : Eqv (aN P v 0) (ofR (R.ofQ 1)))

/-- The lower-bound index of the good line (even `χ`). -/
abbrev lamAg {j S : Nat} {w0 : Cx} (hw : LDr j (S + 1) w0) (L Sh : Nat) : Nat :=
  hbA (4 * Sh + 3) (lamE_apart P v hb h0 hz hev hfib hneg hcm h1 hw).k
    (((lamEnt P v hb).aff w0 hw.2 L).B (0 + 1) + 1) 3 - 1

/-- The bound for `(L/64)‖Λ′/Λ‖` on the good line (even `χ`). -/
abbrev lamMg {j S : Nat} {w0 : Cx} (hw : LDr j (S + 1) w0) (L Sh : Nat) : R :=
  R.ofQ (mq (eHL Sh (lamE_apart P v hb h0 hz hev hfib hneg hcm h1 hw).k
      (((lamEnt P v hb).aff w0 hw.2 L).B (0 + 1) + 1) 3)) +
    R.ofQ (mq (qHL Sh (lamE_apart P v hb h0 hz hev hfib hneg hcm h1 hw).k
      (((lamEnt P v hb).aff w0 hw.2 L).B (0 + 1) + 1) 3))

include h0 hz hev hfib hneg hcm h1 in
set_option maxHeartbeats 2000000 in
/-- **A good bottom edge for `Λ(s, χ)`**, even real `χ`: centred at `w₀ = a₀ + i b₀` with `Re w₀ ≥ σ_j`,
stretched by `L = Lp + 1` so that `(64/L)·|x − a₀| ≤ 3/10` on `[x₁, x₂]`, one of `B + 1` heights
`y₁ = b₀ + (L/64)·i/(Sh+1)` carries `|Λ| ≥ 1/A` and `(L/64)‖Λ′/Λ‖ ≤ M` along the whole edge `[x₁, x₂] + i y₁`. -/
theorem lam_good_bot {j S : Nat} {a0 b0 : Q} (hw : LDr j (S + 1) (⟨R.ofQ a0, R.ofQ b0⟩ : Cx)) (Lp Sh : Nat)
    (hSh : Q.Le (mq (lamB P v hb h0 hz hev hfib hneg hcm h1 hw (Lp + 1)) * invSucc Sh) q310) :
    ∃ i, i ≤ lamB P v hb h0 hz hev hfib hneg hcm h1 hw (Lp + 1) ∧ ∀ x1 x2 : Q, Q.Le x1 x2 →
      Q.Le (kapQ Lp * a0 + -(kapQ Lp * x1)) q310 → Q.Le (kapQ Lp * x2 + -(kapQ Lp * a0)) q310 → ∀ t : R,
      R.Le (R.ofQ (invSucc (lamAg P v hb h0 hz hev hfib hneg hcm h1 hw (Lp + 1) Sh)))
        (norm (LamE P v hb (hp (b0 + mq (Lp + 1) * (invSucc (16 * 3 + 15) * (0 + mq i * invSucc Sh))) x1 x2 t))) ∧
      ∀ a : Apart0 (LamE P v hb (hp (b0 + mq (Lp + 1) * (invSucc (16 * 3 + 15) * (0 + mq i * invSucc Sh))) x1 x2 t)),
        R.Le (R.ofQ (invSucc (16 * 3 + 15) * mq (Lp + 1)) *
            norm (LamE' P v hb (hp (b0 + mq (Lp + 1) * (invSucc (16 * 3 + 15) * (0 + mq i * invSucc Sh))) x1 x2 t) *
              inv _ a))
          (lamMg P v hb h0 hz hev hfib hneg hcm h1 hw (Lp + 1) Sh) := by
  obtain ⟨i, hi, H⟩ := lam_good_line P v hb h0 hz hev hfib hneg hcm h1 hw (Lp + 1) Sh 0
  refine ⟨i, hi, fun x1 x2 hx12 hre1 hre2 t => ?_⟩
  have hn := bwin_norm (a0 := a0) (b0 := b0) Lp hx12 hre1 hre2 (eta_nonneg i Sh) (eta_le hi hSh) t
  have hE := bwin_eqv (⟨R.ofQ a0, R.ofQ b0⟩ : Cx)
    (hp (b0 + mq (Lp + 1) * (invSucc (16 * 3 + 15) * (0 + mq i * invSucc Sh))) x1 x2 t) Lp
  obtain ⟨hlow, hlog⟩ := H _ (bwin_im a0 b0 x1 x2 Lp _ t) (bwin_ok hn).1 (bwin_ok hn).2
  refine ⟨R.le_of_le_of_eqv hlow (norm_respects ((lamEnt P v hb).eF hE)), fun a => ?_⟩
  have h2 := hlog (a.congr ((lamEnt P v hb).eF (eqv_symm hE)))
  exact R.le_of_eqv_of_le (R.mul_respects (R.eqv_refl _) (norm_respects (mul_respects
    ((lamEnt P v hb).eF' (eqv_symm hE)) (inv_respects ((lamEnt P v hb).eF (eqv_symm hE)) _ _)))) h2

end Chi

section ChiO

variable (P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1)
  (h0 : v 0 = 0) (hodd : ∀ r, r < P → v (P - r) = -v (r + 1))
  (hfib : ∀ m, m < P + 1 → ∀ t, t < P + 1 → fibZ v (fun r => (m * r) % (P + 1)) (P + 1) t = v m * v t)
  (hnegO : ∀ m, m < P + 1 → v ((P * m) % (P + 1)) = -v m)
  (hcm : LchCM (aN P v)) (h1 : Eqv (aN P v 0) (ofR (R.ofQ 1)))

/-- The lower-bound index of the good line (odd `χ`). -/
abbrev lamAgO {j S : Nat} {w0 : Cx} (hw : LDo j (S + 1) w0) (L Sh : Nat) : Nat :=
  hbA (4 * Sh + 3) (lamOE_apart P v hb h0 hodd hfib hnegO hcm h1 hw).k
    (((lamOEnt P v hb).aff w0 hw.2 L).B (0 + 1) + 1) 3 - 1

/-- The bound for `(L/64)‖Λ′/Λ‖` on the good line (odd `χ`). -/
abbrev lamMgO {j S : Nat} {w0 : Cx} (hw : LDo j (S + 1) w0) (L Sh : Nat) : R :=
  R.ofQ (mq (eHL Sh (lamOE_apart P v hb h0 hodd hfib hnegO hcm h1 hw).k
      (((lamOEnt P v hb).aff w0 hw.2 L).B (0 + 1) + 1) 3)) +
    R.ofQ (mq (qHL Sh (lamOE_apart P v hb h0 hodd hfib hnegO hcm h1 hw).k
      (((lamOEnt P v hb).aff w0 hw.2 L).B (0 + 1) + 1) 3))

include h0 hodd hfib hnegO hcm h1 in
set_option maxHeartbeats 2000000 in
/-- **A good bottom edge for `Λ(s, χ)`**, odd real `χ`: centred at `w₀ = a₀ + i b₀` with `Re w₀ ≥ σ_j`,
stretched by `L = Lp + 1` so that `(64/L)·|x − a₀| ≤ 3/10` on `[x₁, x₂]`, one of `B + 1` heights
`y₁ = b₀ + (L/64)·i/(Sh+1)` carries `|Λ| ≥ 1/A` and `(L/64)‖Λ′/Λ‖ ≤ M` along the whole edge `[x₁, x₂] + i y₁`. -/
theorem lamO_good_bot {j S : Nat} {a0 b0 : Q} (hw : LDo j (S + 1) (⟨R.ofQ a0, R.ofQ b0⟩ : Cx)) (Lp Sh : Nat)
    (hSh : Q.Le (mq (lamOB P v hb h0 hodd hfib hnegO hcm h1 hw (Lp + 1)) * invSucc Sh) q310) :
    ∃ i, i ≤ lamOB P v hb h0 hodd hfib hnegO hcm h1 hw (Lp + 1) ∧ ∀ x1 x2 : Q, Q.Le x1 x2 →
      Q.Le (kapQ Lp * a0 + -(kapQ Lp * x1)) q310 → Q.Le (kapQ Lp * x2 + -(kapQ Lp * a0)) q310 → ∀ t : R,
      R.Le (R.ofQ (invSucc (lamAgO P v hb h0 hodd hfib hnegO hcm h1 hw (Lp + 1) Sh)))
        (norm (LamOE P v hb (hp (b0 + mq (Lp + 1) * (invSucc (16 * 3 + 15) * (0 + mq i * invSucc Sh))) x1 x2 t))) ∧
      ∀ a : Apart0 (LamOE P v hb (hp (b0 + mq (Lp + 1) * (invSucc (16 * 3 + 15) * (0 + mq i * invSucc Sh))) x1 x2 t)),
        R.Le (R.ofQ (invSucc (16 * 3 + 15) * mq (Lp + 1)) *
            norm (LamOE' P v hb (hp (b0 + mq (Lp + 1) * (invSucc (16 * 3 + 15) * (0 + mq i * invSucc Sh))) x1 x2 t) *
              inv _ a))
          (lamMgO P v hb h0 hodd hfib hnegO hcm h1 hw (Lp + 1) Sh) := by
  obtain ⟨i, hi, H⟩ := lamO_good_line P v hb h0 hodd hfib hnegO hcm h1 hw (Lp + 1) Sh 0
  refine ⟨i, hi, fun x1 x2 hx12 hre1 hre2 t => ?_⟩
  have hn := bwin_norm (a0 := a0) (b0 := b0) Lp hx12 hre1 hre2 (eta_nonneg i Sh) (eta_le hi hSh) t
  have hE := bwin_eqv (⟨R.ofQ a0, R.ofQ b0⟩ : Cx)
    (hp (b0 + mq (Lp + 1) * (invSucc (16 * 3 + 15) * (0 + mq i * invSucc Sh))) x1 x2 t) Lp
  obtain ⟨hlow, hlog⟩ := H _ (bwin_im a0 b0 x1 x2 Lp _ t) (bwin_ok hn).1 (bwin_ok hn).2
  refine ⟨R.le_of_le_of_eqv hlow (norm_respects ((lamOEnt P v hb).eF hE)), fun a => ?_⟩
  have h2 := hlog (a.congr ((lamOEnt P v hb).eF (eqv_symm hE)))
  exact R.le_of_eqv_of_le (R.mul_respects (R.eqv_refl _) (norm_respects (mul_respects
    ((lamOEnt P v hb).eF' (eqv_symm hE)) (inv_respects ((lamOEnt P v hb).eF (eqv_symm hE)) _ _)))) h2

end ChiO

end Cx

end TDLean.Constructive

/-
  TDLean.Constructive.CxZetaTile4 -- **one Taylor expansion of `(s − 1) ζ(s)` for many rectangles** (W760).

  The tile certificate of W757 (`Cx.zgBox3`) carries its own expansion: `N₀ + 2` kernel calls per tile, and near a
  zero of `ζ` the tiles are small, so the expansions are many. The loss is not in the Taylor polynomial but in three
  terms of the error that grow with the tile:
  * the tail bound used `‖S_k(s)‖ ≤ ‖S_k(c)‖ + (variation)`, the variation bounded term by term
    (`Cx.emSD`), which loses the cancellation in `S_k`. Here `S_k` is an explicit **polynomial in `s` with rational
    coefficients** (`Cx.emSP`, `Cx.emS_poly`; the kernel reads a table, `Cx.emSTab`, checked once), bounded by
    `Σ |e_j| Bʲ` at `‖s‖ ≤ B` (`Cx.norm_emS_le4`): no dependence on the centre or on the size;
  * the modulus `(N₀+2)^{−Re s}` was bounded by `e^{x_m}` times its value at the centre, `x_m` the full radius;
    here by `e^{(c₁ − σ₁)⁺ log(N₀+2)}` (`Cx.ztE4`), the left edge of the rectangle only;
  * the term `(s − 1)(s/12)(N₀+2)^{−s−1}` was an uncorrelated product of boxes (`Cx.ztT3`); here it is
    **folded into the Taylor polynomial** by multiplying coefficients by `c + δ` and `c − 1 + δ`
    (`Cx.t2cf`, `Cx.t3cf`, `Cx.g4cf`).
  With these the error of the enclosure `Cx.zgBox4` does not depend on the rectangle beyond `‖δ‖ ≤ x_m/log`, so
  **one expansion serves every rectangle inside its disc**: a zero of `ζ` costs a few more one-call leaves and not
  a few more expansions. The statement is that of W757 for any rectangle (`Cx.ztile_G4`, `Cx.ztile_G_low4`); the
  per-term kernel calls (`Cx.ZTTerms`) are unchanged.

  The coefficient boxes of the Taylor polynomial are **data of the expansion** (`Cx.gsK`: row `N₀ + 1` of the
  prefix table, which the prefix steps do not read), compared once with the computed ones (`Cx.gsChk`, one kernel
  call per expansion): a leaf then runs Horner's rule on literals and never recomputes a coefficient.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaTile

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false

namespace Cx

/-! ## Ring identities -/

theorem t4_c0 (a u : Cx) :
    Eqv (a + u * ofR (R.ofQ 0)) (a) :=
  ⟨RE.eqv [(a).re, (a).im, (u).re, (u).im]
      (e1 := (.add (.var 0) (.add (.mul (.var 2) (.const 0)) (.neg (.mul (.var 3) (.const 0))))))
      (e2 := (.var 0))
      fun v => by qringc,
    RE.eqv [(a).re, (a).im, (u).re, (u).im]
      (e1 := (.add (.var 1) (.add (.mul (.var 2) (.const 0)) (.mul (.var 3) (.const 0)))))
      (e2 := (.var 1))
      fun v => by qringc⟩

theorem t4_x1 (u : Cx) :
    Eqv (ofR (R.ofQ 0) + u * (ofR (R.ofQ 1) + u * ofR (R.ofQ 0))) (u) :=
  ⟨RE.eqv [(u).re, (u).im]
      (e1 := (.add (.const 0) (.add (.mul (.var 0) (.add (.const 1) (.add (.mul (.var 0) (.const 0)) (.neg (.mul (.var 1) (.const 0)))))) (.neg (.mul (.var 1) (.add (.const 0) (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 0)))))))))
      (e2 := (.var 0))
      fun v => by qringc,
    RE.eqv [(u).re, (u).im]
      (e1 := (.add (.const 0) (.add (.mul (.var 0) (.add (.const 0) (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 0))))) (.mul (.var 1) (.add (.const 1) (.add (.mul (.var 0) (.const 0)) (.neg (.mul (.var 1) (.const 0)))))))))
      (e2 := (.var 1))
      fun v => by qringc⟩

theorem t4_T3a (m s P a b : Cx) :
    Eqv (m * ((s * a) * (P * b))) (a * (b * (m * (s * P)))) :=
  ⟨RE.eqv [(m).re, (m).im, (s).re, (s).im, (a).re, (a).im, (P).re, (P).im, (b).re, (b).im]
      (e1 := (.add (.mul (.var 0) (.add (.mul (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))) (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9))))) (.neg (.mul (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))) (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8))))))) (.neg (.mul (.var 1) (.add (.mul (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))) (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8)))) (.mul (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))) (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9))))))))))
      (e2 := (.add (.mul (.var 4) (.add (.mul (.var 8) (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6))))))) (.neg (.mul (.var 9) (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7)))))))))) (.neg (.mul (.var 5) (.add (.mul (.var 8) (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7))))))) (.mul (.var 9) (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6))))))))))))
      fun v => by qringc,
    RE.eqv [(m).re, (m).im, (s).re, (s).im, (a).re, (a).im, (P).re, (P).im, (b).re, (b).im]
      (e1 := (.add (.mul (.var 0) (.add (.mul (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))) (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8)))) (.mul (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))) (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9))))))) (.mul (.var 1) (.add (.mul (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))) (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9))))) (.neg (.mul (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))) (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8)))))))))
      (e2 := (.add (.mul (.var 4) (.add (.mul (.var 8) (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7))))))) (.mul (.var 9) (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6))))))))) (.mul (.var 5) (.add (.mul (.var 8) (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6))))))) (.neg (.mul (.var 9) (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7))))))))))))
      fun v => by qringc⟩

theorem t4_T3b (m s P Pp : Cx) :
    Eqv (m * (s * P)) (m * (s * Pp) + m * (s * (P + -Pp))) :=
  ⟨RE.eqv [(m).re, (m).im, (s).re, (s).im, (P).re, (P).im, (Pp).re, (Pp).im]
      (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))))
      (e2 := (.add (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6)))))) (.add (.mul (.var 0) (.add (.mul (.var 2) (.add (.var 4) (.neg (.var 6)))) (.neg (.mul (.var 3) (.add (.var 5) (.neg (.var 7))))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.add (.var 5) (.neg (.var 7)))) (.mul (.var 3) (.add (.var 4) (.neg (.var 6))))))))))
      fun v => by qringc,
    RE.eqv [(m).re, (m).im, (s).re, (s).im, (P).re, (P).im, (Pp).re, (Pp).im]
      (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))))
      (e2 := (.add (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7)))))) (.add (.mul (.var 0) (.add (.mul (.var 2) (.add (.var 5) (.neg (.var 7)))) (.mul (.var 3) (.add (.var 4) (.neg (.var 6)))))) (.mul (.var 1) (.add (.mul (.var 2) (.add (.var 4) (.neg (.var 6)))) (.neg (.mul (.var 3) (.add (.var 5) (.neg (.var 7))))))))))
      fun v => by qringc⟩

theorem t4_T3c (a b X t3 t2 mR : Cx) :
    Eqv (a * (b * (((X + t3) + t2) + mR))) (a * (b * X) + a * (b * ((t3 + t2) + mR))) :=
  ⟨RE.eqv [(a).re, (a).im, (b).re, (b).im, (X).re, (X).im, (t3).re, (t3).im, (t2).re, (t2).im, (mR).re, (mR).im]
      (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.add (.add (.add (.var 4) (.var 6)) (.var 8)) (.var 10))) (.neg (.mul (.var 3) (.add (.add (.add (.var 5) (.var 7)) (.var 9)) (.var 11)))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.add (.add (.add (.var 5) (.var 7)) (.var 9)) (.var 11))) (.mul (.var 3) (.add (.add (.add (.var 4) (.var 6)) (.var 8)) (.var 10))))))))
      (e2 := (.add (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))) (.add (.mul (.var 0) (.add (.mul (.var 2) (.add (.add (.var 6) (.var 8)) (.var 10))) (.neg (.mul (.var 3) (.add (.add (.var 7) (.var 9)) (.var 11)))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.add (.add (.var 7) (.var 9)) (.var 11))) (.mul (.var 3) (.add (.add (.var 6) (.var 8)) (.var 10)))))))))
      fun v => by qringc,
    RE.eqv [(a).re, (a).im, (b).re, (b).im, (X).re, (X).im, (t3).re, (t3).im, (t2).re, (t2).im, (mR).re, (mR).im]
      (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.add (.add (.add (.var 5) (.var 7)) (.var 9)) (.var 11))) (.mul (.var 3) (.add (.add (.add (.var 4) (.var 6)) (.var 8)) (.var 10))))) (.mul (.var 1) (.add (.mul (.var 2) (.add (.add (.add (.var 4) (.var 6)) (.var 8)) (.var 10))) (.neg (.mul (.var 3) (.add (.add (.add (.var 5) (.var 7)) (.var 9)) (.var 11))))))))
      (e2 := (.add (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))) (.add (.mul (.var 0) (.add (.mul (.var 2) (.add (.add (.var 7) (.var 9)) (.var 11))) (.mul (.var 3) (.add (.add (.var 6) (.var 8)) (.var 10))))) (.mul (.var 1) (.add (.mul (.var 2) (.add (.add (.var 6) (.var 8)) (.var 10))) (.neg (.mul (.var 3) (.add (.add (.var 7) (.var 9)) (.var 11)))))))))
      fun v => by qringc⟩

theorem t4_G5 (Sg top Er S3 E3 mD : Cx) :
    Eqv ((((Sg + top) + Er) + (S3 + E3)) + mD) ((Sg + S3) + (((top + Er) + E3) + mD)) :=
  ⟨RE.eqv [(Sg).re, (Sg).im, (top).re, (top).im, (Er).re, (Er).im, (S3).re, (S3).im, (E3).re, (E3).im, (mD).re, (mD).im]
      (e1 := (.add (.add (.add (.add (.var 0) (.var 2)) (.var 4)) (.add (.var 6) (.var 8))) (.var 10)))
      (e2 := (.add (.add (.var 0) (.var 6)) (.add (.add (.add (.var 2) (.var 4)) (.var 8)) (.var 10))))
      fun v => by qringc,
    RE.eqv [(Sg).re, (Sg).im, (top).re, (top).im, (Er).re, (Er).im, (S3).re, (S3).im, (E3).re, (E3).im, (mD).re, (mD).im]
      (e1 := (.add (.add (.add (.add (.var 1) (.var 3)) (.var 5)) (.add (.var 7) (.var 9))) (.var 11)))
      (e2 := (.add (.add (.var 1) (.var 7)) (.add (.add (.add (.var 3) (.var 5)) (.var 9)) (.var 11))))
      fun v => by qringc⟩

/-! ## `S_k(s)` as a polynomial in `s` -/

theorem evalP_const (c : CQ) (u : Cx) : Eqv (evalP [c] u) (cqc c) := t4_c0 _ _

/-- The polynomial `s`. -/
abbrev pX : List CQ := [qc0, qc1]

theorem pX_ev (u : Cx) : Eqv (evalP pX u) u := t4_x1 u

/-- Powers of a polynomial. -/
def powP (p : List CQ) : Nat → List CQ
  | 0 => [qc1]
  | k + 1 => mulP (powP p k) p

theorem evalP_pow (p : List CQ) (u : Cx) : ∀ k, Eqv (evalP (powP p k) u) (pow (evalP p u) k)
  | 0 => evalP_const qc1 u
  | k + 1 => eqv_trans (evalP_mul _ _ u) (mul_respects (evalP_pow p u k) (eqv_refl _))

abbrev sm1P : List CQ := addP pX (negP [qc1])
abbrev emAP : List CQ := mulP sm1P [qcR (invSucc 1)]
abbrev emBP : List CQ := mulP (mulP pX sm1P) [qcR (invSucc 11)]
abbrev emc1P : List CQ := addP emAP (addP emBP emBP)
abbrev emc2P : List CQ := negP emBP
abbrev emc3P : List CQ := addP (addP emAP emBP) [qc1]
abbrev emc4P : List CQ := addP (negP emAP) (negP (addP emBP emBP))
abbrev emc5P : List CQ := emBP
abbrev emb3P : List CQ := addP [qc1] (negP pX)
abbrev emb4P : List CQ := negP pX
abbrev emb5P : List CQ := negP (addP pX [qc1])

/-- **`S_k` as a list of rational coefficients.** -/
def emSP (k : Nat) : List CQ :=
  addP (addP (addP (addP (mulP emc1P (powP [qc1] k)) (mulP emc2P (powP [qcR 2] k)))
    (mulP emc3P (powP emb3P k))) (mulP emc4P (powP emb4P k))) (mulP emc5P (powP emb5P k))

theorem sm1P_ev (u : Cx) : Eqv (evalP sm1P u) (u + -ofR (R.ofQ 1)) :=
  eqv_trans (evalP_add _ _ u) (add_respects (pX_ev u) (eqv_trans (evalP_neg _ u) (neg_respects (evalP_const qc1 u))))

theorem emAP_ev (u : Cx) : Eqv (evalP emAP u) (emA u) :=
  eqv_trans (evalP_mul _ _ u) (mul_respects (sm1P_ev u) (evalP_const _ u))

theorem emBP_ev (u : Cx) : Eqv (evalP emBP u) (emB u) :=
  eqv_trans (evalP_mul _ _ u) (mul_respects (eqv_trans (evalP_mul _ _ u) (mul_respects (pX_ev u) (sm1P_ev u)))
    (evalP_const _ u))

theorem emc1P_ev (u : Cx) : Eqv (evalP emc1P u) (emc1 u) :=
  eqv_trans (evalP_add _ _ u) (add_respects (emAP_ev u) (eqv_trans (evalP_add _ _ u)
    (add_respects (emBP_ev u) (emBP_ev u))))

theorem emc2P_ev (u : Cx) : Eqv (evalP emc2P u) (emc2 u) := eqv_trans (evalP_neg _ u) (neg_respects (emBP_ev u))

theorem emc3P_ev (u : Cx) : Eqv (evalP emc3P u) (emc3 u) :=
  eqv_trans (evalP_add _ _ u) (add_respects (eqv_trans (evalP_add _ _ u) (add_respects (emAP_ev u) (emBP_ev u)))
    (evalP_const qc1 u))

theorem emc4P_ev (u : Cx) : Eqv (evalP emc4P u) (emc4 u) :=
  eqv_trans (evalP_add _ _ u) (add_respects (eqv_trans (evalP_neg _ u) (neg_respects (emAP_ev u)))
    (eqv_trans (evalP_neg _ u) (neg_respects (eqv_trans (evalP_add _ _ u) (add_respects (emBP_ev u) (emBP_ev u))))))

theorem emb3P_ev (u : Cx) : Eqv (evalP emb3P u) (emb3 u) :=
  eqv_trans (evalP_add _ _ u) (add_respects (evalP_const qc1 u) (eqv_trans (evalP_neg _ u) (neg_respects (pX_ev u))))

theorem emb4P_ev (u : Cx) : Eqv (evalP emb4P u) (emb4 u) := eqv_trans (evalP_neg _ u) (neg_respects (pX_ev u))

theorem emb5P_ev (u : Cx) : Eqv (evalP emb5P u) (emb5 u) :=
  eqv_trans (evalP_neg _ u) (neg_respects (eqv_trans (evalP_add _ _ u) (add_respects (pX_ev u) (evalP_const qc1 u))))

theorem termP_ev {cP bP : List CQ} {u c b : Cx} (hc : Eqv (evalP cP u) c) (hb : Eqv (evalP bP u) b) (k : Nat) :
    Eqv (evalP (mulP cP (powP bP k)) u) (c * pow b k) :=
  eqv_trans (evalP_mul _ _ u) (mul_respects hc (eqv_trans (evalP_pow bP u k) (pow_respects hb k)))

/-- **`S_k(s)` is the value at `s` of the polynomial `emSP k`.** -/
theorem emS_poly (k : Nat) (u : Cx) : Eqv (evalP (emSP k) u) (emS u k) :=
  eqv_trans (evalP_add _ _ u) (add_respects (eqv_trans (evalP_add _ _ u) (add_respects (eqv_trans (evalP_add _ _ u)
    (add_respects (eqv_trans (evalP_add _ _ u) (add_respects
      (termP_ev (emc1P_ev u) (evalP_const qc1 u) k) (termP_ev (emc2P_ev u) (evalP_const (qcR 2) u) k)))
      (termP_ev (emc3P_ev u) (emb3P_ev u) k))) (termP_ev (emc4P_ev u) (emb4P_ev u) k)))
    (termP_ev (emBP_ev u) (emb5P_ev u) k))

/-- Coefficientwise equality of two polynomials (as rationals). -/
def eqvP : List CQ → List CQ → Bool
  | [], [] => true
  | a :: p, b :: q => decide (Q.Eqv a.1 b.1) && decide (Q.Eqv a.2 b.2) && eqvP p q
  | _, _ => false

theorem evalP_eqvP : ∀ (p q : List CQ) (u : Cx), eqvP p q = true → Eqv (evalP p u) (evalP q u)
  | [], [], _, _ => eqv_refl _
  | a :: p, b :: q, u, h => by
    simp only [eqvP, Bool.and_eq_true, decide_eq_true_eq] at h
    exact add_respects (cq_respects h.1.1 h.1.2) (mul_respects (eqv_refl _) (evalP_eqvP p q u h.2))
  | [], _ :: _, _, h => Bool.noConfusion h
  | _ :: _, [], _, h => Bool.noConfusion h

/-- **The coefficients of `S_0, …, S_12`**, written out (`S_1 = ⋯ = S_4 = 0`, and `S_k` has degree `k`). -/
def emSTab : List (List CQ) := [
  [qcR ⟨1, 2, by decide⟩, qcR ⟨5, 12, by decide⟩, qcR ⟨1, 12, by decide⟩],
  [qcR ⟨0, 1, by decide⟩, qcR ⟨0, 1, by decide⟩, qcR ⟨0, 1, by decide⟩, qcR ⟨0, 1, by decide⟩],
  [qcR ⟨0, 1, by decide⟩, qcR ⟨0, 1, by decide⟩, qcR ⟨0, 1, by decide⟩, qcR ⟨0, 1, by decide⟩, qcR ⟨0, 1, by decide⟩],
  [qcR ⟨0, 1, by decide⟩, qcR ⟨0, 1, by decide⟩, qcR ⟨0, 1, by decide⟩, qcR ⟨0, 1, by decide⟩, qcR ⟨0, 1, by decide⟩, qcR ⟨0, 1, by decide⟩],
  [qcR ⟨0, 1, by decide⟩, qcR ⟨0, 1, by decide⟩, qcR ⟨0, 1, by decide⟩, qcR ⟨0, 1, by decide⟩, qcR ⟨0, 1, by decide⟩, qcR ⟨0, 1, by decide⟩, qcR ⟨0, 1, by decide⟩],
  [qcR ⟨0, 1, by decide⟩, qcR ⟨1, 1, by decide⟩, qcR ⟨5, 6, by decide⟩, qcR ⟨-5, 6, by decide⟩, qcR ⟨-5, 6, by decide⟩, qcR ⟨-1, 6, by decide⟩, qcR ⟨0, 1, by decide⟩, qcR ⟨0, 1, by decide⟩],
  [qcR ⟨0, 1, by decide⟩, qcR ⟨3, 1, by decide⟩, qcR ⟨-1, 2, by decide⟩, qcR ⟨-5, 1, by decide⟩, qcR ⟨0, 1, by decide⟩, qcR ⟨2, 1, by decide⟩, qcR ⟨1, 2, by decide⟩, qcR ⟨0, 1, by decide⟩, qcR ⟨0, 1, by decide⟩],
  [qcR ⟨0, 1, by decide⟩, qcR ⟨8, 1, by decide⟩, qcR ⟨-7, 3, by decide⟩, qcR ⟨-49, 6, by decide⟩, qcR ⟨35, 6, by decide⟩, qcR ⟨7, 6, by decide⟩, qcR ⟨-7, 2, by decide⟩, qcR ⟨-1, 1, by decide⟩, qcR ⟨0, 1, by decide⟩, qcR ⟨0, 1, by decide⟩],
  [qcR ⟨0, 1, by decide⟩, qcR ⟨18, 1, by decide⟩, qcR ⟨-11, 1, by decide⟩, qcR ⟨-56, 3, by decide⟩, qcR ⟨35, 3, by decide⟩, qcR ⟨-14, 3, by decide⟩, qcR ⟨-7, 3, by decide⟩, qcR ⟨16, 3, by decide⟩, qcR ⟨5, 3, by decide⟩, qcR ⟨0, 1, by decide⟩, qcR ⟨0, 1, by decide⟩],
  [qcR ⟨0, 1, by decide⟩, qcR ⟨39, 1, by decide⟩, qcR ⟨-55, 2, by decide⟩, qcR ⟨-51, 2, by decide⟩, qcR ⟨35, 1, by decide⟩, qcR ⟨-14, 1, by decide⟩, qcR ⟨0, 1, by decide⟩, qcR ⟨3, 1, by decide⟩, qcR ⟨-15, 2, by decide⟩, qcR ⟨-5, 2, by decide⟩, qcR ⟨0, 1, by decide⟩, qcR ⟨0, 1, by decide⟩],
  [qcR ⟨0, 1, by decide⟩, qcR ⟨81, 1, by decide⟩, qcR ⟨-135, 2, by decide⟩, qcR ⟨-45, 1, by decide⟩, qcR ⟨105, 2, by decide⟩, qcR ⟨-56, 1, by decide⟩, qcR ⟨14, 1, by decide⟩, qcR ⟨10, 1, by decide⟩, qcR ⟨-5, 2, by decide⟩, qcR ⟨10, 1, by decide⟩, qcR ⟨7, 2, by decide⟩, qcR ⟨0, 1, by decide⟩, qcR ⟨0, 1, by decide⟩],
  [qcR ⟨0, 1, by decide⟩, qcR ⟨166, 1, by decide⟩, qcR ⟨-440, 3, by decide⟩, qcR ⟨-341, 6, by decide⟩, qcR ⟨110, 1, by decide⟩, qcR ⟨-187, 2, by decide⟩, qcR ⟨77, 1, by decide⟩, qcR ⟨-11, 1, by decide⟩, qcR ⟨-55, 2, by decide⟩, qcR ⟨0, 1, by decide⟩, qcR ⟨-77, 6, by decide⟩, qcR ⟨-14, 3, by decide⟩, qcR ⟨0, 1, by decide⟩, qcR ⟨0, 1, by decide⟩],
  [qcR ⟨0, 1, by decide⟩, qcR ⟨336, 1, by decide⟩, qcR ⟨-314, 1, by decide⟩, qcR ⟨-88, 1, by decide⟩, qcR ⟨297, 2, by decide⟩, qcR ⟨-231, 1, by decide⟩, qcR ⟨297, 2, by decide⟩, qcR ⟨-88, 1, by decide⟩, qcR ⟨11, 2, by decide⟩, qcR ⟨55, 1, by decide⟩, qcR ⟨11, 2, by decide⟩, qcR ⟨16, 1, by decide⟩, qcR ⟨6, 1, by decide⟩, qcR ⟨0, 1, by decide⟩, qcR ⟨0, 1, by decide⟩]]

/-- The table against the definition, for `k ≤ n`. -/
def emSTabChk : Nat → Bool
  | 0 => eqvP (emSTab.getD 0 []) (emSP 0)
  | k + 1 => emSTabChk k && eqvP (emSTab.getD (k + 1) []) (emSP (k + 1))

theorem emSTabChk_spec : ∀ n, emSTabChk n = true → ∀ k, k ≤ n → eqvP (emSTab.getD k []) (emSP k) = true
  | 0, h, k, hk => by cases Nat.eq_zero_of_le_zero hk; exact h
  | n + 1, h, k, hk => by
    have h' := (Bool.and_eq_true _ _).mp h
    rcases Nat.lt_or_eq_of_le hk with h1 | h1
    · exact emSTabChk_spec n h'.1 k (Nat.le_of_lt_succ h1)
    · subst h1; exact h'.2

theorem emSTab_ok : emSTabChk 12 = true := by decide +kernel

/-- The polynomial of `S_k` as the kernel reads it: the table for `k ≤ 12`. -/
def emSPt (k : Nat) : List CQ := if k ≤ 12 then emSTab.getD k [] else emSP k

theorem emS_polyT (k : Nat) (u : Cx) : Eqv (emS u k) (evalP (emSPt k) u) := by
  by_cases hk : k ≤ 12
  · rw [emSPt, if_pos hk]
    exact eqv_symm (eqv_trans (evalP_eqvP _ _ u (emSTabChk_spec 12 emSTab_ok k hk)) (emS_poly k u))
  · rw [emSPt, if_neg hk]
    exact eqv_symm (emS_poly k u)

/-- The bound `Σ |e_j| Bʲ` of `S_k` on `‖s‖ ≤ B`. -/
def dq4 (B : Q) (k : Nat) : Q := bndP B (emSPt k)

/-- **`‖S_k(s)‖ ≤ dq4 B k` for `‖s‖ ≤ B`**: no centre, no radius. -/
theorem norm_emS_le4 {s : Cx} {B : Q} (hB : R.Le (norm s) (R.ofQ B)) (k : Nat) :
    R.Le (norm (emS s k)) (R.ofQ (dq4 B k)) :=
  R.le_of_eqv_of_le (norm_respects (emS_polyT k s)) (evalP_bound hB _)

/-! ## The coefficients with the third Euler–Maclaurin term folded in -/

/-- The Taylor coefficients of `s (n+1)^{−s}` about `c`. -/
def t2cf (c : CQ) (n k : Nat) : Cx := cqc c * tcf c n k + qsh (tcf c n) k

/-- The Taylor coefficients of `(s − 1) s (n+1)^{−s}` about `c`. -/
def t3cf (c : CQ) (n k : Nat) : Cx := cqc (c.1 + -1, c.2) * t2cf c n k + qsh (t2cf c n) k

/-- The Taylor coefficients of `(s − 1)(Σ + ½ P) + (N₀+2) P + (s − 1)(s/12) P/(N₀+2)`, `P = (N₀+2)^{−s}`. -/
def g4cf (c : CQ) (N k : Nat) : Cx :=
  gcf c N k + ofR (R.ofQ (invSucc 11)) * (ofR (R.ofQ (invSucc (N + 1))) * t3cf c (N + 1) k)

def t2B (T : ZT) (k : Nat) : ZBox :=
  zbAdd (zbMulC T.c (tkB T.D (T.D.N0 + 1) k)) (qshB (tkB T.D (T.D.N0 + 1)) k)

def t3B (T : ZT) (k : Nat) : ZBox := zbAdd (zbMulC (T.c.1 + -1, T.c.2) (t2B T k)) (qshB (t2B T) k)

def g4B (T : ZT) (k : Nat) : ZBox :=
  zbAdd (gcB T k) (zbMulC (qcR (invSucc 11)) (zbMulC (qcR (invSucc (T.D.N0 + 1))) (t3B T k)))

/-- The coefficient boxes carried by the expansion: row `N₀ + 1` of `hs`, which no prefix step reads. -/
def gsK (T : ZT) (k : Nat) : ZBox := if k ≤ T.K then hsB T.hs (T.D.N0 + 1) k else g4B T k

/-- **The check of the coefficient row**: each computed box lies in the carried one. Once per expansion. -/
def gsChk (T : ZT) : Nat → Bool
  | 0 => zbSub (g4B T 0) (hsB T.hs (T.D.N0 + 1) 0)
  | k + 1 => gsChk T k && zbSub (g4B T (k + 1)) (hsB T.hs (T.D.N0 + 1) (k + 1))

theorem gsChk_spec {T : ZT} : ∀ K, gsChk T K = true →
    ∀ k, k ≤ K → zbSub (g4B T k) (hsB T.hs (T.D.N0 + 1) k) = true
  | 0, h, k, hk => by cases Nat.eq_zero_of_le_zero hk; exact h
  | K + 1, h, k, hk => by
    have h' := (Bool.and_eq_true _ _).mp h
    rcases Nat.lt_or_eq_of_le hk with h1 | h1
    · exact gsChk_spec K h'.1 k (Nat.le_of_lt_succ h1)
    · subst h1; exact h'.2

/-- The coefficient check of an expansion (one kernel call). -/
def ZTCoef (T : ZT) : Prop := gsChk T T.K = true

/-- `(c₁ − σ₁)⁺ log(N₀+2)`, rounded up: the exponent of the modulus at the left edge. -/
def ztXm4 (σ1 : Q) (T : ZT) : Q := rup PRC (qmx 0 (T.c.1 + -σ1) * (zdD T.D).l2)

def ztE4 (σ1 : Q) (T : ZT) : Q := expHi (ztXm4 σ1 T) (kE (ztXm4 σ1 T))

/-- The tail bound, to be multiplied by `‖1/(s−1)‖`: polynomial bounds of `S_k`, modulus at the left edge. -/
def ztTail4 (σ1 σ2 τ2 : Q) (T : ZT) : Q :=
  tailQ T.D.S T.D.N0 (dq4 (σ2 + τ2)) ((zdD T.D).p2 * ztE4 σ1 T)

/-- The error of folding the third term: two top terms and the Taylor remainder of `(N₀+2)^{−s}`. -/
def zt3Err (σ1 σ2 τ1 τ2 : Q) (T : ZT) : Q :=
  Q.abs (invSucc 11) * (Q.abs (invSucc (T.D.N0 + 1)) *
    ((bxNrm (t2B T T.K) * qpw (ztDd σ1 σ2 τ1 τ2 T.c) (T.K + 1) +
      bxNrm (sm1Box3 σ1 σ2 τ1 τ2) * (bxNrm (tkB T.D (T.D.N0 + 1) T.K) * qpw (ztDd σ1 σ2 τ1 τ2 T.c) (T.K + 1))) +
      bxNrm (sm1Box3 σ1 σ2 τ1 τ2) * ((σ2 + τ2) * ztPerr T)))

/-- The total error. -/
def ztErr4 (σ1 σ2 τ1 τ2 : Q) (T : ZT) : Q :=
  rup PRC (((bxNrm (qkB T T.K) * qpw (ztDd σ1 σ2 τ1 τ2 T.c) (T.K + 1) +
    (bxNrm (sm1Box3 σ1 σ2 τ1 τ2) * (ztHerr T + Q.abs (invSucc 1) * ztPerr T) +
      qcNrm (qcR (mq (T.D.N0 + 1 + 1))) * ztPerr T)) + zt3Err σ1 σ2 τ1 τ2 T) + 2 * Q.abs (ztTail4 σ1 σ2 τ2 T))

/-- **The box of `(s − 1) ζ(s)` over a rectangle**, from the expansion `T` (any rectangle in its disc). -/
def zgBox4 (σ1 σ2 τ1 τ2 : Q) (T : ZT) : ZBox :=
  zbAdd (hornB (gsK T) (ztDel σ1 σ2 τ1 τ2 T.c) T.K) (errB (ztErr4 σ1 σ2 τ1 τ2 T))

/-- **The check of a rectangle against an expansion** (besides the per-term checks `ZTTerms T`). -/
def zgOK4 (σ1 σ2 τ1 τ2 : Q) (T : ZT) : Bool :=
  decide (Q.Le 0 σ1) && decide (Q.Le 0 τ1) && decide (Q.Le 0 T.c.1) && decide (Q.Le 0 T.c.2) &&
  decide (Q.Le (σ2 + τ2) (mq T.D.S)) && decide (T.D.S + 2 ≤ T.D.N0 + 2) &&
  decide (Q.Le (ztDd σ1 σ2 τ1 τ2 T.c * (zdD T.D).l2) T.xm) && expOK T.xm (kE T.xm) &&
  expOK (ztXm4 σ1 T) (kE (ztXm4 σ1 T))

section Tile

variable {s : Cx} {σ1 σ2 τ1 τ2 : Q} (hx1 : R.Le (R.ofQ σ1) s.re) (hx2 : R.Le s.re (R.ofQ σ2))
  (ht1 : R.Le (R.ofQ τ1) s.im) (ht2 : R.Le s.im (R.ofQ τ2))

include hx1 hx2 ht1 ht2

set_option linter.unusedSectionVars false

theorem ztile_dbound4 (T : ZT) (h : zgOK4 σ1 σ2 τ1 τ2 T = true) (a : Apart0 (s + -ofR (R.ofQ 1))) :
    DBound (fun m => emterm s (T.D.N0 + 1 + m)) (emK T.D.S a.k) 0 := by
  simp only [zgOK4, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hσ, hτ⟩, hc1⟩, hc2⟩, hSq⟩, hN0⟩, hxm⟩, hEo⟩, hEo4⟩ := h
  exact emtail_dbound (R.le_trans (norm_s3 hx1 hx2 ht1 ht2 hσ hτ) (R.ofQ_le hSq)) a.bound hN0
    (R.le_trans (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le (Q.le_trans (by decide) (Q.add_le_add hσ (Q.le_refl _)))))
      (R.le_of_eqv_of_le (R.eqv_symm R.ofQ_add) (R.add_le_add hx1 (R.le_refl _))))

/-- **`(s − 1) ζ_E(s) ∈ zgBox4`** for every `s` of the rectangle. -/
theorem zetaG_box4 (T : ZT) (h : zgOK4 σ1 σ2 τ1 τ2 T = true) (hall : ZTTerms T) (hco : ZTCoef T)
    (a : Apart0 (s + -ofR (R.ofQ 1))) {K j : Nat} (hD : DBound (fun m => emterm s (T.D.N0 + 1 + m)) K j) :
    InZB ((s + -ofR (R.ofQ 1)) * zetaE T.D.N0 s a hD) (zgBox4 σ1 σ2 τ1 τ2 T) := by
  simp only [zgOK4, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hσ, hτ⟩, hc1⟩, hc2⟩, hSq⟩, hN0⟩, hxm⟩, hEo⟩, hEo4⟩ := h
  have hE : R.Le (R.exp (R.ofQ T.xm)) (R.ofQ (ztE T)) := (expEnc_spec hEo).2
  have hE4 : R.Le (R.exp (R.ofQ (ztXm4 σ1 T))) (R.ofQ (ztE4 σ1 T)) := (expEnc_spec hEo4).2
  have hnd := norm_del3 hx1 hx2 ht1 ht2 T.c
  have hdel := del_box3 hx1 hx2 ht1 ht2 T.c
  have hsB := norm_s3 hx1 hx2 ht1 ht2 hσ hτ
  have hS' : R.Le (norm s) (R.ofQ (mq T.D.S)) := R.le_trans hsB (R.ofQ_le hSq)
  have hbn : ∀ n, n ≤ T.D.N0 + 1 → InZB (npow (cqc T.c) n) (T.D.bs.getD n zb0) := fun n hn =>
    tchk_c hc1 hc2 (ztTerms_pt hall n hn)
  have hln : ∀ n, n ≤ T.D.N0 + 1 → R.Le (R.ofQ (T.D.ds.getD n td0).l1) (R.lnat n) ∧
      R.Le (R.lnat n) (R.ofQ (T.D.ds.getD n td0).l2) := fun n hn => tchk_l (ztTerms_pt hall n hn)
  have hl2 : ∀ n, n ≤ T.D.N0 + 1 → R.Le (R.lnat n) (R.ofQ (zdD T.D).l2) := fun n hn =>
    R.le_trans (R.lnat_le hn) (hln (T.D.N0 + 1) (Nat.le_refl _)).2
  have htk : ∀ n, n ≤ T.D.N0 + 1 → ∀ k, InZB (tcf T.c n k) (tkB T.D n k) := fun n hn k =>
    trB_spec (hbn n hn) (lamI_spec (hln n hn).1 (hln n hn).2 k)
  have hhs : ∀ k, InZB (hcf T.c k T.D.N0) (hsK T k) := fun k => by
    by_cases hk : k ≤ T.K
    · rw [hsK, if_pos hk]
      exact hs_spec T.D.N0 (fun n hn k _ => htk n (Nat.le_succ_of_le hn) k) (ztTerms_step hall) k hk
    · rw [hsK, if_neg hk]
      exact hcB_spec k T.D.N0 fun n hn => htk n (Nat.le_succ_of_le hn) k
  have hq : ∀ k, InZB (qcf T.c T.D.N0 k) (qkB T k) := fun k =>
    inZB_add (hhs k)
      (inZB_mulC (qcR (invSucc 1)) (htk _ (Nat.le_refl _) k))
  have hg : ∀ k, InZB (gcf T.c T.D.N0 k) (gcB T k) := fun k =>
    inZB_add (inZB_add (inZB_mulC _ (hq k)) (qsh_box hq k)) (inZB_mulC _ (htk _ (Nat.le_refl _) k))
  have htkN : ∀ k, InZB (tcf T.c (T.D.N0 + 1) k) (tkB T.D (T.D.N0 + 1) k) := htk _ (Nat.le_refl _)
  have ht2c : ∀ k, InZB (t2cf T.c (T.D.N0 + 1) k) (t2B T k) := fun k =>
    inZB_add (inZB_mulC T.c (htkN k)) (qsh_box htkN k)
  have ht3c : ∀ k, InZB (t3cf T.c (T.D.N0 + 1) k) (t3B T k) := fun k =>
    inZB_add (inZB_mulC _ (ht2c k)) (qsh_box ht2c k)
  have hg4 : ∀ k, InZB (g4cf T.c T.D.N0 k) (g4B T k) := fun k =>
    inZB_add (hg k) (inZB_mulC (qcR (invSucc 11)) (inZB_mulC (qcR (invSucc (T.D.N0 + 1))) (ht3c k)))
  have hgs : ∀ k, InZB (g4cf T.c T.D.N0 k) (gsK T k) := fun k => by
    by_cases hk : k ≤ T.K
    · rw [gsK, if_pos hk]
      exact inZB_sub (gsChk_spec T.K hco k hk) (hg4 k)
    · rw [gsK, if_neg hk]
      exact hg4 k
  have hmain := hornB_spec hdel T.K (g4cf T.c T.D.N0) (gsK T) hgs
  have hPerr : R.Le (norm (npow s (T.D.N0 + 1) + -psumN (tcf T.c (T.D.N0 + 1)) (s + -cqc T.c) T.K))
      (R.ofQ (ztPerr T)) :=
    term_tay hnd (hl2 _ (Nat.le_refl _)) hxm hE (norm_le_of_box (hbn _ (Nat.le_refl _)))
  have hHerr : R.Le (norm (zsum s T.D.N0 + -psumN (fun k => hcf T.c k T.D.N0) (s + -cqc T.c) T.K))
      (R.ofQ (ztHerr T)) :=
    head_tay hnd hxm hE T.D.N0 (fun n hn => hbn n (Nat.le_succ_of_le hn)) (fun n hn => hl2 n (Nat.le_succ_of_le hn))
  have hm1 := sm1_box3 hx1 hx2 ht1 ht2
  have htop : R.Le (norm (qcf T.c T.D.N0 T.K * pow (s + -cqc T.c) (T.K + 1)))
      (R.ofQ (bxNrm (qkB T T.K) * qpw (ztDd σ1 σ2 τ1 τ2 T.c) (T.K + 1))) :=
    nmul (norm_le_of_box (hq T.K)) (norm_pow_le hnd _)
  have hQe : R.Le (norm ((zsum s T.D.N0 + ofR (R.ofQ (invSucc 1)) * npow s (T.D.N0 + 1)) +
      -psumN (qcf T.c T.D.N0) (s + -cqc T.c) T.K)) (R.ofQ (ztHerr T + Q.abs (invSucc 1) * ztPerr T)) :=
    R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (eqv_refl _) (neg_respects (eqv_trans
      (psumN_add (fun k => hcf T.c k T.D.N0) (fun k => ofR (R.ofQ (invSucc 1)) * tcf T.c (T.D.N0 + 1) k) _ T.K)
      (add_respects (eqv_refl _) (psumN_smul _ _ _ _))))) (tl_qerr _ _ _ _ _)))
      (nadd hHerr (nmul (nofQ _) hPerr))
  have hEr : R.Le (norm ((s + -ofR (R.ofQ 1)) * ((zsum s T.D.N0 + ofR (R.ofQ (invSucc 1)) * npow s (T.D.N0 + 1)) +
      -psumN (qcf T.c T.D.N0) (s + -cqc T.c) T.K) + cqc (qcR (mq (T.D.N0 + 1 + 1))) *
        (npow s (T.D.N0 + 1) + -psumN (tcf T.c (T.D.N0 + 1)) (s + -cqc T.c) T.K)))
      (R.ofQ (bxNrm (sm1Box3 σ1 σ2 τ1 τ2) * (ztHerr T + Q.abs (invSucc 1) * ztPerr T) +
        qcNrm (qcR (mq (T.D.N0 + 1 + 1))) * ztPerr T)) :=
    nadd (nmul (norm_le_of_box hm1) hQe) (nmul (norm_cqc _) hPerr)
  -- the folded third term
  have hE3 : R.Le (norm (ofR (R.ofQ (invSucc 11)) * (ofR (R.ofQ (invSucc (T.D.N0 + 1))) *
      ((t2cf T.c (T.D.N0 + 1) T.K * pow (s + -cqc T.c) (T.K + 1) +
        (s + -ofR (R.ofQ 1)) * (tcf T.c (T.D.N0 + 1) T.K * pow (s + -cqc T.c) (T.K + 1))) +
        (s + -ofR (R.ofQ 1)) * (s * (npow s (T.D.N0 + 1) + -psumN (tcf T.c (T.D.N0 + 1)) (s + -cqc T.c) T.K))))))
      (R.ofQ (zt3Err σ1 σ2 τ1 τ2 T)) :=
    nmul (nofQ _) (nmul (nofQ _) (nadd (nadd (nmul (norm_le_of_box (ht2c T.K)) (norm_pow_le hnd _))
      (nmul (norm_le_of_box hm1) (nmul (norm_le_of_box (htkN T.K)) (norm_pow_le hnd _))))
      (nmul (norm_le_of_box hm1) (nmul hsB hPerr))))
  have hms : Eqv ((s + -ofR (R.ofQ 1)) * (s * npow s (T.D.N0 + 1)))
      (((psumN (t3cf T.c (T.D.N0 + 1)) (s + -cqc T.c) T.K +
        t2cf T.c (T.D.N0 + 1) T.K * pow (s + -cqc T.c) (T.K + 1)) +
        (s + -ofR (R.ofQ 1)) * (tcf T.c (T.D.N0 + 1) T.K * pow (s + -cqc T.c) (T.K + 1))) +
        (s + -ofR (R.ofQ 1)) * (s * (npow s (T.D.N0 + 1) + -psumN (tcf T.c (T.D.N0 + 1)) (s + -cqc T.c) T.K))) :=
    eqv_trans (t4_T3b _ _ _ (psumN (tcf T.c (T.D.N0 + 1)) (s + -cqc T.c) T.K)) (add_respects
      (eqv_trans (mul_respects (eqv_refl _) (eqv_trans (mul_respects (eqv_symm (tl_split s (cqc T.c))) (eqv_refl _))
        (psumN_mul_lin (cqc T.c) (s + -cqc T.c) (tcf T.c (T.D.N0 + 1)) T.K)))
        (eqv_trans (mul_add _ _ _) (add_respects (eqv_trans (mul_respects (tl_m1 s T.c) (eqv_refl _))
          (psumN_mul_lin (cqc (T.c.1 + -1, T.c.2)) (s + -cqc T.c) (t2cf T.c (T.D.N0 + 1)) T.K)) (eqv_refl _))))
      (eqv_refl _))
  have hmT : Eqv ((s + -ofR (R.ofQ 1)) * ((s * ofR (R.ofQ (invSucc 11))) * npow (s + ofR (R.ofQ 1)) (T.D.N0 + 1)))
      (psumN (fun k => ofR (R.ofQ (invSucc 11)) * (ofR (R.ofQ (invSucc (T.D.N0 + 1))) * t3cf T.c (T.D.N0 + 1) k))
          (s + -cqc T.c) T.K +
        ofR (R.ofQ (invSucc 11)) * (ofR (R.ofQ (invSucc (T.D.N0 + 1))) *
          ((t2cf T.c (T.D.N0 + 1) T.K * pow (s + -cqc T.c) (T.K + 1) +
            (s + -ofR (R.ofQ 1)) * (tcf T.c (T.D.N0 + 1) T.K * pow (s + -cqc T.c) (T.K + 1))) +
            (s + -ofR (R.ofQ 1)) * (s * (npow s (T.D.N0 + 1) + -psumN (tcf T.c (T.D.N0 + 1)) (s + -cqc T.c) T.K))))) :=
    eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (npow_succ_s s _)))
      (eqv_trans (t4_T3a _ _ _ _ _) (eqv_trans (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) hms))
        (eqv_trans (t4_T3c _ _ _ _ _ _) (add_respects (eqv_symm (eqv_trans
          (psumN_smul (ofR (R.ofQ (invSucc 11)))
            (fun k => ofR (R.ofQ (invSucc (T.D.N0 + 1))) * t3cf T.c (T.D.N0 + 1) k) _ T.K)
          (mul_respects (eqv_refl _) (psumN_smul _ (t3cf T.c (T.D.N0 + 1)) _ T.K)))) (eqv_refl _)))))
  -- the tail
  have hMod : R.Le (R.exp (-(s.re * R.lnat (T.D.N0 + 1)))) (R.ofQ ((zdD T.D).p2 * ztE4 σ1 T)) :=
    mod_shift (c1 := T.c.1) (dd := qmx 0 (T.c.1 + -σ1))
      (R.le_trans (zx_sub_hi (R.le_refl _) hx1) (R.ofQ_le (qmx_right _ _))) (R.ofQ_le (qmx_left _ _))
      (R.lnat_nonneg _) (hl2 _ (Nat.le_refl _)) (rup_ge _ _) hE4
      (tchk_mod hc1 (ztTerms_pt hall (T.D.N0 + 1) (Nat.le_refl _)))
  have hTl := tail_fac hS' (R.le_trans (R.ofQ_le hσ) hx1) hN0 a (norm_emS_le4 hsB) hD hMod
  have hmD : R.Le (norm ((s + -ofR (R.ofQ 1)) * dLim (fun m => emterm s (T.D.N0 + 1 + m)) hD))
      (R.ofQ (2 * Q.abs (ztTail4 σ1 σ2 τ2 T))) := by
    refine R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_left' (norm_nonneg _) (R.le_trans hTl
      (R.mul_le_mul_left' (norm_nonneg _) (R.ofQ_le (Q.le_abs_self _))))) ?_)
    exact R.le_trans (R.le_of_eqv (R.eqv_symm (R.mul_assoc _ _ _))) (R.le_of_le_of_eqv
      (R.mul_le_mul_nonneg (norm_mul_inv_two _ a) (R.ofQ_le (Q.abs_nonneg _))) (R.eqv_symm (ofQ_mul2 _ _)))
  have hNp : Eqv (npow (s + -ofR (R.ofQ 1)) (T.D.N0 + 1) * ((s + -ofR (R.ofQ 1)) * inv (s + -ofR (R.ofQ 1)) a))
      (cqc (qcR (mq (T.D.N0 + 1 + 1))) * npow s (T.D.N0 + 1)) :=
    eqv_trans (mul_respects (npow_sub_one s _) (mul_inv _ a)) (eqv_trans (mul_one_eqv _) (mul_comm _ _))
  unfold zetaE
  refine inZB_eqv (eqv_symm ?_) (inZB_add hmain (inZB_errB (R.le_trans (nadd (nadd (nadd htop hEr) hE3) hmD)
    (R.ofQ_le (rup_ge _ _)))))
  refine eqv_trans (tl_G1 _ _ _ _ _ _ _) (eqv_trans (add_respects (add_respects ?_ hmT) (eqv_refl _))
    (eqv_trans (t4_G5 _ _ _ _ _ _) (add_respects (eqv_symm (psumN_add (gcf T.c T.D.N0)
      (fun k => ofR (R.ofQ (invSucc 11)) * (ofR (R.ofQ (invSucc (T.D.N0 + 1))) * t3cf T.c (T.D.N0 + 1) k)) _ T.K))
      (eqv_refl _))))
  refine eqv_trans (add_respects (eqv_refl _) hNp) (eqv_trans (tl_G2 _ _ (psumN (qcf T.c T.D.N0) (s + -cqc T.c) T.K)
    _ _ (psumN (tcf T.c (T.D.N0 + 1)) (s + -cqc T.c) T.K)) (add_respects ?_ (eqv_refl _)))
  exact eqv_trans (add_respects (eqv_trans (mul_respects (tl_m1 s T.c) (eqv_refl _)) (psumN_mul_lin _ _ _ _))
    (eqv_symm (psumN_smul _ _ _ _))) (eqv_trans (tl_G3 _ _ _) (add_respects (eqv_symm (psumN_add
      (fun k => cqc (T.c.1 + -1, T.c.2) * qcf T.c T.D.N0 k + qsh (qcf T.c T.D.N0) k)
      (fun k => cqc (qcR (mq (T.D.N0 + 1 + 1))) * tcf T.c (T.D.N0 + 1) k) _ T.K)) (eqv_refl _)))

end Tile

/-! ## The theorems -/

/-- **`(s − 1) ζ(s) ∈ zgBox4`** for every `s` of the rectangle and any strip data. -/
theorem ztile_G4 {σ1 σ2 τ1 τ2 : Q} (T : ZT) (h : zgOK4 σ1 σ2 τ1 τ2 T = true) (hall : ZTTerms T) (hco : ZTCoef T)
    {s : Cx} (hx1 : R.Le (R.ofQ σ1) s.re) (hx2 : R.Le s.re (R.ofQ σ2)) (ht1 : R.Le (R.ofQ τ1) s.im)
    (ht2 : R.Le s.im (R.ofQ τ2)) {j S : Nat} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S)))
    (a : Apart s (ofR (R.ofQ 1))) : InZB (zeta1 j S s hs hS) (zgBox4 σ1 σ2 τ1 τ2 T) :=
  inZB_eqv (eqv_symm (eqv_trans (eqv_symm (zeta1_eq hs hS a)) (mul_respects (eqv_refl _)
    (zetaE_eqv_zetaC hs hS a (ztile_dbound4 hx1 hx2 ht1 ht2 T h a))))) (zetaG_box4 hx1 hx2 ht1 ht2 T h hall hco a _)

/-- The lower-bound check: the rectangle check and `0` at distance `≥ q` from the box. -/
def zgLow4 (σ1 σ2 τ1 τ2 : Q) (T : ZT) (q : Q) : Bool :=
  zgOK4 σ1 σ2 τ1 τ2 T && decide (Q.Le q (boxLow (zgBox4 σ1 σ2 τ1 τ2 T)))

/-- **`q ≤ ‖(s − 1) ζ(s)‖` on the rectangle.** -/
theorem ztile_G_low4 {σ1 σ2 τ1 τ2 : Q} (T : ZT) {q : Q} (h : zgLow4 σ1 σ2 τ1 τ2 T q = true)
    (hall : ZTTerms T) (hco : ZTCoef T) {s : Cx} (hx1 : R.Le (R.ofQ σ1) s.re) (hx2 : R.Le s.re (R.ofQ σ2))
    (ht1 : R.Le (R.ofQ τ1) s.im) (ht2 : R.Le s.im (R.ofQ τ2)) {j S : Nat} (hs : ZStrip j s)
    (hS : R.Le (norm s) (R.ofQ (mq S))) (a : Apart s (ofR (R.ofQ 1))) :
    R.Le (R.ofQ q) (norm (zeta1 j S s hs hS)) := by
  simp only [zgLow4, Bool.and_eq_true, decide_eq_true_eq] at h
  exact R.le_trans (R.ofQ_le h.2) (boxLow_spec (ztile_G4 T h.1 hall hco hx1 hx2 ht1 ht2 hs hS a))

end Cx

end TDLean.Constructive

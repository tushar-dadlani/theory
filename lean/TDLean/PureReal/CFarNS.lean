/-
  TDLean.PureReal.CFarNS -- **H246: far pieces of a side from bounds on `|ζ|²`, with no axioms at all**: the variant
  `C.piece_logbox_farN` of `C.piece_logbox_far` (`CSideFarNum308`) that takes `A ≤ |ζ_C|² ≤ B` on a σ-interval
  directly instead of a box (side conditions `C.pcChkN`, one kernel-decided `Prop`); and `C.nsTab`, which turns a
  sub-piece of the far table (`C.nsFarE_of`, `CZetaFarTab`) into such bounds for `ζ_C(x + iτ)` on `[2 + d, σ₂]`, through
  `ζ_C = ζ_E` (`C.zcEL`). With these the far pieces `σ ≥ 37/16` of Turing's sides at 308 and 344 need no certificate
  boxes: the 18 Euler–Maclaurin pieces of `CxZetaSeg308f`/`344f` beyond `σ = 37/16` are replaced by 36 sub-pieces of the
  table.

  Guards: `TDLean/Audit/PureRealWave286.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CSideBoxL
import TDLean.PureReal.CZetaFarTab

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-- The rational side conditions of a far piece given by `|ζ|²` bounds. -/
def pcChkN (sa sb b p q A : Q) : Prop :=
  Q.Le sa (qr 2 0 * p) ∧ Q.Le (qr 2 0 * q) sb ∧ Q.Le s17 (qr 2 0 * p) ∧ Q.Le (qr 2 0 * q) b ∧
  Q.Le (invSucc (c2i 7)) A

instance (sa sb b p q A : Q) : Decidable (pcChkN sa sb b p q A) := by
  unfold pcChkN; exact inferInstance

/-- **`α/2 ≤ log |ζ(2r + ih)| ≤ β/2` along a far piece** from `A ≤ |ζ|² ≤ B` on its σ-interval. -/
theorem piece_logbox_farN {hT b : Q} {H Bb : Nat} (hb : Q.Le s17 b) (hbB : Q.Le (Q.abs b) (qn Bb))
    (hhH : Q.Le (Q.abs hT) (qn H)) {sa sb A B : Q}
    (hns : ∀ {x : R}, R.Le (R.ofQ sa) x → R.Le x (R.ofQ sb) → ∀ {j S : Nat} (hs : ZStrip j ⟨x, R.ofQ hT⟩)
      (hS : R.Le (n1 ⟨x, R.ofQ hT⟩) (R.ofQ (qn S))) (a : Apart ⟨x, R.ofQ hT⟩ (ofR (R.ofQ 1))),
      R.Le (R.ofQ A) (normSq (zetaC j S ⟨x, R.ofQ hT⟩ hs hS a)) ∧
        R.Le (normSq (zetaC j S ⟨x, R.ofQ hT⟩ hs hS a)) (R.ofQ B))
    {p q α β : Q} (hc : pcChkN sa sb b p q A)
    (ha : R.Le (R.exp (R.ofQ α)) (R.ofQ A)) (hbe : R.Le (R.ofQ B) (R.exp (R.ofQ β))) :
    ∀ r : Q, Q.Le p r → Q.Le r q →
      R.Le (R.ofQ (invSucc 1 * α)) (logAbsU (zfar hT b H Bb hb hbB hhH) 7 (R.ofQ (qr 2 0) * R.ofQ r)) ∧
      R.Le (logAbsU (zfar hT b H Bb hb hbB hhH) 7 (R.ofQ (qr 2 0) * R.ofQ r)) (R.ofQ (invSucc 1 * β)) := by
  obtain ⟨c1, c2, c3, c4, c10⟩ := hc
  intro r hr1 hr2
  have h2 : Q.Le 0 (qr 2 0) := qr_nonneg 2 0
  have hx : R.Eqv (R.ofQ (qr 2 0) * R.ofQ r) (R.ofQ (qr 2 0 * r)) := R.ofQ_mulE _ _
  have h2R : R.Le (R.ofQ 0) (R.ofQ (qr 2 0)) := R.ofQ_le h2
  have r1 : R.Le (R.ofQ (qr 2 0 * p)) (R.ofQ (qr 2 0 * r)) := R.le_trans (R.le_of_eqv (R.eqv_symm (R.ofQ_mulE _ _)))
    (R.le_trans (R.mul_le_mul_left' h2R (R.ofQ_le hr1)) (R.le_of_eqv hx))
  have r2 : R.Le (R.ofQ (qr 2 0 * r)) (R.ofQ (qr 2 0 * q)) := R.le_trans (R.le_of_eqv (R.eqv_symm hx))
    (R.le_trans (R.mul_le_mul_left' h2R (R.ofQ_le hr2)) (R.le_of_eqv (R.ofQ_mulE _ _)))
  have hcl : R.Eqv (R.clampQ s17 b (R.ofQ (qr 2 0) * R.ofQ r)) (R.ofQ (qr 2 0 * r)) :=
    R.eqv_trans (R.clampQ_eqv (R.le_trans (R.le_trans (R.ofQ_le c3) r1) (R.le_of_eqv (R.eqv_symm hx)))
      (R.le_trans (R.le_of_eqv hx) (R.le_trans r2 (R.ofQ_le c4)))) hx
  have hn := hns (x := R.clampQ s17 b (R.ofQ (qr 2 0) * R.ofQ r))
    (R.le_trans (R.le_trans (R.ofQ_le c1) r1) (R.le_of_eqv (R.eqv_symm hcl)))
    (R.le_trans (R.le_of_eqv hcl) (R.le_trans r2 (R.ofQ_le c2)))
    (zfp_strip _) (zfp_norm hb hbB hhH _) ⟨1, zfp_far _⟩
  exact logAbsU_enc (g := zfar hT b H Bb hb hbB hhH) c10 hn.1 hn.2 ha hbe

/-- `|x + iτ| ≤ σ₂ + τ` for `σ₁ ≤ x ≤ σ₂`, `−σ₂ ≤ σ₁`, `0 ≤ τ`. -/
theorem fns_n1 {sa sb tau : Q} (h0 : Q.Le (-sb) sa) (ht : Q.Le 0 tau) {x : R} (hx1 : R.Le (R.ofQ sa) x)
    (hx2 : R.Le x (R.ofQ sb)) : R.Le (n1 (⟨x, R.ofQ tau⟩ : C)) (R.ofQ (sb + tau)) :=
  R.le_of_le_of_eqv (R.add_le_add (R.abs_le_of_two (R.le_trans (R.ofQ_le h0) hx1) hx2)
    (R.le_of_eqv (R.eqv_trans (R.abs_ofQ_eqv tau) (R.ofQ_eqv (Q.abs_of_nonneg ht)))))
    (RE.eqv [] (e1 := .add (.const sb) (.const tau)) (e2 := .const (sb + tau)) fun _ => Q.eqv_refl' _)

/-- **A sub-piece of the far table gives `A ≤ |ζ_C(x + iτ)|² ≤ B` on `[2 + d, σ₂]`.** -/
theorem nsTab {d A B sb tau : Q} {N0 : Nat} (hd : Q.Le 0 d) (hall : ∀ n, n < 20 → farOKd d (n + 1) = true)
    (ht : tailOKd d = true) (hE1 : Q.Le (Ed d) 1) (hA : Q.Le A ((1 + -Ed d) * (1 + -Ed d)))
    (hB : Q.Le ((1 + Ed d) * (1 + Ed d) + Ed d * Ed d) B) (htau : Q.Le 0 tau)
    (hN : Q.Le (sb + tau + 2) (qn (N0 + 2))) (h0 : Q.Le 0 (sb + tau)) (hsb : Q.Le (-sb) (2 + d)) :
    ∀ {x : R}, R.Le (R.ofQ (2 + d)) x → R.Le x (R.ofQ sb) → ∀ {j S : Nat} (hs : ZStrip j ⟨x, R.ofQ tau⟩)
      (hS : R.Le (n1 ⟨x, R.ofQ tau⟩) (R.ofQ (qn S))) (a : Apart ⟨x, R.ofQ tau⟩ (ofR (R.ofQ 1))),
      R.Le (R.ofQ A) (normSq (zetaC j S ⟨x, R.ofQ tau⟩ hs hS a)) ∧
        R.Le (normSq (zetaC j S ⟨x, R.ofQ tau⟩ hs hS a)) (R.ofQ B) := by
  intro x hx1 hx2 j S hs hS a
  have hd2 : Q.Le 0 (2 + d) := Q.add_nonneg (by decide) hd
  have h2 : R.Le (R.ofQ 2) x :=
    R.le_trans (R.ofQ_le (Q.le_add_of_nonneg_right hd)) hx1
  have hσ0 : R.Le (R.ofQ 0) (⟨x, R.ofQ tau⟩ : C).re := R.le_trans (R.ofQ_le hd2) hx1
  have hSn := fns_n1 hsb htau hx1 hx2
  have h := nsFarE_of hd hall ht hE1 hA hB ⟨x, R.ofQ tau⟩ h0 hSn hσ0 (normSqPB a) N0 hN hx1 h2
  have e := normSq_respects (zcEL h0 hSn hσ0 (normSqPB a) hN hs hS a)
  exact ⟨R.le_of_le_of_eqv h.1 e, R.le_of_eqv_of_le (R.eqv_symm e) h.2⟩

theorem fns_neg (a : Q) : R.Eqv (R.ofQ (-a)) (-R.ofQ a) :=
  RE.eqv [] (e1 := .const (-a)) (e2 := .neg (.const a)) fun _ => Q.eqv_refl' _

/-- **`e^{−y} ≤ A`** from a lower bound `L ≤ e^y` with `1 ≤ A·L`, `y ≥ 0`. -/
theorem exp_negQ_le {y A L : Q} (hL : R.Le (R.ofQ L) (R.exp (R.ofQ y))) (hLA : Q.Le 1 (A * L)) (hA : Q.Le 0 A) :
    R.Le (R.exp (R.ofQ (-y))) (R.ofQ A) :=
  R.le_of_eqv_of_le (R.exp_respects (fns_neg y)) (R.exp_neg_le (R.le_trans (R.ofQ_le hLA)
    (R.le_of_eqv_of_le (R.eqv_symm (R.ofQ_mulE A L)) (R.mul_le_mul_left (R.ofQ_le hA) hL))))

end C

end TDLean.PureReal

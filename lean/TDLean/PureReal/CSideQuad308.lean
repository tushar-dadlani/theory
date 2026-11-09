/-
  TDLean.PureReal.CSideQuad308 -- **H240: `log |ζ|` on a piece of a near side from a certified box, with no axioms at
  all** (the parts of `TDLean.Constructive.CxSideQuad` the height-308 chain uses): `a² ≤ |z|² ≤ b² + m²` for `z` in a
  box (`C.normSq_box`); the rational side conditions of a piece as one kernel-decided `Prop` (`C.pcChk`, a `Bool` in
  the constructive file); `α/2 ≤ log |ζ(2r + ih)| ≤ β/2` for every rational `r` of the piece (`C.piece_logbox`).

  Guards: `TDLean/Audit/PureRealWave280.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CTuringNum308
import TDLean.PureReal.CZetaSegN308

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

theorem sq_alg1 (v m : R) : R.Eqv (v + -(-m)) (m + v) :=
  RE.eqv [v, m] (e1 := .add (.var 0) (.neg (.neg (.var 1)))) (e2 := .add (.var 1) (.var 0)) fun x => by
    show Q.Eqv (x 0 + -(-x 1)) (x 1 + x 0); generalize x 0 = a; generalize x 1 = b; pring

theorem sq_alg2 (v : R) : R.Eqv (v * v) (v * v + R.ofQ 0) :=
  RE.eqv [v] (e1 := .mul (.var 0) (.var 0)) (e2 := .add (.mul (.var 0) (.var 0)) (.const 0)) fun x => by
    show Q.Eqv (x 0 * x 0) (x 0 * x 0 + 0); generalize x 0 = a; pring

theorem sq_alg3 (v m : R) : R.Eqv (v * v + (m + -v) * (m + v)) (m * m) :=
  RE.eqv [v, m] (e1 := .add (.mul (.var 0) (.var 0)) (.mul (.add (.var 1) (.neg (.var 0))) (.add (.var 1) (.var 0))))
    (e2 := .mul (.var 1) (.var 1)) fun x => by
    show Q.Eqv (x 0 * x 0 + (x 1 + -x 0) * (x 1 + x 0)) (x 1 * x 1); generalize x 0 = a; generalize x 1 = b; pring

theorem R.sq_le_of_between {v m : R} (h1 : R.Le (-m) v) (h2 : R.Le v m) : R.Le (v * v) (m * m) := by
  have a := R.sub_nonneg h2
  have b : R.Le (R.ofQ 0) (m + v) := R.le_trans (R.sub_nonneg h1) (R.le_of_eqv (sq_alg1 v m))
  have p := R.mul_nonneg a b
  exact R.le_trans (R.le_of_eqv (sq_alg2 v)) (R.le_trans (R.add_le_add (R.le_refl _) p) (R.le_of_eqv (sq_alg3 v m)))

/-- `a² ≤ |z|² ≤ b² + m²` for `z` in the box `[a, b] × [c, d]`, `0 ≤ a`, `−m ≤ c`, `d ≤ m`. -/
theorem normSq_box {z : C} {bx : TC.PBox} (hz : TC.InPB z bx) {m : Q} (h0 : Q.Le 0 bx.1.1) (hm1 : Q.Le (-m) bx.2.1)
    (hm2 : Q.Le bx.2.2 m) :
    R.Le (R.ofQ (bx.1.1 * bx.1.1)) (normSq z) ∧ R.Le (normSq z) (R.ofQ (bx.1.2 * bx.1.2 + m * m)) := by
  have ha : R.Le (R.ofQ 0) (R.ofQ bx.1.1) := R.ofQ_le h0
  have hre1 := hz.1
  have hre2 := hz.2.1
  have hre0 : R.Le (R.ofQ 0) z.re := R.le_trans ha hre1
  have lo : R.Le (R.ofQ bx.1.1 * R.ofQ bx.1.1) (z.re * z.re) := R.mul_le_mul_both ha hre1 ha hre1
  have hi1 : R.Le (z.re * z.re) (R.ofQ bx.1.2 * R.ofQ bx.1.2) := R.mul_le_mul_both hre0 hre2 hre0 hre2
  have hneg : R.Le (-R.ofQ m) z.im := R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const m))
    (e2 := .const (-m)) fun _ => Q.eqv_refl' _)) (R.ofQ_le hm1)) hz.2.2.1
  have hi2 := R.sq_le_of_between hneg (R.le_trans hz.2.2.2 (R.ofQ_le hm2))
  refine ⟨R.le_trans (R.le_of_eqv (R.eqv_symm (R.ofQ_mulE _ _))) (R.le_trans lo (normSq_ge_re z)), ?_⟩
  exact R.le_trans (R.add_le_add hi1 hi2) (R.le_of_eqv (R.eqv_trans (R.add_respects (R.ofQ_mulE _ _) (R.ofQ_mulE _ _))
    R.ofQ_add))

/-- The rational side conditions of a piece, one kernel-decided `Prop`. -/
def pcChk (sa sb p q m A B : Q) (bx : TC.PBox) : Prop :=
  Q.Le sa (qr 2 0 * p) ∧ Q.Le (qr 2 0 * q) sb ∧ Q.Le (invSucc 1) (qr 2 0 * p) ∧
  Q.Le (qr 2 0 * q) s17 ∧ Q.Le 0 bx.1.1 ∧ Q.Le A (bx.1.1 * bx.1.1) ∧
  Q.Le (-m) bx.2.1 ∧ Q.Le bx.2.2 m ∧ Q.Le (bx.1.2 * bx.1.2 + m * m) B ∧ Q.Le (invSucc (c2i 1)) A

instance (sa sb p q m A B : Q) (bx : TC.PBox) : Decidable (pcChk sa sb p q m A B bx) := by
  unfold pcChk; exact inferInstance

/-- **`α/2 ≤ log |ζ(2r + ih)| ≤ β/2` for every rational `r ∈ [p, q]`** from a certified box over `σ ∈ [σ₁, σ₂]`. -/
theorem piece_logbox {h : Q} {H : Nat} (hh1 : Q.Le 1 h) (hhH : Q.Le (Q.abs h) (qn H)) {sa sb : Q} {bx : TC.PBox}
    (hbox : ∀ {x : R}, R.Le (R.ofQ sa) x → R.Le x (R.ofQ sb) → ∀ {j S : Nat} (hs : ZStrip j ⟨x, R.ofQ h⟩)
      (hS : R.Le (n1 ⟨x, R.ofQ h⟩) (R.ofQ (qn S))) (a : Apart ⟨x, R.ofQ h⟩ (ofR (R.ofQ 1))),
      TC.InPB (zetaC j S ⟨x, R.ofQ h⟩ hs hS a) bx)
    {p q m A B α β : Q} (hc : pcChk sa sb p q m A B bx)
    (ha : R.Le (R.exp (R.ofQ α)) (R.ofQ A)) (hb : R.Le (R.ofQ B) (R.exp (R.ofQ β))) :
    ∀ r : Q, Q.Le p r → Q.Le r q →
      R.Le (R.ofQ (invSucc 1 * α)) (logAbsU (zseg h H hh1 hhH) 1 (R.ofQ (qr 2 0) * R.ofQ r)) ∧
      R.Le (logAbsU (zseg h H hh1 hhH) 1 (R.ofQ (qr 2 0) * R.ofQ r)) (R.ofQ (invSucc 1 * β)) := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8, c9, c10⟩ := hc
  intro r hr1 hr2
  have h2 : Q.Le 0 (qr 2 0) := qr_nonneg 2 0
  have hx : R.Eqv (R.ofQ (qr 2 0) * R.ofQ r) (R.ofQ (qr 2 0 * r)) := R.ofQ_mulE _ _
  have h2R : R.Le (R.ofQ 0) (R.ofQ (qr 2 0)) := R.ofQ_le h2
  have r1 : R.Le (R.ofQ (qr 2 0 * p)) (R.ofQ (qr 2 0 * r)) := R.le_trans (R.le_of_eqv (R.eqv_symm (R.ofQ_mulE _ _)))
    (R.le_trans (R.mul_le_mul_left' h2R (R.ofQ_le hr1)) (R.le_of_eqv hx))
  have r2 : R.Le (R.ofQ (qr 2 0 * r)) (R.ofQ (qr 2 0 * q)) := R.le_trans (R.le_of_eqv (R.eqv_symm hx))
    (R.le_trans (R.mul_le_mul_left' h2R (R.ofQ_le hr2)) (R.le_of_eqv (R.ofQ_mulE _ _)))
  have hcl : R.Eqv (R.clampQ (invSucc 1) s17 (R.ofQ (qr 2 0) * R.ofQ r)) (R.ofQ (qr 2 0 * r)) :=
    R.eqv_trans (R.clampQ_eqv (R.le_trans (R.le_trans (R.ofQ_le c3) r1) (R.le_of_eqv (R.eqv_symm hx)))
      (R.le_trans (R.le_of_eqv hx) (R.le_trans r2 (R.ofQ_le c4)))) hx
  have hz := hbox (x := R.clampQ (invSucc 1) s17 (R.ofQ (qr 2 0) * R.ofQ r))
    (R.le_trans (R.le_trans (R.ofQ_le c1) r1) (R.le_of_eqv (R.eqv_symm hcl)))
    (R.le_trans (R.le_of_eqv hcl) (R.le_trans r2 (R.ofQ_le c2)))
    (zsp_strip h _) (zsp_norm hhH _) ⟨0, zsp_far hh1 _⟩
  have hn := normSq_box hz c5 c7 c8
  exact logAbsU_enc (g := zseg h H hh1 hhH) c10 (R.le_trans (R.ofQ_le c6) hn.1) (R.le_trans hn.2 (R.ofQ_le c9)) ha hb

end C

end TDLean.PureReal

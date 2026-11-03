/-
  TDLean.Constructive.CxSideQuad -- **piece data for the numeric near sides from certified ζ boxes** (W693).

  A segment certificate (`zseg_box`) puts `ζ(σ + ih)` in a box `[a, b] × [c, d]` for every real `σ` of an interval
  `[σ₁, σ₂]`. With `a ≥ 0` and `|c|, |d| ≤ m`, `a² ≤ |ζ|² ≤ b² + m²` (`normSq_box`), and certified exponentials
  `e^α ≤ A ≤ a²`, `b² + m² ≤ B ≤ e^β` give `α/2 ≤ log |ζ| ≤ β/2` (`logAbsU_enc`). `piece_logbox` states this for the
  integrand `t ↦ log |ζ(2t + ih)|` of `side_num_bd` on a `t`-interval `[p, q]` with `[2p, 2q] ⊆ [σ₁, σ₂] ∩ [½, 17/10]`,
  with the rational side conditions bundled into one Boolean check (`pcChk`), so that a piece costs one kernel
  call besides the two exponential bounds.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxTuringNum
import TDLean.Constructive.CxZetaSeg

namespace TDLean.Constructive

open Q

namespace Cx

set_option linter.style.longLine false

theorem R.sq_le_of_between {v m : R} (h1 : R.Le (-m) v) (h2 : R.Le v m) : R.Le (v * v) (m * m) := by
  have a := R.sub_nonneg h2
  have b : R.Le (R.ofQ 0) (m + v) := R.le_trans (R.sub_nonneg h1) (R.le_of_eqv (RE.eqv [v, m]
    (e1 := .add (.var 0) (.neg (.neg (.var 1)))) (e2 := .add (.var 1) (.var 0)) fun v => by qringc))
  have p := R.mul_nonneg a b
  refine R.le_trans (R.le_of_eqv (RE.eqv [v] (e1 := .mul (.var 0) (.var 0)) (e2 := .add (.mul (.var 0) (.var 0)) (.const 0))
    fun v => by qringc)) (R.le_trans (R.add_le_add (R.le_refl _) p) (R.le_of_eqv ?_))
  exact RE.eqv [v, m] (e1 := .add (.mul (.var 0) (.var 0)) (.mul (.add (.var 1) (.neg (.var 0))) (.add (.var 1) (.var 0))))
    (e2 := .mul (.var 1) (.var 1)) fun v => by qringc

/-- `a² ≤ |z|² ≤ b² + m²` for `z` in the box `[a, b] × [c, d]`, `0 ≤ a`, `−m ≤ c`, `d ≤ m`. -/
theorem normSq_box {z : Cx} {bx : ZBox} (hz : InZB z bx) {m : Q} (h0 : Q.Le 0 bx.1.1) (hm1 : Q.Le (-m) bx.2.1)
    (hm2 : Q.Le bx.2.2 m) :
    R.Le (R.ofQ (bx.1.1 * bx.1.1)) (normSq z) ∧ R.Le (normSq z) (R.ofQ (bx.1.2 * bx.1.2 + m * m)) := by
  have ha : R.Le (R.ofQ 0) (R.ofQ bx.1.1) := R.ofQ_le h0
  have hre1 := hz.1
  have hre2 := hz.2.1
  have hre0 : R.Le (R.ofQ 0) z.re := R.le_trans ha hre1
  have lo : R.Le (R.ofQ bx.1.1 * R.ofQ bx.1.1) (z.re * z.re) := rmul_le2 hre1 hre1 hre0 ha
  have hi1 : R.Le (z.re * z.re) (R.ofQ bx.1.2 * R.ofQ bx.1.2) := rmul_le2 hre2 hre2 (R.le_trans hre0 hre2) hre0
  have hneg : R.Le (-R.ofQ m) z.im := R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const m))
    (e2 := .const (-m)) fun v => by simp only [RE.ev]; exact Q.eqv_refl _)) (R.ofQ_le hm1)) hz.2.2.1
  have hi2 := R.sq_le_of_between hneg (R.le_trans hz.2.2.2 (R.ofQ_le hm2))
  refine ⟨R.le_trans (R.le_of_eqv (ofQ_mulE' _ _)) (R.le_trans lo (R.le_trans (R.le_of_eqv (RE.eqv [z.re, z.im]
    (e1 := .mul (.var 0) (.var 0)) (e2 := .add (.mul (.var 0) (.var 0)) (.const 0)) fun v => by qringc))
    (R.add_le_add (R.le_refl _) (R.mul_self_nonneg _)))), ?_⟩
  exact R.le_trans (R.add_le_add hi1 hi2) (R.le_of_eqv (RE.eqv [] (e1 := .add (.mul (.const bx.1.2) (.const bx.1.2))
    (.mul (.const m) (.const m))) (e2 := .const (bx.1.2 * bx.1.2 + m * m)) fun v => by simp only [RE.ev]; exact Q.eqv_refl _))

/-- The rational side conditions of a piece, one Boolean. -/
def pcChk (sa sb p q m A B : Q) (bx : ZBox) : Bool :=
  decide (Q.Le sa (qr 2 0 * p)) && decide (Q.Le (qr 2 0 * q) sb) && decide (Q.Le (invSucc 1) (qr 2 0 * p)) &&
  decide (Q.Le (qr 2 0 * q) s17) && decide (Q.Le 0 bx.1.1) && decide (Q.Le A (bx.1.1 * bx.1.1)) &&
  decide (Q.Le (-m) bx.2.1) && decide (Q.Le bx.2.2 m) && decide (Q.Le (bx.1.2 * bx.1.2 + m * m) B) &&
  decide (Q.Le (invSucc (c2i 1)) A)

/-- **`α/2 ≤ log |ζ(2r + ih)| ≤ β/2` for every rational `r ∈ [p, q]`** from a certified box over `σ ∈ [σ₁, σ₂]`. -/
theorem piece_logbox {h : Q} {H : Nat} (hh1 : Q.Le 1 h) (hhH : Q.Le (Q.abs h) (mq H)) {sa sb : Q} {bx : ZBox}
    (hbox : ∀ {x : R}, R.Le (R.ofQ sa) x → R.Le x (R.ofQ sb) → ∀ {j S : Nat} (hs : ZStrip j ⟨x, R.ofQ h⟩)
      (hS : R.Le (norm ⟨x, R.ofQ h⟩) (R.ofQ (mq S))) (a : Apart ⟨x, R.ofQ h⟩ (ofR (R.ofQ 1))),
      InZB (zetaC j S ⟨x, R.ofQ h⟩ hs hS a) bx)
    {p q m A B α β : Q} (hc : pcChk sa sb p q m A B bx = true)
    (ha : R.Le (R.exp (R.ofQ α)) (R.ofQ A)) (hb : R.Le (R.ofQ B) (R.exp (R.ofQ β))) :
    ∀ r : Q, Q.Le p r → Q.Le r q →
      R.Le (R.ofQ (qhalf * α)) (logAbsU (zseg h H hh1 hhH) 1 (R.ofQ (qr 2 0) * R.ofQ r)) ∧
      R.Le (logAbsU (zseg h H hh1 hhH) 1 (R.ofQ (qr 2 0) * R.ofQ r)) (R.ofQ (qhalf * β)) := by
  simp only [pcChk, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨c1, c2⟩, c3⟩, c4⟩, c5⟩, c6⟩, c7⟩, c8⟩, c9⟩, c10⟩ := hc
  intro r hr1 hr2
  have h2 : Q.Le 0 (qr 2 0) := by decide
  have hx : R.Eqv (R.ofQ (qr 2 0) * R.ofQ r) (R.ofQ (qr 2 0 * r)) := ofQ_mulE _ _
  have h2R : R.Le (R.ofQ 0) (R.ofQ (qr 2 0)) := R.ofQ_le h2
  have r1 : R.Le (R.ofQ (qr 2 0 * p)) (R.ofQ (qr 2 0 * r)) := R.le_trans (R.le_of_eqv (ofQ_mulE' _ _))
    (R.le_trans (R.mul_le_mul_left' h2R (R.ofQ_le hr1)) (R.le_of_eqv hx))
  have r2 : R.Le (R.ofQ (qr 2 0 * r)) (R.ofQ (qr 2 0 * q)) := R.le_trans (R.le_of_eqv (R.eqv_symm hx))
    (R.le_trans (R.mul_le_mul_left' h2R (R.ofQ_le hr2)) (R.le_of_eqv (ofQ_mulE _ _)))
  have hcl : R.Eqv (R.clampQ (invSucc 1) s17 (R.ofQ (qr 2 0) * R.ofQ r)) (R.ofQ (qr 2 0 * r)) :=
    R.eqv_trans (R.clampQ_eqv (R.le_trans (R.le_trans (R.ofQ_le c3) r1) (R.le_of_eqv (R.eqv_symm hx)))
      (R.le_trans (R.le_of_eqv hx) (R.le_trans r2 (R.ofQ_le c4)))) hx
  have hz := hbox (x := R.clampQ (invSucc 1) s17 (R.ofQ (qr 2 0) * R.ofQ r))
    (R.le_trans (R.le_trans (R.ofQ_le c1) r1) (R.le_of_eqv (R.eqv_symm hcl)))
    (R.le_trans (R.le_of_eqv hcl) (R.le_trans r2 (R.ofQ_le c2)))
    (zsp_strip h _) (zsp_norm hhH _) (zsp_apart hh1 _)
  have hn := normSq_box hz c5 c7 c8
  exact logAbsU_enc (g := zseg h H hh1 hhH) c10 (R.le_trans (R.ofQ_le c6) hn.1) (R.le_trans hn.2 (R.ofQ_le c9)) ha hb

end Cx

end TDLean.Constructive

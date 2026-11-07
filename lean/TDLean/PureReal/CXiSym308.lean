/-
  TDLean.PureReal.CXiSym308 -- **H159: the symmetry halving of the zero count of `ξ`, with no axioms at all** (the
  parts of `TDLean.Constructive.CxXiSym` the height-308 chain uses).

  `ξ(2w)` is even about `w = 1/4` (`C.Xi_symm`), so its derivative is odd (**`C.Xid_symm`**) and the integrand
  `ξ'/ξ` of the zero count is odd (`C.wXi_odd`). On a rectangle symmetric under `w ↦ 1/2 − w`
  (`x₁ + x₂ = 1/2`, `y₁ + y₂ = 0`) the reflection `∫ₐᵇ g(c − u) du = ∫_{c−b}^{c−a} g` (`C.side_refl`) turns the top
  side into minus the bottom and the left into minus the right, so **`∮_{∂r} g = 2(∫_bottom g + ∫_right g)`** for
  every odd `g` (`C.rint_sym`).

  Guards: `TDLean/Audit/PureRealWave199.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CArgMul308
import TDLean.PureReal.CXiData
import TDLean.PureReal.CSubst
import TDLean.PureReal.CZetaCont

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

def pwsL : CE := .mul (.ofQ 2) (.add (.add (.add (.ofQ (invSucc 1)) (.neg (.var 0))) (.neg (.ofQ (invSucc 1))))
  (.add (.ofQ (invSucc 1)) (.neg (.var 0))))
def pwsR : CE := .neg (.mul (.ofQ 2) (.add (.add (.var 0) (.neg (.ofQ (invSucc 1)))) (.var 0)))

theorem pwd_sym_alg (w : C) : Eqv (ofR (R.ofQ 2) * (((hf + -w) + -hf) + (hf + -w))) (-(ofR (R.ofQ 2) * ((w + -hf) + w))) := by
  have e : Eqv (pwsL.toC [w]) (pwsR.toC [w]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def ncL : CE := .add (.mul (.neg (.var 0)) (.var 1)) (.mul (.var 2) (.neg (.var 3)))
def ncR : CE := .neg (.add (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))

theorem negcomb_alg (a b p d : C) : Eqv ((-a) * b + p * (-d)) (-(a * b + p * d)) := by
  have e : Eqv (ncL.toC [a, b, p, d]) (ncR.toC [a, b, p, d]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

theorem negneg_alg (a : C) : Eqv (-(-a)) a := by
  have e : Eqv ((CE.neg (.neg (.var 0))).toC [a]) ((CE.var 0).toC [a]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def sfL : CE := .add (.var 0) (.neg (.var 1))
def sfR : CE := .neg (.add (.var 1) (.neg (.var 0)))

theorem subflip_alg (a b : C) : Eqv (a + -b) (-(b + -a)) := by
  have e : Eqv (sfL.toC [a, b]) (sfR.toC [a, b]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def s4L : CE := .add (.add (.add (.var 0) (.var 1)) (.neg (.neg (.var 0)))) (.neg (.neg (.var 1)))
def s4R : CE := .add (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))

theorem sym4_alg (B V : C) : Eqv (B + V + -(-B) + -(-V)) ((B + V) + (B + V)) := by
  have e : Eqv (s4L.toC [B, V]) (s4R.toC [B, V]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

/-! ### `ξ'` is odd -/

theorem Pw_symm (w : C) : Eqv (Pw (hf + -w)) (Pw w) := mul_respects (eqv_refl _) (xi_sym_alg w)

theorem Lzd_symm (w : C) : Eqv (Lzd (hf + -w)) (-(Lzd w)) :=
  eqv_trans (add_respects (eqv_refl _) (neg_respects (Iw'_respects (fe_inv_alg w)))) (subflip_alg _ _)

/-- **`ξ'(1/2 − w) = −ξ'(w)`.** -/
theorem Xid_symm (w : C) : Eqv (Xid (hf + -w)) (-(Xid w)) :=
  eqv_trans (add_respects (mul_respects (pwd_sym_alg w) (Lz_symm w)) (mul_respects (Pw_symm w) (Lzd_symm w)))
    (negcomb_alg _ _ _ _)

/-- The integrand of the zero count is odd. -/
theorem wXi_odd (m : Nat) (w : C) : Eqv (wF Xi Xid m (hf + -w)) (-(wF Xi Xid m w)) :=
  eqv_trans (mul_respects (Xid_symm w) (kern_respects 0 0 m (Xi_symm w))) (neg_mul_alg _ _)

theorem wXi_respects (m : Nat) {a b : C} (h : Eqv a b) : Eqv (wF Xi Xid m a) (wF Xi Xid m b) :=
  mul_respects (Xid_respects h) (kern_respects 0 0 m (Xi_respects h))

/-! ### The reflection of one side -/

theorem qe1_alg (a b : Q) : Q.Eqv ((a + b) + -b) a := by pring
theorem qe2_alg (a b : Q) : Q.Eqv ((a + b) + -a) b := by pring

theorem q_end1 {a b c : Q} (h : Q.Eqv (a + b) c) : Q.Eqv (c - b) a :=
  Q.eqv_trans' (Q.add_respects (Q.eqv_symm' h) (Q.eqv_refl' _)) (qe1_alg a b)

theorem q_end2 {a b c : Q} (h : Q.Eqv (a + b) c) : Q.Eqv (c - a) b :=
  Q.eqv_trans' (Q.add_respects (Q.eqv_symm' h) (Q.eqv_refl' _)) (qe2_alg a b)

/-- `t ∈ [x₁, x₂]` gives `c − t ∈ [x₁, x₂]` when `x₁ + x₂ = c`. -/
theorem refl_bounds {x1 x2 c : Q} {t : R} (hs : R.Eqv (R.ofQ x1 + R.ofQ x2) (R.ofQ c)) (h1 : R.Le (R.ofQ x1) t)
    (h2 : R.Le t (R.ofQ x2)) : R.Le (R.ofQ x1) (R.ofQ c + -t) ∧ R.Le (R.ofQ c + -t) (R.ofQ x2) :=
  ⟨R.le_trans (R.le_of_eqv (RE.eqvQ [R.ofQ x1, R.ofQ x2] (e1 := .var 0) (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 1)))
      (by decide +kernel))) (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg h2)) (R.le_of_eqv (R.add_respects hs
        (R.eqv_refl _)))),
   R.le_trans (R.le_of_eqv (R.add_respects (R.eqv_symm hs) (R.eqv_refl _))) (R.le_trans (R.add_le_add (R.le_refl _)
     (R.neg_le_neg h1)) (R.le_of_eqv (RE.eqvQ [R.ofQ x1, R.ofQ x2] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0)))
       (e2 := .var 1) (by decide +kernel))))⟩

theorem refl_clamp {x1 x2 c : Q} {t : R} (hs : R.Eqv (R.ofQ x1 + R.ofQ x2) (R.ofQ c)) (h1 : R.Le (R.ofQ x1) t)
    (h2 : R.Le t (R.ofQ x2)) : R.Eqv (R.ofQ c + -R.clampQ x1 x2 t) (R.clampQ x1 x2 (R.ofQ c + -t)) :=
  R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects (R.clampQ_eqv h1 h2)))
    (R.eqv_symm (R.clampQ_eqv (refl_bounds hs h1 h2).1 (refl_bounds hs h1 h2).2))

theorem refl_const {a b c : Q} (hs : R.Eqv (R.ofQ a + R.ofQ b) (R.ofQ c)) : R.Eqv (R.ofQ c + -R.ofQ a) (R.ofQ b) :=
  R.eqv_trans (R.add_respects (R.eqv_symm hs) (R.eqv_refl _))
    (RE.eqvQ [R.ofQ a, R.ofQ b] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1) (by decide +kernel))

/-- **One side reflected**: if `H(q) = −G(c − q)` on `[a, b]` and `c − [a, b] = [a, b]`, then `∫ₐᵇ H = −∫ₐᵇ G`. -/
theorem side_refl {G H : R → C} {ω ωH : Nat → Nat} {M : Nat} (c : Q)
    (hGU : ∀ k x y, R.Le (R.abs (x + -y)) (R.ofQ (invSucc (ω k))) → R.Le (n1 (G x + -G y)) (R.ofQ (invSucc k)))
    (hG : UCI G M ω) (hH : UCI H M ωH) (hGe : ∀ x y, R.Eqv x y → Eqv (G x) (G y))
    {a b : Q} (hab : Q.Le a b) (ha : Q.Le (Q.abs a) (qn M)) (hb : Q.Le (Q.abs b) (qn M))
    (ea : Q.Eqv (c - b) a) (eb : Q.Eqv (c - a) b)
    (hHG : ∀ q, Q.Le a q → Q.Le q b → Eqv (H (R.ofQ q)) (-(G (R.ofQ c + -R.ofQ q)))) :
    Eqv (intI H hH ha hb) (-(intI G hG ha hb)) := by
  have hGr : UCI (fun u => G (R.ofQ c + -u)) M ω := fun k x y _ _ h => hGU k _ _ (R.le_trans (R.le_of_eqv
    (R.eqv_trans (R.abs_respects (RE.eqvQ [R.ofQ c, x, y]
      (e1 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.add (.var 0) (.neg (.var 2)))))
      (e2 := .neg (.add (.var 1) (.neg (.var 2)))) (by decide +kernel))) (R.abs_neg_eqv _))) h)
  have ha' : Q.Le (Q.abs (c - b)) (qn M) := Q.le_of_eqv_of_le (Q.abs_respects (Q.eqv_symm' ea)) ha
  have hb' : Q.Le (Q.abs (c - a)) (qn M) := Q.le_of_eqv_of_le (Q.abs_respects (Q.eqv_symm' eb)) hb
  have r := intI_refl c hG hGr hGe hab ha hb ha' hb'
  have en := intI_endpoints hG hG hGe ea eb ha' hb' ha hb
  have hn := intI_neg hGr (uci_neg hGr) ha hb
  exact eqv_trans (intI_congr_on hH (uci_neg hGr) ha hb ha hb hab hHG) (eqv_trans hn (neg_respects (eqv_trans r en)))

/-! ### The symmetric rectangle -/

/-- The bottom side `∫ g(x + iy₁) dx`. -/
abbrev rBot {g : C → C} {r : Rct} {ω : Nat → Nat} (hF : UCS r.In g ω) {M : Nat} (hM : r.Bd M) : C :=
  intI (fun t => g (hp r.y1 r.x1 r.x2 t)) (hp_uci hF (Q.le_refl _) (Q.le_of_lt' r.hy) M) hM.x1 hM.x2

/-- The right side `∫ g(x₂ + iy) i dy`. -/
abbrev rRgt {g : C → C} {r : Rct} {ω : Nat → Nat} (hF : UCS r.In g ω) {M : Nat} (hM : r.Bd M) : C :=
  intI (fun t => g (vp r.x2 r.y1 r.y2 t) * I) (vp_uci hF (Q.le_of_lt' r.hx) (Q.le_refl _) M) hM.y1 hM.y2

theorem hp_respects (y a b : Q) {t t' : R} (h : R.Eqv t t') : Eqv (hp y a b t) (hp y a b t') :=
  ⟨R.clampQ_respects a b h, R.eqv_refl _⟩

theorem vp_respects (x a b : Q) {t t' : R} (h : R.Eqv t t') : Eqv (vp x a b t) (vp x a b t') :=
  ⟨R.eqv_refl _, R.clampQ_respects a b h⟩

/-- `g(z) = −g(1/2 − z)` from oddness. -/
theorem odd_flip {g : C → C} (hodd : ∀ z, Eqv (g (hf + -z)) (-(g z))) (hge : ∀ a b, Eqv a b → Eqv (g a) (g b))
    {z z' : C} (e : Eqv (hf + -z) z') : Eqv (g z) (-(g z')) :=
  eqv_symm (eqv_trans (neg_respects (eqv_trans (hge _ _ (eqv_symm e)) (hodd z))) (negneg_alg _))

theorem hp_refl {r : Rct} (hx : R.Eqv (R.ofQ r.x1 + R.ofQ r.x2) (R.ofQ (invSucc 1)))
    (hy : R.Eqv (R.ofQ r.y2 + R.ofQ r.y1) (R.ofQ 0)) {q : Q} (h1 : Q.Le r.x1 q) (h2 : Q.Le q r.x2) :
    Eqv (hf + -hp r.y2 r.x1 r.x2 (R.ofQ q)) (hp r.y1 r.x1 r.x2 (R.ofQ (invSucc 1) + -R.ofQ q)) :=
  ⟨refl_clamp hx (R.ofQ_le h1) (R.ofQ_le h2), refl_const hy⟩

theorem vp_refl {r : Rct} (hx : R.Eqv (R.ofQ r.x1 + R.ofQ r.x2) (R.ofQ (invSucc 1)))
    (hy : R.Eqv (R.ofQ r.y1 + R.ofQ r.y2) (R.ofQ 0)) {q : Q} (h1 : Q.Le r.y1 q) (h2 : Q.Le q r.y2) :
    Eqv (hf + -vp r.x1 r.y1 r.y2 (R.ofQ q)) (vp r.x2 r.y1 r.y2 (R.ofQ 0 + -R.ofQ q)) :=
  ⟨refl_const hx, refl_clamp hy (R.ofQ_le h1) (R.ofQ_le h2)⟩

theorem hp_gu {g : C → C} {r : Rct} {ω : Nat → Nat} (hF : UCS r.In g ω) :
    ∀ k x y, R.Le (R.abs (x + -y)) (R.ofQ (invSucc (ω k))) →
      R.Le (n1 (g (hp r.y1 r.x1 r.x2 x) + -g (hp r.y1 r.x1 r.x2 y))) (R.ofQ (invSucc k)) :=
  fun k x y h => hF k _ _ (hp_in r (Q.le_refl _) (Q.le_of_lt' r.hy) x)
    (hp_in r (Q.le_refl _) (Q.le_of_lt' r.hy) y) (R.le_trans (n1_hp_sub _ _ _ x y) h)

theorem vp_gu {g : C → C} {r : Rct} {ω : Nat → Nat} (hF : UCS r.In g ω) :
    ∀ k x y, R.Le (R.abs (x + -y)) (R.ofQ (invSucc (ω k))) →
      R.Le (n1 (g (vp r.x2 r.y1 r.y2 x) * I + -(g (vp r.x2 r.y1 r.y2 y) * I))) (R.ofQ (invSucc k)) :=
  fun k x y h => R.le_trans (R.le_of_eqv_of_le (n1_respects (mulI_alg _ _))
    (n1_mul_I _)) (hF k _ _ (vp_in r (Q.le_of_lt' r.hx) (Q.le_refl _) x)
      (vp_in r (Q.le_of_lt' r.hx) (Q.le_refl _) y) (R.le_trans (n1_vp_sub _ _ _ x y) h))

theorem tside_refl {g : C → C} {r : Rct} {ω : Nat → Nat} (hF : UCS r.In g ω) {M : Nat} (hM : r.Bd M)
    (hx : Q.Eqv (r.x1 + r.x2) (invSucc 1)) (hy : R.Eqv (R.ofQ r.y2 + R.ofQ r.y1) (R.ofQ 0))
    (hodd : ∀ z, Eqv (g (hf + -z)) (-(g z))) (hge : ∀ a b, Eqv a b → Eqv (g a) (g b)) :
    Eqv (intI (fun t => g (hp r.y2 r.x1 r.x2 t)) (hp_uci hF (Q.le_of_lt' r.hy) (Q.le_refl _) M) hM.x1 hM.x2)
      (-rBot hF hM) :=
  side_refl (invSucc 1) (hp_gu hF) _ _ (fun _ _ h => hge _ _ (hp_respects _ _ _ h)) (Q.le_of_lt' r.hx) _ _
    (q_end1 hx) (q_end2 hx) fun _ h1 h2 => odd_flip hodd hge (hp_refl (R.eqv_trans R.ofQ_add (R.ofQ_eqv hx)) hy h1 h2)

theorem lside_refl {g : C → C} {r : Rct} {ω : Nat → Nat} (hF : UCS r.In g ω) {M : Nat} (hM : r.Bd M)
    (hx : R.Eqv (R.ofQ r.x1 + R.ofQ r.x2) (R.ofQ (invSucc 1))) (hy : Q.Eqv (r.y1 + r.y2) 0)
    (hodd : ∀ z, Eqv (g (hf + -z)) (-(g z))) (hge : ∀ a b, Eqv a b → Eqv (g a) (g b)) :
    Eqv (intI (fun t => g (vp r.x1 r.y1 r.y2 t) * I) (vp_uci hF (Q.le_refl _) (Q.le_of_lt' r.hx) M) hM.y1 hM.y2)
      (-rRgt hF hM) :=
  side_refl 0 (vp_gu hF) _ _ (fun _ _ h => mul_respects (hge _ _ (vp_respects _ _ _ h)) (eqv_refl _))
    (Q.le_of_lt' r.hy) _ _ (q_end1 hy) (q_end2 hy) fun _ h1 h2 => eqv_trans (mul_respects
      (odd_flip hodd hge (vp_refl hx (R.eqv_trans R.ofQ_add (R.ofQ_eqv hy)) h1 h2)) (eqv_refl _)) (neg_mul_alg _ _)

/-- **`∮_{∂r} g = 2(∫_bottom + ∫_right)`** for `g` odd about `1/4` on a rectangle symmetric under `w ↦ 1/2 − w`. -/
theorem rint_sym {g : C → C} {r : Rct} {ω : Nat → Nat} (hF : UCS r.In g ω) {M : Nat} (hM : r.Bd M)
    (hx : Q.Eqv (r.x1 + r.x2) (invSucc 1)) (hy : Q.Eqv (r.y1 + r.y2) 0)
    (hodd : ∀ z, Eqv (g (hf + -z)) (-(g z))) (hge : ∀ a b, Eqv a b → Eqv (g a) (g b)) :
    Eqv (rint g r hF hM) ((rBot hF hM + rRgt hF hM) + (rBot hF hM + rRgt hF hM)) := by
  have hyR' : R.Eqv (R.ofQ r.y2 + R.ofQ r.y1) (R.ofQ 0) :=
    R.eqv_trans (RE.eqvQ [R.ofQ r.y1, R.ofQ r.y2] (e1 := .add (.var 1) (.var 0)) (e2 := .add (.var 0) (.var 1))
      (by decide +kernel)) (R.eqv_trans R.ofQ_add (R.ofQ_eqv hy))
  have hT := tside_refl hF hM hx hyR' hodd hge
  have hL := lside_refl hF hM (R.eqv_trans R.ofQ_add (R.ofQ_eqv hx)) hy hodd hge
  unfold rint
  exact eqv_trans (add_respects (add_respects (add_respects (eqv_refl _) (eqv_refl _)) (neg_respects hT))
    (neg_respects hL)) (sym4_alg _ _)

end C

end TDLean.PureReal

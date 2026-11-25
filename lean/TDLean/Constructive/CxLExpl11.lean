/-
  TDLean.Constructive.CxLExpl11 -- **W1379: the explicit formula for `L(s, χ)` on one symmetric rectangle** (move 21,
  explicit formula, step E5).

  UNCONDITIONAL. The zero side (`Cx.windh_exact_lam`, W1364) and the contour symmetry (`Cx.windh_sym_lam`, W1371;
  odd case W1373) are about the same integral `∮_{∂r} h Λ′/Λ` (`Cx.windh` at kernel index `2(2c+1)+2`), so for an
  entire weight `h` with `h(a − w) = h(w)` and a rectangle symmetric about the centre of the functional equation
  (`a = 1/2`, centre `1/4`, even `χ`; `a = 3/2`, centre `3/4`, odd `χ`) on whose boundary `|Λ| ≥ 1/(c+1)`, with
  winding number `2πi n` and `n` listed separated zeros `ρ_i`:
  * **`Cx.expl_rect_lam`** (even `χ`, `ε = 1`) and **`Cx.expl_rect_lamO`** (odd `χ`, `ε = 1`):
    **`2πi Σ_{i<n} h(ρ_i) = 2·(∫_{bottom} h Λ′/Λ + ∫_{right} h Λ′/Λ)`**, the edges written with the abbreviations
    `Cx.edgeBot`, `Cx.edgeRt`;
  * instances mod 5, 8 (even) and mod 3, 4 (odd).
  On the right edge the integrand is the arithmetic one `h·(log(N/π) + ψ − 2Σ χ(n)Λ(n)n^{−s})` pointwise
  (`Cx.wFh_arith`, W1372); the bottom edge is where the good lines of W1378 enter. Nothing about where the zeros
  are; GRH is not touched.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLExpl10

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The bottom edge `∫_{x₁}^{x₂} h F′ kern(F) (t + i y₁) dt` of the weighted winding integral. -/
abbrev edgeBot {h h' F F' : Cx → Cx} (E : Ent h h') (G : Ent F F') {r : Rct} {M : Nat} (hM : r.Bd M) (m : Nat) :
    Cx :=
  intI (fun t => wFh h F F' m (hp r.y1 r.x1 r.x2 t))
    (hp_uci (ucs_wFh (E.holo hM) (G.holo hM) m).2 (Q.le_refl _) (Q.le_of_lt r.hy) M) hM.x1 hM.x2

/-- The right edge `∫_{y₁}^{y₂} h F′ kern(F) (x₂ + i t) · i dt` of the weighted winding integral. -/
abbrev edgeRt {h h' F F' : Cx → Cx} (E : Ent h h') (G : Ent F F') {r : Rct} {M : Nat} (hM : r.Bd M) (m : Nat) :
    Cx :=
  intI (fun t => wFh h F F' m (vp r.x2 r.y1 r.y2 t) * cI)
    (vp_uci (ucs_wFh (E.holo hM) (G.holo hM) m).2 (Q.le_of_lt r.hx) (Q.le_refl _) M) hM.y1 hM.y2

section Even

variable (P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1)
  (hε : Eqv (epsT P v) (ofR (R.ofQ 1))) {h h' : Cx → Cx} (E : Ent h h') (hh : ∀ z, Eqv (h (hf + -z)) (h z))

include hε hh in
/-- **The explicit formula for `L(s, χ)`, `χ` even real, on one rectangle symmetric about `1/4`**:
`2πi Σ h(ρ) = 2·(bottom + right)`. -/
theorem expl_rect_lam {r : Rct} (hxs : Q.Eqv (invSucc 1 - r.x2) r.x1) (hxs' : Q.Eqv (invSucc 1 - r.x1) r.x2)
    (hys : Q.Eqv (0 - r.y2) r.y1) (hys' : Q.Eqv (0 - r.y1) r.y2) {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M)
    {x0 y0 : Q} {K : Nat} (hin : ∀ z, r.In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (K + 1) * invSucc 3)))
    {A : Nat} (n : Nat) {MB : Nat} (hMB : (bigSq x0 y0 (4 * pw32 n K - 1)).Bd MB)
    (zs : Nat → ZPt r M) (h0s : ∀ i, i < n → Eqv (LamE P v hb (zs i).z) (ofR (R.ofQ 0)))
    (hap : ∀ i j, i < n → j < n → i ≠ j → R.Le (R.ofQ (invSucc A)) (norm ((zs i).z + -(zs j).z)))
    {c : Nat} (hlow : BdLowF r (LamE P v hb) c)
    (hn : Eqv (windI ((lamEnt P v hb).holo hM) (2 * (2 * c + 1) + 1 + 1) hM) (c2pi * ofR (R.ofQ (mq n)))) :
    Eqv (c2pi * sumW h zs n)
      ((edgeBot E (lamEnt P v hb) hM (2 * (2 * c + 1) + 1 + 1) + edgeRt E (lamEnt P v hb) hM (2 * (2 * c + 1) + 1 + 1)) +
       (edgeBot E (lamEnt P v hb) hM (2 * (2 * c + 1) + 1 + 1) + edgeRt E (lamEnt P v hb) hM (2 * (2 * c + 1) + 1 + 1))) :=
  eqv_trans (eqv_symm (windh_exact_lam P v hb hM hM1 hin (E.holo hM) n hMB (E.holo hMB) zs h0s hap hlow hn))
    (windh_sym_lam P v hb hε E hh hxs hxs' hys hys' hM _)

end Even

section Odd

variable (P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1)
  (hε : Eqv (epsO P v) (ofR (R.ofQ 1))) {h h' : Cx → Cx} (E : Ent h h') (hh : ∀ z, Eqv (h (hf3 + -z)) (h z))

include hε hh in
/-- **The explicit formula for `L(s, χ)`, `χ` odd real, on one rectangle symmetric about `3/4`**:
`2πi Σ h(ρ) = 2·(bottom + right)`. -/
theorem expl_rect_lamO {r : Rct} (hxs : Q.Eqv (mq 3 * invSucc 1 - r.x2) r.x1)
    (hxs' : Q.Eqv (mq 3 * invSucc 1 - r.x1) r.x2)
    (hys : Q.Eqv (0 - r.y2) r.y1) (hys' : Q.Eqv (0 - r.y1) r.y2) {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M)
    {x0 y0 : Q} {K : Nat} (hin : ∀ z, r.In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (K + 1) * invSucc 3)))
    {A : Nat} (n : Nat) {MB : Nat} (hMB : (bigSq x0 y0 (4 * pw32 n K - 1)).Bd MB)
    (zs : Nat → ZPt r M) (h0s : ∀ i, i < n → Eqv (LamOE P v hb (zs i).z) (ofR (R.ofQ 0)))
    (hap : ∀ i j, i < n → j < n → i ≠ j → R.Le (R.ofQ (invSucc A)) (norm ((zs i).z + -(zs j).z)))
    {c : Nat} (hlow : BdLowF r (LamOE P v hb) c)
    (hn : Eqv (windI ((lamOEnt P v hb).holo hM) (2 * (2 * c + 1) + 1 + 1) hM) (c2pi * ofR (R.ofQ (mq n)))) :
    Eqv (c2pi * sumW h zs n)
      ((edgeBot E (lamOEnt P v hb) hM (2 * (2 * c + 1) + 1 + 1) +
          edgeRt E (lamOEnt P v hb) hM (2 * (2 * c + 1) + 1 + 1)) +
       (edgeBot E (lamOEnt P v hb) hM (2 * (2 * c + 1) + 1 + 1) +
          edgeRt E (lamOEnt P v hb) hM (2 * (2 * c + 1) + 1 + 1))) :=
  eqv_trans (eqv_symm (windh_exact_lamO P v hb hM hM1 hin (E.holo hM) n hMB (E.holo hMB) zs h0s hap hlow hn))
    (windh_sym_lamO P v hb hε E hh hxs hxs' hys hys' hM _)

end Odd

/-! ## Instances -/

section Inst

variable {h h' : Cx → Cx} {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M)
  {x0 y0 : Q} {K : Nat} (hin : ∀ z, r.In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (K + 1) * invSucc 3)))
  {A : Nat} (n : Nat) {MB : Nat} (hMB : (bigSq x0 y0 (4 * pw32 n K - 1)).Bd MB)
  (zs : Nat → ZPt r M)
  (hap : ∀ i j, i < n → j < n → i ≠ j → R.Le (R.ofQ (invSucc A)) (norm ((zs i).z + -(zs j).z)))
  (hys : Q.Eqv (0 - r.y2) r.y1) (hys' : Q.Eqv (0 - r.y1) r.y2) {c : Nat}

include hM1 hin hMB hap hys hys' in
/-- **The explicit formula for `χ` mod 5 on one rectangle.** -/
theorem expl_rect_chi5 (E : Ent h h') (hh : ∀ z, Eqv (h (hf + -z)) (h z))
    (hxs : Q.Eqv (invSucc 1 - r.x2) r.x1) (hxs' : Q.Eqv (invSucc 1 - r.x1) r.x2)
    (h0s : ∀ i, i < n → Eqv (LamE 4 chi5v chi5_bd (zs i).z) (ofR (R.ofQ 0)))
    (hlow : BdLowF r (LamE 4 chi5v chi5_bd) c)
    (hn : Eqv (windI ((lamEnt 4 chi5v chi5_bd).holo hM) (2 * (2 * c + 1) + 1 + 1) hM) (c2pi * ofR (R.ofQ (mq n)))) :
    Eqv (c2pi * sumW h zs n)
      ((edgeBot E (lamEnt 4 chi5v chi5_bd) hM (2 * (2 * c + 1) + 1 + 1) +
          edgeRt E (lamEnt 4 chi5v chi5_bd) hM (2 * (2 * c + 1) + 1 + 1)) +
       (edgeBot E (lamEnt 4 chi5v chi5_bd) hM (2 * (2 * c + 1) + 1 + 1) +
          edgeRt E (lamEnt 4 chi5v chi5_bd) hM (2 * (2 * c + 1) + 1 + 1))) :=
  expl_rect_lam 4 chi5v chi5_bd eps_one_chi5' E hh hxs hxs' hys hys' hM hM1 hin n hMB zs h0s hap hlow hn

include hM1 hin hMB hap hys hys' in
/-- **The explicit formula for `χ` mod 8 on one rectangle.** -/
theorem expl_rect_chi8 (E : Ent h h') (hh : ∀ z, Eqv (h (hf + -z)) (h z))
    (hxs : Q.Eqv (invSucc 1 - r.x2) r.x1) (hxs' : Q.Eqv (invSucc 1 - r.x1) r.x2)
    (h0s : ∀ i, i < n → Eqv (LamE 7 chi8av chi8a_bd (zs i).z) (ofR (R.ofQ 0)))
    (hlow : BdLowF r (LamE 7 chi8av chi8a_bd) c)
    (hn : Eqv (windI ((lamEnt 7 chi8av chi8a_bd).holo hM) (2 * (2 * c + 1) + 1 + 1) hM)
      (c2pi * ofR (R.ofQ (mq n)))) :
    Eqv (c2pi * sumW h zs n)
      ((edgeBot E (lamEnt 7 chi8av chi8a_bd) hM (2 * (2 * c + 1) + 1 + 1) +
          edgeRt E (lamEnt 7 chi8av chi8a_bd) hM (2 * (2 * c + 1) + 1 + 1)) +
       (edgeBot E (lamEnt 7 chi8av chi8a_bd) hM (2 * (2 * c + 1) + 1 + 1) +
          edgeRt E (lamEnt 7 chi8av chi8a_bd) hM (2 * (2 * c + 1) + 1 + 1))) :=
  expl_rect_lam 7 chi8av chi8a_bd eps_one_chi8a' E hh hxs hxs' hys hys' hM hM1 hin n hMB zs h0s hap hlow hn

include hM1 hin hMB hap hys hys' in
/-- **The explicit formula for `χ` mod 3 on one rectangle.** -/
theorem expl_rect_chi3 (E : Ent h h') (hh : ∀ z, Eqv (h (hf3 + -z)) (h z))
    (hxs : Q.Eqv (mq 3 * invSucc 1 - r.x2) r.x1) (hxs' : Q.Eqv (mq 3 * invSucc 1 - r.x1) r.x2)
    (h0s : ∀ i, i < n → Eqv (LamOE 2 chi3v chi3_bd (zs i).z) (ofR (R.ofQ 0)))
    (hlow : BdLowF r (LamOE 2 chi3v chi3_bd) c)
    (hn : Eqv (windI ((lamOEnt 2 chi3v chi3_bd).holo hM) (2 * (2 * c + 1) + 1 + 1) hM)
      (c2pi * ofR (R.ofQ (mq n)))) :
    Eqv (c2pi * sumW h zs n)
      ((edgeBot E (lamOEnt 2 chi3v chi3_bd) hM (2 * (2 * c + 1) + 1 + 1) +
          edgeRt E (lamOEnt 2 chi3v chi3_bd) hM (2 * (2 * c + 1) + 1 + 1)) +
       (edgeBot E (lamOEnt 2 chi3v chi3_bd) hM (2 * (2 * c + 1) + 1 + 1) +
          edgeRt E (lamOEnt 2 chi3v chi3_bd) hM (2 * (2 * c + 1) + 1 + 1))) :=
  expl_rect_lamO 2 chi3v chi3_bd epsO_one_chi3 E hh hxs hxs' hys hys' hM hM1 hin n hMB zs h0s hap hlow hn

include hM1 hin hMB hap hys hys' in
/-- **The explicit formula for `χ` mod 4 on one rectangle.** -/
theorem expl_rect_chi4 (E : Ent h h') (hh : ∀ z, Eqv (h (hf3 + -z)) (h z))
    (hxs : Q.Eqv (mq 3 * invSucc 1 - r.x2) r.x1) (hxs' : Q.Eqv (mq 3 * invSucc 1 - r.x1) r.x2)
    (h0s : ∀ i, i < n → Eqv (LamOE 3 chi4v chi4_bd (zs i).z) (ofR (R.ofQ 0)))
    (hlow : BdLowF r (LamOE 3 chi4v chi4_bd) c)
    (hn : Eqv (windI ((lamOEnt 3 chi4v chi4_bd).holo hM) (2 * (2 * c + 1) + 1 + 1) hM)
      (c2pi * ofR (R.ofQ (mq n)))) :
    Eqv (c2pi * sumW h zs n)
      ((edgeBot E (lamOEnt 3 chi4v chi4_bd) hM (2 * (2 * c + 1) + 1 + 1) +
          edgeRt E (lamOEnt 3 chi4v chi4_bd) hM (2 * (2 * c + 1) + 1 + 1)) +
       (edgeBot E (lamOEnt 3 chi4v chi4_bd) hM (2 * (2 * c + 1) + 1 + 1) +
          edgeRt E (lamOEnt 3 chi4v chi4_bd) hM (2 * (2 * c + 1) + 1 + 1))) :=
  expl_rect_lamO 3 chi4v chi4_bd epsO_one_chi4 E hh hxs hxs' hys hys' hM hM1 hin n hMB zs h0s hap hlow hn

end Inst

end Cx

end TDLean.Constructive

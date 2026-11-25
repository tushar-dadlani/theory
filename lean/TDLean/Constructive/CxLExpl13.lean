/-
  TDLean.Constructive.CxLExpl13 -- **W1381: the top edge from the bottom edge** (move 21, explicit formula, step
  E5c-ii).

  UNCONDITIONAL. On a rectangle symmetric about the centre `a/2` of the functional equation `F(a − w) = F(w)`, the
  reflection `w ↦ a − w` maps the bottom edge onto the top edge (`Re`: `[x₁, x₂] → [x₁, x₂]`, `Im`: `y₁ → −y₁ = y₂`):
  * **`Cx.top_of_bot`**: a lower bound for `|F|` along the bottom edge gives the same along the top edge;
  * **`Cx.bdlow_lam_bot`**, **`Cx.bdlow_lamO_bot`**: the boundary hypothesis `BdLowF r Λ c` of the explicit formula
    (`Cx.expl_rect_lam`, W1379) from a lower bound along the **bottom edge alone** (W1380 supplies the vertical
    edges), for even and odd real `χ`.
  So one good line (W1378) placed on the bottom edge discharges the whole boundary hypothesis.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLExpl12

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **The top edge from the bottom edge** under `F(a − w) = F(w)`, on a rectangle symmetric about `a/2`. -/
theorem top_of_bot {F : Cx → Cx} (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b)) (a : Q)
    (hrefl : ∀ z, Eqv (F (ofR (R.ofQ a) + -z)) (F z)) {r : Rct} (hxs : Q.Eqv (a - r.x2) r.x1)
    (hxs' : Q.Eqv (a - r.x1) r.x2) (hys : Q.Eqv (0 - r.y2) r.y1) {c : Nat}
    (hbot : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (F (hp r.y1 r.x1 r.x2 t)))) (t : R) :
    R.Le (R.ofQ (invSucc c)) (norm (F (hp r.y2 r.x1 r.x2 t))) := by
  have hu1 : R.Le (R.ofQ r.x1) (R.ofQ a + -R.clampQ r.x1 r.x2 t) :=
    R.le_trans (R.le_of_eqv (R.eqv_trans (R.ofQ_eqv (Q.eqv_symm hxs)) (ofQ_subL _ _)))
      (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.clampQ_hi (Q.le_of_lt r.hx) t)))
  have hu2 : R.Le (R.ofQ a + -R.clampQ r.x1 r.x2 t) (R.ofQ r.x2) :=
    R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.clampQ_lo _ _ t)))
      (R.le_of_eqv (R.eqv_symm (R.eqv_trans (R.ofQ_eqv (Q.eqv_symm hxs')) (ofQ_subL _ _))))
  have he : Eqv (ofR (R.ofQ a) + -hp r.y2 r.x1 r.x2 t) (hp r.y1 r.x1 r.x2 (R.ofQ a + -R.clampQ r.x1 r.x2 t)) :=
    ⟨R.eqv_symm (R.clampQ_eqv hu1 hu2),
     R.eqv_symm (R.eqv_trans (R.ofQ_eqv (Q.eqv_symm hys)) (ofQ_subL _ _))⟩
  exact R.le_of_le_of_eqv (hbot _) (norm_respects (eqv_trans (hFe (eqv_symm he)) (hrefl _)))

section Even

variable (P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1)
  (h0 : v 0 = 0) (hz : chIsum (fun r => vN P v (r + 1)) P = 0)
  (hev : ∀ r, r < P → v (P - r) = v (r + 1))
  (hfib : ∀ m, m < P + 1 → ∀ t, t < P + 1 → fibZ v (fun r => (m * r) % (P + 1)) (P + 1) t = v m * v t)
  (hneg : ∀ m, m < P + 1 → v ((P * m) % (P + 1)) = v m)
  (hcm : LchCM (aN P v)) (h1 : Eqv (aN P v 0) (ofR (R.ofQ 1))) (hε : Eqv (epsT P v) (ofR (R.ofQ 1)))

include h0 hz hev hfib hneg hcm h1 hε in
/-- **The boundary hypothesis from the bottom edge alone** (even `χ`, rectangle symmetric about `1/4`). -/
theorem bdlow_lam_bot {r : Rct} {M j c : Nat} (hM : r.Bd M) (hxs : Q.Eqv (invSucc 1 - r.x2) r.x1)
    (hxs' : Q.Eqv (invSucc 1 - r.x1) r.x2) (hys : Q.Eqv (0 - r.y2) r.y1)
    (hx2 : Q.Le (sigP j + invSucc (2 * j + 1)) r.x2) (hc : lamKu P j (cxM hf + (M + M)) ≤ c)
    (hbot : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (LamE P v hb (hp r.y1 r.x1 r.x2 t)))) :
    BdLowF r (LamE P v hb) c :=
  bdlow_lam P v hb h0 hz hev hfib hneg hcm h1 hε hM hxs' hx2 hc hbot
    (top_of_bot (lamEnt P v hb).eF (invSucc 1) (lamE_refl P v hb hε) hxs hxs' hys hbot)

end Even

section Odd

variable (P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1)
  (h0 : v 0 = 0) (hodd : ∀ r, r < P → v (P - r) = -v (r + 1))
  (hfib : ∀ m, m < P + 1 → ∀ t, t < P + 1 → fibZ v (fun r => (m * r) % (P + 1)) (P + 1) t = v m * v t)
  (hnegO : ∀ m, m < P + 1 → v ((P * m) % (P + 1)) = -v m)
  (hcm : LchCM (aN P v)) (h1 : Eqv (aN P v 0) (ofR (R.ofQ 1))) (hε : Eqv (epsO P v) (ofR (R.ofQ 1)))

include h0 hodd hfib hnegO hcm h1 hε in
/-- **The boundary hypothesis from the bottom edge alone** (odd `χ`, rectangle symmetric about `3/4`). -/
theorem bdlow_lamO_bot {r : Rct} {M j c : Nat} (hM : r.Bd M) (hxs : Q.Eqv (mq 3 * invSucc 1 - r.x2) r.x1)
    (hxs' : Q.Eqv (mq 3 * invSucc 1 - r.x1) r.x2) (hys : Q.Eqv (0 - r.y2) r.y1)
    (hx2 : Q.Le (SigO j) r.x2) (hc : lamKu P j (cxM hf3 + (M + M)) ≤ c)
    (hbot : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (LamOE P v hb (hp r.y1 r.x1 r.x2 t)))) :
    BdLowF r (LamOE P v hb) c :=
  bdlow_lamO P v hb h0 hodd hfib hnegO hcm h1 hε hM hxs' hx2 hc hbot
    (top_of_bot (lamOEnt P v hb).eF (mq 3 * invSucc 1) (lamOE_refl P v hb hε) hxs hxs' hys hbot)

end Odd

end Cx

end TDLean.Constructive

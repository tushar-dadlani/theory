/-
  TDLean.Constructive.CxLExpl12 -- **W1380: a uniform lower bound for `Λ(s, χ)` on the half-plane of absolute
  convergence** (move 21, explicit formula, step E5c-i).

  UNCONDITIONAL. The apartness `Cx.lamE_apart` (W1369) has a rate built from three witnesses: `e^{−wc}` (rate from
  `‖w‖ ≤ S`), `L(2w, χ)` (Euler product, rate `zKe j`) and `Γ(w)`; only the last (`Cx.gaJL`) used the
  representation-dependent bound `cxM (w·1)`. Here:
  * `Cx.gaJLu`: `Γ(w)` apart from `0` with a rate depending on `S` only;
  * **`Cx.lamE_low`** (even `χ`) and **`Cx.lamOE_low`** (odd `χ`): **`|Λ(w)| ≥ 1/(K+1)`** for every `w` with
    `Re w ≥ σ_j` and `‖w‖ ≤ S + 1`, with one `K = lamKu P j S` for all of them;
  * `Cx.lamE_low_rt`/`Cx.lamE_low_lf` (and the odd `Cx.lamOE_low_rt`/`_lf`): the bound along the right edge
    `Re w = x₂ ≥ σ_j` of a rectangle and, by `Λ(a − w) = Λ(w)`, along its reflected left edge;
  * **`Cx.bdlow_lam`**, **`Cx.bdlow_lamO`**: the boundary hypothesis `BdLowF r Λ c` of the explicit formula from
    lower bounds on the two horizontal edges alone, for any `c ≥ K`.
  This is the lower bound the explicit formula `Cx.expl_rect_lam` (W1379) needs on the right edge of the rectangle
  (and, by the functional equation, on the left edge); the horizontal edges take theirs from the good lines (W1378).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLExpl11

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **`Γ(w)` is apart from `0`** on `Re w ≥ 1/(j+1)`, `‖w‖ ≤ S`, with a rate depending on `S` only. -/
def gaJLu {j S : Nat} {w : Cx} (hs : ZStrip j w) (hS : R.Le (norm w) (R.ofQ (mq S))) : Apart0 (Gam j S w hs hS) :=
  have h3 : ZStrip 3 (shK w 1) := R.le_trans (R.ofQ_le (by decide))
    (shK_re_mq (R.le_trans (R.ofQ_le (invSucc_nonneg j)) hs) 1)
  apart_div (y := wprodK w 1) (B := S * 1) (bd_mul hS norm_one_le) ((gaA h3 (shK_norm hS 1)).congr
    (eqv_trans (Gam_resp (eqv_refl _) h3 (shK_norm hS 1) (R.le_trans hs (shK_re w 1)) (shK_norm hS 1))
      (Gam_shift hs hS 1)))

/-- The uniform rate: `|Λ(w)| ≥ 1/(lamKu + 1)` on `Re w ≥ σ_j`, `‖w‖ ≤ S + 1`. -/
abbrev lamKu (P j S : Nat) : Nat :=
  2 * (2 * eB ((S + 1) * cxM (cPN P)) + 1) *
    (2 * ((GLA (S + 1 + 1) + 1) * ((S + 1) * 1) + 1) * (2 * (zKe j + 1)))

/-- `a − b` as a real sum. -/
theorem ofQ_subL (a b : Q) : R.Eqv (R.ofQ (a - b)) (R.ofQ a + -R.ofQ b) :=
  RE.eqv [] (e1 := .const (a - b)) (e2 := .add (.const a) (.neg (.const b))) fun _ => by
    simp only [RE.ev, Q.sub_def]; exact Q.eqv_refl _

section Even

variable (P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1)
  (h0 : v 0 = 0) (hz : chIsum (fun r => vN P v (r + 1)) P = 0)
  (hev : ∀ r, r < P → v (P - r) = v (r + 1))
  (hfib : ∀ m, m < P + 1 → ∀ t, t < P + 1 → fibZ v (fun r => (m * r) % (P + 1)) (P + 1) t = v m * v t)
  (hneg : ∀ m, m < P + 1 → v ((P * m) % (P + 1)) = v m)
  (hcm : LchCM (aN P v)) (h1 : Eqv (aN P v 0) (ofR (R.ofQ 1))) (hε : Eqv (epsT P v) (ofR (R.ofQ 1)))

include h0 hz hev hfib hneg hcm h1 in
/-- **A uniform lower bound for `Λ(s, χ)`, `χ` even real, on the half-plane of absolute convergence.** -/
theorem lamE_low {j S : Nat} {w : Cx} (hw : LDr j (S + 1) w) :
    R.Le (R.ofQ (invSucc (lamKu P j S))) (norm (LamE P v hb w)) :=
  ((apart_of_inv (PL_inv (aN_bd P v hb) j (cPN P) (S + 1) hw (lamWE P hw) (gaJLu (LDr_gd hw).1 (LDr_gd hw).2)
      (lamWZ P v hb hcm h1 hw))
    (inv3_bd _ _ _ (lamWE P hw) (gaJLu (LDr_gd hw).1 (LDr_gd hw).2) (lamWZ P v hb hcm h1 hw))).congr
    (eqv_symm (lamE_PL P v hb h0 hz hev hfib hneg hw))).bound

include h0 hz hev hfib hneg hcm h1 in
/-- **The right edge**: `|Λ| ≥ 1/(K+1)` along `Re w = x₂ ≥ σ_j`. -/
theorem lamE_low_rt {r : Rct} {M j : Nat} (hM : r.Bd M) (hx2 : Q.Le (sigP j + invSucc (2 * j + 1)) r.x2) (t : R) :
    R.Le (R.ofQ (invSucc (lamKu P j (cxM hf + (M + M))))) (norm (LamE P v hb (vp r.x2 r.y1 r.y2 t))) :=
  lamE_low P v hb h0 hz hev hfib hneg hcm h1 (S := cxM hf + (M + M))
    ⟨R.ofQ_le hx2, R.le_mq_up (in_norm_le hM (vp_in r (Q.le_of_lt r.hx) (Q.le_refl _) t)) (by omega)⟩

include h0 hz hev hfib hneg hcm h1 hε in
/-- **The left edge**, by `Λ(1/2 − w) = Λ(w)`: `|Λ| ≥ 1/(K+1)` along `Re w = x₁ = 1/2 − x₂`. -/
theorem lamE_low_lf {r : Rct} {M j : Nat} (hM : r.Bd M) (hxs' : Q.Eqv (invSucc 1 - r.x1) r.x2)
    (hx2 : Q.Le (sigP j + invSucc (2 * j + 1)) r.x2) (t : R) :
    R.Le (R.ofQ (invSucc (lamKu P j (cxM hf + (M + M))))) (norm (LamE P v hb (vp r.x1 r.y1 r.y2 t))) :=
  R.le_of_le_of_eqv (lamE_low P v hb h0 hz hev hfib hneg hcm h1 (S := cxM hf + (M + M))
    (w := hf + -vp r.x1 r.y1 r.y2 t)
    ⟨R.le_trans (R.ofQ_le hx2) (R.le_of_eqv (R.eqv_trans (R.ofQ_eqv (Q.eqv_symm hxs')) (ofQ_subL _ _))),
     R.le_mq_up (ball_refl hf (in_norm_le hM (vp_in r (Q.le_refl _) (Q.le_of_lt r.hx) t))) (by omega)⟩)
    (norm_respects (lamE_refl P v hb hε _))

include h0 hz hev hfib hneg hcm h1 hε in
/-- **The boundary lower bound** on a rectangle symmetric about `1/4` reaching `Re w ≥ σ_j`: the vertical edges
are free, the horizontal ones are hypotheses (from the good lines). -/
theorem bdlow_lam {r : Rct} {M j c : Nat} (hM : r.Bd M) (hxs' : Q.Eqv (invSucc 1 - r.x1) r.x2)
    (hx2 : Q.Le (sigP j + invSucc (2 * j + 1)) r.x2) (hc : lamKu P j (cxM hf + (M + M)) ≤ c)
    (hbot : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (LamE P v hb (hp r.y1 r.x1 r.x2 t))))
    (htop : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (LamE P v hb (hp r.y2 r.x1 r.x2 t)))) :
    BdLowF r (LamE P v hb) c := fun t =>
  ⟨hbot t, htop t,
   R.le_trans (R.ofQ_le (invSucc_anti hc)) (lamE_low_lf P v hb h0 hz hev hfib hneg hcm h1 hε hM hxs' hx2 t),
   R.le_trans (R.ofQ_le (invSucc_anti hc)) (lamE_low_rt P v hb h0 hz hev hfib hneg hcm h1 hM hx2 t)⟩

end Even

section Odd

variable (P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1)
  (h0 : v 0 = 0) (hodd : ∀ r, r < P → v (P - r) = -v (r + 1))
  (hfib : ∀ m, m < P + 1 → ∀ t, t < P + 1 → fibZ v (fun r => (m * r) % (P + 1)) (P + 1) t = v m * v t)
  (hnegO : ∀ m, m < P + 1 → v ((P * m) % (P + 1)) = -v m)
  (hcm : LchCM (aN P v)) (h1 : Eqv (aN P v 0) (ofR (R.ofQ 1))) (hε : Eqv (epsO P v) (ofR (R.ofQ 1)))

include h0 hodd hfib hnegO hcm h1 in
/-- **A uniform lower bound for `Λ(s, χ)`, `χ` odd real, on the half-plane of absolute convergence.** -/
theorem lamOE_low {j S : Nat} {w : Cx} (hw : LDo j (S + 1) w) :
    R.Le (R.ofQ (invSucc (lamKu P j S))) (norm (LamOE P v hb w)) :=
  ((apart_of_inv (PLo_inv (aN_bd P v hb) j (cPN P) (S + 1) hw (lamWEo P hw) (gaJLu (LDo_gd hw).1 (LDo_gd hw).2)
      (lamWZo P v hb hcm h1 hw))
    (inv3_bd _ _ _ (lamWEo P hw) (gaJLu (LDo_gd hw).1 (LDo_gd hw).2) (lamWZo P v hb hcm h1 hw))).congr
    (eqv_symm (lamOE_PL P v hb h0 hodd hfib hnegO hw))).bound

include h0 hodd hfib hnegO hcm h1 in
/-- **The right edge** (odd `χ`): `|Λ| ≥ 1/(K+1)` along `Re w = x₂ ≥ σ_j`. -/
theorem lamOE_low_rt {r : Rct} {M j : Nat} (hM : r.Bd M) (hx2 : Q.Le (SigO j) r.x2) (t : R) :
    R.Le (R.ofQ (invSucc (lamKu P j (cxM hf3 + (M + M))))) (norm (LamOE P v hb (vp r.x2 r.y1 r.y2 t))) :=
  lamOE_low P v hb h0 hodd hfib hnegO hcm h1 (S := cxM hf3 + (M + M))
    ⟨R.ofQ_le hx2, R.le_mq_up (in_norm_le hM (vp_in r (Q.le_of_lt r.hx) (Q.le_refl _) t)) (by omega)⟩

include h0 hodd hfib hnegO hcm h1 hε in
/-- **The left edge** (odd `χ`), by `Λ(3/2 − w) = Λ(w)`. -/
theorem lamOE_low_lf {r : Rct} {M j : Nat} (hM : r.Bd M) (hxs' : Q.Eqv (mq 3 * invSucc 1 - r.x1) r.x2)
    (hx2 : Q.Le (SigO j) r.x2) (t : R) :
    R.Le (R.ofQ (invSucc (lamKu P j (cxM hf3 + (M + M))))) (norm (LamOE P v hb (vp r.x1 r.y1 r.y2 t))) :=
  R.le_of_le_of_eqv (lamOE_low P v hb h0 hodd hfib hnegO hcm h1 (S := cxM hf3 + (M + M))
    (w := hf3 + -vp r.x1 r.y1 r.y2 t)
    ⟨R.le_trans (R.ofQ_le hx2) (R.le_of_eqv (R.eqv_trans (R.ofQ_eqv (Q.eqv_symm hxs')) (ofQ_subL _ _))),
     R.le_mq_up (ball_refl hf3 (in_norm_le hM (vp_in r (Q.le_refl _) (Q.le_of_lt r.hx) t))) (by omega)⟩)
    (norm_respects (lamOE_refl P v hb hε _))

include h0 hodd hfib hnegO hcm h1 hε in
/-- **The boundary lower bound** (odd `χ`) on a rectangle symmetric about `3/4` reaching `Re w ≥ σ_j`. -/
theorem bdlow_lamO {r : Rct} {M j c : Nat} (hM : r.Bd M) (hxs' : Q.Eqv (mq 3 * invSucc 1 - r.x1) r.x2)
    (hx2 : Q.Le (SigO j) r.x2) (hc : lamKu P j (cxM hf3 + (M + M)) ≤ c)
    (hbot : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (LamOE P v hb (hp r.y1 r.x1 r.x2 t))))
    (htop : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (LamOE P v hb (hp r.y2 r.x1 r.x2 t)))) :
    BdLowF r (LamOE P v hb) c := fun t =>
  ⟨hbot t, htop t,
   R.le_trans (R.ofQ_le (invSucc_anti hc)) (lamOE_low_lf P v hb h0 hodd hfib hnegO hcm h1 hε hM hxs' hx2 t),
   R.le_trans (R.ofQ_le (invSucc_anti hc)) (lamOE_low_rt P v hb h0 hodd hfib hnegO hcm h1 hM hx2 t)⟩

end Odd

end Cx

end TDLean.Constructive

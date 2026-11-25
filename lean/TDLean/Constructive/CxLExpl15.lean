/-
  TDLean.Constructive.CxLExpl15 -- **W1383: the explicit formula for `L(s, χ)` on a rectangle with a good bottom
  edge** (move 21, explicit formula, step E5d).

  UNCONDITIONAL. Assembles W1379-W1382: for an entire symmetric weight `h`, a centre `w₀ = a₀ + i b₀` in the
  half-plane of absolute convergence and a stretch `L = Lp + 1`, **`∃ i ≤ B`** such that on **every** rectangle
  symmetric about the centre of the functional equation with bottom edge at the height
  `y₁ = b₀ + (L/64)·i/(Sh+1)`, reaching `Re w ≥ σ_j` on the right and lying in the window (`(64/L)|x − a₀| ≤ 3/10` on
  `[x₁, x₂]`), and for every kernel index `c` at least the two lower-bound indices (`Cx.lamKu` for the vertical
  edges, `Cx.lamAg` for the horizontal ones), with `n` listed separated zeros and winding number `2πi n`:
  * **`Cx.expl_good_lam`** (even `χ`), **`Cx.expl_good_lamO`** (odd `χ`):
    **`2πi Σ_{i<n} h(ρ_i) = 2·(∫_{bottom} + ∫_{right}) h Λ′/Λ`**,
  with no boundary hypothesis left: the bottom edge from the good line (`Cx.lam_good_bot`), the top edge by
  reflection (`Cx.top_of_bot`), the vertical edges from the uniform bound (`Cx.lamE_low`). The zero side still takes
  the zero list and the winding number as data. Nothing about where the zeros are; GRH is not touched.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLExpl14

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

section Chi

variable (P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1)
  (h0 : v 0 = 0) (hz : chIsum (fun r => vN P v (r + 1)) P = 0)
  (hev : ∀ r, r < P → v (P - r) = v (r + 1))
  (hfib : ∀ m, m < P + 1 → ∀ t, t < P + 1 → fibZ v (fun r => (m * r) % (P + 1)) (P + 1) t = v m * v t)
  (hneg : ∀ m, m < P + 1 → v ((P * m) % (P + 1)) = v m)
  (hcm : LchCM (aN P v)) (h1 : Eqv (aN P v 0) (ofR (R.ofQ 1))) (hε : Eqv (epsT P v) (ofR (R.ofQ 1)))

include h0 hz hev hfib hneg hcm h1 hε in
/-- **The explicit formula for `L(s, χ)`, `χ` even real, on a rectangle with a good bottom edge**: no boundary
hypothesis left. -/
theorem expl_good_lam {h h' : Cx → Cx} (E : Ent h h') (hh : ∀ z, Eqv (h (hf + -z)) (h z)) {j S : Nat} {a0 b0 : Q}
    (hw : LDr j (S + 1) (⟨R.ofQ a0, R.ofQ b0⟩ : Cx)) (Lp Sh : Nat)
    (hSh : Q.Le (mq (lamB P v hb h0 hz hev hfib hneg hcm h1 hw (Lp + 1)) * invSucc Sh) q310) :
    ∃ i, i ≤ lamB P v hb h0 hz hev hfib hneg hcm h1 hw (Lp + 1) ∧ ∀ r : Rct,
      Q.Eqv (b0 + mq (Lp + 1) * (invSucc (16 * 3 + 15) * (0 + mq i * invSucc Sh))) r.y1 →
      Q.Eqv (invSucc 1 - r.x2) r.x1 → Q.Eqv (invSucc 1 - r.x1) r.x2 →
      Q.Eqv (0 - r.y2) r.y1 → Q.Eqv (0 - r.y1) r.y2 → Q.Le (sigP j + invSucc (2 * j + 1)) r.x2 →
      Q.Le (kapQ Lp * a0 + -(kapQ Lp * r.x1)) q310 → Q.Le (kapQ Lp * r.x2 + -(kapQ Lp * a0)) q310 →
      ∀ {M c : Nat} (hM : r.Bd M), 1 ≤ M → lamKu P j (cxM hf + (M + M)) ≤ c →
      lamAg P v hb h0 hz hev hfib hneg hcm h1 hw (Lp + 1) Sh ≤ c →
      ∀ {x0 y0 : Q} {K : Nat}, (∀ z, r.In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (K + 1) * invSucc 3))) →
      ∀ {A : Nat} (n : Nat) {MB : Nat}, (bigSq x0 y0 (4 * pw32 n K - 1)).Bd MB →
      ∀ zs : Nat → ZPt r M, (∀ k, k < n → Eqv (LamE P v hb (zs k).z) (ofR (R.ofQ 0))) →
      (∀ k l, k < n → l < n → k ≠ l → R.Le (R.ofQ (invSucc A)) (norm ((zs k).z + -(zs l).z))) →
      Eqv (windI ((lamEnt P v hb).holo hM) (2 * (2 * c + 1) + 1 + 1) hM) (c2pi * ofR (R.ofQ (mq n))) →
      Eqv (c2pi * sumW h zs n)
        ((edgeBot E (lamEnt P v hb) hM (2 * (2 * c + 1) + 1 + 1) +
            edgeRt E (lamEnt P v hb) hM (2 * (2 * c + 1) + 1 + 1)) +
         (edgeBot E (lamEnt P v hb) hM (2 * (2 * c + 1) + 1 + 1) +
            edgeRt E (lamEnt P v hb) hM (2 * (2 * c + 1) + 1 + 1))) := by
  obtain ⟨i, hi, G⟩ := lam_good_bot P v hb h0 hz hev hfib hneg hcm h1 hw Lp Sh hSh
  refine ⟨i, hi, fun r hy1 hxs hxs' hys hys' hx2 hre1 hre2 {M c} hM hM1 hc1 hc2 {x0 y0 K} hin {A} n {MB} hMB zs h0s
    hap hn => ?_⟩
  have hbot : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (LamE P v hb (hp r.y1 r.x1 r.x2 t))) := fun t =>
    R.le_trans (R.ofQ_le (invSucc_anti hc2)) (R.le_of_le_of_eqv (G r.x1 r.x2 (Q.le_of_lt r.hx) hre1 hre2 t).1
      (norm_respects ((lamEnt P v hb).eF ⟨R.eqv_refl _, R.ofQ_eqv hy1⟩)))
  exact expl_rect_lam P v hb hε E hh hxs hxs' hys hys' hM hM1 hin n hMB zs h0s hap
    (bdlow_lam_bot P v hb h0 hz hev hfib hneg hcm h1 hε hM hxs hxs' hys hx2 hc1 hbot) hn

end Chi

section ChiO

variable (P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1)
  (h0 : v 0 = 0) (hodd : ∀ r, r < P → v (P - r) = -v (r + 1))
  (hfib : ∀ m, m < P + 1 → ∀ t, t < P + 1 → fibZ v (fun r => (m * r) % (P + 1)) (P + 1) t = v m * v t)
  (hnegO : ∀ m, m < P + 1 → v ((P * m) % (P + 1)) = -v m)
  (hcm : LchCM (aN P v)) (h1 : Eqv (aN P v 0) (ofR (R.ofQ 1))) (hε : Eqv (epsO P v) (ofR (R.ofQ 1)))

include h0 hodd hfib hnegO hcm h1 hε in
/-- **The explicit formula for `L(s, χ)`, `χ` odd real, on a rectangle with a good bottom edge**: no boundary
hypothesis left. -/
theorem expl_good_lamO {h h' : Cx → Cx} (E : Ent h h') (hh : ∀ z, Eqv (h (hf3 + -z)) (h z)) {j S : Nat}
    {a0 b0 : Q} (hw : LDo j (S + 1) (⟨R.ofQ a0, R.ofQ b0⟩ : Cx)) (Lp Sh : Nat)
    (hSh : Q.Le (mq (lamOB P v hb h0 hodd hfib hnegO hcm h1 hw (Lp + 1)) * invSucc Sh) q310) :
    ∃ i, i ≤ lamOB P v hb h0 hodd hfib hnegO hcm h1 hw (Lp + 1) ∧ ∀ r : Rct,
      Q.Eqv (b0 + mq (Lp + 1) * (invSucc (16 * 3 + 15) * (0 + mq i * invSucc Sh))) r.y1 →
      Q.Eqv (mq 3 * invSucc 1 - r.x2) r.x1 → Q.Eqv (mq 3 * invSucc 1 - r.x1) r.x2 →
      Q.Eqv (0 - r.y2) r.y1 → Q.Eqv (0 - r.y1) r.y2 → Q.Le (SigO j) r.x2 →
      Q.Le (kapQ Lp * a0 + -(kapQ Lp * r.x1)) q310 → Q.Le (kapQ Lp * r.x2 + -(kapQ Lp * a0)) q310 →
      ∀ {M c : Nat} (hM : r.Bd M), 1 ≤ M → lamKu P j (cxM hf3 + (M + M)) ≤ c →
      lamAgO P v hb h0 hodd hfib hnegO hcm h1 hw (Lp + 1) Sh ≤ c →
      ∀ {x0 y0 : Q} {K : Nat}, (∀ z, r.In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (K + 1) * invSucc 3))) →
      ∀ {A : Nat} (n : Nat) {MB : Nat}, (bigSq x0 y0 (4 * pw32 n K - 1)).Bd MB →
      ∀ zs : Nat → ZPt r M, (∀ k, k < n → Eqv (LamOE P v hb (zs k).z) (ofR (R.ofQ 0))) →
      (∀ k l, k < n → l < n → k ≠ l → R.Le (R.ofQ (invSucc A)) (norm ((zs k).z + -(zs l).z))) →
      Eqv (windI ((lamOEnt P v hb).holo hM) (2 * (2 * c + 1) + 1 + 1) hM) (c2pi * ofR (R.ofQ (mq n))) →
      Eqv (c2pi * sumW h zs n)
        ((edgeBot E (lamOEnt P v hb) hM (2 * (2 * c + 1) + 1 + 1) +
            edgeRt E (lamOEnt P v hb) hM (2 * (2 * c + 1) + 1 + 1)) +
         (edgeBot E (lamOEnt P v hb) hM (2 * (2 * c + 1) + 1 + 1) +
            edgeRt E (lamOEnt P v hb) hM (2 * (2 * c + 1) + 1 + 1))) := by
  obtain ⟨i, hi, G⟩ := lamO_good_bot P v hb h0 hodd hfib hnegO hcm h1 hw Lp Sh hSh
  refine ⟨i, hi, fun r hy1 hxs hxs' hys hys' hx2 hre1 hre2 {M c} hM hM1 hc1 hc2 {x0 y0 K} hin {A} n {MB} hMB zs h0s
    hap hn => ?_⟩
  have hbot : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (LamOE P v hb (hp r.y1 r.x1 r.x2 t))) := fun t =>
    R.le_trans (R.ofQ_le (invSucc_anti hc2)) (R.le_of_le_of_eqv (G r.x1 r.x2 (Q.le_of_lt r.hx) hre1 hre2 t).1
      (norm_respects ((lamOEnt P v hb).eF ⟨R.eqv_refl _, R.ofQ_eqv hy1⟩)))
  exact expl_rect_lamO P v hb hε E hh hxs hxs' hys hys' hM hM1 hin n hMB zs h0s hap
    (bdlow_lamO_bot P v hb h0 hodd hfib hnegO hcm h1 hε hM hxs hxs' hys hx2 hc1 hbot) hn

end ChiO

end Cx

end TDLean.Constructive

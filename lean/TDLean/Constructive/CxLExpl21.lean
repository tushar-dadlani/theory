/-
  TDLean.Constructive.CxLExpl21 -- **W1389: the explicit formula with the Gaussian test function** (move 21,
  explicit formula, step E7b-ii).

  UNCONDITIONAL. With `h(w) = exp(δ(w − c)²)`, `c = 1/4` (even `χ`, `Cx.gauF4`) or `c = 3/4` (odd `χ`,
  `Cx.gauF34`), `δ ≥ 0` rational, entire by W1388 (`Cx.gauE4`, `Cx.gauE34`):
  * **`Cx.expl_gau`**, **`Cx.expl_gauO`**: for a good bottom height `y₁` and an admissible symmetric rectangle with
    `n` separated zeros and winding number `n`, if `|x − c| ≤ X` on `[x₁, x₂]`, `δ(X² − y₁²) ≤ −t` and
    `M_h + 1 ≤ 2ᵗ`, then there is one uniformly continuous `Γ` integrand such that for every `k` and `N ≥ dμ(k)`,
    **`‖2πi Σ h(ρ) − 2(∫ h(log(N/π) + ψ) i dt − Σ_{d ≤ N} ∫ h·2χ(d+1)Λ(d+1)(d+1)^{−s} i dt)‖
      ≤ 2(2·(2/(M_h+1))·(64/L)·M·|x₂ − x₁| + 2·C_k·|y₂ − y₁|)`**.
  So both errors are explicit and can be made small: the bottom edge by a low good height (`y₁² ≥ X² + t/δ`), the
  tail by `k`. The symmetry hypothesis of W1387 is discharged (`Cx.gau_symE`, `Cx.gau_symO`); the zero list and
  winding number are still data. Nothing about where the zeros are.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLExpl19
import TDLean.Constructive.CxLExpl20
import TDLean.Constructive.CxEMBound
import TDLean.Constructive.CxJgOddB

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The Gaussian test function centred at `invSucc 3` with real `δ`. -/
abbrev gauF4 (δ : Q) : Cx → Cx := gau (ofR (R.ofQ δ)) (ofR (R.ofQ (invSucc 3)))

def gauE4 (δ : Q) {Bd : Nat} (hd : Q.Le (Q.abs δ) (mq Bd)) :=
  gauEnt (ofR (R.ofQ δ)) (ofR (R.ofQ (invSucc 3))) (jo_norm_q δ hd) (norm_q_le1 (by decide))
section Even

variable (P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1)
  (h0 : v 0 = 0) (hz : chIsum (fun r => vN P v (r + 1)) P = 0)
  (hev : ∀ r, r < P → v (P - r) = v (r + 1))
  (hfib : ∀ m, m < P + 1 → ∀ t, t < P + 1 → fibZ v (fun r => (m * r) % (P + 1)) (P + 1) t = v m * v t)
  (hneg : ∀ m, m < P + 1 → v ((P * m) % (P + 1)) = v m)
  (hcm : LchCM (aN P v)) (h1 : Eqv (aN P v 0) (ofR (R.ofQ 1))) (hε : Eqv (epsT P v) (ofR (R.ofQ 1)))

include hε in
theorem expl_gau {δ : Q} {Bd : Nat} (hd : Q.Le (Q.abs δ) (mq Bd)) (hδ : Q.Le 0 δ) {j S : Nat} {a0 b0 : Q}
    {hw : LDr j (S + 1) (⟨R.ofQ a0, R.ofQ b0⟩ : Cx)} {Lp Sh i : Nat}
    (hG : goodBotE P v hb h0 hz hev hfib hneg hcm h1 hw Lp Sh i) (r : Rct)
    (hy1 : Q.Eqv (b0 + mq (Lp + 1) * (invSucc (16 * 3 + 15) * (0 + mq i * invSucc Sh))) r.y1)
    (hxs : Q.Eqv (invSucc 1 - r.x2) r.x1) (hxs' : Q.Eqv (invSucc 1 - r.x1) r.x2)
    (hys : Q.Eqv (0 - r.y2) r.y1) (hys' : Q.Eqv (0 - r.y1) r.y2) (hx2 : Q.Le (sigP j + invSucc (2 * j + 1)) r.x2)
    (hre1 : Q.Le (kapQ Lp * a0 + -(kapQ Lp * r.x1)) q310) (hre2 : Q.Le (kapQ Lp * r.x2 + -(kapQ Lp * a0)) q310)
    {M c : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) (hc1 : lamKu P j (cxM hf + (M + M)) ≤ c)
    (hc2 : lamAg P v hb h0 hz hev hfib hneg hcm h1 hw (Lp + 1) Sh ≤ c)
    {x0 y0 : Q} {K : Nat} (hin : ∀ z, r.In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (K + 1) * invSucc 3)))
    {A : Nat} (n : Nat) {MB : Nat} (hMB : (bigSq x0 y0 (4 * pw32 n K - 1)).Bd MB)
    (zs : Nat → ZPt r M) (h0s : ∀ k, k < n → Eqv (LamE P v hb (zs k).z) (ofR (R.ofQ 0)))
    (hap : ∀ k l, k < n → l < n → k ≠ l → R.Le (R.ofQ (invSucc A)) (norm ((zs k).z + -(zs l).z)))
    (hn : Eqv (windI ((lamEnt P v hb).holo hM) (2 * (2 * c + 1) + 1 + 1) hM) (c2pi * ofR (R.ofQ (mq n))))
    {Mq : Q} (hMq0 : Q.Le 0 Mq) (hMq : R.Le (lamMg P v hb h0 hz hev hfib hneg hcm h1 hw (Lp + 1) Sh) (R.ofQ Mq))
    {X : Q} (h1X : Q.Le (r.x2 + -(invSucc 3)) X) (h2X : Q.Le ((invSucc 3) + -r.x1) X) {Mh t : Nat} (hMt : Mh + 1 ≤ 2 ^ t)
    (hq : Q.Le (δ * (X * X + -(r.y1 * r.y1))) (-mq t)) :
    ∃ ω, ∃ ug : UCI (gRt P (gauF4 δ) hM hx2) M ω, ∀ k N, dμ (2 * (8 * j + 8)) (2 * j + 1) k ≤ N →
      R.Le (norm (c2pi * sumW (gauF4 δ) zs n +
          -((intI _ ug hM.y1 hM.y2 + -dsum (fun d => intI _ (tRtU (a := aN P v) (gauE4 δ hd) r (fun w => w + w) hM
              (cEv (aN P v)) (fun d w => tE_lam (aN P v) w d) d).2 hM.y1 hM.y2) N) +
            (intI _ ug hM.y1 hM.y2 + -dsum (fun d => intI _ (tRtU (a := aN P v) (gauE4 δ hd) r (fun w => w + w) hM
              (cEv (aN P v)) (fun d w => tE_lam (aN P v) w d) d).2 hM.y1 hM.y2) N))))
        ((R.ofQ ((mq 2 * invSucc Mh) * (kapQ Lp * Mq) * Q.abs (r.x2 - r.x1) +
            (mq 2 * invSucc Mh) * (kapQ Lp * Mq) * Q.abs (r.x2 - r.x1)) +
          (R.ofQ (rtC ((gauE4 δ hd).B (M + M)) k) * R.ofQ (Q.abs (r.y2 - r.y1)) +
            R.ofQ (rtC ((gauE4 δ hd).B (M + M)) k) * R.ofQ (Q.abs (r.y2 - r.y1)))) +
         (R.ofQ ((mq 2 * invSucc Mh) * (kapQ Lp * Mq) * Q.abs (r.x2 - r.x1) +
            (mq 2 * invSucc Mh) * (kapQ Lp * Mq) * Q.abs (r.x2 - r.x1)) +
          (R.ofQ (rtC ((gauE4 δ hd).B (M + M)) k) * R.ofQ (Q.abs (r.y2 - r.y1)) +
            R.ofQ (rtC ((gauE4 δ hd).B (M + M)) k) * R.ofQ (Q.abs (r.y2 - r.y1))))) :=
  expl_arith P v hb h0 hz hev hfib hneg hcm h1 hε (gauE4 δ hd) (fun z => gau_symE _ z) hG r hy1 hxs hxs' hys hys' hx2
    hre1 hre2 hM hM1 hc1 hc2 hin n hMB zs h0s hap hn hMq0 hMq (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))
    (fun τ => gau_bot (Q.le_of_lt r.hx) hδ h1X h2X hMt hq τ)

end Even

/-- The Gaussian test function centred at `mq 3 * invSucc 3` with real `δ`. -/
abbrev gauF34 (δ : Q) : Cx → Cx := gau (ofR (R.ofQ δ)) (ofR (R.ofQ (mq 3 * invSucc 3)))

def gauE34 (δ : Q) {Bd : Nat} (hd : Q.Le (Q.abs δ) (mq Bd)) :=
  gauEnt (ofR (R.ofQ δ)) (ofR (R.ofQ (mq 3 * invSucc 3))) (jo_norm_q δ hd) (norm_q_le1 (by decide))
section Odd

variable (P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1)
  (h0 : v 0 = 0) (hodd : ∀ r, r < P → v (P - r) = -v (r + 1))
  (hfib : ∀ m, m < P + 1 → ∀ t, t < P + 1 → fibZ v (fun r => (m * r) % (P + 1)) (P + 1) t = v m * v t)
  (hnegO : ∀ m, m < P + 1 → v ((P * m) % (P + 1)) = -v m)
  (hcm : LchCM (aN P v)) (h1 : Eqv (aN P v 0) (ofR (R.ofQ 1))) (hε : Eqv (epsO P v) (ofR (R.ofQ 1)))

include hε in
theorem expl_gauO {δ : Q} {Bd : Nat} (hd : Q.Le (Q.abs δ) (mq Bd)) (hδ : Q.Le 0 δ) {j S : Nat} {a0 b0 : Q}
    {hw : LDo j (S + 1) (⟨R.ofQ a0, R.ofQ b0⟩ : Cx)} {Lp Sh i : Nat}
    (hG : goodBotO P v hb h0 hodd hfib hnegO hcm h1 hw Lp Sh i) (r : Rct)
    (hy1 : Q.Eqv (b0 + mq (Lp + 1) * (invSucc (16 * 3 + 15) * (0 + mq i * invSucc Sh))) r.y1)
    (hxs : Q.Eqv (mq 3 * invSucc 1 - r.x2) r.x1) (hxs' : Q.Eqv (mq 3 * invSucc 1 - r.x1) r.x2)
    (hys : Q.Eqv (0 - r.y2) r.y1) (hys' : Q.Eqv (0 - r.y1) r.y2) (hx2 : Q.Le (SigO j) r.x2)
    (hre1 : Q.Le (kapQ Lp * a0 + -(kapQ Lp * r.x1)) q310) (hre2 : Q.Le (kapQ Lp * r.x2 + -(kapQ Lp * a0)) q310)
    {M c : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) (hc1 : lamKu P j (cxM hf3 + (M + M)) ≤ c)
    (hc2 : lamAgO P v hb h0 hodd hfib hnegO hcm h1 hw (Lp + 1) Sh ≤ c)
    {x0 y0 : Q} {K : Nat} (hin : ∀ z, r.In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (K + 1) * invSucc 3)))
    {A : Nat} (n : Nat) {MB : Nat} (hMB : (bigSq x0 y0 (4 * pw32 n K - 1)).Bd MB)
    (zs : Nat → ZPt r M) (h0s : ∀ k, k < n → Eqv (LamOE P v hb (zs k).z) (ofR (R.ofQ 0)))
    (hap : ∀ k l, k < n → l < n → k ≠ l → R.Le (R.ofQ (invSucc A)) (norm ((zs k).z + -(zs l).z)))
    (hn : Eqv (windI ((lamOEnt P v hb).holo hM) (2 * (2 * c + 1) + 1 + 1) hM) (c2pi * ofR (R.ofQ (mq n))))
    {Mq : Q} (hMq0 : Q.Le 0 Mq) (hMq : R.Le (lamMgO P v hb h0 hodd hfib hnegO hcm h1 hw (Lp + 1) Sh) (R.ofQ Mq))
    {X : Q} (h1X : Q.Le (r.x2 + -(mq 3 * invSucc 3)) X) (h2X : Q.Le ((mq 3 * invSucc 3) + -r.x1) X) {Mh t : Nat} (hMt : Mh + 1 ≤ 2 ^ t)
    (hq : Q.Le (δ * (X * X + -(r.y1 * r.y1))) (-mq t)) :
    ∃ ω, ∃ ug : UCI (gRtO P (gauF34 δ) hM hx2) M ω, ∀ k N, dμ (2 * (8 * j + 8)) (2 * j + 1) k ≤ N →
      R.Le (norm (c2pi * sumW (gauF34 δ) zs n +
          -((intI _ ug hM.y1 hM.y2 + -dsum (fun d => intI _ (tRtU (a := aN P v) (gauE34 δ hd) r (fun w => w + w + m1c) hM
              (cOd (aN P v)) (fun d w => tEo_lam (aN P v) w d) d).2 hM.y1 hM.y2) N) +
            (intI _ ug hM.y1 hM.y2 + -dsum (fun d => intI _ (tRtU (a := aN P v) (gauE34 δ hd) r (fun w => w + w + m1c) hM
              (cOd (aN P v)) (fun d w => tEo_lam (aN P v) w d) d).2 hM.y1 hM.y2) N))))
        ((R.ofQ ((mq 2 * invSucc Mh) * (kapQ Lp * Mq) * Q.abs (r.x2 - r.x1) +
            (mq 2 * invSucc Mh) * (kapQ Lp * Mq) * Q.abs (r.x2 - r.x1)) +
          (R.ofQ (rtC ((gauE34 δ hd).B (M + M)) k) * R.ofQ (Q.abs (r.y2 - r.y1)) +
            R.ofQ (rtC ((gauE34 δ hd).B (M + M)) k) * R.ofQ (Q.abs (r.y2 - r.y1)))) +
         (R.ofQ ((mq 2 * invSucc Mh) * (kapQ Lp * Mq) * Q.abs (r.x2 - r.x1) +
            (mq 2 * invSucc Mh) * (kapQ Lp * Mq) * Q.abs (r.x2 - r.x1)) +
          (R.ofQ (rtC ((gauE34 δ hd).B (M + M)) k) * R.ofQ (Q.abs (r.y2 - r.y1)) +
            R.ofQ (rtC ((gauE34 δ hd).B (M + M)) k) * R.ofQ (Q.abs (r.y2 - r.y1))))) :=
  expl_arithO P v hb h0 hodd hfib hnegO hcm h1 hε (gauE34 δ hd) (fun z => gau_symO _ z) hG r hy1 hxs hxs' hys hys' hx2
    hre1 hre2 hM hM1 hc1 hc2 hin n hMB zs h0s hap hn hMq0 hMq (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))
    (fun τ => gau_bot (Q.le_of_lt r.hx) hδ h1X h2X hMt hq τ)

end Odd

end Cx

end TDLean.Constructive

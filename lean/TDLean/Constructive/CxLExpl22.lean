/-
  TDLean.Constructive.CxLExpl22 -- **W1390: the explicit formula in contour form, with no zero list** (move 21,
  explicit formula, step E7c-i).

  UNCONDITIONAL. The zero side is taken as the weighted contour integral `Z_h = ∮_{∂r} h Λ′/Λ` (`Cx.windh` at the
  kernel index `2(2c+1)+2`), which needs no list of zeros and no winding number. For a real character (even:
  `s = 2w`, centre `1/4`; odd: `s = 2w − 1`, centre `3/4`), a good bottom height and a rectangle symmetric about the
  centre:
  * **`Cx.expl_cont`**, **`Cx.expl_contO`** (entire symmetric `h`, `|h| ≤ H_b` on the bottom edge):
    `|Λ| ≥ 1/(c+1)` on the whole boundary (so the kernel is `1/Λ` there and `Z_h` is `∮ h Λ′/Λ`), and there is
    one uniformly continuous `Γ` integrand such that for every `k` and `N ≥ dμ(k)`,
    **`‖Z_h − 2(∫ h(log(N/π) + ψ) i dt − Σ_{d ≤ N} ∫ h·2χ(d+1)Λ(d+1)(d+1)^{−s} i dt)‖
      ≤ 2(2·H_b·(64/L)·M·|x₂ − x₁| + 2·C_k·|y₂ − y₁|)`**;
  * **`Cx.expl_contG`**, **`Cx.expl_contGO`**: the same with `h = exp(δ(w − c)²)`, `H_b = 2/(M_h + 1)` once
    `δ(X² − y₁²) ≤ −t`, `M_h + 1 ≤ 2ᵗ`.
  The symmetry `Z_h = 2(bottom + right)` is `Cx.windh_sym_lam`/`Cx.windh_sym_lamO` (W1371, W1373), which uses no
  zeros. When a complete separated list of zeros with winding number `n` is available, `Z_h = 2πi Σ h(ρ)`
  (`Cx.windh_exact_lam`, W1364), and the formula becomes `Cx.expl_gau` (W1389). Nothing about where the zeros are.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLExpl21

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx
section Even

variable (P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1)
  (h0 : v 0 = 0) (hz : chIsum (fun r => vN P v (r + 1)) P = 0)
  (hev : ∀ r, r < P → v (P - r) = v (r + 1))
  (hfib : ∀ m, m < P + 1 → ∀ t, t < P + 1 → fibZ v (fun r => (m * r) % (P + 1)) (P + 1) t = v m * v t)
  (hneg : ∀ m, m < P + 1 → v ((P * m) % (P + 1)) = v m)
  (hcm : LchCM (aN P v)) (h1 : Eqv (aN P v 0) (ofR (R.ofQ 1))) (hε : Eqv (epsT P v) (ofR (R.ofQ 1)))

include hε in
theorem expl_cont {h h' : Cx → Cx} (E : Ent h h') (hh : ∀ z, Eqv (h (hf + -z)) (h z)) {j S : Nat} {a0 b0 : Q}
    {hw : LDr j (S + 1) (⟨R.ofQ a0, R.ofQ b0⟩ : Cx)} {Lp Sh i : Nat}
    (hG : goodBotE P v hb h0 hz hev hfib hneg hcm h1 hw Lp Sh i) (r : Rct)
    (hy1 : Q.Eqv (b0 + mq (Lp + 1) * (invSucc (16 * 3 + 15) * (0 + mq i * invSucc Sh))) r.y1)
    (hxs : Q.Eqv (invSucc 1 - r.x2) r.x1) (hxs' : Q.Eqv (invSucc 1 - r.x1) r.x2)
    (hys : Q.Eqv (0 - r.y2) r.y1) (hys' : Q.Eqv (0 - r.y1) r.y2) (hx2 : Q.Le (sigP j + invSucc (2 * j + 1)) r.x2)
    (hre1 : Q.Le (kapQ Lp * a0 + -(kapQ Lp * r.x1)) q310) (hre2 : Q.Le (kapQ Lp * r.x2 + -(kapQ Lp * a0)) q310)
    {M c : Nat} (hM : r.Bd M) (hc1 : lamKu P j (cxM hf + (M + M)) ≤ c)
    (hc2 : lamAg P v hb h0 hz hev hfib hneg hcm h1 hw (Lp + 1) Sh ≤ c)
    {Mq : Q} (hMq0 : Q.Le 0 Mq) (hMq : R.Le (lamMg P v hb h0 hz hev hfib hneg hcm h1 hw (Lp + 1) Sh) (R.ofQ Mq))
    {Hb : Q} (hHb0 : Q.Le 0 Hb) (hHb : ∀ t, R.Le (norm (h (hp r.y1 r.x1 r.x2 t))) (R.ofQ Hb)) :
    BdLowF r (LamE P v hb) c ∧ ∃ ω, ∃ ug : UCI (gRt P h hM hx2) M ω, ∀ k N, dμ (2 * (8 * j + 8)) (2 * j + 1) k ≤ N →
      R.Le (norm (windh (E.holo hM) ((lamEnt P v hb).holo hM) (2 * (2 * c + 1) + 1 + 1) hM +
          -((intI _ ug hM.y1 hM.y2 + -dsum (fun d => intI _ (tRtU (a := aN P v) E r (fun w => w + w) hM
              (cEv (aN P v)) (fun d w => tE_lam (aN P v) w d) d).2 hM.y1 hM.y2) N) +
            (intI _ ug hM.y1 hM.y2 + -dsum (fun d => intI _ (tRtU (a := aN P v) E r (fun w => w + w) hM
              (cEv (aN P v)) (fun d w => tE_lam (aN P v) w d) d).2 hM.y1 hM.y2) N))))
        ((R.ofQ (Hb * (kapQ Lp * Mq) * Q.abs (r.x2 - r.x1) +
            Hb * (kapQ Lp * Mq) * Q.abs (r.x2 - r.x1)) +
          (R.ofQ (rtC (E.B (M + M)) k) * R.ofQ (Q.abs (r.y2 - r.y1)) +
            R.ofQ (rtC (E.B (M + M)) k) * R.ofQ (Q.abs (r.y2 - r.y1)))) +
         (R.ofQ (Hb * (kapQ Lp * Mq) * Q.abs (r.x2 - r.x1) +
            Hb * (kapQ Lp * Mq) * Q.abs (r.x2 - r.x1)) +
          (R.ofQ (rtC (E.B (M + M)) k) * R.ofQ (Q.abs (r.y2 - r.y1)) +
            R.ofQ (rtC (E.B (M + M)) k) * R.ofQ (Q.abs (r.y2 - r.y1))))) := by
  have e : ∀ t, Eqv (hp r.y1 r.x1 r.x2 t)
      (hp (b0 + mq (Lp + 1) * (invSucc (16 * 3 + 15) * (0 + mq i * invSucc Sh))) r.x1 r.x2 t) :=
    fun t => ⟨R.eqv_refl _, R.ofQ_eqv (Q.eqv_symm hy1)⟩
  have hlow : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (LamE P v hb (hp r.y1 r.x1 r.x2 t))) := fun t =>
    R.le_trans (R.ofQ_le (invSucc_anti hc2)) (R.le_of_le_of_eqv (hG r.x1 r.x2 (Q.le_of_lt r.hx) hre1 hre2 t).1
      (norm_respects ((lamEnt P v hb).eF (eqv_symm (e t)))))
  have hbot := edgeBot_bdH E (lamEnt P v hb) hM hMq0 hHb0 hHb hlow fun t a => by
    have h2 := (hG r.x1 r.x2 (Q.le_of_lt r.hx) hre1 hre2 t).2 (a.congr ((lamEnt P v hb).eF (e t)))
    exact R.le_trans (R.le_of_eqv_of_le (R.mul_respects (R.eqv_refl _) (norm_respects (mul_respects
      ((lamEnt P v hb).eF' (e t)) (inv_respects ((lamEnt P v hb).eF (e t)) _ _)))) h2) hMq
  obtain ⟨_, ug⟩ := gRt_uci P v hb h0 hz hev hfib hneg hcm h1 E hM hx2 hc1
  obtain ⟨_, ud⟩ := dRt_uci (aN_bd P v hb) E hM hx2
  refine ⟨bdlow_lam_bot P v hb h0 hz hev hfib hneg hcm h1 hε hM hxs hxs' hys hx2 hc1 hlow, _, ug,
    fun k N hN => explc_bd (windh_sym_lam P v hb hε E hh hxs hxs' hys hys' hM _) hbot ?_⟩
  have es := rt_split P v hb h0 hz hev hfib hneg hcm h1 E hM hx2 hc1 ug ud
  have hi := rt_interG (aN_bd P v hb) E r (fun w => w + w) (fun t => zhalf_of (w := vp r.x2 r.y1 r.y2 t) (R.ofQ_le hx2))
    hM (cEv (aN P v)) (fun d w => tE_lam (aN P v) w d) ud k N hN
  exact R.le_of_eqv_of_le (R.eqv_trans (norm_respects (rtcomb_alg _ _ _ _ es)) (norm_neg _)) hi

include hε in
theorem expl_contG {δ : Q} {Bd : Nat} (hd : Q.Le (Q.abs δ) (mq Bd)) (hδ : Q.Le 0 δ) {j S : Nat} {a0 b0 : Q}
    {hw : LDr j (S + 1) (⟨R.ofQ a0, R.ofQ b0⟩ : Cx)} {Lp Sh i : Nat}
    (hG : goodBotE P v hb h0 hz hev hfib hneg hcm h1 hw Lp Sh i) (r : Rct)
    (hy1 : Q.Eqv (b0 + mq (Lp + 1) * (invSucc (16 * 3 + 15) * (0 + mq i * invSucc Sh))) r.y1)
    (hxs : Q.Eqv (invSucc 1 - r.x2) r.x1) (hxs' : Q.Eqv (invSucc 1 - r.x1) r.x2)
    (hys : Q.Eqv (0 - r.y2) r.y1) (hys' : Q.Eqv (0 - r.y1) r.y2) (hx2 : Q.Le (sigP j + invSucc (2 * j + 1)) r.x2)
    (hre1 : Q.Le (kapQ Lp * a0 + -(kapQ Lp * r.x1)) q310) (hre2 : Q.Le (kapQ Lp * r.x2 + -(kapQ Lp * a0)) q310)
    {M c : Nat} (hM : r.Bd M) (hc1 : lamKu P j (cxM hf + (M + M)) ≤ c)
    (hc2 : lamAg P v hb h0 hz hev hfib hneg hcm h1 hw (Lp + 1) Sh ≤ c)
    {Mq : Q} (hMq0 : Q.Le 0 Mq) (hMq : R.Le (lamMg P v hb h0 hz hev hfib hneg hcm h1 hw (Lp + 1) Sh) (R.ofQ Mq))
    {X : Q} (h1X : Q.Le (r.x2 + -(invSucc 3)) X) (h2X : Q.Le ((invSucc 3) + -r.x1) X) {Mh t : Nat} (hMt : Mh + 1 ≤ 2 ^ t)
    (hq : Q.Le (δ * (X * X + -(r.y1 * r.y1))) (-mq t)) :
    BdLowF r (LamE P v hb) c ∧ ∃ ω, ∃ ug : UCI (gRt P (gauF4 δ) hM hx2) M ω, ∀ k N, dμ (2 * (8 * j + 8)) (2 * j + 1) k ≤ N →
      R.Le (norm (windh ((gauE4 δ hd).holo hM) ((lamEnt P v hb).holo hM) (2 * (2 * c + 1) + 1 + 1) hM +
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
  expl_cont P v hb h0 hz hev hfib hneg hcm h1 hε (gauE4 δ hd) (fun z => gau_symE _ z) hG r hy1 hxs hxs' hys hys' hx2
    hre1 hre2 hM hc1 hc2 hMq0 hMq (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))
    (fun τ => gau_bot (Q.le_of_lt r.hx) hδ h1X h2X hMt hq τ)

end Even

section Odd

variable (P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1)
  (h0 : v 0 = 0) (hodd : ∀ r, r < P → v (P - r) = -v (r + 1))
  (hfib : ∀ m, m < P + 1 → ∀ t, t < P + 1 → fibZ v (fun r => (m * r) % (P + 1)) (P + 1) t = v m * v t)
  (hnegO : ∀ m, m < P + 1 → v ((P * m) % (P + 1)) = -v m)
  (hcm : LchCM (aN P v)) (h1 : Eqv (aN P v 0) (ofR (R.ofQ 1))) (hε : Eqv (epsO P v) (ofR (R.ofQ 1)))

include hε in
theorem expl_contO {h h' : Cx → Cx} (E : Ent h h') (hh : ∀ z, Eqv (h (hf3 + -z)) (h z)) {j S : Nat} {a0 b0 : Q}
    {hw : LDo j (S + 1) (⟨R.ofQ a0, R.ofQ b0⟩ : Cx)} {Lp Sh i : Nat}
    (hG : goodBotO P v hb h0 hodd hfib hnegO hcm h1 hw Lp Sh i) (r : Rct)
    (hy1 : Q.Eqv (b0 + mq (Lp + 1) * (invSucc (16 * 3 + 15) * (0 + mq i * invSucc Sh))) r.y1)
    (hxs : Q.Eqv (mq 3 * invSucc 1 - r.x2) r.x1) (hxs' : Q.Eqv (mq 3 * invSucc 1 - r.x1) r.x2)
    (hys : Q.Eqv (0 - r.y2) r.y1) (hys' : Q.Eqv (0 - r.y1) r.y2) (hx2 : Q.Le (SigO j) r.x2)
    (hre1 : Q.Le (kapQ Lp * a0 + -(kapQ Lp * r.x1)) q310) (hre2 : Q.Le (kapQ Lp * r.x2 + -(kapQ Lp * a0)) q310)
    {M c : Nat} (hM : r.Bd M) (hc1 : lamKu P j (cxM hf3 + (M + M)) ≤ c)
    (hc2 : lamAgO P v hb h0 hodd hfib hnegO hcm h1 hw (Lp + 1) Sh ≤ c)
    {Mq : Q} (hMq0 : Q.Le 0 Mq) (hMq : R.Le (lamMgO P v hb h0 hodd hfib hnegO hcm h1 hw (Lp + 1) Sh) (R.ofQ Mq))
    {Hb : Q} (hHb0 : Q.Le 0 Hb) (hHb : ∀ t, R.Le (norm (h (hp r.y1 r.x1 r.x2 t))) (R.ofQ Hb)) :
    BdLowF r (LamOE P v hb) c ∧ ∃ ω, ∃ ug : UCI (gRtO P h hM hx2) M ω, ∀ k N, dμ (2 * (8 * j + 8)) (2 * j + 1) k ≤ N →
      R.Le (norm (windh (E.holo hM) ((lamOEnt P v hb).holo hM) (2 * (2 * c + 1) + 1 + 1) hM +
          -((intI _ ug hM.y1 hM.y2 + -dsum (fun d => intI _ (tRtU (a := aN P v) E r (fun w => w + w + m1c) hM
              (cOd (aN P v)) (fun d w => tEo_lam (aN P v) w d) d).2 hM.y1 hM.y2) N) +
            (intI _ ug hM.y1 hM.y2 + -dsum (fun d => intI _ (tRtU (a := aN P v) E r (fun w => w + w + m1c) hM
              (cOd (aN P v)) (fun d w => tEo_lam (aN P v) w d) d).2 hM.y1 hM.y2) N))))
        ((R.ofQ (Hb * (kapQ Lp * Mq) * Q.abs (r.x2 - r.x1) +
            Hb * (kapQ Lp * Mq) * Q.abs (r.x2 - r.x1)) +
          (R.ofQ (rtC (E.B (M + M)) k) * R.ofQ (Q.abs (r.y2 - r.y1)) +
            R.ofQ (rtC (E.B (M + M)) k) * R.ofQ (Q.abs (r.y2 - r.y1)))) +
         (R.ofQ (Hb * (kapQ Lp * Mq) * Q.abs (r.x2 - r.x1) +
            Hb * (kapQ Lp * Mq) * Q.abs (r.x2 - r.x1)) +
          (R.ofQ (rtC (E.B (M + M)) k) * R.ofQ (Q.abs (r.y2 - r.y1)) +
            R.ofQ (rtC (E.B (M + M)) k) * R.ofQ (Q.abs (r.y2 - r.y1))))) := by
  have e : ∀ t, Eqv (hp r.y1 r.x1 r.x2 t)
      (hp (b0 + mq (Lp + 1) * (invSucc (16 * 3 + 15) * (0 + mq i * invSucc Sh))) r.x1 r.x2 t) :=
    fun t => ⟨R.eqv_refl _, R.ofQ_eqv (Q.eqv_symm hy1)⟩
  have hlow : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (LamOE P v hb (hp r.y1 r.x1 r.x2 t))) := fun t =>
    R.le_trans (R.ofQ_le (invSucc_anti hc2)) (R.le_of_le_of_eqv (hG r.x1 r.x2 (Q.le_of_lt r.hx) hre1 hre2 t).1
      (norm_respects ((lamOEnt P v hb).eF (eqv_symm (e t)))))
  have hbot := edgeBot_bdH E (lamOEnt P v hb) hM hMq0 hHb0 hHb hlow fun t a => by
    have h2 := (hG r.x1 r.x2 (Q.le_of_lt r.hx) hre1 hre2 t).2 (a.congr ((lamOEnt P v hb).eF (e t)))
    exact R.le_trans (R.le_of_eqv_of_le (R.mul_respects (R.eqv_refl _) (norm_respects (mul_respects
      ((lamOEnt P v hb).eF' (e t)) (inv_respects ((lamOEnt P v hb).eF (e t)) _ _)))) h2) hMq
  obtain ⟨_, ug⟩ := gRtO_uci P v hb h0 hodd hfib hnegO hcm h1 E hM hx2 hc1
  obtain ⟨_, ud⟩ := dRtO_uci (aN_bd P v hb) E hM hx2
  refine ⟨bdlow_lamO_bot P v hb h0 hodd hfib hnegO hcm h1 hε hM hxs hxs' hys hx2 hc1 hlow, _, ug,
    fun k N hN => explc_bd (windh_sym_lamO P v hb hε E hh hxs hxs' hys hys' hM _) hbot ?_⟩
  have es := rt_splitO P v hb h0 hodd hfib hnegO hcm h1 E hM hx2 hc1 ug ud
  have hi := rt_interG (aN_bd P v hb) E r (fun w => w + w + m1c) (fun t => zhalf_odd (w := vp r.x2 r.y1 r.y2 t) (R.ofQ_le hx2))
    hM (cOd (aN P v)) (fun d w => tEo_lam (aN P v) w d) ud k N hN
  exact R.le_of_eqv_of_le (R.eqv_trans (norm_respects (rtcomb_alg _ _ _ _ es)) (norm_neg _)) hi

include hε in
theorem expl_contGO {δ : Q} {Bd : Nat} (hd : Q.Le (Q.abs δ) (mq Bd)) (hδ : Q.Le 0 δ) {j S : Nat} {a0 b0 : Q}
    {hw : LDo j (S + 1) (⟨R.ofQ a0, R.ofQ b0⟩ : Cx)} {Lp Sh i : Nat}
    (hG : goodBotO P v hb h0 hodd hfib hnegO hcm h1 hw Lp Sh i) (r : Rct)
    (hy1 : Q.Eqv (b0 + mq (Lp + 1) * (invSucc (16 * 3 + 15) * (0 + mq i * invSucc Sh))) r.y1)
    (hxs : Q.Eqv (mq 3 * invSucc 1 - r.x2) r.x1) (hxs' : Q.Eqv (mq 3 * invSucc 1 - r.x1) r.x2)
    (hys : Q.Eqv (0 - r.y2) r.y1) (hys' : Q.Eqv (0 - r.y1) r.y2) (hx2 : Q.Le (SigO j) r.x2)
    (hre1 : Q.Le (kapQ Lp * a0 + -(kapQ Lp * r.x1)) q310) (hre2 : Q.Le (kapQ Lp * r.x2 + -(kapQ Lp * a0)) q310)
    {M c : Nat} (hM : r.Bd M) (hc1 : lamKu P j (cxM hf3 + (M + M)) ≤ c)
    (hc2 : lamAgO P v hb h0 hodd hfib hnegO hcm h1 hw (Lp + 1) Sh ≤ c)
    {Mq : Q} (hMq0 : Q.Le 0 Mq) (hMq : R.Le (lamMgO P v hb h0 hodd hfib hnegO hcm h1 hw (Lp + 1) Sh) (R.ofQ Mq))
    {X : Q} (h1X : Q.Le (r.x2 + -(mq 3 * invSucc 3)) X) (h2X : Q.Le ((mq 3 * invSucc 3) + -r.x1) X) {Mh t : Nat} (hMt : Mh + 1 ≤ 2 ^ t)
    (hq : Q.Le (δ * (X * X + -(r.y1 * r.y1))) (-mq t)) :
    BdLowF r (LamOE P v hb) c ∧ ∃ ω, ∃ ug : UCI (gRtO P (gauF34 δ) hM hx2) M ω, ∀ k N, dμ (2 * (8 * j + 8)) (2 * j + 1) k ≤ N →
      R.Le (norm (windh ((gauE34 δ hd).holo hM) ((lamOEnt P v hb).holo hM) (2 * (2 * c + 1) + 1 + 1) hM +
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
  expl_contO P v hb h0 hodd hfib hnegO hcm h1 hε (gauE34 δ hd) (fun z => gau_symO _ z) hG r hy1 hxs hxs' hys hys' hx2
    hre1 hre2 hM hc1 hc2 hMq0 hMq (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))
    (fun τ => gau_bot (Q.le_of_lt r.hx) hδ h1X h2X hMt hq τ)

end Odd

end Cx

end TDLean.Constructive

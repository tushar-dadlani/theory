/-
  TDLean.Constructive.CxLExpl19 -- **W1387: the explicit formula with the arithmetic right edge and explicit
  errors** (move 21, explicit formula, step E7a).

  UNCONDITIONAL. For a real character `χ` mod `P + 1` (even: `s = 2w`; odd: `s = 2w − 1`), a good bottom height
  `i` (W1384) and an admissible symmetric rectangle carrying `n` separated zeros `ρ` of `Λ` with winding number `n`:
  * `Cx.edgeBot_bdH` (generic): the bottom edge bounded by `2·H_b·(64/L)·M·|x₂ − x₁|` with `H_b` a bound of `|h|`
    on the bottom edge alone (not on the whole rectangle), so it can be made small by the choice of `h`;
  * `Cx.explc_alg`, `Cx.explc_bd` (generic): from `X = 2(B + R)`, `‖B‖ ≤ b` and `‖R − A‖ ≤ t` follows
    `‖X − 2A‖ ≤ 2(b + t)`;
  * **`Cx.expl_arith`**, **`Cx.expl_arithO`**: there is one uniformly continuous `Γ` integrand `gRt` such that for
    every `k` and every `N ≥ dμ(k)`,
    **`‖2πi Σ h(ρ) − 2(∫ h(log(N/π) + ψ) i dt − Σ_{d ≤ N} ∫ h·2χ(d+1)Λ(d+1)(d+1)^{−s} i dt)‖
      ≤ 2(2·H_b·(64/L)·M·|x₂ − x₁| + 2·C_k·|y₂ − y₁|)`**,
    `H_b` any bound of `|h|` on the bottom edge, `C_k = H·(4/(k+1))·‖2i‖` with `H = E.B(M + M)` the bound of `h` on
    the rectangle (W1384 good height, W1386 tail).
  So the zero side is twice the `Γ` integral minus the prime sum, with an error that is the bottom edge plus a tail
  tending to `0` in `k`. The zero list and the winding number are still data; nothing about where the zeros are.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLExpl16
import TDLean.Constructive.CxLExpl18

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **The bottom edge bounded by the size of `h` on the bottom edge alone**: `2·H_b·(64/L)·M·|x₂ − x₁|` when
`|h| ≤ H_b` along the bottom edge, `|F| ≥ 1/(c+1)` and `(L/64)‖F′/F‖ ≤ M` there. -/
theorem edgeBot_bdH {h h' F F' : Cx → Cx} (E : Ent h h') (G : Ent F F') {r : Rct} {M c : Nat} (hM : r.Bd M)
    {Lp : Nat} {Mq Hb : Q} (hMq : Q.Le 0 Mq) (hHb0 : Q.Le 0 Hb)
    (hHb : ∀ t, R.Le (norm (h (hp r.y1 r.x1 r.x2 t))) (R.ofQ Hb))
    (hlow : ∀ t, R.Le (R.ofQ (invSucc c)) (norm (F (hp r.y1 r.x1 r.x2 t))))
    (hlog : ∀ t (a : Apart0 (F (hp r.y1 r.x1 r.x2 t))),
      R.Le (R.ofQ (invSucc (16 * 3 + 15) * mq (Lp + 1)) * norm (F' (hp r.y1 r.x1 r.x2 t) * inv _ a)) (R.ofQ Mq)) :
    R.Le (norm (edgeBot E G hM (2 * (2 * c + 1) + 1 + 1)))
      (R.ofQ (Hb * (kapQ Lp * Mq) * Q.abs (r.x2 - r.x1) + Hb * (kapQ Lp * Mq) * Q.abs (r.x2 - r.x1))) := by
  refine intI_bound _ _ _ (Q.mul_nonneg hHb0 (Q.mul_nonneg (kap_nonneg Lp) hMq)) fun y _ => ?_
  have hk := kern0_inv (Nat.le_refl (2 * (2 * c + 1) + 1)) (hlow y)
  have hW : R.Le (norm (F' (hp r.y1 r.x1 r.x2 y) * kern 0 0 (2 * (2 * c + 1) + 1 + 1) (F (hp r.y1 r.x1 r.x2 y))))
      (R.ofQ (kapQ Lp * Mq)) :=
    R.le_of_eqv_of_le (norm_respects (mul_respects (eqv_refl _) hk)) (R.le_of_eqv_of_le (kap_inv_r Lp _)
      (R.le_of_le_of_eqv (R.mul_le_mul_ofQ (kap_nonneg Lp) (hlog y _)) (ofQ_mulE _ _)))
  exact R.le_trans (norm_mul_le_of (hHb y)) (R.le_of_le_of_eqv (R.mul_le_mul_ofQ hHb0 hW) (ofQ_mulE _ _))

theorem explc_alg (X B Rr A : Cx) (e : Eqv X ((B + Rr) + (B + Rr))) :
    Eqv (X + -(A + A)) ((B + (Rr + -A)) + (B + (Rr + -A))) :=
  eqv_trans (add_respects e (eqv_refl _)) (CE.eqv [B, Rr, A]
    (e1 := .add (.add (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))) (.neg (.add (.var 2) (.var 2))))
    (e2 := .add (.add (.var 0) (.add (.var 1) (.neg (.var 2)))) (.add (.var 0) (.add (.var 1) (.neg (.var 2)))))
    (fun v => by cering) (fun v => by cering))

theorem explc_bd {X B Rr A : Cx} {bB tB : R} (e : Eqv X ((B + Rr) + (B + Rr)))
    (hB : R.Le (norm B) bB) (hT : R.Le (norm (Rr + -A)) tB) :
    R.Le (norm (X + -(A + A))) ((bB + tB) + (bB + tB)) := by
  have h1 : R.Le (norm (B + (Rr + -A))) (bB + tB) :=
    R.le_trans (norm_add_le _ _) (R.add_le_add hB hT)
  exact R.le_of_eqv_of_le (norm_respects (explc_alg X B Rr A e))
    (R.le_trans (norm_add_le _ _) (R.add_le_add h1 h1))


section Even

variable (P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1)
  (h0 : v 0 = 0) (hz : chIsum (fun r => vN P v (r + 1)) P = 0)
  (hev : ∀ r, r < P → v (P - r) = v (r + 1))
  (hfib : ∀ m, m < P + 1 → ∀ t, t < P + 1 → fibZ v (fun r => (m * r) % (P + 1)) (P + 1) t = v m * v t)
  (hneg : ∀ m, m < P + 1 → v ((P * m) % (P + 1)) = v m)
  (hcm : LchCM (aN P v)) (h1 : Eqv (aN P v 0) (ofR (R.ofQ 1))) (hε : Eqv (epsT P v) (ofR (R.ofQ 1)))

include hε in
theorem expl_arith {h h' : Cx → Cx} (E : Ent h h') (hh : ∀ z, Eqv (h (hf + -z)) (h z)) {j S : Nat} {a0 b0 : Q}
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
    {Hb : Q} (hHb0 : Q.Le 0 Hb) (hHb : ∀ t, R.Le (norm (h (hp r.y1 r.x1 r.x2 t))) (R.ofQ Hb)) :
    ∃ ω, ∃ ug : UCI (gRt P h hM hx2) M ω, ∀ k N, dμ (2 * (8 * j + 8)) (2 * j + 1) k ≤ N →
      R.Le (norm (c2pi * sumW h zs n +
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
  have ef := (expl_of_good P v hb h0 hz hev hfib hneg hcm h1 hε E hh hG r hy1 hxs hxs' hys hys' hx2
    hre1 hre2 hM hM1 hc1 hc2 hin n hMB zs h0s hap hn hMq0 hMq).1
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
  refine ⟨_, ug, fun k N hN => explc_bd ef hbot ?_⟩
  have es := rt_split P v hb h0 hz hev hfib hneg hcm h1 E hM hx2 hc1 ug ud
  have hi := rt_interG (aN_bd P v hb) E r (fun w => w + w) (fun t => zhalf_of (w := vp r.x2 r.y1 r.y2 t) (R.ofQ_le hx2))
    hM (cEv (aN P v)) (fun d w => tE_lam (aN P v) w d) ud k N hN
  exact R.le_of_eqv_of_le (R.eqv_trans (norm_respects (rtcomb_alg _ _ _ _ es)) (norm_neg _)) hi

end Even

section Odd

variable (P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1)
  (h0 : v 0 = 0) (hodd : ∀ r, r < P → v (P - r) = -v (r + 1))
  (hfib : ∀ m, m < P + 1 → ∀ t, t < P + 1 → fibZ v (fun r => (m * r) % (P + 1)) (P + 1) t = v m * v t)
  (hnegO : ∀ m, m < P + 1 → v ((P * m) % (P + 1)) = -v m)
  (hcm : LchCM (aN P v)) (h1 : Eqv (aN P v 0) (ofR (R.ofQ 1))) (hε : Eqv (epsO P v) (ofR (R.ofQ 1)))

include hε in
theorem expl_arithO {h h' : Cx → Cx} (E : Ent h h') (hh : ∀ z, Eqv (h (hf3 + -z)) (h z)) {j S : Nat} {a0 b0 : Q}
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
    {Hb : Q} (hHb0 : Q.Le 0 Hb) (hHb : ∀ t, R.Le (norm (h (hp r.y1 r.x1 r.x2 t))) (R.ofQ Hb)) :
    ∃ ω, ∃ ug : UCI (gRtO P h hM hx2) M ω, ∀ k N, dμ (2 * (8 * j + 8)) (2 * j + 1) k ≤ N →
      R.Le (norm (c2pi * sumW h zs n +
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
  have ef := (expl_of_goodO P v hb h0 hodd hfib hnegO hcm h1 hε E hh hG r hy1 hxs hxs' hys hys' hx2
    hre1 hre2 hM hM1 hc1 hc2 hin n hMB zs h0s hap hn hMq0 hMq).1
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
  refine ⟨_, ug, fun k N hN => explc_bd ef hbot ?_⟩
  have es := rt_splitO P v hb h0 hodd hfib hnegO hcm h1 E hM hx2 hc1 ug ud
  have hi := rt_interG (aN_bd P v hb) E r (fun w => w + w + m1c) (fun t => zhalf_odd (w := vp r.x2 r.y1 r.y2 t) (R.ofQ_le hx2))
    hM (cOd (aN P v)) (fun d w => tEo_lam (aN P v) w d) ud k N hN
  exact R.le_of_eqv_of_le (R.eqv_trans (norm_respects (rtcomb_alg _ _ _ _ es)) (norm_neg _)) hi

end Odd

end Cx

end TDLean.Constructive

/-
  TDLean.Constructive.CxLamRe -- **W368a: `Re L(σ + it) ≥ −L(σ)`**.

  `L(s) = Σ Λ(n) n^{−s} = −ζ′/ζ(s)`: each term has `Re(Λ(n) n^{−s}) = Λ(n) n^{−σ} cos(t log n) ≥ −Λ(n) n^{−σ}`, and the
  partial sums and the limits keep the inequality:
  * **`Cx.lam_re_lower`**: `−Re L(σ) ≤ Re L(σ + it)` on `Re s ≥ 1 + 1/(j+1)` (the real point `⟨σ, 0⟩`).

  With the pole bound (`Cx.lam_pole`) this gives `Re(ζ′/ζ)(σ + it) ≤ 1/(σ − 1) + C₀` at every height -- the bound on the
  model's root sum used for the lower bound of `|ζ|` in the zero-free region.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRootProd
import TDLean.Constructive.CxLamPole

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **One term**: `−Re(Λ(n)n^{−σ}) ≤ Re(Λ(n)n^{−s})`. -/
theorem lamT_re_lower (s : Cx) (d : Nat) : R.Le (-(lamT ⟨s.re, R.ofQ 0⟩ d).re) (lamT s d).re := by
  have hc : R.Le (-R.ofQ 1) (R.cos (-(s * ofR (R.lnat d))).im) :=
    R.le_trans (R.neg_le_neg (R.abs_cos_le_one _)) (R.neg_abs_le_self' _)
  have hre : R.Eqv (-(s * ofR (R.lnat d))).re (-(⟨s.re, R.ofQ 0⟩ * ofR (R.lnat d) : Cx)).re := by
    change R.Eqv (-(s.re * R.lnat d + -(s.im * R.ofQ 0))) (-(s.re * R.lnat d + -(R.ofQ 0 * R.ofQ 0)))
    exact RE.eqv [s.re, s.im, R.lnat d] (e1 := .neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0)))))
      (e2 := .neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.const 0) (.const 0))))) fun v => by qr2
  have him0 : R.Eqv (-(⟨s.re, R.ofQ 0⟩ * ofR (R.lnat d) : Cx)).im (R.ofQ 0) := by
    change R.Eqv (-(s.re * R.ofQ 0 + R.ofQ 0 * R.lnat d)) (R.ofQ 0)
    exact RE.eqv [s.re, R.lnat d] (e1 := .neg (.add (.mul (.var 0) (.const 0)) (.mul (.const 0) (.var 1))))
      (e2 := .const 0) fun v => by qr2
  have hcos1 : R.Eqv (R.cos (-(⟨s.re, R.ofQ 0⟩ * ofR (R.lnat d) : Cx)).im) (R.ofQ 1) :=
    R.eqv_trans (R.cos_respects him0) R.cos_zero
  -- the real term is `Λ e^{x}`, the complex one `Λ e^{x} cos y`
  have hx := R.exp_respects hre
  have e1 : R.Eqv (lamT ⟨s.re, R.ofQ 0⟩ d).re (R.vonM (d + 1) * R.exp (-(s * ofR (R.lnat d))).re) := by
    change R.Eqv (R.vonM (d + 1) * (R.exp (-(⟨s.re, R.ofQ 0⟩ * ofR (R.lnat d) : Cx)).re *
        R.cos (-(⟨s.re, R.ofQ 0⟩ * ofR (R.lnat d) : Cx)).im) +
      -(R.ofQ 0 * (R.exp (-(⟨s.re, R.ofQ 0⟩ * ofR (R.lnat d) : Cx)).re *
        R.sin (-(⟨s.re, R.ofQ 0⟩ * ofR (R.lnat d) : Cx)).im))) _
    refine R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_symm hx) hcos1))
      (R.eqv_refl _)) ?_
    exact RE.eqv [R.vonM (d + 1), R.exp (-(s * ofR (R.lnat d))).re,
        R.exp (-(⟨s.re, R.ofQ 0⟩ * ofR (R.lnat d) : Cx)).re * R.sin (-(⟨s.re, R.ofQ 0⟩ * ofR (R.lnat d) : Cx)).im]
      (e1 := .add (.mul (.var 0) (.mul (.var 1) (.const 1))) (.neg (.mul (.const 0) (.var 2))))
      (e2 := .mul (.var 0) (.var 1)) fun v => by qr2
  have e2 : R.Eqv (lamT s d).re (R.vonM (d + 1) * (R.exp (-(s * ofR (R.lnat d))).re * R.cos (-(s * ofR (R.lnat d))).im)) := by
    change R.Eqv (R.vonM (d + 1) * (R.exp (-(s * ofR (R.lnat d))).re * R.cos (-(s * ofR (R.lnat d))).im) +
      -(R.ofQ 0 * (R.exp (-(s * ofR (R.lnat d))).re * R.sin (-(s * ofR (R.lnat d))).im))) _
    exact RE.eqv [R.vonM (d + 1) * (R.exp (-(s * ofR (R.lnat d))).re * R.cos (-(s * ofR (R.lnat d))).im),
        R.exp (-(s * ofR (R.lnat d))).re * R.sin (-(s * ofR (R.lnat d))).im]
      (e1 := .add (.var 0) (.neg (.mul (.const 0) (.var 1)))) (e2 := .var 0) fun v => by qr2
  have hΛ := R.vonM_nonneg (d + 1)
  have hE := R.exp_nonneg (-(s * ofR (R.lnat d))).re
  -- `−Λ e^x ≤ Λ e^x cos y`
  have k : R.Le (-(R.vonM (d + 1) * R.exp (-(s * ofR (R.lnat d))).re))
      (R.vonM (d + 1) * (R.exp (-(s * ofR (R.lnat d))).re * R.cos (-(s * ofR (R.lnat d))).im)) := by
    have k1 := R.mul_le_mul_left' (R.mul_nonneg hΛ hE) hc
    refine R.le_trans (R.le_of_eqv ?_) (R.le_trans k1 (R.le_of_eqv ?_))
    · exact RE.eqv [R.vonM (d + 1), R.exp (-(s * ofR (R.lnat d))).re] (e1 := .neg (.mul (.var 0) (.var 1)))
        (e2 := .mul (.mul (.var 0) (.var 1)) (.neg (.const 1))) fun v => by qr2
    · exact RE.eqv [R.vonM (d + 1), R.exp (-(s * ofR (R.lnat d))).re, R.cos (-(s * ofR (R.lnat d))).im]
        (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) fun v => by qr2
  exact R.le_trans (R.le_of_eqv (R.neg_respects e1)) (R.le_trans k (R.le_of_eqv (R.eqv_symm e2)))

theorem dsum_re_lower (s : Cx) : ∀ N, R.Le (-(dsum (lamT ⟨s.re, R.ofQ 0⟩) N).re) (dsum (lamT s) N).re
  | 0 => lamT_re_lower s 0
  | N + 1 => by
    show R.Le (-((dsum (lamT ⟨s.re, R.ofQ 0⟩) N).re + (lamT ⟨s.re, R.ofQ 0⟩ (N + 1)).re))
      ((dsum (lamT s) N).re + (lamT s (N + 1)).re)
    refine R.le_trans (R.le_of_eqv (RE.eqv [(dsum (lamT ⟨s.re, R.ofQ 0⟩) N).re, (lamT ⟨s.re, R.ofQ 0⟩ (N + 1)).re]
      (e1 := .neg (.add (.var 0) (.var 1))) (e2 := .add (.neg (.var 0)) (.neg (.var 1))) fun v => by qr2)) ?_
    exact R.add_le_add (dsum_re_lower s N) (lamT_re_lower s (N + 1))

theorem re_nearL {a A : R} {k : Nat} (h : R.Le (R.abs (a + -A)) (R.ofQ (invSucc k + invSucc k))) :
    R.Le a (A + R.ofQ (invSucc k + invSucc k)) :=
  R.le_trans (R.le_of_eqv (RE.eqv [a, A] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1))))
    fun v => by qr2)) (R.add_le_add (R.le_refl _) (R.le_trans (R.le_abs_self' _) h))

theorem le_of_smallR' {X Y C : R} (_hC : R.Le (R.ofQ 0) C) (h : ∀ n, R.Le X (Y + C * R.ofQ (invSucc n))) :
    R.Le X Y :=
  R.le_of_le_add_small (c := R.bound C) fun n => R.le_trans (h n) (R.add_le_add (R.le_refl _)
    (R.le_trans (R.mul_le_mul_nonneg (R.le_trans (R.le_abs_self' _) (R.abs_le_bound C)) (R.ofQ_le (invSucc_nonneg n)))
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (R.bound C))) (.const (invSucc n)))
        (e2 := .const (ofInt ((R.bound C : Nat) : Int) * invSucc n)) fun _ => Q.eqv_refl _))))

set_option maxHeartbeats 400000 in
/-- **`−Re L(σ) ≤ Re L(σ + it)`**. -/
theorem lam_re_lower {j : Nat} {s : Cx} (hs : ZHalf j s) :
    R.Le (-(Lam j ⟨s.re, R.ofQ 0⟩ hs).re) (Lam j s hs).re := by
  refine le_of_smallR' (C := R.ofQ (mq 4)) (R.ofQ_le (ofInt_nonneg 4)) fun k => ?_
  have hN : dμ (2 * (8 * j + 8)) (2 * j + 1) k ≤ dμ (2 * (8 * j + 8)) (2 * j + 1) k := Nat.le_refl _
  have l1 := (dSeq (lamT s) (2 * (8 * j + 8)) (2 * j + 1) (lamT_bound hs)).lim_spec k _ hN
  have l2 := (dSeq (lamT ⟨s.re, R.ofQ 0⟩) (2 * (8 * j + 8)) (2 * j + 1) (lamT_bound (s := ⟨s.re, R.ofQ 0⟩) hs)).lim_spec k _ hN
  have a1 : R.Le (R.abs ((dsum (lamT s) (dμ (2 * (8 * j + 8)) (2 * j + 1) k)).re + -(Lam j s hs).re))
      (R.ofQ (invSucc k + invSucc k)) :=
    R.le_trans (abs_re_le (dsum (lamT s) (dμ (2 * (8 * j + 8)) (2 * j + 1) k) + -Lam j s hs)) l1
  have a2 : R.Le (R.abs ((dsum (lamT ⟨s.re, R.ofQ 0⟩) (dμ (2 * (8 * j + 8)) (2 * j + 1) k)).re +
      -(Lam j ⟨s.re, R.ofQ 0⟩ hs).re)) (R.ofQ (invSucc k + invSucc k)) :=
    R.le_trans (abs_re_le (dsum (lamT ⟨s.re, R.ofQ 0⟩) (dμ (2 * (8 * j + 8)) (2 * j + 1) k) + -Lam j ⟨s.re, R.ofQ 0⟩ hs)) l2
  have d := dsum_re_lower s (dμ (2 * (8 * j + 8)) (2 * j + 1) k)
  generalize (dsum (lamT s) (dμ (2 * (8 * j + 8)) (2 * j + 1) k)).re = a at a1 d
  generalize (dsum (lamT ⟨s.re, R.ofQ 0⟩) (dμ (2 * (8 * j + 8)) (2 * j + 1) k)).re = b at a2 d
  generalize (Lam j s hs).re = A at a1 ⊢
  generalize (Lam j ⟨s.re, R.ofQ 0⟩ hs).re = B at a2 ⊢
  -- `−B ≤ −b + e ≤ a + e ≤ A + 2e`
  have hb : R.Le (-B) (-b + R.ofQ (invSucc k + invSucc k)) := by
    have := R.le_trans (R.le_abs_self' _) a2
    refine R.le_trans (R.le_of_eqv (RE.eqv [b, B] (e1 := .neg (.var 1))
      (e2 := .add (.neg (.var 0)) (.add (.var 0) (.neg (.var 1)))) fun v => by qr2)) ?_
    exact R.add_le_add (R.le_refl _) this
  have ha : R.Le a (A + R.ofQ (invSucc k + invSucc k)) := re_nearL a1
  refine R.le_trans hb (R.le_trans (R.add_le_add d (R.le_refl _)) (R.le_trans (R.add_le_add ha (R.le_refl _))
    (R.le_of_eqv ?_)))
  exact RE.eqv [A] (e1 := .add (.add (.var 0) (.const (invSucc k + invSucc k))) (.const (invSucc k + invSucc k)))
    (e2 := .add (.var 0) (.mul (.const (mq 4)) (.const (invSucc k)))) fun v => by qrh2

theorem ghL_alg (G H : Cx) : Eqv (G) (H + (G + -H)) :=
  ⟨RE.eqv [(G).re, (G).im, (H).re, (H).im]
      (e1 := (.var 0))
      (e2 := (.add (.var 2) (.add (.var 0) (.neg (.var 2)))))
      fun v => by qr2,
   RE.eqv [(G).re, (G).im, (H).re, (H).im]
      (e1 := (.var 1))
      (e2 := (.add (.var 3) (.add (.var 1) (.neg (.var 3)))))
      fun v => by qr2⟩


theorem norm_lower_of_close {G H : Cx} {g e : R} (hG : R.Le g (norm G)) (hd : R.Le (norm (G + -H)) e) :
    R.Le (g + -e) (norm H) := by
  have h1 : R.Le (norm G) (norm H + e) :=
    R.le_trans (R.le_of_eqv (norm_respects (ghL_alg G H))) (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_refl _) hd))
  refine R.le_trans (R.add_le_add (R.le_trans hG h1) (R.le_refl _)) (R.le_of_eqv ?_)
  exact RE.eqv [norm H, e] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 1))) (e2 := .var 0) fun v => by qr2

theorem fin_W {L L0 i W : Cx} {P : Q} (hcmp : R.Le (L + -i + W).re (R.ofQ 1)) (hi : R.Le i.re (R.ofQ 2))
    (hlo : R.Le (-L0.re) L.re) (hp : R.Le L0.re (R.ofQ P)) : R.Le W.re (R.ofQ (1 + 2 + P)) := by
  refine R.le_trans (R.le_of_eqv (RE.eqv [L.re, i.re, W.re] (e1 := .var 2)
      (e2 := .add (.add (.add (.var 0) (.neg (.var 1))) (.var 2)) (.add (.neg (.var 0)) (.var 1))) fun v => by qr2))
    (R.le_trans (R.add_le_add hcmp (R.add_le_add (R.le_trans (R.neg_le_neg hlo) (R.le_trans (R.le_of_eqv (RE.eqv [L0.re]
      (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun v => by qr2)) hp)) hi)) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.const 1) (.add (.const P) (.const 2))) (e2 := .const (1 + 2 + P)) fun _ => by qr2)))

set_option maxHeartbeats 4000000 in
/-- **The model's root sum at `s₁ = σ + iτ`**: `Re Σ_a 1/(s₁ − c − a) ≤ 3 + (M + 1) + C₀` (from `logd_model`,
`Re L(s₁) ≥ −L(σ)` and the pole bound), and for every root the separation and the case `Re(s₁ − c − a) ≥ 0` or
`|s₁ − c − a| ≥ 5/2`. -/
theorem point_W (z T Mm KK : Nat) (hT : 6 ≤ T) (hMm : 1 ≤ Mm) (hB : 2 * etaB 0 2 ≤ Mm + 1) {τ : R}
    (hγ : R.Le (R.abs (τ + -R.ofQ (mq T))) (R.ofQ qH))
    (hX : Q.Lt (mq 4 * (eM z T * eM z T)) (ℓx Mm * ℓx Mm))
    (hK : Q.Le (mq (KK + 1) * eM z T) (mq 1))
    (hg : 0 < (gMz Mm).num) (heg : 0 < (gMz Mm * 1).num)
    (hC : Q.Le (mq 2 * ((εd KK + qbF z T Mm * eM z T) * (εd KK + qbF z T Mm * eM z T)))
      ((gMz Mm * 1) * (gMz Mm * 1))) :
    R.Le (wsumL (pfactor (DM z T + 3) (zpT z T) (zpT_hlp z T) (zpT_hlead z T)).1 (2 * Mm + 2)
        ((⟨σM Mm, τ⟩ : Cx) + -zcT T)).re (R.ofQ (1 + 2 + (mq (Mm + 1) + mq (2 * (etaB 0 2 + etaDB 0 2))))) ∧
    (∀ zr, zr ∈ (pfactor (DM z T + 3) (zpT z T) (zpT_hlp z T) (zpT_hlead z T)).1 →
      R.Le (R.ofQ (invSucc 0)) (R.ofQ (mq ((2 * Mm + 2) * (2 * Mm + 2))) * dsq 0 0 (((⟨σM Mm, τ⟩ : Cx) + -zcT T) + -zr)) ∧
      (R.Le (R.ofQ 0) (((⟨σM Mm, τ⟩ : Cx) + -zcT T) + -zr).re ∨
        R.Le (R.ofQ qR52) (norm (((⟨σM Mm, τ⟩ : Cx) + -zcT T) + -zr)))) ∧
    R.Le (R.ofQ (gMz Mm) + -R.ofQ (eM z T)) (norm (κM z T * peval (zpT z T) ((⟨σM Mm, τ⟩ : Cx) + -zcT T))) := by
  have he0 : Q.Le 0 (eM z T) := invSucc_nonneg _
  -- A: the plain model at every point of the zone
  have hmod : ∀ a (ha : Zone T a), R.Le (norm ((ofR (R.ofQ 1) + (a + -ofR (R.ofQ 1)) * eta 1 (T + 6) a ha.hs ha.hS) +
      -(κM z T * peval (zpT z T) (a + -zcT T)))) (R.ofQ (eM z T)) :=
    fun a ha => zm_G z T ha.hu ha.hS ha.hk ha.hσ ha.hs ha.hS
  -- C: the reading of `γ` and the point `s₁ = σ + iγ`
  obtain ⟨hy1, hy2, hy3⟩ := read_y0 hγ
  have hs1c : R.Le (norm ((⟨σM Mm, τ⟩ : Cx) + -ctr (σQ Mm) (τ.seq 999))) (R.ofQ (invSucc 999)) := by
    refine R.le_trans (R.add_le_add (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqv []
      (e1 := .add (.add (.const 1) (.const (invSucc Mm))) (.neg (.const (1 + invSucc Mm)))) (e2 := .const 0)
      fun v => by qrc)) (R.abs_of_nonneg (R.le_refl _)))) hy3) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const 0) (.const (invSucc 999))) (e2 := .const (invSucc 999))
        fun _ => show Q.Eqv (0 + invSucc 999) (invSucc 999) by decide))
  have zs1 : Zone T (⟨σM Mm, τ⟩ : Cx) := zoneM hT hMm hy1 hy2 (R.le_trans hs1c (R.ofQ_le (by decide)))
  -- D: the box and `G` on it
  have hw : Q.Le 0 (invSucc 3) := invSucc_nonneg 3
  have hbox : ∀ s, Box (σQ Mm) (τ.seq 999) (invSucc 3) s → EDom 1 (T + 6) s := fun s hb =>
    have hz := box_zone hT hMm hy1 hy2 hb
    ⟨hz.hs, hz.hS⟩
  have hDB : Q.Le (mq 4 * rho 15) (invSucc 3) := by decide
  have hS1 : ∀ s, DB (ctr (σQ Mm) (τ.seq 999)) 15 s → R.Le (norm (s + -ofR (R.ofQ 1))) (R.ofQ (mq (T + 7))) :=
    fun s hs => R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (box_zone hT hMm hy1 hy2 (db_box15 hs)).hS
      (R.le_of_eqv (R.eqv_trans (norm_neg _) (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (by decide)))))))
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq (T + 6))) (.const 1)) (e2 := .const (mq (T + 7)))
        fun v => by qrc)))
  -- E: `G` on the box, its derivative data, and the model error on the Cauchy disc
  have hGd := (GT_der hw hbox hDB hS1).2
  have clampE : ∀ s (hb : Box (σQ Mm) (τ.seq 999) (invSucc 3) s) (hs : ZStrip 1 s)
      (hS : R.Le (norm s) (R.ofQ (mq (T + 6)))), Eqv (eT hw hbox s) (eta 1 (T + 6) s hs hS) :=
    fun s hb hs hS => eta_eqv _ _ _ _ (clampSq_eqv hb)
  have clampD : ∀ s (hb : Box (σQ Mm) (τ.seq 999) (invSucc 3) s) (hs : ZStrip 1 s)
      (hS : R.Le (norm s) (R.ofQ (mq (T + 6)))), Eqv (eTD hw hbox s) (etaD 1 (T + 6) s hs hS) :=
    fun s hb hs hS => etaD_eqv _ _ _ _ (clampSq_eqv hb)
  have herr : ∀ w, DS (ctr (σQ Mm) (τ.seq 999)) 15 w → R.Le (norm (GT hw hbox w +
      -Hp (zcT T) (κM z T) (zpT z T) w)) (R.ofQ (eM z T)) := fun w hw' =>
    have hb := db_box15 (ds_db15 hw')
    have hz := box_zone hT hMm hy1 hy2 hb
    R.le_of_eqv_of_le (norm_respects (add_respects (add_respects (eqv_refl _) (mul_respects (eqv_refl _)
      (clampE w hb hz.hs hz.hS))) (eqv_refl _))) (hmod w hz)
  -- F: `H` and the bounds
  have hR : ∀ s, DB (ctr (σQ Mm) (τ.seq 999)) 15 s → R.Le (norm (s + -zcT T)) (R.ofQ (mq 4)) :=
    fun s hs => (box_zone hT hMm hy1 hy2 (db_box15 hs)).hu
  have hHd := (Hp_der (zcT T) hR (κM_bd z T) (zpT z T)).2
  have hBH : ∀ s, DB (ctr (σQ Mm) (τ.seq 999)) 15 s → R.Le (norm (Hp (zcT T) (κM z T) (zpT z T) s))
      (R.ofQ (mq (1 * pcBd (zpT z T) 4))) := fun s hs =>
    R.le_trans (norm_mul_le _ _) (rmul_le2 (κM_bd z T) (polyc_bd (zcT T) hR _ s hs) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)
      |> fun h => R.le_trans h (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 1)) (.const (mq (pcBd (zpT z T) 4))))
        (e2 := .const (mq (1 * pcBd (zpT z T) 4))) fun v => by qrc)))
  have hBH' : ∀ s, DB (ctr (σQ Mm) (τ.seq 999)) 15 s → R.Le (norm (Hp' (zcT T) (κM z T) (zpT z T) s))
      (R.ofQ (mq (1 * pcBd (pder (zpT z T)) 4))) := fun s hs =>
    R.le_trans (norm_mul_le _ _) (rmul_le2 (κM_bd z T) (polyc_bd (zcT T) hR _ s hs) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)
      |> fun h => R.le_trans h (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 1)) (.const (mq (pcBd (pder (zpT z T)) 4))))
        (e2 := .const (mq (1 * pcBd (pder (zpT z T)) 4))) fun v => by qrc)))
  -- G: Cauchy's estimate for the derivative error at `s₁`
  have md := model_deriv_err hGd hHd (fun h => GT_resp hw hbox h) (fun h => GTD_resp hw hbox h)
    (fun h => mul_respects (eqv_refl _) (peval_respects_arg _ (add_respects h (eqv_refl _))))
    (fun h => mul_respects (eqv_refl _) (peval_respects_arg _ (add_respects h (eqv_refl _))))
    (GT_bd hw hbox hS1) (GTD_bd hw hbox hS1) hBH hBH' herr hK (r := invSucc 63) (α := invSucc 2) (β := mq 29)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hs1c (j := 99) (by decide)
  have hGP' : R.Le (norm (GTD hw hbox ⟨σM Mm, τ⟩ + -Hp' (zcT T) (κM z T) (zpT z T) ⟨σM Mm, τ⟩))
      (R.ofQ (εd KK)) := by
    have t := R.mul_le_mul_ofQ (invSucc_nonneg KK) md
    refine R.le_trans (R.le_of_eqv (RE.eqv [norm (GTD hw hbox ⟨σM Mm, τ⟩ +
      -Hp' (zcT T) (κM z T) (zpT z T) ⟨σM Mm, τ⟩)] (e1 := .var 0)
      (e2 := .mul (.const (invSucc KK)) (.mul (.const (mq (KK + 1))) (.var 0))) fun v => by qrc)) (R.le_trans t
        (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (invSucc KK)) (.const (mq (2 * (1 * 2)) * mq 29)))
          (e2 := .const (εd KK)) fun v => by qrc)))
  -- H: the log-derivative identity at `s₁`, moved to the clamped `G`
  have hb1 : Box (σQ Mm) (τ.seq 999) (invSucc 3) ⟨σM Mm, τ⟩ := box_of_norm hs1c (by decide)
  have hs1H : ZHalf Mm (⟨σM Mm, τ⟩ : Cx) := R.le_refl _
  have hE1 : EDom 1 (T + 6) (⟨σM Mm, τ⟩ : Cx) := ⟨zs1.hs, zs1.hS⟩
  have lG := lam_G hs1H hE1 zs1.hk
  have eG1 : Eqv (GT hw hbox ⟨σM Mm, τ⟩) (ofR (R.ofQ 1) + ((⟨σM Mm, τ⟩ : Cx) + -ofR (R.ofQ 1)) *
      eta 1 (T + 6) ⟨σM Mm, τ⟩ hE1.1 hE1.2) :=
    add_respects (eqv_refl _) (mul_respects (eqv_refl _) (clampE _ hb1 hE1.1 hE1.2))
  have eD1 : Eqv (GTD hw hbox ⟨σM Mm, τ⟩) (eta 1 (T + 6) ⟨σM Mm, τ⟩ hE1.1 hE1.2 +
      ((⟨σM Mm, τ⟩ : Cx) + -ofR (R.ofQ 1)) * etaD 1 (T + 6) ⟨σM Mm, τ⟩ hE1.1 hE1.2) :=
    add_respects (clampE _ hb1 hE1.1 hE1.2) (mul_respects (eqv_refl _) (clampD _ hb1 hE1.1 hE1.2))
  have hLG : Eqv ((Lam Mm ⟨σM Mm, τ⟩ hs1H + -inv ((⟨σM Mm, τ⟩ : Cx) + -ofR (R.ofQ 1)) ⟨0, zs1.hk⟩) *
      GT hw hbox ⟨σM Mm, τ⟩) (-GTD hw hbox ⟨σM Mm, τ⟩) :=
    eqv_trans (mul_respects (eqv_refl _) eG1) (eqv_trans lG (neg_respects (eqv_symm eD1)))
  -- I: `‖G(s₁)‖ ≥ g`
  have hGl : R.Le (R.ofQ (gMz Mm)) (norm (GT hw hbox ⟨σM Mm, τ⟩)) := by
    have hz := zeta_lower_mu hs1H
    have hx : R.Le (R.ofQ 1) (norm ((⟨σM Mm, τ⟩ : Cx) + -ofR (R.ofQ 1))) := R.le_trans (R.ofQ_le (by decide)) zs1.hk
    have lo : R.Le (R.ofQ (gMz Mm)) (norm (((⟨σM Mm, τ⟩ : Cx) + -ofR (R.ofQ 1)) * zeta Mm ⟨σM Mm, τ⟩ hs1H)) :=
      G_low (by simp only [invSucc]; decide) hx hz
    have z1 : Eqv (zeta Mm ⟨σM Mm, τ⟩ hs1H) (inv ((⟨σM Mm, τ⟩ : Cx) + -ofR (R.ofQ 1)) ⟨0, zs1.hk⟩ +
        eta 1 (T + 6) ⟨σM Mm, τ⟩ hE1.1 hE1.2) := zeta_eqv_zetaC hs1H hE1.1 hE1.2 ⟨0, zs1.hk⟩
    have z2 : Eqv (((⟨σM Mm, τ⟩ : Cx) + -ofR (R.ofQ 1)) * zeta Mm ⟨σM Mm, τ⟩ hs1H)
        (ofR (R.ofQ 1) + ((⟨σM Mm, τ⟩ : Cx) + -ofR (R.ofQ 1)) * eta 1 (T + 6) ⟨σM Mm, τ⟩ hE1.1 hE1.2) :=
      eqv_trans (mul_respects (eqv_refl _) z1) (eqv_trans (ge_alg _ _ _) (add_respects (mul_inv _ _) (eqv_refl _)))
    exact R.le_of_le_of_eqv lo (norm_respects (eqv_trans z2 (eqv_symm eG1)))

  -- J: the roots of the plain model
  have hlp := zpT_hlp z T
  have hlead := zpT_hlead z T
  have hcz : ∀ zr : Cx, Eqv ((zcT T + zr) + -zcT T) zr := fun zr =>
    eqv_trans (add_respects (add_comm' _ _) (eqv_refl _)) (eqv_trans (add_assoc' _ _ _) (eqv_trans
      (add_respects (eqv_refl _) (sub_self_zero _)) (eqv_symm (add_zero' _))))
  have hcn : R.Le (norm (zcT T)) (R.ofQ (mq 2 + mq T)) :=
    R.add_le_add (abs_ofQ_le (M := 2) (by unfold σc Q.abs Q.Le mq ofInt; decide)) (abs_ofQ_mq T)
  have he0 : Q.Le 0 (eM z T) := invSucc_nonneg _
  have rc : ∀ zr, zr ∈ (pfactor (DM z T + 3) (zpT z T) hlp hlead).1 →
      R.Le (R.ofQ (invSucc 0)) (R.ofQ (mq ((2 * Mm + 2) * (2 * Mm + 2))) * dsq 0 0 (((⟨σM Mm, τ⟩ : Cx) + -zcT T) + -zr)) ∧
      (R.Le (R.ofQ 0) (((⟨σM Mm, τ⟩ : Cx) + -zcT T) + -zr).re ∨
        R.Le (R.ofQ qR52) (norm (((⟨σM Mm, τ⟩ : Cx) + -zcT T) + -zr))) := by
    intro zr hzr
    have hroot := pfactor_root hlp hlead hzr
    refine root_case (c := zcT T) (Mm := Mm) ?_ ?_ ?_
    · intro hz4
      have haS : R.Le (norm (zcT T + zr)) (R.ofQ (mq (T + 6))) :=
        R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hcn hz4) (R.le_of_eqv_of_le (RE.eqv []
          (e1 := .add (.const (mq 2 + mq T)) (.const (mq 4))) (e2 := .const (mq 2 + mq T + mq 4)) fun _ => Q.eqv_refl _)
          (R.ofQ_le (by unfold Q.Le mq ofInt; simp only [add_num, add_den]; push_cast; omega))))
      have hak : R.Le (R.ofQ (invSucc 0)) (norm (zcT T + zr + -ofR (R.ofQ 1))) := by
        have hi : R.Le (R.ofQ (mq T + -mq 4)) (zcT T + zr + -ofR (R.ofQ 1)).im := by
          refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq T + -mq 4)) (e2 := .add (.const (mq T)) (.neg (.const (mq 4))))
            fun _ => Q.eqv_refl _)) (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.le_trans (R.le_trans
              (R.le_trans (R.le_abs_self' (-zr.im)) (R.le_of_eqv (R.abs_neg_eqv _))) (abs_im_le zr)) hz4)))
              (R.le_of_eqv (RE.eqv [zr.im] (e1 := .add (.const (mq T)) (.neg (.neg (.var 0))))
                (e2 := .add (.add (.const (mq T)) (.var 0)) (.neg (.const 0))) fun v => by qrc)))
        have hT4 : Q.Le (invSucc 0) (mq T + -mq 4) := by
          unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den]; push_cast; omega
        exact R.le_trans (R.le_trans (R.ofQ_le hT4) hi) (R.le_trans (R.le_abs_self' _) (abs_im_le _))
      have hG : ∀ hs : ZStrip 1 (zcT T + zr), R.Le (norm (ofR (R.ofQ 1) + (zcT T + zr + -ofR (R.ofQ 1)) *
          eta 1 (T + 6) (zcT T + zr) hs haS)) (R.ofQ (eM z T)) := fun hs => by
        have hu' : R.Le (norm (zcT T + zr + -zcT T)) (R.ofQ (mq 4)) := R.le_of_eqv_of_le (norm_respects (hcz zr)) hz4
        have hσ' : R.Le (R.ofQ 1 + R.ofQ (invSucc 15) + R.ofQ (invSucc 15)) ((zcT T + zr).re + R.ofQ (mq 4)) :=
          R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.add (.const 1) (.const (invSucc 15))) (.const (invSucc 15)))
            (e2 := .const (1 + invSucc 15 + invSucc 15)) fun _ => Q.eqv_refl _)) (R.le_trans (R.ofQ_le
              (by decide : Q.Le (1 + invSucc 15 + invSucc 15) (invSucc 1 + mq 4))) (R.le_trans (R.le_of_eqv (RE.eqv []
                (e1 := .const (invSucc 1 + mq 4)) (e2 := .add (.const (invSucc 1)) (.const (mq 4))) fun _ => Q.eqv_refl _))
                (R.add_le_add hs (R.le_refl _))))
        have mz := zm_G z T hu' haS hak hσ' hs haS
        have ep : Eqv (κM z T * peval (zpT z T) (zcT T + zr + -zcT T)) (ofR (R.ofQ 0)) :=
          eqv_trans (mul_respects (eqv_refl _) (eqv_trans (peval_respects_arg _ (hcz zr)) hroot)) (mul_zero_eqv _)
        have e2 : Eqv (ofR (R.ofQ 1) + (zcT T + zr + -ofR (R.ofQ 1)) * eta 1 (T + 6) (zcT T + zr) hs haS)
            ((ofR (R.ofQ 1) + (zcT T + zr + -ofR (R.ofQ 1)) * eta 1 (T + 6) (zcT T + zr) hs haS) +
              -(κM z T * peval (zpT z T) (zcT T + zr + -zcT T))) :=
          eqv_trans (add_zero' _) (add_respects (eqv_refl _) (eqv_trans (eqv_symm neg_zero_eqv) (neg_respects (eqv_symm ep))))
        exact R.le_of_eqv_of_le (norm_respects e2) mz
      have ex := excl_at (j' := 2 * Mm + 1) haS hak hG he0 hX
      exact R.le_trans ex (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.const (invSucc (2 * Mm + 1))))
        (e2 := .const (1 + invSucc (2 * Mm + 1))) fun _ => Q.eqv_refl _))
    · exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (1 + invSucc Mm)) (e2 := .add (.const 1) (.const (invSucc Mm)))
        fun _ => Q.eqv_refl _)) (R.le_of_eqv (eqv_symm (ca_alg (zcT T) ⟨σM Mm, τ⟩)).1)
    · have a1 : R.Le (R.abs (σM Mm + -R.ofQ σc)) (R.ofQ qZ38) := by
        refine R.le_of_eqv_of_le (R.abs_respects (RE.eqv [] (e1 := .add (.add (.const 1) (.const (invSucc Mm))) (.neg (.const σc)))
          (e2 := .add (.const (σQ Mm)) (.neg (.const σc))) fun _ => Q.eqv_refl _)) (abs_sub_le_Q (R.ofQ_le ?_) (R.ofQ_le ?_))
        · unfold σc σQ Q.Le invSucc; simp only [add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
            show (1 : Q).den = 1 from rfl]; push_cast; omega
        · unfold σc σQ Q.Le invSucc; simp only [add_num, add_den, show (1 : Q).num = 1 from rfl,
            show (1 : Q).den = 1 from rfl]; push_cast; omega
      exact R.le_trans (R.add_le_add a1 hγ) (R.le_trans (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const qZ38) (.const qH)) (e2 := .const (qZ38 + qH))
        fun _ => Q.eqv_refl _)) (R.ofQ_le (by decide)))
  -- L: the size of the root sum
  have hlen := (pfactor (DM z T + 3) (zpT z T) hlp hlead).2.1
  have hQb : R.Le (norm (wsumL (pfactor (DM z T + 3) (zpT z T) hlp hlead).1 (2 * Mm + 2) ((⟨σM Mm, τ⟩ : Cx) + -zcT T)))
      (R.ofQ (qbF z T Mm)) := by
    have i2 := wsum_norm_le (m := 2 * Mm + 2) (by omega) _ (fun zr h => (rc zr h).1)
    rw [hlen] at i2
    exact i2
  -- M: the comparison
  have hs1DS : DS (ctr (σQ Mm) (τ.seq 999)) 15 ⟨σM Mm, τ⟩ := R.le_trans hs1c (R.ofQ_le (by decide))
  have cmp := logd_model (L := Lam Mm ⟨σM Mm, τ⟩ hs1H) (m := 2 * Mm + 2) hlp hlead (fun zr h => (rc zr h).1) hLG
    (herr _ hs1DS) hGP' hQb hGl hg heg hC
  -- N: the final inequality
  have hi : R.Le (inv ((⟨σM Mm, τ⟩ : Cx) + -ofR (R.ofQ 1)) ⟨0, zs1.hk⟩).re (R.ofQ 2) :=
    R.le_trans (R.le_trans (R.le_abs_self' _) (abs_re_le _)) (R.le_trans (norm_invW_le (mul_inv _ ⟨0, zs1.hk⟩)
      (δ := invSucc 0) (by decide) zs1.hk) (R.le_of_eqv (R.ofQ_eqv (by decide))))
  have hlo := lam_re_lower hs1H
  have hpole := lam_pole hB
  have hHp : R.Le (R.ofQ (gMz Mm) + -R.ofQ (eM z T)) (norm (Hp (zcT T) (κM z T) (zpT z T) ⟨σM Mm, τ⟩)) :=
    norm_lower_of_close hGl (herr _ hs1DS)
  refine ⟨fin_W cmp hi hlo hpole, rc, hHp⟩


end Cx

end TDLean.Constructive

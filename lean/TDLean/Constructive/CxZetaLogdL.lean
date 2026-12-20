/-
  TDLean.Constructive.CxZetaLogdL -- **W341: EF10j, `G′/G` bounded on the pigeonhole line**.

  `Cx.zeta_lowL` (the line, the lower bound, Landau's bound for the model's roots and their separation) with
  `Cx.model_DL`, `Cx.deriv_ptL` (`ε = 1/A`, `ε′ = 8(m+1)/A`) through `Cx.logd_line_bd`, for `G = 1 + (s−1)η`
  on any clamp box and domain in the zone at height `T`:
  * **`Cx.logd_lowL`**: for every `T ≥ 5` there is a height `T − 1/4 + i/(S_h+1)`, `i ≤ B`, such that at every
    admissible point `s` of that line (with an `8/(m+1)`-neighbourhood in the domain)
    **`|G(s)| ≥ 1/(8A)`** and **`‖G′(s)/G(s)‖ ≤ 16(8(m+1) + q_L) + q_L`**, where
    `q_L = B·2(F+1) + 400(L₀+2) + 40(D+3)` (`D + 3` = the model's length) (`Cx.qLL`) does not involve `A`.
  The factor `1/A` cancels: the lower bound and both model errors are of the same size, so only their ratio
  enters. With `B = O(log T)`, `F = 8B + 7`, `L₀, D = O(log T · log log T)` (from the definitions in
  `CxBudgetNat`/`CxBudgetPig`) this is the classical `O(log² T)`; that growth statement itself is not
  formalized here.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaModelL
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- push_cast-free copy (core `push_cast` loops here). -/
local macro "qrprN" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl,
    show (4 : Q).num = 4 from rfl, show (4 : Q).den = 1 from rfl]; try iring))


/-- **`‖xy‖ ≥ g`** from `‖x‖ ≥ a`, `‖y‖ ≥ b` and `4g² ≤ (ab)²`. -/
theorem norm_mul_lowR {x y : Cx} {a b : R} {g : Q} (hg : 0 < g.num) (ha : R.Le (R.ofQ 0) a)
    (hb : R.Le (R.ofQ 0) b) (hx : R.Le a (norm x)) (hy : R.Le b (norm y))
    (hgab : R.Le (R.ofQ (mq 4) * (R.ofQ g * R.ofQ g)) (a * a * (b * b))) : R.Le (R.ofQ g) (norm (x * y)) := by
  have a1 := rmul_le2 hx hx (norm_nonneg _) ha
  have a2 := rmul_le2 hy hy (norm_nonneg _) hb
  have a12 := rmul_le2 a1 a2 (R.mul_nonneg (norm_nonneg x) (norm_nonneg x)) (R.mul_nonneg hb hb)
  have b' := rmul_le2 (norm_sq_le_two x) (norm_sq_le_two y) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) (normSq_nonneg x))
    (R.mul_nonneg (norm_nonneg y) (norm_nonneg y))
  have c := R.le_of_eqv_of_le (R.eqv_symm (normSq_mul x y)) (normSq_le_norm_sq (x * y))
  have s1 : R.Le (R.ofQ (mq 4) * (R.ofQ g * R.ofQ g)) (R.ofQ (mq 4) * (norm (x * y) * norm (x * y))) :=
    R.le_trans hgab (R.le_trans a12 (R.le_trans b' (R.le_trans (R.le_of_eqv (RE.eqv [normSq x, normSq y]
      (e1 := .mul (.mul (.const (mq 2)) (.var 0)) (.mul (.const (mq 2)) (.var 1)))
      (e2 := .mul (.const (mq 4)) (.mul (.var 0) (.var 1))) fun v => by qrpr)) (R.mul_le_mul_ofQ (ofInt_nonneg 4) c))))
  refine R.ge_of_sq_ge_q hg (norm_nonneg _) (R.le_trans (R.le_of_eqv ?_)
    (R.le_trans (R.mul_le_mul_ofQ (invSucc_nonneg 3) s1) (R.le_of_eqv ?_)))
  · exact RE.eqv [R.ofQ g] (e1 := .mul (.var 0) (.var 0))
      (e2 := .mul (.const (invSucc 3)) (.mul (.const (mq 4)) (.mul (.var 0) (.var 0)))) fun v => by qrpr
  · exact RE.eqv [norm (x * y)] (e1 := .mul (.const (invSucc 3)) (.mul (.const (mq 4)) (.mul (.var 0) (.var 0))))
      (e2 := .mul (.var 0) (.var 0)) fun v => by qrpr

theorem wsumL_respects (m : Nat) {x y : Cx} (h : Eqv x y) : ∀ zs : List Cx, Eqv (wsumL zs m x) (wsumL zs m y)
  | [] => eqv_refl _
  | _ :: zs => add_respects (kern_respects 0 0 m (add_respects h (eqv_refl _))) (wsumL_respects m h zs)

theorem dsq_respects {a b : Cx} (h : Eqv a b) : R.Eqv (dsq 0 0 a) (dsq 0 0 b) :=
  R.eqv_trans (dsq_normSq a) (R.eqv_trans (normSq_respects h) (R.eqv_symm (dsq_normSq b)))

theorem cx_sub_alg (c x : Cx) : Eqv (c + x + -c) x :=
  ⟨RE.eqv [c.re, x.re] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1) fun v => by qrpr,
    RE.eqv [c.im, x.im] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1) fun v => by qrpr⟩

/-- **Landau's bound as a natural number** (`(9/10)^K ≤ 1`). -/
theorem landau_nat (B F L0 n K : Nat) :
    R.Le (R.ofQ 1 * R.ofQ (mq (B * (2 * (F + 1)))) +
      ((R.ofQ (mq 4) * (R.ofQ (mq L0) + R.ofQ 2)) * (R.ofQ (mq (9 + 1)) * R.ofQ (mq (9 + 1))) +
        R.ofQ 1 * (R.ofQ (mq n) * (R.ofQ (mq (2 * (0 + 1))) * (R.pw (R.ofQ q910) K * R.ofQ (mq (2 * (9 + 1))))))))
      (R.ofQ (mq (B * (2 * (F + 1)) + 400 * (L0 + 2) + 40 * n))) := by
  have hp : R.Le (R.pw (R.ofQ q910) K) (R.ofQ 1) :=
    R.pw_le_one (R.ofQ_le (by unfold q910 Q.Le; decide)) (R.ofQ_le (by unfold q910 Q.Le; decide)) K
  refine R.le_trans (R.add_le_add (R.le_refl _) (R.add_le_add (R.le_refl _) (R.mul_le_mul_ofQ (by decide)
    (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
      (R.mul_le_mul_nonneg hp (R.ofQ_le (ofInt_nonneg _)))))))) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .add (.mul (.const 1) (.const (mq (B * (2 * (F + 1))))))
      (.add (.mul (.mul (.const (mq 4)) (.add (.const (mq L0)) (.const 2))) (.mul (.const (mq (9 + 1))) (.const (mq (9 + 1)))))
        (.mul (.const 1) (.mul (.const (mq n)) (.mul (.const (mq (2 * (0 + 1)))) (.mul (.const 1) (.const (mq (2 * (9 + 1))))))))))
    (e2 := .const (mq (B * (2 * (F + 1)) + 400 * (L0 + 2) + 40 * n))) fun v => by qrprN

/-- `4(ε′ + qε)² = (g e)²` for `ε = t`, `ε′ = 8(a+1)t`, `g = t/8`, `e = 16(8(a+1) + c)`. -/
theorem hcondL (t : Q) (a c : Nat) :
    Q.Le (mq 4 * ((mq (2 * (1 * 2)) * mq (2 * (a + 1)) * t + mq c * t) * (mq (2 * (1 * 2)) * mq (2 * (a + 1)) * t + mq c * t)))
      ((t * invSucc 7 * mq (16 * (4 * (2 * (a + 1)) + c))) * (t * invSucc 7 * mq (16 * (4 * (2 * (a + 1)) + c)))) :=
  Q.le_of_eqv (by
    unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul]; push_cast; iring)

/-- **Landau's bound on the line**, `O(log² T)` (`A`-free). -/
def qLL (T : Nat) : Nat :=
  bpB (zK 7) (T + 6) * (2 * (FL T + 1)) + 400 * (bqL0 (FL T) (zK 7) (T + 6) + 2) +
    40 * (gpoly (zcT T) (bqN0 (FL T) (zK 7) (T + 6)) (bqD (FL T) (zK 7) (T + 6))).length
/-- The transfer error `16(8(m+1) + q_L)`. -/
abbrev eoL (m T : Nat) : Nat := 16 * (4 * (2 * (m + 1)) + qLL T)

theorem qLL_ge (T : Nat) : R.Le (R.ofQ 1 * R.ofQ (mq (bpB (zK 7) (T + 6) * (2 * (FL T + 1)))) +
      ((R.ofQ (mq 4) * (R.ofQ (mq (bqL0 (FL T) (zK 7) (T + 6))) + R.ofQ 2)) * (R.ofQ (mq (9 + 1)) * R.ofQ (mq (9 + 1))) +
        R.ofQ 1 * (R.ofQ (mq (gpoly (zcT T) (bqN0 (FL T) (zK 7) (T + 6)) (bqD (FL T) (zK 7) (T + 6))).length) *
          (R.ofQ (mq (2 * (0 + 1))) * (R.pw (R.ofQ q910) (bqK (FL T) (zK 7) (T + 6)) * R.ofQ (mq (2 * (9 + 1))))))))
      (R.ofQ (mq (qLL T))) :=
  landau_nat (bpB (zK 7) (T + 6)) (FL T) (bqL0 (FL T) (zK 7) (T + 6))
    (gpoly (zcT T) (bqN0 (FL T) (zK 7) (T + 6)) (bqD (FL T) (zK 7) (T + 6))).length (bqK (FL T) (zK 7) (T + 6))

section
variable (T : Nat) {j S : Nat} {x0 y0 w : Q} (hw : Q.Le 0 w) (hbox : ∀ s, Box x0 y0 w s → EDom j S s)
  {D : Cx → Prop} (hDZ : ∀ s, D s → ZoneJ T s) (hDB : ∀ s, D s → Box x0 y0 w s)

include hDZ hDB in
/-- **`G′/G` on the pigeonhole line**: `|G| ≥ 1/(8A)` and `‖G′/G‖ ≤ 16(8(m+1) + q_L) + q_L`. -/
theorem logd_lowL (hT : 5 ≤ T) :
    ∃ iy, iy ≤ bpB (zK 7) (T + 6) ∧ ∀ x : Cx, R.Eqv x.im (R.ofQ (y0c + mq iy * invSucc (ShL T))) →
      R.Le (norm x) (R.ofQ q910 * R.ofQ 1) → R.Le (R.ofQ (mq 2) * normSq x) (R.ofQ q910 * R.ofQ q910 * R.ofQ cfc) →
      ∀ {m : Nat}, (∀ v, R.Le (norm (v + -(zcT T + x))) (R.ofQ (mq 8 * rho m)) → D v) →
        R.Le (R.ofQ (eML T * invSucc 7)) (norm (GT hw hbox (zcT T + x))) ∧
        ∀ a : Apart0 (GT hw hbox (zcT T + x)),
          R.Le (norm (GTD hw hbox (zcT T + x) * inv (GT hw hbox (zcT T + x)) a))
            (R.ofQ (mq (eoL m T)) + R.ofQ (mq (qLL T))) := by
  obtain ⟨iy, hiy, h⟩ := zeta_lowL T hT
  refine ⟨iy, hiy, fun x hxi hxn hxq m hxD => ?_⟩
  have hDs : D (zcT T + x) := hxD _ (R.le_trans (R.le_of_eqv (norm_zero_eqv (sub_self_zero _)))
    (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg 8) (invSucc_nonneg m))))
  have hZ := hDZ _ hDs
  have hσx : R.Le (R.ofQ 1 + R.ofQ (invSucc 15)) ((zcT T + x).re + R.ofQ (mq 4)) :=
    R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ 1 + R.ofQ (invSucc 15)] (e1 := .var 0)
      (e2 := .add (.var 0) (.const 0)) fun v => by qringc)) (R.add_le_add (R.le_refl _) (R.ofQ_le (invSucc_nonneg 15)))) hZ.hσ
  obtain ⟨hlow, hlan, hsep⟩ := h x hxi hxn hxq hZ.hS6 hZ.hk hσx
  have hB := hDB _ hDs
  -- `G = (s − 1) ζ_E(s)`
  have eG : Eqv (GT hw hbox (zcT T + x)) ((zcT T + x + -ofR (R.ofQ 1)) * zetaE (bqN0 (FL T) (zK 7) (T + 6)) (zcT T + x)
      ⟨0, hZ.hk⟩ (emtail_dbound hZ.hS6 hZ.hk (Nat.add_le_add_right (bq_hN0 (FL T) (zK 7) (T + 6)) 2) hσx)) :=
    eqv_trans (GT_zeta hw hbox hB ⟨0, hZ.hk⟩) (mul_respects (eqv_refl _)
      (zetaE_eqv_zetaC (hbox _ hB).1 (hbox _ hB).2 ⟨0, hZ.hk⟩
        (emtail_dbound hZ.hS6 hZ.hk (Nat.add_le_add_right (bq_hN0 (FL T) (zK 7) (T + 6)) 2) hσx)))
  -- `‖s − 1‖ ≥ |Im s| ≥ T − 1/4 ≥ (T+7)/4`
  have hy0 : R.Le (R.ofQ y0c) x.im := R.le_trans (R.ofQ_le (Q.le_add_of_nonneg_right
    (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)))) (R.le_of_eqv (R.eqv_symm hxi))
  have him : R.Le (R.ofQ (mq (T + 6 + 1) * invSucc 3)) (norm (zcT T + x + -ofR (R.ofQ 1))) := by
    refine R.le_trans ?_ (R.le_trans (R.le_abs_self' _) (abs_im_le _))
    have k : R.Le (R.ofQ (mq (T + 6 + 1) * invSucc 3)) (R.ofQ (mq T) + R.ofQ y0c + -R.ofQ 0) :=
      cle (a := mq (T + 6 + 1) * invSucc 3) (b := mq T + y0c + -0) (fun _ => rfl) (fun _ => rfl) (by unfold y0c; qfx)
    exact R.le_trans k (R.add_le_add (R.add_le_add (R.le_refl _) hy0) (R.le_refl _))
  have hg : 0 < (eML T * invSucc 7).num := by unfold eML; simp only [mul_num, invSucc]; decide
  have hGlow : R.Le (R.ofQ (eML T * invSucc 7)) (norm (GT hw hbox (zcT T + x))) := by
    refine R.le_of_le_of_eqv (norm_mul_lowR hg (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg 3)))
      (norm_nonneg _) him (R.le_refl _) ?_) (norm_respects (eqv_symm eG))
    have hP0 : R.Le (R.ofQ 0) (R.ofQ (mq (T + 6 + 1)) * norm (zetaE (bqN0 (FL T) (zK 7) (T + 6)) (zcT T + x)
        ⟨0, hZ.hk⟩ (emtail_dbound hZ.hS6 hZ.hk (Nat.add_le_add_right (bq_hN0 (FL T) (zK 7) (T + 6)) 2) hσx))) :=
      R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)
    have sq := R.mul_le_mul_ofQ (Q.mul_nonneg (invSucc_nonneg 3) (invSucc_nonneg 3))
      (rmul_le2 hlow hlow hP0 (R.ofQ_le (invSucc_nonneg _)))
    refine R.le_trans (R.le_of_eqv ?_) (R.le_trans sq (R.le_of_eqv ?_))
    · exact RE.eqv [R.ofQ (eML T)] (e1 := .mul (.const (mq 4)) (.mul (.mul (.var 0) (.const (invSucc 7)))
        (.mul (.var 0) (.const (invSucc 7))))) (e2 := .mul (.const (invSucc 3 * invSucc 3)) (.mul (.var 0) (.var 0)))
        fun v => by qrpr
    · exact RE.eqv [norm (zetaE (bqN0 (FL T) (zK 7) (T + 6)) (zcT T + x) ⟨0, hZ.hk⟩
          (emtail_dbound hZ.hS6 hZ.hk (Nat.add_le_add_right (bq_hN0 (FL T) (zK 7) (T + 6)) 2) hσx))]
        (e1 := .mul (.const (invSucc 3 * invSucc 3)) (.mul (.mul (.const (mq (T + 6 + 1))) (.var 0))
          (.mul (.const (mq (T + 6 + 1))) (.var 0))))
        (e2 := .mul (.mul (.const (mq (T + 6 + 1) * invSucc 3)) (.const (mq (T + 6 + 1) * invSucc 3)))
          (.mul (.var 0) (.var 0))) fun v => by qrpr
  refine ⟨hGlow, fun a => ?_⟩
  have hs_c : Eqv (zcT T + x + -zcT T) x := cx_sub_alg _ _
  have hex : ∀ z, z ∈ (pfactor (gpoly (zcT T) (bqN0 (FL T) (zK 7) (T + 6)) (bqD (FL T) (zK 7) (T + 6))).length (zpL T)
      (mon_length _ _) (mon_lead _ _)).1 →
      R.Le (R.ofQ (invSucc 0)) (R.ofQ (mq (mwL T * mwL T)) * dsq 0 0 ((zcT T + x) + -zcT T + -z)) :=
    fun z hz => R.le_of_le_of_eqv (hsep z hz)
      (R.mul_respects (R.eqv_refl _) (dsq_respects (add_respects (eqv_symm hs_c) (eqv_refl _))))
  have hQb : R.Le (norm (wsumL (pfactor (gpoly (zcT T) (bqN0 (FL T) (zK 7) (T + 6)) (bqD (FL T) (zK 7) (T + 6))).length
      (zpL T) (mon_length _ _) (mon_lead _ _)).1 (mwL T) (zcT T + x + -zcT T))) (R.ofQ (mq (qLL T))) := by
    refine R.le_of_eqv_of_le (norm_respects (wsumL_respects _ hs_c _)) (R.le_trans (R.le_trans (R.le_of_eqv ?_) hlan)
      (qLL_ge T))
    exact RE.eqv [norm (wsumL (pfactor (gpoly (zcT T) (bqN0 (FL T) (zK 7) (T + 6)) (bqD (FL T) (zK 7) (T + 6))).length
      (zpL T) (mon_length _ _) (mon_lead _ _)).1 (mwL T) x)] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0))
      fun v => by qrpr
  have heg : 0 < (eML T * invSucc 7 * mq (eoL m T)).num := by
    unfold eML eoL; simp only [mul_num, invSucc, mq, ofInt]; push_cast; omega
  exact logd_line_bd (mon_length _ _) (mon_lead _ _) a hex (model_DL T hw hbox hDZ hDB _ hDs)
    (deriv_ptL T hw hbox hDZ hDB hxD) hQb hGlow hg heg (hcondL _ _ _)

end

end Cx

end TDLean.Constructive

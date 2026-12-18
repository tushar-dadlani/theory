/-
  TDLean.Constructive.CxCount200 -- **the exact zero count of `ξ` at height `200`: `n = 158`** (W584).

  The instance of `Cx.count_formula` (W576) on `[-1/2, 1] × [-100, 100]` (`w = s/2`), with the three certificates at
  `T = 200`: `ζ(1/2 + 200i) ∈ [4.5860, 4.5952] + i[−3.1941, −3.1848]` (`zeta_half200`), the phase
  `B(200) ∈ [245.6504, 245.6541]` (`phase_half200`), and `Re ζ(σ + 200i) ≥ 1/2` on `σ ∈ [1/2, 2]`
  (`re_zeta_seg_200`, 33 pieces). The generic lemmas of `CxCount515` are reused; the boundary constant is
  `c200 = 2048·(GLA 200 + 1)`, kept as a local notation (see `CxCount515`). The argument of `ζ(1/2 + 200i)` is
  `−arctan(w)` with `w = −Im ζ / Re ζ ∈ [0.6930, 0.6965]`, and `arctan(0.6948) ≈ 0.6072275` (`atan_near`), so
  `n·π = 2(π/2 + B + arg ζ) + π` gives `|2π(n − 158)| < 0.1` and `n = 158`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxCount515
import TDLean.Constructive.CxZetaSeg200
import TDLean.Constructive.CxZetaHalf200
import TDLean.Constructive.CxPhaseHalf200
import TDLean.Constructive.CxWindLin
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



/-! ## The rectangle -/

/-- `[-1/2, 1] × [-100, 100]` in `w = s/2`. -/
def r200 : Rct := ⟨⟨-1, 2, by decide⟩, ⟨1, 1, by decide⟩, ⟨-100, 1, by decide⟩, ⟨100, 1, by decide⟩, by decide, by decide⟩

theorem r200_bd : r200.Bd 100 := ⟨by decide, by decide, by decide, by decide⟩

/-! ## `|ξ|` on the right side -/

theorem h2x200 (t : R) : R.Le (R.ofQ (mq 2)) (vp r200.x2 r200.y1 r200.y2 t + vp r200.x2 r200.y1 r200.y2 t).re :=
  R.le_trans (R.ofQ_le (by decide)) (R.le_of_eqv (R.eqv_symm R.ofQ_add))

/-- The log-domain data of `ζ(2w)` on the right side `Re w = 1`. -/
theorem hζR200 (t : R) : LD 3 (2 * (1 + 1) + etaB (2 * 1 + 1) (100 + 100 + (100 + 100)))
    (zetaC (2 * 1 + 1) (100 + 100 + (100 + 100)) (vp r200.x2 r200.y1 r200.y2 t + vp r200.x2 r200.y1 r200.y2 t)
      (FD_cdom (vpc_FD r200_bd r200_bd.x2 (by decide) (k := 1) (by decide) t)).1.1
      (FD_cdom (vpc_FD r200_bd r200_bd.x2 (by decide) (k := 1) (by decide) t)).1.2
      ⟨1, (FD_cdom (vpc_FD r200_bd r200_bd.x2 (by decide) (k := 1) (by decide) t)).2⟩) :=
  ⟨zeta_re_ge2 (FD_cdom (vpc_FD r200_bd r200_bd.x2 (by decide) (k := 1) (by decide) t)) (h2x200 t),
    zetaC_norm_le (FD_cdom (vpc_FD r200_bd r200_bd.x2 (by decide) (k := 1) (by decide) t))⟩

/-- The boundary constant, a local notation for the same reason as in `CxCount515`. -/
local notation "c200" => 2048 * (GLA (100 + 100) + 1)

theorem right_low200 (t : R) : R.Le (R.ofQ (invSucc c200)) (norm (Xi (vp r200.x2 r200.y1 r200.y2 t))) :=
  R.le_trans (R.ofQ_le (invSucc_prod_le (c515_geR (GLA (100 + 100)))))
    (xi_low (vpc_FD r200_bd r200_bd.x2 (by decide) (k := 1) (by decide) t) (hζR200 t)
      (expE_low (w := vp r200.x2 r200.y1 r200.y2 t) (R.ofQ_le (by decide)) (R.ofQ_le (by decide))))

/-! ## `|ξ|` on the left and bottom sides, by symmetry -/

theorem left_refl200 (t : R) : Eqv (hf + -vp r200.x1 r200.y1 r200.y2 t) (conj (vp r200.x2 r200.y1 r200.y2 t)) :=
  ⟨RE.eqv [] (e1 := .add (.const (invSucc 1)) (.neg (.const ⟨-1, 2, by decide⟩))) (e2 := .const 1)
    fun v => by simp only [RE.ev]; decide,
   RE.eqv [R.clampQ r200.y1 r200.y2 t] (e1 := .add (.const 0) (.neg (.var 0))) (e2 := .neg (.var 0)) fun v => by qringc⟩

theorem left_low200 (t : R) : R.Le (R.ofQ (invSucc c200)) (norm (Xi (vp r200.x1 r200.y1 r200.y2 t))) :=
  R.le_of_le_of_eqv (right_low200 t) (R.eqv_trans (R.eqv_symm (norm_conj _)) (R.eqv_trans
    (norm_respects (cj_Xi _)) (R.eqv_trans (norm_respects (Xi_respects (eqv_symm (left_refl200 t))))
      (norm_respects (Xi_symm _)))))

theorem bot_conj200 (t : R) : Eqv (hp r200.y1 r200.x1 r200.x2 t) (conj (hp r200.y2 r200.x1 r200.x2 t)) :=
  eqv_trans (⟨R.eqv_refl _, R.ofQ_eqv (by decide)⟩ : Eqv (hp r200.y1 r200.x1 r200.x2 t) (hp (-r200.y2) r200.x1 r200.x2 t))
    (hp_conj r200.y2 r200.x1 r200.x2 t)

/-! ## `|ξ|` on the top side -/

/-- The log-domain data of `ζ(2w)` on the top side `Im w = 103/4`, `Re w ∈ [1/4, 1]` (W575). -/
theorem hζT200 (t : R) : LD 1 (2 * (1 + 1) + etaB (2 * 1 + 1) (100 + 100 + (100 + 100)))
    (zetaC (2 * 1 + 1) (100 + 100 + (100 + 100)) (hp r200.y2 (invSucc 3) r200.x2 t + hp r200.y2 (invSucc 3) r200.x2 t)
      (FD_cdom (hpc_FD r200_bd r200_bd.y2 (k := 1) (by decide) (by decide) (by decide) t)).1.1
      (FD_cdom (hpc_FD r200_bd r200_bd.y2 (k := 1) (by decide) (by decide) (by decide) t)).1.2
      ⟨1, (FD_cdom (hpc_FD r200_bd r200_bd.y2 (k := 1) (by decide) (by decide) (by decide) t)).2⟩) := by
  have C := FD_cdom (hpc_FD r200_bd r200_bd.y2 (k := 1) (by decide) (by decide) (by decide) t)
  have e : Eqv (hp r200.y2 (invSucc 3) r200.x2 t + hp r200.y2 (invSucc 3) r200.x2 t)
      ⟨R.clampQ (invSucc 3) r200.x2 t + R.clampQ (invSucc 3) r200.x2 t, R.ofQ t200⟩ :=
    ⟨R.eqv_refl _, R.eqv_trans R.ofQ_add (R.ofQ_eqv (by decide))⟩
  have C' := CDom_respects e C
  have hx1 : R.Le (R.ofQ (invSucc 1)) (R.clampQ (invSucc 3) r200.x2 t + R.clampQ (invSucc 3) r200.x2 t) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by decide)))))
      (R.add_le_add (R.clampQ_lo _ _ _) (R.clampQ_lo _ _ _))
  have hx2 : R.Le (R.clampQ (invSucc 3) r200.x2 t + R.clampQ (invSucc 3) r200.x2 t) (R.ofQ 2) :=
    R.le_trans (R.add_le_add (R.clampQ_hi (by decide) _) (R.clampQ_hi (by decide) _))
      (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by decide))))
  exact ⟨R.le_of_le_of_eqv (re_zeta_seg_200 hx1 hx2 C'.1.1 C'.1.2 ⟨1, C'.2⟩)
    (zetaC_eqv2 (eqv_symm e) _ _ _ _ _ _).1, zetaC_norm_le C⟩

theorem top_low_hp200 (t : R) : R.Le (R.ofQ (invSucc c200)) (norm (Xi (hp r200.y2 (invSucc 3) r200.x2 t))) :=
  R.le_trans (R.ofQ_le (invSucc_prod_le (c515_geT (GLA (100 + 100)))))
    (xi_low (hpc_FD r200_bd r200_bd.y2 (k := 1) (by decide) (by decide) (by decide) t) (hζT200 t)
      (expE_low (w := hp r200.y2 (invSucc 3) r200.x2 t) (R.le_trans (R.ofQ_le (by decide)) (R.clampQ_lo _ _ _))
        (R.le_trans (R.clampQ_hi (by decide) _) (R.ofQ_le (by decide)))))

/-- `|ξ(x + 100i)| ≥ 1/(c+1)` for `1/4 ≤ x ≤ 1`. -/
theorem top_low_pt200 {x : R} (h1 : R.Le (R.ofQ (invSucc 3)) x) (h2 : R.Le x (R.ofQ r200.x2)) :
    R.Le (R.ofQ (invSucc c200)) (norm (Xi ⟨x, R.ofQ r200.y2⟩)) :=
  R.le_of_le_of_eqv (top_low_hp200 x) (norm_respects (Xi_respects ⟨R.clampQ_eqv h1 h2, R.eqv_refl _⟩))

theorem ball101 {x : R} (h1 : R.Le (R.ofQ r200.x1) x) (h2 : R.Le x (R.ofQ r200.x2)) : Ball 101 (⟨x, R.ofQ r200.y2⟩ : Cx) := by
  change R.Le (R.abs x + R.abs (R.ofQ r200.y2)) (R.ofQ (mq 101))
  have hx : R.Le (R.abs x) (R.ofQ 1) := R.abs_le_of_both (R.le_trans h2 (R.ofQ_le (by decide)))
    (R.le_trans (R.neg_le_neg h1) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const ⟨-1, 2, by decide⟩))
      (e2 := .const (invSucc 1)) fun v => by simp only [RE.ev]; decide)) (R.ofQ_le (by decide))))
  exact R.le_trans (R.add_le_add hx (R.le_of_eqv (R.abs_ofQ_eqv _))) (R.le_trans (R.le_of_eqv R.ofQ_add)
    (R.ofQ_le (by decide)))

/-- **`|ξ| ≥ 1/(c+1)` on the whole top side** `[-1/2, 1] + i·103/4`: directly on `[1/4, 1]` (W575), by
  reflection on `[-1/2, 1/4]`, and the two are glued through the modulus of continuity of `ξ`. -/
theorem top_low_all200 {x : R} (h1 : R.Le (R.ofQ r200.x1) x) (h2 : R.Le x (R.ofQ r200.x2)) :
    R.Le (R.ofQ (invSucc c200)) (norm (Xi ⟨x, R.ofQ r200.y2⟩)) := by
  refine R.le_of_le_add_small (c := 1) fun n => ?_
  obtain ⟨w, hw⟩ : ∃ w : Nat, ∀ z z' : Cx, Ball 101 z → Ball 101 z' → R.Le (norm (z + -z')) (R.ofQ (invSucc w)) →
      R.Le (norm (Xi z + -Xi z')) (R.ofQ (invSucc n)) := ⟨_, Xi_ucs 101 n⟩
  -- the gap: `a = 1/4 − δ`, `δ = 1/(2w+2)`, `2δ = 1/(w+1)`
  have hlt : Q.Lt ((invSucc 3 + -invSucc (2 * w + 1)) + (invSucc (4 * w + 4) + invSucc (4 * w + 4))) (invSucc 3) :=
    Q.lt_of_lt_of_le (Q.add_lt_add_of_lt_of_le (two_invSucc_lt w) (Q.le_refl (invSucc 3 + -invSucc (2 * w + 1))) |>
      fun h => Q.lt_of_le_of_lt (Q.le_of_eqv_of_le (by
        unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring) (Q.le_refl _)) h)
      (Q.le_of_eqv_of_le (by unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring :
        Q.Eqv (invSucc 3) (invSucc (2 * w + 1) + (invSucc 3 + -invSucc (2 * w + 1)))) (Q.le_refl _))
  rcases (ltQ (a := invSucc 3 + -invSucc (2 * w + 1)) (b := invSucc 3) (4 * w + 4) hlt).cotrans x with hA | hB
  · -- `x > 1/4 − δ`: compare with `x' = clamp x ∈ [1/4, 1]`, `|x − x'| ≤ 2δ = 1/(w+1)`
    have hx' : R.Eqv (R.clampQ (invSucc 3) r200.x2 x) (R.clampLo (invSucc 3) x) := R.clampLo_respects (R.clampHi_eqv h2)
    have hxd : R.Le (R.ofQ (invSucc 3)) (x + R.ofQ (invSucc (2 * w + 1))) :=
      R.le_trans (R.le_of_eqv (R.eqv_trans (R.ofQ_eqv (by
        unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring :
        Q.Eqv (invSucc 3) ((invSucc 3 + -invSucc (2 * w + 1)) + invSucc (2 * w + 1)))) (R.eqv_symm R.ofQ_add)))
        (R.add_le_add (R.le_of_lt hA) (R.le_refl _))
    have hcl := R.clamp_eqv hxd
    have hlip := R.clampLo_lip (invSucc 3) x (x + R.ofQ (invSucc (2 * w + 1)))
    have hδ : R.Eqv (R.abs (x + -(x + R.ofQ (invSucc (2 * w + 1))))) (R.ofQ (invSucc (2 * w + 1))) :=
      R.eqv_trans (R.abs_respects (RE.eqv [x, R.ofQ (invSucc (2 * w + 1))] (e1 := .add (.var 0) (.neg (.add (.var 0) (.var 1))))
        (e2 := .neg (.var 1)) fun v => by qringc)) (R.eqv_trans (R.abs_neg_eqv _) (R.eqv_trans (R.abs_ofQ_eqv _)
        (R.ofQ_eqv (Q.abs_of_nonneg (invSucc_nonneg _)))))
    have hdist : R.Le (R.abs (x + -R.clampQ (invSucc 3) r200.x2 x)) (R.ofQ (invSucc w)) := by
      refine R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [x, R.clampQ (invSucc 3) r200.x2 x, x + R.ofQ (invSucc (2 * w + 1))]
        (e1 := .add (.var 0) (.neg (.var 1))) (e2 := .add (.add (.var 0) (.neg (.var 2))) (.add (.var 2) (.neg (.var 1))))
        fun v => by qringc))) (R.le_trans (R.abs_add_le _ _) ?_)
      refine R.le_trans (R.add_le_add (R.le_of_eqv hδ) (R.le_trans (R.le_of_eqv (R.abs_respects (R.add_respects
        (R.eqv_symm hcl) (R.neg_respects hx')))) (R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv
        [R.clampLo (invSucc 3) (x + R.ofQ (invSucc (2 * w + 1))), R.clampLo (invSucc 3) x]
        (e1 := .add (.var 0) (.neg (.var 1))) (e2 := .neg (.add (.var 1) (.neg (.var 0)))) fun v => by qringc)))
        (R.le_trans (R.le_of_eqv (R.abs_neg_eqv _)) (R.le_trans hlip (R.le_of_eqv hδ)))))) ?_
      exact R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (invSucc_double w)))
    have hz' := top_low_pt200 (R.clampQ_lo _ _ x) (R.clampQ_hi (by decide) x)
    have hnear : R.Le (norm ((⟨x, R.ofQ r200.y2⟩ : Cx) + -⟨R.clampQ (invSucc 3) r200.x2 x, R.ofQ r200.y2⟩))
        (R.ofQ (invSucc w)) := by
      change R.Le (R.abs (x + -R.clampQ (invSucc 3) r200.x2 x) + R.abs (R.ofQ r200.y2 + -R.ofQ r200.y2)) _
      refine R.le_trans (R.add_le_add hdist (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqv [R.ofQ r200.y2]
        (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0) fun v => by qringc)) (R.eqv_trans (R.abs_ofQ_eqv _)
        (R.ofQ_eqv (by decide : Q.Eqv (Q.abs 0) 0)))))) (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by
          unfold Q.Eqv; simp only [add_num, add_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
          push_cast; iring : Q.Eqv (invSucc w + 0) (invSucc w)))))
    have hU := hw _ _ (ball101 h1 h2) (ball101 (R.le_trans (R.ofQ_le (by decide)) (R.clampQ_lo _ _ x))
      (R.clampQ_hi (by decide) x)) hnear
    -- `|ξ(x')| ≤ |ξ(x)| + |ξ(x) − ξ(x')|`
    refine R.le_trans hz' (R.le_trans (R.le_of_eqv (norm_respects (subback_alg _ (Xi ⟨x, R.ofQ r200.y2⟩))))
      (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_refl _) (R.le_trans (R.le_of_eqv (norm_sub_comm _ _))
        (R.le_trans hU (R.ofQ_le (Q.le_of_eqv_of_le (by
          unfold Q.Eqv ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring :
          Q.Eqv (ofInt 1 * invSucc n) (invSucc n)) (Q.le_refl _))))))))
  · -- `x < 1/4`: reflect to `½ − x ∈ [1/4, 1]`
    have h1' : R.Le (R.ofQ (invSucc 3)) (R.ofQ (invSucc 1) + -x) :=
      R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 3)) (e2 := .add (.const (invSucc 1)) (.neg (.const (invSucc 3))))
        fun v => by simp only [RE.ev]; decide)) (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.le_of_lt hB)))
    have h2' : R.Le (R.ofQ (invSucc 1) + -x) (R.ofQ r200.x2) :=
      R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg h1)) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const (invSucc 1)) (.neg (.const ⟨-1, 2, by decide⟩))) (e2 := .const 1) fun v => by simp only [RE.ev]; decide))
    exact R.le_trans (R.le_of_le_of_eqv (top_low_pt200 h1' h2') (R.eqv_symm (xi_refl_norm x (R.ofQ r200.y2))))
      (R.le_trans (R.le_of_eqv (RE.eqv [norm (Xi ⟨x, R.ofQ r200.y2⟩)] (e1 := .var 0) (e2 := .add (.var 0) (.const 0))
        fun v => by qringc)) (R.add_le_add (R.le_refl _) (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)))))

/-! ## The boundary lower bound and the count -/

theorem low200 : BdLowF r200 Xi c200 := fun t =>
  ⟨R.le_of_le_of_eqv (top_low_all200 (R.clampQ_lo _ _ t) (R.clampQ_hi (by decide) t))
      (R.eqv_symm (R.eqv_trans (norm_respects (Xi_respects (bot_conj200 t)))
        (R.eqv_trans (norm_respects (eqv_symm (cj_Xi _))) (norm_conj _)))),
   top_low_all200 (R.clampQ_lo _ _ t) (R.clampQ_hi (by decide) t), left_low200 t, right_low200 t⟩

/-- The value `ζ(1/2 + 200i)` as it appears in the count formula. -/
abbrev Z200 : Cx := zetaC (2 * 1 + 1) (100 + 100 + (100 + 100))
  (hp r200.y2 (invSucc 3) r200.x2 (R.ofQ (invSucc 3)) + hp r200.y2 (invSucc 3) r200.x2 (R.ofQ (invSucc 3)))
  (FD_cdom (hpc_FD r200_bd r200_bd.y2 (k := 1) (by decide) (by decide) (by decide) (R.ofQ (invSucc 3)))).1.1
  (FD_cdom (hpc_FD r200_bd r200_bd.y2 (k := 1) (by decide) (by decide) (by decide) (R.ofQ (invSucc 3)))).1.2
  ⟨1, (FD_cdom (hpc_FD r200_bd r200_bd.y2 (k := 1) (by decide) (by decide) (by decide) (R.ofQ (invSucc 3)))).2⟩

theorem Z200_pt : Eqv (hp r200.y2 (invSucc 3) r200.x2 (R.ofQ (invSucc 3)) + hp r200.y2 (invSucc 3) r200.x2 (R.ofQ (invSucc 3)))
    (wLine (R.ofQ t200) + wLine (R.ofQ t200)) :=
  ⟨R.add_respects (clamp_self (Q.le_refl _) (by decide)) (clamp_self (Q.le_refl _) (by decide)),
    R.add_respects (R.eqv_trans (R.ofQ_eqv (by decide)) (ofQ_mul2 (invSucc 1) t200))
      (R.eqv_trans (R.ofQ_eqv (by decide)) (ofQ_mul2 (invSucc 1) t200))⟩

theorem Z200_eqv : Eqv Z200 (zLine (R.ofQ t200)) :=
  zetaC_eqv2 Z200_pt (FD_cdom (hpc_FD r200_bd r200_bd.y2 (k := 1) (by decide) (by decide) (by decide) (R.ofQ (invSucc 3)))).1.1
    (FD_cdom (hpc_FD r200_bd r200_bd.y2 (k := 1) (by decide) (by decide) (by decide) (R.ofQ (invSucc 3)))).1.2
    ⟨1, (FD_cdom (hpc_FD r200_bd r200_bd.y2 (k := 1) (by decide) (by decide) (by decide) (R.ofQ (invSucc 3)))).2⟩
    (FD_cdom (wFD _)).1.1 (FD_cdom (wFD _)).1.2 ⟨3, (FD_cdom (wFD _)).2⟩

abbrev k200a1 : Q := ⟨4585953, 1000000, by decide⟩
abbrev k200a2 : Q := ⟨2297599, 500000, by decide⟩
abbrev k200c1 : Q := ⟨-199627, 62500, by decide⟩
abbrev k200c2 : Q := ⟨-3184787, 1000000, by decide⟩
abbrev k200u0 : Q := ⟨1737, 2500, by decide⟩
abbrev k200u1 : Q := ⟨6930, 10000, by decide⟩
abbrev k200u2 : Q := ⟨6965, 10000, by decide⟩
abbrev k200e3 : Q := ⟨2, 1000, by decide⟩
abbrev k200e0 : Q := ⟨1, 1000000, by decide⟩
abbrev k200eA : Q := ⟨2001, 1000000, by decide⟩
/-- `arctan(0.6948)`. -/
abbrev at200 : Q := ⟨6072275, 10000000, by decide⟩
abbrev k200aL : Q := -(at200 + k200eA)
abbrev k200aU : Q := -(at200 + -k200eA)
abbrev k200b1 : Q := ⟨307063, 1250, by decide⟩
abbrev k200b2 : Q := ⟨2456541, 10000, by decide⟩

/-- `arg ζ(1/2 + 200i) ∈ [−(at200 + 2001/10⁶), −(at200 − 2001/10⁶)]`: with `w = −Im ζ · (Re ζ)⁻¹ ∈ [0.6930, 0.6965]`,
  `arg ζ = arctan(−w) = −arctan w`, `|w − 0.6948| ≤ 2/1000`, `arctan` is `1`-Lipschitz, and
  `arctan(0.6948) ∈ at200 ± 10⁻⁶` (`atan_near`). -/
theorem arg200 :
    R.Le (R.ofQ k200aL)
      (R.arctan (Z200.im * R.inv Z200.re (R.posBound_of_ge 1 (hζT200 (R.ofQ (invSucc 3))).1))) ∧
    R.Le (R.arctan (Z200.im * R.inv Z200.re (R.posBound_of_ge 1 (hζT200 (R.ofQ (invSucc 3))).1)))
      (R.ofQ k200aU) := by
  have hz := zeta_half200
  have hre1 : R.Le (R.ofQ k200a1) Z200.re := R.le_of_le_of_eqv hz.1 (R.eqv_symm Z200_eqv.1)
  have hre2 : R.Le Z200.re (R.ofQ k200a2) := R.le_of_eqv_of_le Z200_eqv.1 hz.2.1
  have him1 : R.Le (R.ofQ k200c1) Z200.im := R.le_of_le_of_eqv hz.2.2.1 (R.eqv_symm Z200_eqv.2)
  have him2 : R.Le Z200.im (R.ofQ k200c2) := R.le_of_eqv_of_le Z200_eqv.2 hz.2.2.2
  have hX : R.Le (R.ofQ (invSucc 1)) Z200.re := R.le_trans (R.ofQ_le (by decide)) hre1
  generalize R.posBound_of_ge 1 (hζT200 (R.ofQ (invSucc 3))).1 = PB
  have hinv1 := q_le_inv PB hX hre2 (by decide) (by decide)
  have hinv2 := inv_le_q PB hX hre1 (by decide) (by decide)
  -- `−Im ζ ∈ [−k200c2, −k200c1]`, both positive
  have hn1 : R.Le (R.ofQ (-k200c2)) (-Z200.im) := R.le_trans (R.le_of_eqv (R.eqv_symm (negq _))) (R.neg_le_neg him2)
  have hn2 : R.Le (-Z200.im) (R.ofQ (-k200c1)) := R.le_trans (R.neg_le_neg him1) (R.le_of_eqv (negq _))
  have hw1 := rmul_le2 hn1 hinv1 (R.le_trans (R.ofQ_le (by decide)) hn1) (R.ofQ_le (by decide))
  have hw2 := rmul_le2 hn2 hinv2 (R.ofQ_le (by decide)) (R.inv_nonneg _ _)
  have hw1' : R.Le (R.ofQ k200u1) (-Z200.im * R.inv Z200.re PB) :=
    R.le_trans (R.ofQ_le (by decide +kernel)) (R.le_trans (R.le_of_eqv (ofQ_mul2 _ _)) hw1)
  have hw2' : R.Le (-Z200.im * R.inv Z200.re PB) (R.ofQ k200u2) :=
    R.le_trans hw2 (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))) (R.ofQ_le (by decide +kernel)))
  have hwb : R.Le (R.abs (-Z200.im * R.inv Z200.re PB)) (R.ofQ (mq 1)) := R.abs_le_of_both (R.le_trans hw2' (R.ofQ_le (by decide)))
    (R.le_trans (R.neg_le_neg hw1') (R.le_of_eqv_of_le (RE.eqv [] (e1 := .neg (.const k200u1)) (e2 := .const (-k200u1))
      fun v => by qrpr) (R.ofQ_le (by decide))))
  -- `arctan(Im ζ · inv) = −arctan(w)`
  have eA : R.Eqv (R.arctan (Z200.im * R.inv Z200.re PB)) (-R.arctan (-Z200.im * R.inv Z200.re PB)) :=
    R.eqv_trans (R.arctan_respects (RE.eqv [Z200.im, R.inv Z200.re PB] (e1 := .mul (.var 0) (.var 1))
      (e2 := .neg (.mul (.neg (.var 0)) (.var 1))) fun v => by qringc)) (R.arctan_neg (M := 1) (Nat.le_refl 1) hwb)
  generalize -Z200.im * R.inv Z200.re PB = w at hw1' hw2' hwb eA
  have hd : R.Le (R.abs (w + -R.ofQ k200u0)) (R.ofQ k200e3) :=
    R.abs_le_of_both (R.le_trans (R.add_le_add hw2' (R.le_refl _)) (R.le_of_eqv_of_le (RE.eqv []
      (e1 := .add (.const k200u2) (.neg (.const k200u0)))
      (e2 := .const (k200u2 + -k200u0)) fun v => by qrpr) (R.ofQ_le (by decide))))
      (R.le_trans (R.le_of_eqv (RE.eqv [w] (e1 := .neg (.add (.var 0) (.neg (.const k200u0))))
        (e2 := .add (.const k200u0) (.neg (.var 0))) fun v => by qringc)) (R.le_trans (R.add_le_add (R.le_refl _)
        (R.neg_le_neg hw1')) (R.le_of_eqv_of_le (RE.eqv [] (e1 := .add (.const k200u0) (.neg (.const k200u1)))
          (e2 := .const (k200u0 + -k200u1)) fun v => by qrpr) (R.ofQ_le (by decide)))))
  have hlip := R.arctan_lip (M := 1) (Nat.le_refl 1) (x := R.ofQ k200u0) (y := w)
    (R.le_trans (R.le_of_eqv (R.abs_ofQ_eqv _)) (R.ofQ_le (by decide))) hwb
  have hat := atan_near (u := k200u0) (γ := at200) (by decide +kernel)
  have heps : Q.Le (aeps k200u0 at200) k200e0 := by decide +kernel
  have hlip' : R.Le (R.abs (R.arctan w + -R.arctan (R.ofQ k200u0))) (R.ofQ k200e3) :=
    R.le_trans hlip (R.le_trans (R.le_of_eqv (RE.eqv [R.abs (w + -R.ofQ k200u0)] (e1 := .mul (.const 1) (.var 0))
      (e2 := .var 0) fun v => by qringc)) hd)
  have hlo : R.Le (R.ofQ (at200 + -k200eA)) (R.arctan w) := by
    refine R.le_trans (R.le_trans (R.ofQ_le (q := (at200 + -aeps k200u0 at200) + -k200e3)
      (Q.le_of_eqv_of_le (by decide +kernel : Q.Eqv ((at200 + -k200e0) + -k200e3)
        (at200 + -k200eA)) (Q.add_le_add (Q.add_le_add (Q.le_refl _) (Q.neg_le_neg' heps)) (Q.le_refl _))))
      (R.le_trans (R.le_of_eqv (R.eqv_symm R.ofQ_add)) (R.add_le_add hat.1 (R.le_refl _)))) ?_
    have := R.neg_abs_le_self' (R.arctan w + -R.arctan (R.ofQ k200u0))
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg hlip')) (R.le_trans (R.add_le_add (R.le_refl _) this) ?_)
    exact R.le_of_eqv (RE.eqv [R.arctan (R.ofQ k200u0), R.arctan w]
      (e1 := .add (.var 0) (.add (.var 1) (.neg (.var 0)))) (e2 := .var 1) fun v => by qringc)
  have hhi : R.Le (R.arctan w) (R.ofQ (at200 + k200eA)) := by
    refine R.le_trans ?_ (R.ofQ_le (p := (at200 + aeps k200u0 at200) + k200e3)
      (Q.le_of_le_of_eqv (Q.add_le_add (Q.add_le_add (Q.le_refl _) heps) (Q.le_refl _))
        (by decide +kernel : Q.Eqv ((at200 + k200e0) + k200e3) (at200 + k200eA))))
    refine R.le_trans ?_ (R.le_trans (R.add_le_add hat.2 (R.le_refl _)) (R.le_of_eqv R.ofQ_add))
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.arctan (R.ofQ k200u0), R.arctan w]
      (e1 := .var 1) (e2 := .add (.var 0) (.add (.var 1) (.neg (.var 0)))) fun v => by qringc)) ?_
    exact R.add_le_add (R.le_refl _) (R.le_trans (R.le_abs_self' _) hlip')
  exact ⟨R.le_of_le_of_eqv (R.le_of_eqv_of_le (R.eqv_symm (negq _)) (R.neg_le_neg hhi)) (R.eqv_symm eA),
    R.le_of_eqv_of_le eA (R.le_of_le_of_eqv (R.neg_le_neg hlo) (negq _))⟩

/-- `B(200)` at the argument `y₂ + y₂`. -/
theorem phase200' : R.Le (R.ofQ k200b1) (phE (R.ofQ (r200.y2 + r200.y2))).im ∧
    R.Le (phE (R.ofQ (r200.y2 + r200.y2))).im (R.ofQ k200b2) :=
  ⟨R.le_of_le_of_eqv phase_half200.1 (R.eqv_symm (phE_resp (R.ofQ_eqv (by decide))).2),
   R.le_of_eqv_of_le (phE_resp (R.ofQ_eqv (by decide))).2 phase_half200.2⟩

/-- **The exact count at height `200`: the winding number `(1/2πi)∮_{∂r} ξ'/ξ = 158`** on
  `[-1/2, 1] × [-100, 100]` (`w = s/2`). -/
theorem count_200 : Eqv (xiCount r200_bd c200) (c2pi * ofR (R.ofQ (ofInt 158))) := by
  obtain ⟨n, hn, hE⟩ := count_formula r200_bd (by decide) c200 low200 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (kT := 1) (e' := 1) (by decide) (by decide)
    (kR := 1) (by decide) (by decide) (by decide) hζT200 (Nat.le_trans (by decide) (Nat.le_add_right _ _))
  have hA := arg200
  have hB := phase200'
  have hπ1 := pi_ge_cert2
  have hπ2 := pi_le_cert2
  have ePi : R.Eqv R.pi (R.piHalf + R.piHalf) := R.eqv_refl _
  generalize (phE (R.ofQ (r200.y2 + r200.y2))).im = B at hE hB
  generalize R.arctan (Z200.im * R.inv Z200.re (R.posBound_of_ge 1 (hζT200 (R.ofQ (invSucc 3))).1)) = A at hE hA
  generalize R.piHalf = H at hE ePi
  -- `Im(c2πi·n − c2πi·158) = 2(nπ) − 316π = 4B + 4A − 312π`
  have hX : R.Eqv ((c2pi * ofR (R.ofQ (ofInt n)) + -(c2pi * ofR (R.ofQ (ofInt 158)))).im)
      (R.ofQ (mq 4) * B + R.ofQ (mq 4) * A + -(R.ofQ (mq 312) * R.pi)) := by
    refine R.eqv_trans (RE.eqv [R.pi, R.ofQ (ofInt n)] (e1 := .add (.add (.mul (.const 0) (.const 0)) (.mul (.mul (.const 2) (.var 0)) (.var 1)))
      (.neg (.add (.mul (.const 0) (.const 0)) (.mul (.mul (.const 2) (.var 0)) (.const (ofInt 158))))))
      (e2 := .add (.mul (.const 2) (.mul (.var 1) (.var 0))) (.neg (.mul (.const (mq 316)) (.var 0)))) fun v => by qrprN) ?_
    refine R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) (R.eqv_trans hE (R.add_respects (R.eqv_refl _) ePi)))
      (R.neg_respects (R.mul_respects (R.eqv_refl _) ePi))) ?_
    refine R.eqv_trans (RE.eqv [H, B, A] (e1 := .add (.mul (.const 2) (.add (.mul (.const 2) (.add (.add (.var 0) (.var 1)) (.var 2)))
      (.add (.var 0) (.var 0)))) (.neg (.mul (.const (mq 316)) (.add (.var 0) (.var 0)))))
      (e2 := .add (.add (.mul (.const (mq 4)) (.var 1)) (.mul (.const (mq 4)) (.var 2)))
        (.neg (.mul (.const (mq 312)) (.add (.var 0) (.var 0))))) fun v => by qrprN) ?_
    exact R.add_respects (R.eqv_refl _) (R.neg_respects (R.mul_respects (R.eqv_refl _) (R.eqv_symm ePi)))
  have hRe : R.Eqv ((c2pi * ofR (R.ofQ (ofInt n)) + -(c2pi * ofR (R.ofQ (ofInt 158)))).re) (R.ofQ 0) :=
    RE.eqv [R.pi, R.ofQ (ofInt n)] (e1 := .add (.add (.mul (.const 0) (.var 1)) (.neg (.mul (.mul (.const 2) (.var 0)) (.const 0))))
      (.neg (.add (.mul (.const 0) (.const (ofInt 158))) (.neg (.mul (.mul (.const 2) (.var 0)) (.const 0))))))
      (e2 := .const 0) fun v => by qrpr
  have hup : R.Le (R.ofQ (mq 4) * B + R.ofQ (mq 4) * A + -(R.ofQ (mq 312) * R.pi)) (R.ofQ 1) := by
    refine R.le_trans (R.add_le_add (R.add_le_add (R.mul_le_mul_ofQ (by decide) hB.2) (R.mul_le_mul_ofQ (by decide) hA.2))
      (R.neg_le_neg (R.mul_le_mul_ofQ (by decide) hπ1))) ?_
    refine R.le_of_eqv_of_le (RE.eqv [] (e1 := .add (.add (.mul (.const (mq 4)) (.const k200b2))
      (.mul (.const (mq 4)) (.const k200aU))) (.neg (.mul (.const (mq 312)) (.const (qpiL2 + qpiL2)))))
      (e2 := .const (mq 4 * k200b2 + mq 4 * k200aU + -(mq 312 * (qpiL2 + qpiL2))))
      fun v => by qrpr) ?_
    exact R.ofQ_le (by decide +kernel)
  have hlo : R.Le (-(R.ofQ (mq 4) * B + R.ofQ (mq 4) * A + -(R.ofQ (mq 312) * R.pi))) (R.ofQ 1) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [B, A, R.pi] (e1 := .neg (.add (.add (.mul (.const (mq 4)) (.var 0)) (.mul (.const (mq 4)) (.var 1)))
      (.neg (.mul (.const (mq 312)) (.var 2))))) (e2 := .add (.add (.mul (.const (mq 312)) (.var 2)) (.neg (.mul (.const (mq 4)) (.var 0))))
      (.neg (.mul (.const (mq 4)) (.var 1)))) fun v => by qrprN)) ?_
    refine R.le_trans (R.add_le_add (R.add_le_add (R.mul_le_mul_ofQ (by decide) hπ2) (R.neg_le_neg
      (R.mul_le_mul_ofQ (by decide) hB.1))) (R.neg_le_neg (R.mul_le_mul_ofQ (by decide) hA.1))) ?_
    refine R.le_of_eqv_of_le (RE.eqv [] (e1 := .add (.add (.mul (.const (mq 312)) (.const (qpiU2 + qpiU2)))
      (.neg (.mul (.const (mq 4)) (.const k200b1))))
      (.neg (.mul (.const (mq 4)) (.const k200aL))))
      (e2 := .const (mq 312 * (qpiU2 + qpiU2) + -(mq 4 * k200b1) + -(mq 4 * k200aL)))
      fun v => by qrpr) ?_
    exact R.ofQ_le (by decide +kernel)
  have hnorm : R.Le (norm (c2pi * ofR (R.ofQ (ofInt n)) + -(c2pi * ofR (R.ofQ (ofInt 158))))) (R.ofQ 1) := by
    change R.Le (R.abs _ + R.abs _) _
    refine R.le_trans (R.add_le_add (R.le_of_eqv (R.eqv_trans (R.abs_respects hRe) (R.eqv_trans (R.abs_ofQ_eqv _)
      (R.ofQ_eqv (by decide : Q.Eqv (Q.abs 0) 0))))) (R.le_of_eqv_of_le (R.abs_respects hX) (R.abs_le_of_both hup hlo))) ?_
    exact R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by decide : Q.Eqv (0 + 1) 1)))
  have h158 : n = 158 := int_close hnorm
  rw [h158] at hn
  exact hn

end Cx

end TDLean.Constructive

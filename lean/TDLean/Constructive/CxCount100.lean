/-
  TDLean.Constructive.CxCount100 -- **the exact zero count of `ξ` at height `100`: `n = 58`** (W583).

  The instance of `Cx.count_formula` (W576) on `[-1/2, 1] × [-50, 50]` (`w = s/2`), with the three certificates at
  `T = 100`: `ζ(1/2 + 100i) ∈ [2.6893, 2.6960] + i[−0.0237, −0.0171]` (`zeta_half100`), the phase
  `B(100) ∈ [87.9703, 87.9773]` (`phase_half100`), and `Re ζ(σ + 100i) ≥ 1/2` on `σ ∈ [1/2, 2]`
  (`re_zeta_seg_100`, 39 pieces). The generic lemmas of `CxCount515` are reused; the boundary constant is
  `c100 = 2048·(GLA 100 + 1)`, kept as a local notation (see `CxCount515`). The argument of `ζ(1/2 + 100i)` is
  within `9/1000` of `0`, so `n·π = 2(π/2 + B + arg ζ) + π` gives `|2π(n − 58)| < 0.1` and `n = 58`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxCount515
import TDLean.Constructive.CxZetaSeg100
import TDLean.Constructive.CxZetaHalf100
import TDLean.Constructive.CxPhaseHalf100
import TDLean.Constructive.CxWindLin
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

set_option linter.style.longLine false

/-! ## The rectangle -/

/-- `[-1/2, 1] × [-50, 50]` in `w = s/2`. -/
def r100 : Rct := ⟨⟨-1, 2, by decide⟩, ⟨1, 1, by decide⟩, ⟨-50, 1, by decide⟩, ⟨50, 1, by decide⟩, by decide, by decide⟩

theorem r100_bd : r100.Bd 50 := ⟨by decide, by decide, by decide, by decide⟩

/-! ## `|ξ|` on the right side -/

theorem h2x100 (t : R) : R.Le (R.ofQ (mq 2)) (vp r100.x2 r100.y1 r100.y2 t + vp r100.x2 r100.y1 r100.y2 t).re :=
  R.le_trans (R.ofQ_le (by decide)) (R.le_of_eqv (R.eqv_symm R.ofQ_add))

/-- The log-domain data of `ζ(2w)` on the right side `Re w = 1`. -/
theorem hζR100 (t : R) : LD 3 (2 * (1 + 1) + etaB (2 * 1 + 1) (50 + 50 + (50 + 50)))
    (zetaC (2 * 1 + 1) (50 + 50 + (50 + 50)) (vp r100.x2 r100.y1 r100.y2 t + vp r100.x2 r100.y1 r100.y2 t)
      (FD_cdom (vpc_FD r100_bd r100_bd.x2 (by decide) (k := 1) (by decide) t)).1.1
      (FD_cdom (vpc_FD r100_bd r100_bd.x2 (by decide) (k := 1) (by decide) t)).1.2
      ⟨1, (FD_cdom (vpc_FD r100_bd r100_bd.x2 (by decide) (k := 1) (by decide) t)).2⟩) :=
  ⟨zeta_re_ge2 (FD_cdom (vpc_FD r100_bd r100_bd.x2 (by decide) (k := 1) (by decide) t)) (h2x100 t),
    zetaC_norm_le (FD_cdom (vpc_FD r100_bd r100_bd.x2 (by decide) (k := 1) (by decide) t))⟩

/-- The boundary constant, a local notation for the same reason as in `CxCount515`. -/
local notation "c100" => 2048 * (GLA (50 + 50) + 1)

theorem right_low100 (t : R) : R.Le (R.ofQ (invSucc c100)) (norm (Xi (vp r100.x2 r100.y1 r100.y2 t))) :=
  R.le_trans (R.ofQ_le (invSucc_prod_le (c515_geR (GLA (50 + 50)))))
    (xi_low (vpc_FD r100_bd r100_bd.x2 (by decide) (k := 1) (by decide) t) (hζR100 t)
      (expE_low (w := vp r100.x2 r100.y1 r100.y2 t) (R.ofQ_le (by decide)) (R.ofQ_le (by decide))))

/-! ## `|ξ|` on the left and bottom sides, by symmetry -/

theorem left_refl100 (t : R) : Eqv (hf + -vp r100.x1 r100.y1 r100.y2 t) (conj (vp r100.x2 r100.y1 r100.y2 t)) :=
  ⟨RE.eqv [] (e1 := .add (.const (invSucc 1)) (.neg (.const ⟨-1, 2, by decide⟩))) (e2 := .const 1)
    fun v => by simp only [RE.ev]; decide,
   RE.eqv [R.clampQ r100.y1 r100.y2 t] (e1 := .add (.const 0) (.neg (.var 0))) (e2 := .neg (.var 0)) fun v => by qringc⟩

theorem left_low100 (t : R) : R.Le (R.ofQ (invSucc c100)) (norm (Xi (vp r100.x1 r100.y1 r100.y2 t))) :=
  R.le_of_le_of_eqv (right_low100 t) (R.eqv_trans (R.eqv_symm (norm_conj _)) (R.eqv_trans
    (norm_respects (cj_Xi _)) (R.eqv_trans (norm_respects (Xi_respects (eqv_symm (left_refl100 t))))
      (norm_respects (Xi_symm _)))))

theorem bot_conj100 (t : R) : Eqv (hp r100.y1 r100.x1 r100.x2 t) (conj (hp r100.y2 r100.x1 r100.x2 t)) :=
  eqv_trans (⟨R.eqv_refl _, R.ofQ_eqv (by decide)⟩ : Eqv (hp r100.y1 r100.x1 r100.x2 t) (hp (-r100.y2) r100.x1 r100.x2 t))
    (hp_conj r100.y2 r100.x1 r100.x2 t)

/-! ## `|ξ|` on the top side -/

/-- The log-domain data of `ζ(2w)` on the top side `Im w = 103/4`, `Re w ∈ [1/4, 1]` (W575). -/
theorem hζT100 (t : R) : LD 1 (2 * (1 + 1) + etaB (2 * 1 + 1) (50 + 50 + (50 + 50)))
    (zetaC (2 * 1 + 1) (50 + 50 + (50 + 50)) (hp r100.y2 (invSucc 3) r100.x2 t + hp r100.y2 (invSucc 3) r100.x2 t)
      (FD_cdom (hpc_FD r100_bd r100_bd.y2 (k := 1) (by decide) (by decide) (by decide) t)).1.1
      (FD_cdom (hpc_FD r100_bd r100_bd.y2 (k := 1) (by decide) (by decide) (by decide) t)).1.2
      ⟨1, (FD_cdom (hpc_FD r100_bd r100_bd.y2 (k := 1) (by decide) (by decide) (by decide) t)).2⟩) := by
  have C := FD_cdom (hpc_FD r100_bd r100_bd.y2 (k := 1) (by decide) (by decide) (by decide) t)
  have e : Eqv (hp r100.y2 (invSucc 3) r100.x2 t + hp r100.y2 (invSucc 3) r100.x2 t)
      ⟨R.clampQ (invSucc 3) r100.x2 t + R.clampQ (invSucc 3) r100.x2 t, R.ofQ t100⟩ :=
    ⟨R.eqv_refl _, R.eqv_trans R.ofQ_add (R.ofQ_eqv (by decide))⟩
  have C' := CDom_respects e C
  have hx1 : R.Le (R.ofQ (invSucc 1)) (R.clampQ (invSucc 3) r100.x2 t + R.clampQ (invSucc 3) r100.x2 t) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by decide)))))
      (R.add_le_add (R.clampQ_lo _ _ _) (R.clampQ_lo _ _ _))
  have hx2 : R.Le (R.clampQ (invSucc 3) r100.x2 t + R.clampQ (invSucc 3) r100.x2 t) (R.ofQ 2) :=
    R.le_trans (R.add_le_add (R.clampQ_hi (by decide) _) (R.clampQ_hi (by decide) _))
      (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by decide))))
  exact ⟨R.le_of_le_of_eqv (re_zeta_seg_100 hx1 hx2 C'.1.1 C'.1.2 ⟨1, C'.2⟩)
    (zetaC_eqv2 (eqv_symm e) _ _ _ _ _ _).1, zetaC_norm_le C⟩

theorem top_low_hp100 (t : R) : R.Le (R.ofQ (invSucc c100)) (norm (Xi (hp r100.y2 (invSucc 3) r100.x2 t))) :=
  R.le_trans (R.ofQ_le (invSucc_prod_le (c515_geT (GLA (50 + 50)))))
    (xi_low (hpc_FD r100_bd r100_bd.y2 (k := 1) (by decide) (by decide) (by decide) t) (hζT100 t)
      (expE_low (w := hp r100.y2 (invSucc 3) r100.x2 t) (R.le_trans (R.ofQ_le (by decide)) (R.clampQ_lo _ _ _))
        (R.le_trans (R.clampQ_hi (by decide) _) (R.ofQ_le (by decide)))))

/-- `|ξ(x + 50i)| ≥ 1/(c+1)` for `1/4 ≤ x ≤ 1`. -/
theorem top_low_pt100 {x : R} (h1 : R.Le (R.ofQ (invSucc 3)) x) (h2 : R.Le x (R.ofQ r100.x2)) :
    R.Le (R.ofQ (invSucc c100)) (norm (Xi ⟨x, R.ofQ r100.y2⟩)) :=
  R.le_of_le_of_eqv (top_low_hp100 x) (norm_respects (Xi_respects ⟨R.clampQ_eqv h1 h2, R.eqv_refl _⟩))

theorem ball51 {x : R} (h1 : R.Le (R.ofQ r100.x1) x) (h2 : R.Le x (R.ofQ r100.x2)) : Ball 51 (⟨x, R.ofQ r100.y2⟩ : Cx) := by
  change R.Le (R.abs x + R.abs (R.ofQ r100.y2)) (R.ofQ (mq 51))
  have hx : R.Le (R.abs x) (R.ofQ 1) := R.abs_le_of_both (R.le_trans h2 (R.ofQ_le (by decide)))
    (R.le_trans (R.neg_le_neg h1) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const ⟨-1, 2, by decide⟩))
      (e2 := .const (invSucc 1)) fun v => by simp only [RE.ev]; decide)) (R.ofQ_le (by decide))))
  exact R.le_trans (R.add_le_add hx (R.le_of_eqv (R.abs_ofQ_eqv _))) (R.le_trans (R.le_of_eqv R.ofQ_add)
    (R.ofQ_le (by decide)))

/-- **`|ξ| ≥ 1/(c+1)` on the whole top side** `[-1/2, 1] + i·103/4`: directly on `[1/4, 1]` (W575), by
  reflection on `[-1/2, 1/4]`, and the two are glued through the modulus of continuity of `ξ`. -/
theorem top_low_all100 {x : R} (h1 : R.Le (R.ofQ r100.x1) x) (h2 : R.Le x (R.ofQ r100.x2)) :
    R.Le (R.ofQ (invSucc c100)) (norm (Xi ⟨x, R.ofQ r100.y2⟩)) := by
  refine R.le_of_le_add_small (c := 1) fun n => ?_
  obtain ⟨w, hw⟩ : ∃ w : Nat, ∀ z z' : Cx, Ball 51 z → Ball 51 z' → R.Le (norm (z + -z')) (R.ofQ (invSucc w)) →
      R.Le (norm (Xi z + -Xi z')) (R.ofQ (invSucc n)) := ⟨_, Xi_ucs 51 n⟩
  -- the gap: `a = 1/4 − δ`, `δ = 1/(2w+2)`, `2δ = 1/(w+1)`
  have hlt : Q.Lt ((invSucc 3 + -invSucc (2 * w + 1)) + (invSucc (4 * w + 4) + invSucc (4 * w + 4))) (invSucc 3) :=
    Q.lt_of_lt_of_le (Q.add_lt_add_of_lt_of_le (two_invSucc_lt w) (Q.le_refl (invSucc 3 + -invSucc (2 * w + 1))) |>
      fun h => Q.lt_of_le_of_lt (Q.le_of_eqv_of_le (by
        unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring) (Q.le_refl _)) h)
      (Q.le_of_eqv_of_le (by unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring :
        Q.Eqv (invSucc 3) (invSucc (2 * w + 1) + (invSucc 3 + -invSucc (2 * w + 1)))) (Q.le_refl _))
  rcases (ltQ (a := invSucc 3 + -invSucc (2 * w + 1)) (b := invSucc 3) (4 * w + 4) hlt).cotrans x with hA | hB
  · -- `x > 1/4 − δ`: compare with `x' = clamp x ∈ [1/4, 1]`, `|x − x'| ≤ 2δ = 1/(w+1)`
    have hx' : R.Eqv (R.clampQ (invSucc 3) r100.x2 x) (R.clampLo (invSucc 3) x) := R.clampLo_respects (R.clampHi_eqv h2)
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
    have hdist : R.Le (R.abs (x + -R.clampQ (invSucc 3) r100.x2 x)) (R.ofQ (invSucc w)) := by
      refine R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [x, R.clampQ (invSucc 3) r100.x2 x, x + R.ofQ (invSucc (2 * w + 1))]
        (e1 := .add (.var 0) (.neg (.var 1))) (e2 := .add (.add (.var 0) (.neg (.var 2))) (.add (.var 2) (.neg (.var 1))))
        fun v => by qringc))) (R.le_trans (R.abs_add_le _ _) ?_)
      refine R.le_trans (R.add_le_add (R.le_of_eqv hδ) (R.le_trans (R.le_of_eqv (R.abs_respects (R.add_respects
        (R.eqv_symm hcl) (R.neg_respects hx')))) (R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv
        [R.clampLo (invSucc 3) (x + R.ofQ (invSucc (2 * w + 1))), R.clampLo (invSucc 3) x]
        (e1 := .add (.var 0) (.neg (.var 1))) (e2 := .neg (.add (.var 1) (.neg (.var 0)))) fun v => by qringc)))
        (R.le_trans (R.le_of_eqv (R.abs_neg_eqv _)) (R.le_trans hlip (R.le_of_eqv hδ)))))) ?_
      exact R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (invSucc_double w)))
    have hz' := top_low_pt100 (R.clampQ_lo _ _ x) (R.clampQ_hi (by decide) x)
    have hnear : R.Le (norm ((⟨x, R.ofQ r100.y2⟩ : Cx) + -⟨R.clampQ (invSucc 3) r100.x2 x, R.ofQ r100.y2⟩))
        (R.ofQ (invSucc w)) := by
      change R.Le (R.abs (x + -R.clampQ (invSucc 3) r100.x2 x) + R.abs (R.ofQ r100.y2 + -R.ofQ r100.y2)) _
      refine R.le_trans (R.add_le_add hdist (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqv [R.ofQ r100.y2]
        (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0) fun v => by qringc)) (R.eqv_trans (R.abs_ofQ_eqv _)
        (R.ofQ_eqv (by decide : Q.Eqv (Q.abs 0) 0)))))) (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by
          unfold Q.Eqv; simp only [add_num, add_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
          push_cast; iring : Q.Eqv (invSucc w + 0) (invSucc w)))))
    have hU := hw _ _ (ball51 h1 h2) (ball51 (R.le_trans (R.ofQ_le (by decide)) (R.clampQ_lo _ _ x))
      (R.clampQ_hi (by decide) x)) hnear
    -- `|ξ(x')| ≤ |ξ(x)| + |ξ(x) − ξ(x')|`
    refine R.le_trans hz' (R.le_trans (R.le_of_eqv (norm_respects (subback_alg _ (Xi ⟨x, R.ofQ r100.y2⟩))))
      (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_refl _) (R.le_trans (R.le_of_eqv (norm_sub_comm _ _))
        (R.le_trans hU (R.ofQ_le (Q.le_of_eqv_of_le (by
          unfold Q.Eqv ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring :
          Q.Eqv (ofInt 1 * invSucc n) (invSucc n)) (Q.le_refl _))))))))
  · -- `x < 1/4`: reflect to `½ − x ∈ [1/4, 1]`
    have h1' : R.Le (R.ofQ (invSucc 3)) (R.ofQ (invSucc 1) + -x) :=
      R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 3)) (e2 := .add (.const (invSucc 1)) (.neg (.const (invSucc 3))))
        fun v => by simp only [RE.ev]; decide)) (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.le_of_lt hB)))
    have h2' : R.Le (R.ofQ (invSucc 1) + -x) (R.ofQ r100.x2) :=
      R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg h1)) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const (invSucc 1)) (.neg (.const ⟨-1, 2, by decide⟩))) (e2 := .const 1) fun v => by simp only [RE.ev]; decide))
    exact R.le_trans (R.le_of_le_of_eqv (top_low_pt100 h1' h2') (R.eqv_symm (xi_refl_norm x (R.ofQ r100.y2))))
      (R.le_trans (R.le_of_eqv (RE.eqv [norm (Xi ⟨x, R.ofQ r100.y2⟩)] (e1 := .var 0) (e2 := .add (.var 0) (.const 0))
        fun v => by qringc)) (R.add_le_add (R.le_refl _) (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)))))

/-! ## The boundary lower bound and the count -/

theorem low100 : BdLowF r100 Xi c100 := fun t =>
  ⟨R.le_of_le_of_eqv (top_low_all100 (R.clampQ_lo _ _ t) (R.clampQ_hi (by decide) t))
      (R.eqv_symm (R.eqv_trans (norm_respects (Xi_respects (bot_conj100 t)))
        (R.eqv_trans (norm_respects (eqv_symm (cj_Xi _))) (norm_conj _)))),
   top_low_all100 (R.clampQ_lo _ _ t) (R.clampQ_hi (by decide) t), left_low100 t, right_low100 t⟩

/-- The value `ζ(1/2 + 51.5i)` as it appears in the count formula. -/
abbrev Z100 : Cx := zetaC (2 * 1 + 1) (50 + 50 + (50 + 50))
  (hp r100.y2 (invSucc 3) r100.x2 (R.ofQ (invSucc 3)) + hp r100.y2 (invSucc 3) r100.x2 (R.ofQ (invSucc 3)))
  (FD_cdom (hpc_FD r100_bd r100_bd.y2 (k := 1) (by decide) (by decide) (by decide) (R.ofQ (invSucc 3)))).1.1
  (FD_cdom (hpc_FD r100_bd r100_bd.y2 (k := 1) (by decide) (by decide) (by decide) (R.ofQ (invSucc 3)))).1.2
  ⟨1, (FD_cdom (hpc_FD r100_bd r100_bd.y2 (k := 1) (by decide) (by decide) (by decide) (R.ofQ (invSucc 3)))).2⟩

theorem Z100_pt : Eqv (hp r100.y2 (invSucc 3) r100.x2 (R.ofQ (invSucc 3)) + hp r100.y2 (invSucc 3) r100.x2 (R.ofQ (invSucc 3)))
    (wLine (R.ofQ t100) + wLine (R.ofQ t100)) :=
  ⟨R.add_respects (clamp_self (Q.le_refl _) (by decide)) (clamp_self (Q.le_refl _) (by decide)),
    R.add_respects (R.eqv_trans (R.ofQ_eqv (by decide)) (ofQ_mul2 (invSucc 1) t100))
      (R.eqv_trans (R.ofQ_eqv (by decide)) (ofQ_mul2 (invSucc 1) t100))⟩

theorem Z100_eqv : Eqv Z100 (zLine (R.ofQ t100)) :=
  zetaC_eqv2 Z100_pt (FD_cdom (hpc_FD r100_bd r100_bd.y2 (k := 1) (by decide) (by decide) (by decide) (R.ofQ (invSucc 3)))).1.1
    (FD_cdom (hpc_FD r100_bd r100_bd.y2 (k := 1) (by decide) (by decide) (by decide) (R.ofQ (invSucc 3)))).1.2
    ⟨1, (FD_cdom (hpc_FD r100_bd r100_bd.y2 (k := 1) (by decide) (by decide) (by decide) (R.ofQ (invSucc 3)))).2⟩
    (FD_cdom (wFD _)).1.1 (FD_cdom (wFD _)).1.2 ⟨3, (FD_cdom (wFD _)).2⟩

abbrev k100a1 : Q := ⟨2689311, 1000000, by decide⟩
abbrev k100c1 : Q := ⟨-23697, 1000000, by decide⟩
abbrev k100c2 : Q := ⟨-17061, 1000000, by decide⟩
abbrev k100e3 : Q := ⟨9, 1000, by decide⟩
abbrev k100b1 : Q := ⟨879703, 10000, by decide⟩
abbrev k100b2 : Q := ⟨879773, 10000, by decide⟩

/-- `arg ζ(1/2 + 100i) ∈ [−9/1000, 9/1000]`: `|Im ζ| ≤ 0.0237`, `Re ζ ≥ 2.689`, so `|Im/Re| ≤ 0.0089`, and
  `arctan` is `1`-Lipschitz with `arctan 0 = 0`. -/
theorem arg100 :
    R.Le (R.ofQ (-k100e3))
      (R.arctan (Z100.im * R.inv Z100.re (R.posBound_of_ge 1 (hζT100 (R.ofQ (invSucc 3))).1))) ∧
    R.Le (R.arctan (Z100.im * R.inv Z100.re (R.posBound_of_ge 1 (hζT100 (R.ofQ (invSucc 3))).1)))
      (R.ofQ k100e3) := by
  have hz := zeta_half100
  have hre1 : R.Le (R.ofQ k100a1) Z100.re := R.le_of_le_of_eqv hz.1 (R.eqv_symm Z100_eqv.1)
  have him1 : R.Le (R.ofQ k100c1) Z100.im := R.le_of_le_of_eqv hz.2.2.1 (R.eqv_symm Z100_eqv.2)
  have him2 : R.Le Z100.im (R.ofQ k100c2) := R.le_of_eqv_of_le Z100_eqv.2 hz.2.2.2
  have hX : R.Le (R.ofQ (invSucc 1)) Z100.re := R.le_trans (R.ofQ_le (by decide)) hre1
  generalize R.posBound_of_ge 1 (hζT100 (R.ofQ (invSucc 3))).1 = PB
  have hinv2 := inv_le_q PB hX hre1 (by decide) (by decide)
  have habsim : R.Le (R.abs Z100.im) (R.ofQ (-k100c1)) :=
    R.abs_le_of_both (R.le_trans him2 (R.ofQ_le (by decide))) (R.le_trans (R.neg_le_neg him1) (R.le_of_eqv (negq _)))
  have hu : R.Le (R.abs (Z100.im * R.inv Z100.re PB)) (R.ofQ k100e3) := by
    refine R.le_of_eqv_of_le (R.abs_mul_eqv _ _) ?_
    refine R.le_trans (rmul_le2 habsim (R.le_of_eqv_of_le (R.abs_of_nonneg (R.inv_nonneg _ _)) hinv2) (R.ofQ_le (by decide))
      (R.abs_nonneg _)) ?_
    exact R.le_trans (R.le_of_eqv (ofQ_mulW _ _)) (R.ofQ_le (by decide +kernel))
  generalize Z100.im * R.inv Z100.re PB = u at hu
  have hu1b : R.Le (R.abs u) (R.ofQ (mq 1)) := R.le_trans hu (R.ofQ_le (by decide))
  have hlip := R.arctan_lip (M := 1) (Nat.le_refl 1) (x := R.ofQ 0) (y := u)
    (R.le_trans (R.le_of_eqv (R.abs_ofQ_eqv _)) (R.ofQ_le (by decide))) hu1b
  have hlip' : R.Le (R.abs (R.arctan u)) (R.ofQ k100e3) := by
    refine R.le_trans (R.le_of_eqv (R.abs_respects (R.eqv_symm (R.eqv_trans (R.add_respects (R.eqv_refl _)
      (R.neg_respects R.arctan_zero)) (R.add_zero0 _))))) (R.le_trans hlip ?_)
    refine R.le_trans (R.le_of_eqv (one_mulW _)) (R.le_trans (R.le_of_eqv (R.abs_respects (R.add_zero0 _))) hu)
  exact ⟨R.le_of_eqv_of_le (negq _) (R.le_trans (R.neg_le_neg hlip') (R.neg_abs_le_self' _)),
    R.le_trans (R.le_abs_self' _) hlip'⟩

/-- `B(100)` at the argument `y₂ + y₂`. -/
theorem phase100' : R.Le (R.ofQ k100b1) (phE (R.ofQ (r100.y2 + r100.y2))).im ∧
    R.Le (phE (R.ofQ (r100.y2 + r100.y2))).im (R.ofQ k100b2) :=
  ⟨R.le_of_le_of_eqv phase_half100.1 (R.eqv_symm (phE_resp (R.ofQ_eqv (by decide))).2),
   R.le_of_eqv_of_le (phE_resp (R.ofQ_eqv (by decide))).2 phase_half100.2⟩

/-- **The exact count at height `100`: the winding number `(1/2πi)∮_{∂r} ξ'/ξ = 58`** on
  `[-1/2, 1] × [-50, 50]` (`w = s/2`). -/
theorem count_100 : Eqv (xiCount r100_bd c100) (c2pi * ofR (R.ofQ (ofInt 58))) := by
  obtain ⟨n, hn, hE⟩ := count_formula r100_bd (by decide) c100 low100 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (kT := 1) (e' := 1) (by decide) (by decide)
    (kR := 1) (by decide) (by decide) (by decide) hζT100 (Nat.le_trans (by decide) (Nat.le_add_right _ _))
  have hA := arg100
  have hB := phase100'
  have hπ1 := pi_ge_cert2
  have hπ2 := pi_le_cert2
  have ePi : R.Eqv R.pi (R.piHalf + R.piHalf) := R.eqv_refl _
  generalize (phE (R.ofQ (r100.y2 + r100.y2))).im = B at hE hB
  generalize R.arctan (Z100.im * R.inv Z100.re (R.posBound_of_ge 1 (hζT100 (R.ofQ (invSucc 3))).1)) = A at hE hA
  generalize R.piHalf = H at hE ePi
  -- `Im(c2πi·n − c2πi·58) = 2(nπ) − 116π = 4B + 4A − 112π`
  have hX : R.Eqv ((c2pi * ofR (R.ofQ (ofInt n)) + -(c2pi * ofR (R.ofQ (ofInt 58)))).im)
      (R.ofQ (mq 4) * B + R.ofQ (mq 4) * A + -(R.ofQ (mq 112) * R.pi)) := by
    refine R.eqv_trans (RE.eqv [R.pi, R.ofQ (ofInt n)] (e1 := .add (.add (.mul (.const 0) (.const 0)) (.mul (.mul (.const 2) (.var 0)) (.var 1)))
      (.neg (.add (.mul (.const 0) (.const 0)) (.mul (.mul (.const 2) (.var 0)) (.const (ofInt 58))))))
      (e2 := .add (.mul (.const 2) (.mul (.var 1) (.var 0))) (.neg (.mul (.const (mq 116)) (.var 0)))) fun v => by qrpr) ?_
    refine R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) (R.eqv_trans hE (R.add_respects (R.eqv_refl _) ePi)))
      (R.neg_respects (R.mul_respects (R.eqv_refl _) ePi))) ?_
    refine R.eqv_trans (RE.eqv [H, B, A] (e1 := .add (.mul (.const 2) (.add (.mul (.const 2) (.add (.add (.var 0) (.var 1)) (.var 2)))
      (.add (.var 0) (.var 0)))) (.neg (.mul (.const (mq 116)) (.add (.var 0) (.var 0)))))
      (e2 := .add (.add (.mul (.const (mq 4)) (.var 1)) (.mul (.const (mq 4)) (.var 2)))
        (.neg (.mul (.const (mq 112)) (.add (.var 0) (.var 0))))) fun v => by qrpr) ?_
    exact R.add_respects (R.eqv_refl _) (R.neg_respects (R.mul_respects (R.eqv_refl _) (R.eqv_symm ePi)))
  have hRe : R.Eqv ((c2pi * ofR (R.ofQ (ofInt n)) + -(c2pi * ofR (R.ofQ (ofInt 58)))).re) (R.ofQ 0) :=
    RE.eqv [R.pi, R.ofQ (ofInt n)] (e1 := .add (.add (.mul (.const 0) (.var 1)) (.neg (.mul (.mul (.const 2) (.var 0)) (.const 0))))
      (.neg (.add (.mul (.const 0) (.const (ofInt 58))) (.neg (.mul (.mul (.const 2) (.var 0)) (.const 0))))))
      (e2 := .const 0) fun v => by qrpr
  have hup : R.Le (R.ofQ (mq 4) * B + R.ofQ (mq 4) * A + -(R.ofQ (mq 112) * R.pi)) (R.ofQ 1) := by
    refine R.le_trans (R.add_le_add (R.add_le_add (R.mul_le_mul_ofQ (by decide) hB.2) (R.mul_le_mul_ofQ (by decide) hA.2))
      (R.neg_le_neg (R.mul_le_mul_ofQ (by decide) hπ1))) ?_
    refine R.le_of_eqv_of_le (RE.eqv [] (e1 := .add (.add (.mul (.const (mq 4)) (.const k100b2))
      (.mul (.const (mq 4)) (.const k100e3))) (.neg (.mul (.const (mq 112)) (.const (qpiL2 + qpiL2)))))
      (e2 := .const (mq 4 * k100b2 + mq 4 * k100e3 + -(mq 112 * (qpiL2 + qpiL2))))
      fun v => by qrpr) ?_
    exact R.ofQ_le (by decide +kernel)
  have hlo : R.Le (-(R.ofQ (mq 4) * B + R.ofQ (mq 4) * A + -(R.ofQ (mq 112) * R.pi))) (R.ofQ 1) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [B, A, R.pi] (e1 := .neg (.add (.add (.mul (.const (mq 4)) (.var 0)) (.mul (.const (mq 4)) (.var 1)))
      (.neg (.mul (.const (mq 112)) (.var 2))))) (e2 := .add (.add (.mul (.const (mq 112)) (.var 2)) (.neg (.mul (.const (mq 4)) (.var 0))))
      (.neg (.mul (.const (mq 4)) (.var 1)))) fun v => by qrpr)) ?_
    refine R.le_trans (R.add_le_add (R.add_le_add (R.mul_le_mul_ofQ (by decide) hπ2) (R.neg_le_neg
      (R.mul_le_mul_ofQ (by decide) hB.1))) (R.neg_le_neg (R.mul_le_mul_ofQ (by decide) hA.1))) ?_
    refine R.le_of_eqv_of_le (RE.eqv [] (e1 := .add (.add (.mul (.const (mq 112)) (.const (qpiU2 + qpiU2)))
      (.neg (.mul (.const (mq 4)) (.const k100b1))))
      (.neg (.mul (.const (mq 4)) (.const (-k100e3)))))
      (e2 := .const (mq 112 * (qpiU2 + qpiU2) + -(mq 4 * k100b1) + -(mq 4 * (-k100e3))))
      fun v => by qrpr) ?_
    exact R.ofQ_le (by decide +kernel)
  have hnorm : R.Le (norm (c2pi * ofR (R.ofQ (ofInt n)) + -(c2pi * ofR (R.ofQ (ofInt 58))))) (R.ofQ 1) := by
    change R.Le (R.abs _ + R.abs _) _
    refine R.le_trans (R.add_le_add (R.le_of_eqv (R.eqv_trans (R.abs_respects hRe) (R.eqv_trans (R.abs_ofQ_eqv _)
      (R.ofQ_eqv (by decide : Q.Eqv (Q.abs 0) 0))))) (R.le_of_eqv_of_le (R.abs_respects hX) (R.abs_le_of_both hup hlo))) ?_
    exact R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by decide : Q.Eqv (0 + 1) 1)))
  have h58 : n = 58 := int_close hnorm
  rw [h58] at hn
  exact hn

end Cx

end TDLean.Constructive

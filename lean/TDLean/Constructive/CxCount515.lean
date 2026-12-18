/-
  TDLean.Constructive.CxCount515 -- **the exact zero count of `ξ` at height `51.5`: `n = 20`** (W576c).

  On the rectangle `[-1/2, 1] × [-103/4, 103/4]` in `w = s/2` (i.e. `-1 ≤ Re s ≤ 2`, `|Im s| ≤ 51.5`) the
  winding integral `(1/2πi)∮ ξ'/ξ` equals `20`: `|ξ| ≥ 1/(c+1)` on the boundary comes from the factorisation
  `ξ = 2w(w − ½) e^{−w log π} Γ(w) ζ(2w)` with the Gamma lower bound of `CxGamAll`, `Re ζ ≥ 1/2` on the top side
  (W575, extended by one piece below `σ = 1/2`), `Re ζ ≥ 1/4` on the right side (W576a), the reflection
  `ξ(½ − w) = ξ(w)` and conjugation for the other sides. Then Backlund's exact formula (W576b) gives
  `nπ = 2(π/2 + B(51.5) + arg ζ(1/2 + 51.5i)) + π` with `B(51.5) ∈ [28.0244, 28.0383]` (W575 instance) and
  `arg ζ(1/2 + 51.5i) ∈ [0.242, 0.248]` (the certified box of W571 at `51.5`), so `|n − 20| < 0.01` and `n = 20`.
  The ten zeros of `ten_zeros_50` and their conjugates account for twenty. Reading the winding number as the
  number of zeros with multiplicity -- so that there is no other zero and each is simple -- is the constructive
  argument principle, not yet in the development (W577).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxCountSides
import TDLean.Constructive.CxZetaSeg515
import TDLean.Constructive.CxZetaHalf515
import TDLean.Constructive.CxPhaseHalf515
import TDLean.Constructive.CxLogF2
import TDLean.Constructive.CxLogBC
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace Cx

/-! ## The rectangle -/

/-- `[-1/2, 1] × [-103/4, 103/4]` in `w = s/2`. -/
def r515 : Rct := ⟨⟨-1, 2, by decide⟩, ⟨1, 1, by decide⟩, ⟨-103, 4, by decide⟩, ⟨103, 4, by decide⟩, by decide, by decide⟩

theorem r515_bd : r515.Bd 26 := ⟨by decide, by decide, by decide, by decide⟩

/-! ## `log π ≤ 1.145` and `‖e^{−w log π}‖ ≥ 1/4` on `0 ≤ Re w ≤ 1` -/

abbrev lpiB : Q := ⟨1145, 1000, by decide⟩

theorem lpi_le_B : R.Le R.lpi (R.ofQ lpiB) := lpi_hi (K := kE lpiB) (by decide +kernel) (by decide +kernel)

theorem expE_low {w : Cx} (h0 : R.Le (R.ofQ 0) w.re) (h1 : R.Le w.re (R.ofQ 1)) :
    R.Le (R.ofQ (invSucc 3)) (norm (exp (-(w * ofR R.lpi)))) := by
  have hb : R.Le (R.ofQ (negLo lpiB)) (R.exp (-R.ofQ lpiB)) := negLo_spec (by decide +kernel)
  have h3 : Q.Le (invSucc 3) (negLo lpiB) := by decide +kernel
  have hre : R.Eqv (-(w * ofR R.lpi)).re (-(w.re * R.lpi)) :=
    RE.eqv [w.re, w.im, R.lpi] (e1 := .neg (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.const 0)))))
      (e2 := .neg (.mul (.var 0) (.var 2))) fun v => by qringc
  have hm : R.Le (w.re * R.lpi) (R.ofQ lpiB) :=
    R.le_trans (R.mul_le_mul_nonneg h1 R.lpi_nonneg) (R.le_trans (R.le_of_eqv (RE.eqv [R.lpi]
      (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qringc)) lpi_le_B)
  exact R.le_trans (R.ofQ_le h3) (R.le_trans hb (R.le_trans (R.exp_mono (R.neg_le_neg hm))
    (R.le_trans (R.le_of_eqv (R.exp_respects (R.eqv_symm hre))) (exp_re_le_norm _))))

/-! ## The phase respects the height -/

theorem wLine_resp {t t' : R} (h : R.Eqv t t') : Eqv (wLine t) (wLine t') :=
  ⟨R.eqv_refl _, R.mul_respects (R.eqv_refl _) h⟩

theorem phE_resp {t t' : R} (h : R.Eqv t t') : Eqv (phE t) (phE t') :=
  add_respects (neg_respects (mul_respects (wLine_resp h) (eqv_refl _)))
    (add_respects (phk_resp (wLine_hd t) (wLine_hd t') (wLine_resp h)) (rhoA_resp (wLine_hd t) (wLine_hd t') (wLine_resp h)))

/-! ## `|ξ|` on the right side -/

/-- `1/n` for `n > 0`; `invSucc a = qinv (a+1)`. -/
abbrev qinv (n : Nat) (h : 0 < n) : Q := ⟨1, n, h⟩

theorem qinv_mul {m n : Nat} (hm : 0 < m) (hn : 0 < n) :
    Q.Eqv (qinv m hm * qinv n hn) (qinv (m * n) (Nat.mul_pos hm hn)) := by
  unfold Q.Eqv qinv; simp only [mul_num, mul_den]; push_cast; iring

theorem qinv_anti {m n : Nat} (hm : 0 < m) (hn : 0 < n) (h : m ≤ n) : Q.Le (qinv n hn) (qinv m hm) := by
  unfold Q.Le qinv; push_cast; omega

/-- `1/(P+1) ≤ ∏ 1/(aᵢ+1)` once `∏ (aᵢ+1) ≤ P + 1`. -/
theorem invSucc_prod_le {a b c d e f P : Nat}
    (hP : (a + 1) * ((b + 1) * ((c + 1) * ((d + 1) * ((e + 1) * (f + 1))))) ≤ P + 1) :
    Q.Le (invSucc P) (invSucc a * (invSucc b * (invSucc c * (invSucc d * (invSucc e * invSucc f))))) := by
  have s5 := qinv_mul (Nat.succ_pos e) (Nat.succ_pos f)
  have s4 := Q.eqv_trans (Q.mul_respects (Q.eqv_refl (invSucc d)) s5) (qinv_mul (Nat.succ_pos d) _)
  have s3 := Q.eqv_trans (Q.mul_respects (Q.eqv_refl (invSucc c)) s4) (qinv_mul (Nat.succ_pos c) _)
  have s2 := Q.eqv_trans (Q.mul_respects (Q.eqv_refl (invSucc b)) s3) (qinv_mul (Nat.succ_pos b) _)
  have s1 := Q.eqv_trans (Q.mul_respects (Q.eqv_refl (invSucc a)) s2) (qinv_mul (Nat.succ_pos a) _)
  exact Q.le_of_le_of_eqv (qinv_anti _ (Nat.succ_pos P) hP) (Q.eqv_symm s1)

theorem h2x515 (t : R) : R.Le (R.ofQ (mq 2)) (vp r515.x2 r515.y1 r515.y2 t + vp r515.x2 r515.y1 r515.y2 t).re :=
  R.le_trans (R.ofQ_le (by decide)) (R.le_of_eqv (R.eqv_symm R.ofQ_add))

/-- The log-domain data of `ζ(2w)` on the right side `Re w = 1`. -/
theorem hζR515 (t : R) : LD 3 (2 * (1 + 1) + etaB (2 * 1 + 1) (26 + 26 + (26 + 26)))
    (zetaC (2 * 1 + 1) (26 + 26 + (26 + 26)) (vp r515.x2 r515.y1 r515.y2 t + vp r515.x2 r515.y1 r515.y2 t)
      (FD_cdom (vpc_FD r515_bd r515_bd.x2 (by decide) (k := 1) (by decide) t)).1.1
      (FD_cdom (vpc_FD r515_bd r515_bd.x2 (by decide) (k := 1) (by decide) t)).1.2
      ⟨1, (FD_cdom (vpc_FD r515_bd r515_bd.x2 (by decide) (k := 1) (by decide) t)).2⟩) :=
  ⟨zeta_re_ge2 (FD_cdom (vpc_FD r515_bd r515_bd.x2 (by decide) (k := 1) (by decide) t)) (h2x515 t),
    zetaC_norm_le (FD_cdom (vpc_FD r515_bd r515_bd.x2 (by decide) (k := 1) (by decide) t))⟩

/-- The constant `c` of the boundary lower bound `1/(c+1) ≤ |ξ|` on `∂r`. It is a notation, not a definition:
  the kernel evaluates every closed `Nat` expression it has to compare up to definitional unfolding, and
  `GLA 52` is astronomically large, so the constant must occur as one and the same syntactic term throughout. -/
local notation "c515" => 2048 * (GLA (26 + 26) + 1)

theorem c515_geR (G : Nat) : (15 + 1) * ((3 + 1) * ((1 + 1) * ((3 + 1) * ((G + 1) * (3 + 1))))) ≤ 2048 * (G + 1) + 1 := by
  omega
theorem c515_geT (G : Nat) : (15 + 1) * ((3 + 1) * ((1 + 1) * ((3 + 1) * ((G + 1) * (1 + 1))))) ≤ 2048 * (G + 1) + 1 := by
  omega

theorem right_low515 (t : R) : R.Le (R.ofQ (invSucc c515)) (norm (Xi (vp r515.x2 r515.y1 r515.y2 t))) :=
  R.le_trans (R.ofQ_le (invSucc_prod_le (c515_geR (GLA (26 + 26)))))
    (xi_low (vpc_FD r515_bd r515_bd.x2 (by decide) (k := 1) (by decide) t) (hζR515 t)
      (expE_low (w := vp r515.x2 r515.y1 r515.y2 t) (R.ofQ_le (by decide)) (R.ofQ_le (by decide))))

/-! ## `|ξ|` on the left and bottom sides, by symmetry -/

theorem left_refl515 (t : R) : Eqv (hf + -vp r515.x1 r515.y1 r515.y2 t) (conj (vp r515.x2 r515.y1 r515.y2 t)) :=
  ⟨RE.eqv [] (e1 := .add (.const (invSucc 1)) (.neg (.const ⟨-1, 2, by decide⟩))) (e2 := .const 1)
    fun v => by simp only [RE.ev]; decide,
   RE.eqv [R.clampQ r515.y1 r515.y2 t] (e1 := .add (.const 0) (.neg (.var 0))) (e2 := .neg (.var 0)) fun v => by qringc⟩

theorem left_low515 (t : R) : R.Le (R.ofQ (invSucc c515)) (norm (Xi (vp r515.x1 r515.y1 r515.y2 t))) :=
  R.le_of_le_of_eqv (right_low515 t) (R.eqv_trans (R.eqv_symm (norm_conj _)) (R.eqv_trans
    (norm_respects (cj_Xi _)) (R.eqv_trans (norm_respects (Xi_respects (eqv_symm (left_refl515 t))))
      (norm_respects (Xi_symm _)))))

theorem bot_conj (t : R) : Eqv (hp r515.y1 r515.x1 r515.x2 t) (conj (hp r515.y2 r515.x1 r515.x2 t)) :=
  eqv_trans (⟨R.eqv_refl _, R.ofQ_eqv (by decide)⟩ : Eqv (hp r515.y1 r515.x1 r515.x2 t) (hp (-r515.y2) r515.x1 r515.x2 t))
    (hp_conj r515.y2 r515.x1 r515.x2 t)

/-! ## `|ξ|` on the top side -/

/-- The log-domain data of `ζ(2w)` on the top side `Im w = 103/4`, `Re w ∈ [1/4, 1]` (W575). -/
theorem hζT515 (t : R) : LD 1 (2 * (1 + 1) + etaB (2 * 1 + 1) (26 + 26 + (26 + 26)))
    (zetaC (2 * 1 + 1) (26 + 26 + (26 + 26)) (hp r515.y2 (invSucc 3) r515.x2 t + hp r515.y2 (invSucc 3) r515.x2 t)
      (FD_cdom (hpc_FD r515_bd r515_bd.y2 (k := 1) (by decide) (by decide) (by decide) t)).1.1
      (FD_cdom (hpc_FD r515_bd r515_bd.y2 (k := 1) (by decide) (by decide) (by decide) t)).1.2
      ⟨1, (FD_cdom (hpc_FD r515_bd r515_bd.y2 (k := 1) (by decide) (by decide) (by decide) t)).2⟩) := by
  have C := FD_cdom (hpc_FD r515_bd r515_bd.y2 (k := 1) (by decide) (by decide) (by decide) t)
  have e : Eqv (hp r515.y2 (invSucc 3) r515.x2 t + hp r515.y2 (invSucc 3) r515.x2 t)
      ⟨R.clampQ (invSucc 3) r515.x2 t + R.clampQ (invSucc 3) r515.x2 t, R.ofQ t515⟩ :=
    ⟨R.eqv_refl _, R.eqv_trans R.ofQ_add (R.ofQ_eqv (by decide))⟩
  have C' := CDom_respects e C
  have hx1 : R.Le (R.ofQ (invSucc 1)) (R.clampQ (invSucc 3) r515.x2 t + R.clampQ (invSucc 3) r515.x2 t) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by decide)))))
      (R.add_le_add (R.clampQ_lo _ _ _) (R.clampQ_lo _ _ _))
  have hx2 : R.Le (R.clampQ (invSucc 3) r515.x2 t + R.clampQ (invSucc 3) r515.x2 t) (R.ofQ 2) :=
    R.le_trans (R.add_le_add (R.clampQ_hi (by decide) _) (R.clampQ_hi (by decide) _))
      (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by decide))))
  exact ⟨R.le_of_le_of_eqv (re_zeta_seg_515 hx1 hx2 C'.1.1 C'.1.2 ⟨1, C'.2⟩)
    (zetaC_eqv2 (eqv_symm e) _ _ _ _ _ _).1, zetaC_norm_le C⟩

theorem top_low_hp (t : R) : R.Le (R.ofQ (invSucc c515)) (norm (Xi (hp r515.y2 (invSucc 3) r515.x2 t))) :=
  R.le_trans (R.ofQ_le (invSucc_prod_le (c515_geT (GLA (26 + 26)))))
    (xi_low (hpc_FD r515_bd r515_bd.y2 (k := 1) (by decide) (by decide) (by decide) t) (hζT515 t)
      (expE_low (w := hp r515.y2 (invSucc 3) r515.x2 t) (R.le_trans (R.ofQ_le (by decide)) (R.clampQ_lo _ _ _))
        (R.le_trans (R.clampQ_hi (by decide) _) (R.ofQ_le (by decide)))))

/-- `|ξ(x + i·103/4)| ≥ 1/(c+1)` for `1/4 ≤ x ≤ 1`. -/
theorem top_low_pt {x : R} (h1 : R.Le (R.ofQ (invSucc 3)) x) (h2 : R.Le x (R.ofQ r515.x2)) :
    R.Le (R.ofQ (invSucc c515)) (norm (Xi ⟨x, R.ofQ r515.y2⟩)) :=
  R.le_of_le_of_eqv (top_low_hp x) (norm_respects (Xi_respects ⟨R.clampQ_eqv h1 h2, R.eqv_refl _⟩))

/-- The reflection `ξ(x + iy) ↦ ξ((½ − x) + iy)` preserves the modulus. -/
theorem xi_refl_norm (x y : R) : R.Eqv (norm (Xi ⟨x, y⟩)) (norm (Xi ⟨R.ofQ (invSucc 1) + -x, y⟩)) := by
  have e : Eqv (hf + -(⟨x, y⟩ : Cx)) (conj ⟨R.ofQ (invSucc 1) + -x, y⟩) :=
    ⟨R.eqv_refl _, RE.eqv [y] (e1 := .add (.const 0) (.neg (.var 0))) (e2 := .neg (.var 0)) fun v => by qringc⟩
  exact R.eqv_trans (norm_respects (eqv_symm (Xi_symm _))) (R.eqv_trans (norm_respects (Xi_respects e))
    (R.eqv_trans (norm_respects (eqv_symm (cj_Xi _))) (norm_conj _)))

theorem ball27 {x : R} (h1 : R.Le (R.ofQ r515.x1) x) (h2 : R.Le x (R.ofQ r515.x2)) : Ball 27 (⟨x, R.ofQ r515.y2⟩ : Cx) := by
  change R.Le (R.abs x + R.abs (R.ofQ r515.y2)) (R.ofQ (mq 27))
  have hx : R.Le (R.abs x) (R.ofQ 1) := R.abs_le_of_both (R.le_trans h2 (R.ofQ_le (by decide)))
    (R.le_trans (R.neg_le_neg h1) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const ⟨-1, 2, by decide⟩))
      (e2 := .const (invSucc 1)) fun v => by simp only [RE.ev]; decide)) (R.ofQ_le (by decide))))
  exact R.le_trans (R.add_le_add hx (R.le_of_eqv (R.abs_ofQ_eqv _))) (R.le_trans (R.le_of_eqv R.ofQ_add)
    (R.ofQ_le (by decide)))

theorem two_invSucc_lt (w : Nat) : Q.Lt (invSucc (4 * w + 4) + invSucc (4 * w + 4)) (invSucc (2 * w + 1)) := by
  unfold Q.Lt invSucc; simp only [add_num, add_den]; push_cast
  have e1 : (1 * (4 * (w : Int) + 1 + 1 + 1 + 1 + 1) + 1 * (4 * w + 1 + 1 + 1 + 1 + 1)) * (2 * w + 1 + 1) = (4 * w + 4 + 1) * (4 * w + 4) := by iring
  have e2 : (1 : Int) * ((4 * w + 1 + 1 + 1 + 1 + 1) * (4 * w + 1 + 1 + 1 + 1 + 1)) = (4 * w + 4 + 1) * (4 * w + 4 + 1) := by iring
  rw [e1, e2]
  exact Int.mul_lt_mul_of_pos_left (by omega) (by omega)

/-- **`|ξ| ≥ 1/(c+1)` on the whole top side** `[-1/2, 1] + i·103/4`: directly on `[1/4, 1]` (W575), by
  reflection on `[-1/2, 1/4]`, and the two are glued through the modulus of continuity of `ξ`. -/
theorem top_low_all {x : R} (h1 : R.Le (R.ofQ r515.x1) x) (h2 : R.Le x (R.ofQ r515.x2)) :
    R.Le (R.ofQ (invSucc c515)) (norm (Xi ⟨x, R.ofQ r515.y2⟩)) := by
  refine R.le_of_le_add_small (c := 1) fun n => ?_
  obtain ⟨w, hw⟩ : ∃ w : Nat, ∀ z z' : Cx, Ball 27 z → Ball 27 z' → R.Le (norm (z + -z')) (R.ofQ (invSucc w)) →
      R.Le (norm (Xi z + -Xi z')) (R.ofQ (invSucc n)) := ⟨_, Xi_ucs 27 n⟩
  -- the gap: `a = 1/4 − δ`, `δ = 1/(2w+2)`, `2δ = 1/(w+1)`
  have hlt : Q.Lt ((invSucc 3 + -invSucc (2 * w + 1)) + (invSucc (4 * w + 4) + invSucc (4 * w + 4))) (invSucc 3) :=
    Q.lt_of_lt_of_le (Q.add_lt_add_of_lt_of_le (two_invSucc_lt w) (Q.le_refl (invSucc 3 + -invSucc (2 * w + 1))) |>
      fun h => Q.lt_of_le_of_lt (Q.le_of_eqv_of_le (by
        unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring) (Q.le_refl _)) h)
      (Q.le_of_eqv_of_le (by unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring :
        Q.Eqv (invSucc 3) (invSucc (2 * w + 1) + (invSucc 3 + -invSucc (2 * w + 1)))) (Q.le_refl _))
  rcases (ltQ (a := invSucc 3 + -invSucc (2 * w + 1)) (b := invSucc 3) (4 * w + 4) hlt).cotrans x with hA | hB
  · -- `x > 1/4 − δ`: compare with `x' = clamp x ∈ [1/4, 1]`, `|x − x'| ≤ 2δ = 1/(w+1)`
    have hx' : R.Eqv (R.clampQ (invSucc 3) r515.x2 x) (R.clampLo (invSucc 3) x) := R.clampLo_respects (R.clampHi_eqv h2)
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
    have hdist : R.Le (R.abs (x + -R.clampQ (invSucc 3) r515.x2 x)) (R.ofQ (invSucc w)) := by
      refine R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [x, R.clampQ (invSucc 3) r515.x2 x, x + R.ofQ (invSucc (2 * w + 1))]
        (e1 := .add (.var 0) (.neg (.var 1))) (e2 := .add (.add (.var 0) (.neg (.var 2))) (.add (.var 2) (.neg (.var 1))))
        fun v => by qringc))) (R.le_trans (R.abs_add_le _ _) ?_)
      refine R.le_trans (R.add_le_add (R.le_of_eqv hδ) (R.le_trans (R.le_of_eqv (R.abs_respects (R.add_respects
        (R.eqv_symm hcl) (R.neg_respects hx')))) (R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv
        [R.clampLo (invSucc 3) (x + R.ofQ (invSucc (2 * w + 1))), R.clampLo (invSucc 3) x]
        (e1 := .add (.var 0) (.neg (.var 1))) (e2 := .neg (.add (.var 1) (.neg (.var 0)))) fun v => by qringc)))
        (R.le_trans (R.le_of_eqv (R.abs_neg_eqv _)) (R.le_trans hlip (R.le_of_eqv hδ)))))) ?_
      exact R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (invSucc_double w)))
    have hz' := top_low_pt (R.clampQ_lo _ _ x) (R.clampQ_hi (by decide) x)
    have hnear : R.Le (norm ((⟨x, R.ofQ r515.y2⟩ : Cx) + -⟨R.clampQ (invSucc 3) r515.x2 x, R.ofQ r515.y2⟩))
        (R.ofQ (invSucc w)) := by
      change R.Le (R.abs (x + -R.clampQ (invSucc 3) r515.x2 x) + R.abs (R.ofQ r515.y2 + -R.ofQ r515.y2)) _
      refine R.le_trans (R.add_le_add hdist (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqv [R.ofQ r515.y2]
        (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0) fun v => by qringc)) (R.eqv_trans (R.abs_ofQ_eqv _)
        (R.ofQ_eqv (by decide : Q.Eqv (Q.abs 0) 0)))))) (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by
          unfold Q.Eqv; simp only [add_num, add_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
          push_cast; iring : Q.Eqv (invSucc w + 0) (invSucc w)))))
    have hU := hw _ _ (ball27 h1 h2) (ball27 (R.le_trans (R.ofQ_le (by decide)) (R.clampQ_lo _ _ x))
      (R.clampQ_hi (by decide) x)) hnear
    -- `|ξ(x')| ≤ |ξ(x)| + |ξ(x) − ξ(x')|`
    refine R.le_trans hz' (R.le_trans (R.le_of_eqv (norm_respects (subback_alg _ (Xi ⟨x, R.ofQ r515.y2⟩))))
      (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_refl _) (R.le_trans (R.le_of_eqv (norm_sub_comm _ _))
        (R.le_trans hU (R.ofQ_le (Q.le_of_eqv_of_le (by
          unfold Q.Eqv ofInt invSucc; simp only [mul_num, mul_den]; push_cast; iring :
          Q.Eqv (ofInt 1 * invSucc n) (invSucc n)) (Q.le_refl _))))))))
  · -- `x < 1/4`: reflect to `½ − x ∈ [1/4, 1]`
    have h1' : R.Le (R.ofQ (invSucc 3)) (R.ofQ (invSucc 1) + -x) :=
      R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 3)) (e2 := .add (.const (invSucc 1)) (.neg (.const (invSucc 3))))
        fun v => by simp only [RE.ev]; decide)) (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.le_of_lt hB)))
    have h2' : R.Le (R.ofQ (invSucc 1) + -x) (R.ofQ r515.x2) :=
      R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg h1)) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.const (invSucc 1)) (.neg (.const ⟨-1, 2, by decide⟩))) (e2 := .const 1) fun v => by simp only [RE.ev]; decide))
    exact R.le_trans (R.le_of_le_of_eqv (top_low_pt h1' h2') (R.eqv_symm (xi_refl_norm x (R.ofQ r515.y2))))
      (R.le_trans (R.le_of_eqv (RE.eqv [norm (Xi ⟨x, R.ofQ r515.y2⟩)] (e1 := .var 0) (e2 := .add (.var 0) (.const 0))
        fun v => by qringc)) (R.add_le_add (R.le_refl _) (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)))))

/-! ## The boundary lower bound and the count -/

theorem low515 : BdLowF r515 Xi c515 := fun t =>
  ⟨R.le_of_le_of_eqv (top_low_all (R.clampQ_lo _ _ t) (R.clampQ_hi (by decide) t))
      (R.eqv_symm (R.eqv_trans (norm_respects (Xi_respects (bot_conj t)))
        (R.eqv_trans (norm_respects (eqv_symm (cj_Xi _))) (norm_conj _)))),
   top_low_all (R.clampQ_lo _ _ t) (R.clampQ_hi (by decide) t), left_low515 t, right_low515 t⟩

/-- The value `ζ(1/2 + 51.5i)` as it appears in the count formula. -/
abbrev Z515 : Cx := zetaC (2 * 1 + 1) (26 + 26 + (26 + 26))
  (hp r515.y2 (invSucc 3) r515.x2 (R.ofQ (invSucc 3)) + hp r515.y2 (invSucc 3) r515.x2 (R.ofQ (invSucc 3)))
  (FD_cdom (hpc_FD r515_bd r515_bd.y2 (k := 1) (by decide) (by decide) (by decide) (R.ofQ (invSucc 3)))).1.1
  (FD_cdom (hpc_FD r515_bd r515_bd.y2 (k := 1) (by decide) (by decide) (by decide) (R.ofQ (invSucc 3)))).1.2
  ⟨1, (FD_cdom (hpc_FD r515_bd r515_bd.y2 (k := 1) (by decide) (by decide) (by decide) (R.ofQ (invSucc 3)))).2⟩

theorem Z515_pt : Eqv (hp r515.y2 (invSucc 3) r515.x2 (R.ofQ (invSucc 3)) + hp r515.y2 (invSucc 3) r515.x2 (R.ofQ (invSucc 3)))
    (wLine (R.ofQ th515) + wLine (R.ofQ th515)) :=
  ⟨R.add_respects (clamp_self (Q.le_refl _) (by decide)) (clamp_self (Q.le_refl _) (by decide)),
    R.add_respects (R.eqv_trans (R.ofQ_eqv (by decide)) (ofQ_mul2 (invSucc 1) th515))
      (R.eqv_trans (R.ofQ_eqv (by decide)) (ofQ_mul2 (invSucc 1) th515))⟩

theorem Z515_eqv : Eqv Z515 (zLine (R.ofQ th515)) :=
  zetaC_eqv2 Z515_pt (FD_cdom (hpc_FD r515_bd r515_bd.y2 (k := 1) (by decide) (by decide) (by decide) (R.ofQ (invSucc 3)))).1.1
    (FD_cdom (hpc_FD r515_bd r515_bd.y2 (k := 1) (by decide) (by decide) (by decide) (R.ofQ (invSucc 3)))).1.2
    ⟨1, (FD_cdom (hpc_FD r515_bd r515_bd.y2 (k := 1) (by decide) (by decide) (by decide) (R.ofQ (invSucc 3)))).2⟩
    (FD_cdom (wFD _)).1.1 (FD_cdom (wFD _)).1.2 ⟨3, (FD_cdom (wFD _)).2⟩

abbrev at515 : Q := ⟨2449787, 10000000, by decide⟩
abbrev k515a1 : Q := ⟨249537, 125000, by decide⟩
abbrev k515a2 : Q := ⟨500247, 250000, by decide⟩
abbrev k515c1 : Q := ⟨499989, 1000000, by decide⟩
abbrev k515c2 : Q := ⟨504681, 1000000, by decide⟩
abbrev k515u1 : Q := ⟨2498, 10000, by decide⟩
abbrev k515u2 : Q := ⟨2529, 10000, by decide⟩
abbrev k515e3 : Q := ⟨3, 1000, by decide⟩
abbrev k515e0 : Q := ⟨1, 1000000, by decide⟩
abbrev k515eA : Q := ⟨3001, 1000000, by decide⟩
abbrev k515b1 : Q := ⟨70061, 2500, by decide⟩
abbrev k515b2 : Q := ⟨280383, 10000, by decide⟩

/-- `arg ζ(1/2 + 51.5i) ∈ [at515 − 3001/10⁶, at515 + 3001/10⁶]`. -/
theorem arg515 :
    R.Le (R.ofQ (at515 + -k515eA))
      (R.arctan (Z515.im * R.inv Z515.re (R.posBound_of_ge 1 (hζT515 (R.ofQ (invSucc 3))).1))) ∧
    R.Le (R.arctan (Z515.im * R.inv Z515.re (R.posBound_of_ge 1 (hζT515 (R.ofQ (invSucc 3))).1)))
      (R.ofQ (at515 + k515eA)) := by
  have hz := zeta_half515
  have hre1 : R.Le (R.ofQ k515a1) Z515.re := R.le_of_le_of_eqv hz.1 (R.eqv_symm Z515_eqv.1)
  have hre2 : R.Le Z515.re (R.ofQ k515a2) := R.le_of_eqv_of_le Z515_eqv.1 hz.2.1
  have him1 : R.Le (R.ofQ k515c1) Z515.im := R.le_of_le_of_eqv hz.2.2.1 (R.eqv_symm Z515_eqv.2)
  have him2 : R.Le Z515.im (R.ofQ k515c2) := R.le_of_eqv_of_le Z515_eqv.2 hz.2.2.2
  have hX : R.Le (R.ofQ (invSucc 1)) Z515.re := R.le_trans (R.ofQ_le (by decide)) hre1
  generalize R.posBound_of_ge 1 (hζT515 (R.ofQ (invSucc 3))).1 = PB
  have hinv1 := q_le_inv PB hX hre2 (by decide) (by decide)
  have hinv2 := inv_le_q PB hX hre1 (by decide) (by decide)
  have hu1 := rmul_le2 him1 hinv1 (R.le_trans (R.ofQ_le (by decide)) him1) (R.ofQ_le (by decide))
  have hu2 := rmul_le2 him2 hinv2 (R.ofQ_le (by decide)) (R.inv_nonneg _ _)
  generalize Z515.im * R.inv Z515.re PB = u at hu1 hu2
  have hu1' : R.Le (R.ofQ k515u1) u :=
    R.le_trans (R.ofQ_le (by decide +kernel)) (R.le_trans (R.le_of_eqv (ofQ_mul2 _ _)) hu1)
  have hu2' : R.Le u (R.ofQ k515u2) :=
    R.le_trans hu2 (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))) (R.ofQ_le (by decide +kernel)))
  have hd : R.Le (R.abs (u + -R.ofQ (invSucc 3))) (R.ofQ k515e3) :=
    R.abs_le_of_both (R.le_trans (R.add_le_add hu2' (R.le_refl _)) (R.le_of_eqv_of_le (RE.eqv []
      (e1 := .add (.const k515u2) (.neg (.const (invSucc 3))))
      (e2 := .const (k515u2 + -invSucc 3)) fun v => by qrpr) (R.ofQ_le (by decide))))
      (R.le_trans (R.le_of_eqv (RE.eqv [u] (e1 := .neg (.add (.var 0) (.neg (.const (invSucc 3)))))
        (e2 := .add (.const (invSucc 3)) (.neg (.var 0))) fun v => by qringc)) (R.le_trans (R.add_le_add (R.le_refl _)
        (R.neg_le_neg hu1')) (R.le_of_eqv_of_le (RE.eqv [] (e1 := .add (.const (invSucc 3)) (.neg (.const k515u1)))
          (e2 := .const (invSucc 3 + -k515u1)) fun v => by qrpr) (R.ofQ_le (by decide)))))
  have hu1b : R.Le (R.abs u) (R.ofQ (mq 1)) := R.abs_le_of_both (R.le_trans hu2' (R.ofQ_le (by decide)))
    (R.le_trans (R.neg_le_neg hu1') (R.le_of_eqv_of_le (RE.eqv [] (e1 := .neg (.const k515u1)) (e2 := .const (-k515u1))
      fun v => by qrpr) (R.ofQ_le (by decide))))
  have hlip := R.arctan_lip (M := 1) (Nat.le_refl 1) (x := R.ofQ (invSucc 3)) (y := u)
    (R.le_trans (R.le_of_eqv (R.abs_ofQ_eqv _)) (R.ofQ_le (by decide))) hu1b
  have hat := atan_near (u := invSucc 3) (γ := at515) (by decide +kernel)
  have heps : Q.Le (aeps (invSucc 3) at515) k515e0 := by decide +kernel
  have hlip' : R.Le (R.abs (R.arctan u + -R.arctan (R.ofQ (invSucc 3)))) (R.ofQ k515e3) :=
    R.le_trans hlip (R.le_trans (R.le_of_eqv (RE.eqv [R.abs (u + -R.ofQ (invSucc 3))] (e1 := .mul (.const 1) (.var 0))
      (e2 := .var 0) fun v => by qringc)) hd)
  constructor
  · -- `arctan u ≥ arctan(1/4) − 3/1000 ≥ γ − aeps − 3/1000`
    refine R.le_trans (R.le_trans (R.ofQ_le (q := (at515 + -aeps (invSucc 3) at515) + -k515e3)
      (Q.le_of_eqv_of_le (by decide +kernel : Q.Eqv ((at515 + -k515e0) + -k515e3)
        (at515 + -k515eA)) (Q.add_le_add (Q.add_le_add (Q.le_refl _) (Q.neg_le_neg' heps)) (Q.le_refl _))))
      (R.le_trans (R.le_of_eqv (R.eqv_symm R.ofQ_add)) (R.add_le_add hat.1 (R.le_refl _)))) ?_
    have := R.neg_abs_le_self' (R.arctan u + -R.arctan (R.ofQ (invSucc 3)))
    refine R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg hlip')) (R.le_trans (R.add_le_add (R.le_refl _) this) ?_)
    exact R.le_of_eqv (RE.eqv [R.arctan (R.ofQ (invSucc 3)), R.arctan u]
      (e1 := .add (.var 0) (.add (.var 1) (.neg (.var 0)))) (e2 := .var 1) fun v => by qringc)
  · refine R.le_trans ?_ (R.ofQ_le (p := (at515 + aeps (invSucc 3) at515) + k515e3)
      (Q.le_of_le_of_eqv (Q.add_le_add (Q.add_le_add (Q.le_refl _) heps) (Q.le_refl _))
        (by decide +kernel : Q.Eqv ((at515 + k515e0) + k515e3) (at515 + k515eA))))
    refine R.le_trans ?_ (R.le_trans (R.add_le_add hat.2 (R.le_refl _)) (R.le_of_eqv R.ofQ_add))
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.arctan (R.ofQ (invSucc 3)), R.arctan u]
      (e1 := .var 1) (e2 := .add (.var 0) (.add (.var 1) (.neg (.var 0)))) fun v => by qringc)) ?_
    exact R.add_le_add (R.le_refl _) (R.le_trans (R.le_abs_self' _) hlip')

/-- `B(51.5)` at the argument `y₂ + y₂`. -/
theorem phase515' : R.Le (R.ofQ k515b1) (phE (R.ofQ (r515.y2 + r515.y2))).im ∧
    R.Le (phE (R.ofQ (r515.y2 + r515.y2))).im (R.ofQ k515b2) :=
  ⟨R.le_of_le_of_eqv phase_half515.1 (R.eqv_symm (phE_resp (R.ofQ_eqv (by decide))).2),
   R.le_of_eqv_of_le (phE_resp (R.ofQ_eqv (by decide))).2 phase_half515.2⟩

/-- **The exact count at height `51.5`: the winding number `(1/2πi)∮_{∂r} ξ'/ξ = 20`** on
  `[-1/2, 1] × [-103/4, 103/4]` (`w = s/2`). -/
theorem count_515 : Eqv (xiCount r515_bd c515) (c2pi * ofR (R.ofQ (ofInt 20))) := by
  obtain ⟨n, hn, hE⟩ := count_formula r515_bd (by decide) c515 low515 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (kT := 1) (e' := 1) (by decide) (by decide)
    (kR := 1) (by decide) (by decide) (by decide) hζT515 (Nat.le_trans (by decide) (Nat.le_add_right _ _))
  have hA := arg515
  have hB := phase515'
  have hπ1 := pi_ge_cert2
  have hπ2 := pi_le_cert2
  have ePi : R.Eqv R.pi (R.piHalf + R.piHalf) := R.eqv_refl _
  generalize (phE (R.ofQ (r515.y2 + r515.y2))).im = B at hE hB
  generalize R.arctan (Z515.im * R.inv Z515.re (R.posBound_of_ge 1 (hζT515 (R.ofQ (invSucc 3))).1)) = A at hE hA
  generalize R.piHalf = H at hE ePi
  -- `Im(c2πi·n − c2πi·20) = 2(nπ) − 40π = 4B + 4A − 36π`
  have hX : R.Eqv ((c2pi * ofR (R.ofQ (ofInt n)) + -(c2pi * ofR (R.ofQ (ofInt 20)))).im)
      (R.ofQ (mq 4) * B + R.ofQ (mq 4) * A + -(R.ofQ (mq 36) * R.pi)) := by
    refine R.eqv_trans (RE.eqv [R.pi, R.ofQ (ofInt n)] (e1 := .add (.add (.mul (.const 0) (.const 0)) (.mul (.mul (.const 2) (.var 0)) (.var 1)))
      (.neg (.add (.mul (.const 0) (.const 0)) (.mul (.mul (.const 2) (.var 0)) (.const (ofInt 20))))))
      (e2 := .add (.mul (.const 2) (.mul (.var 1) (.var 0))) (.neg (.mul (.const (mq 40)) (.var 0)))) fun v => by qrpr) ?_
    refine R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) (R.eqv_trans hE (R.add_respects (R.eqv_refl _) ePi)))
      (R.neg_respects (R.mul_respects (R.eqv_refl _) ePi))) ?_
    refine R.eqv_trans (RE.eqv [H, B, A] (e1 := .add (.mul (.const 2) (.add (.mul (.const 2) (.add (.add (.var 0) (.var 1)) (.var 2)))
      (.add (.var 0) (.var 0)))) (.neg (.mul (.const (mq 40)) (.add (.var 0) (.var 0)))))
      (e2 := .add (.add (.mul (.const (mq 4)) (.var 1)) (.mul (.const (mq 4)) (.var 2)))
        (.neg (.mul (.const (mq 36)) (.add (.var 0) (.var 0))))) fun v => by qrpr) ?_
    exact R.add_respects (R.eqv_refl _) (R.neg_respects (R.mul_respects (R.eqv_refl _) (R.eqv_symm ePi)))
  have hRe : R.Eqv ((c2pi * ofR (R.ofQ (ofInt n)) + -(c2pi * ofR (R.ofQ (ofInt 20)))).re) (R.ofQ 0) :=
    RE.eqv [R.pi, R.ofQ (ofInt n)] (e1 := .add (.add (.mul (.const 0) (.var 1)) (.neg (.mul (.mul (.const 2) (.var 0)) (.const 0))))
      (.neg (.add (.mul (.const 0) (.const (ofInt 20))) (.neg (.mul (.mul (.const 2) (.var 0)) (.const 0))))))
      (e2 := .const 0) fun v => by qrpr
  have hup : R.Le (R.ofQ (mq 4) * B + R.ofQ (mq 4) * A + -(R.ofQ (mq 36) * R.pi)) (R.ofQ 1) := by
    refine R.le_trans (R.add_le_add (R.add_le_add (R.mul_le_mul_ofQ (by decide) hB.2) (R.mul_le_mul_ofQ (by decide) hA.2))
      (R.neg_le_neg (R.mul_le_mul_ofQ (by decide) hπ1))) ?_
    refine R.le_of_eqv_of_le (RE.eqv [] (e1 := .add (.add (.mul (.const (mq 4)) (.const k515b2))
      (.mul (.const (mq 4)) (.const (at515 + k515eA)))) (.neg (.mul (.const (mq 36)) (.const (qpiL2 + qpiL2)))))
      (e2 := .const (mq 4 * k515b2 + mq 4 * (at515 + k515eA) + -(mq 36 * (qpiL2 + qpiL2))))
      fun v => by qrpr) ?_
    exact R.ofQ_le (by decide +kernel)
  have hlo : R.Le (-(R.ofQ (mq 4) * B + R.ofQ (mq 4) * A + -(R.ofQ (mq 36) * R.pi))) (R.ofQ 1) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [B, A, R.pi] (e1 := .neg (.add (.add (.mul (.const (mq 4)) (.var 0)) (.mul (.const (mq 4)) (.var 1)))
      (.neg (.mul (.const (mq 36)) (.var 2))))) (e2 := .add (.add (.mul (.const (mq 36)) (.var 2)) (.neg (.mul (.const (mq 4)) (.var 0))))
      (.neg (.mul (.const (mq 4)) (.var 1)))) fun v => by qrpr)) ?_
    refine R.le_trans (R.add_le_add (R.add_le_add (R.mul_le_mul_ofQ (by decide) hπ2) (R.neg_le_neg
      (R.mul_le_mul_ofQ (by decide) hB.1))) (R.neg_le_neg (R.mul_le_mul_ofQ (by decide) hA.1))) ?_
    refine R.le_of_eqv_of_le (RE.eqv [] (e1 := .add (.add (.mul (.const (mq 36)) (.const (qpiU2 + qpiU2)))
      (.neg (.mul (.const (mq 4)) (.const k515b1))))
      (.neg (.mul (.const (mq 4)) (.const (at515 + -k515eA)))))
      (e2 := .const (mq 36 * (qpiU2 + qpiU2) + -(mq 4 * k515b1) + -(mq 4 * (at515 + -k515eA))))
      fun v => by qrpr) ?_
    exact R.ofQ_le (by decide +kernel)
  have hnorm : R.Le (norm (c2pi * ofR (R.ofQ (ofInt n)) + -(c2pi * ofR (R.ofQ (ofInt 20))))) (R.ofQ 1) := by
    change R.Le (R.abs _ + R.abs _) _
    refine R.le_trans (R.add_le_add (R.le_of_eqv (R.eqv_trans (R.abs_respects hRe) (R.eqv_trans (R.abs_ofQ_eqv _)
      (R.ofQ_eqv (by decide : Q.Eqv (Q.abs 0) 0))))) (R.le_of_eqv_of_le (R.abs_respects hX) (R.abs_le_of_both hup hlo))) ?_
    exact R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by decide : Q.Eqv (0 + 1) 1)))
  have h20 : n = 20 := int_close hnorm
  rw [h20] at hn
  exact hn

end Cx

end TDLean.Constructive

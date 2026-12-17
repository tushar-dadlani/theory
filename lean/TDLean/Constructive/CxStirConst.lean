/-
  TDLean.Constructive.CxStirConst -- **the constant of Stirling's formula, numerically** (W589, Riemann–Siegel RS4c).

  `Γ(w) = C · e^{φ(w) + ρ(w)}` (`Cx.stirling_all`) with `C = stirC = Γ(Z₀+1) e^{−Sx(Z₀+1)}`, `Z₀ = 38484936` -- a
  positive real (`Cx.stirC_real`), but not a usable number. The Riemann–Siegel main terms `λₙ^{−w} Γ(w)` need `|Γ(w)|`,
  hence `C` (`= √(2π)`) to a few digits.
  * **The real part of the Stirling series**: `|Re ρ(w)| ≤ (1/12)((Y+2)/Y² + 1/Y)` for `Im w ≥ Y + 1`
    (`Cx.rhoA_re_bd`, the mirror of `rhoA_im_bd` through `rS_re_sharp`) and for `Re w ≥ Y + 1` (`Cx.rhoA_re_bd'`);
    at a real point the series is real (`Cx.rhoA_im_real`).
  * **The constant**: at `w = M + 1`, `Γ(M+1) = M!` (`gam_gpt_fact`) and `Re φ(M+1) = (M + ½)·½ log((M+1)²) − (M+1)`
    (`Cx.phk0_re`), so `M! = C e^{X + Re ρ(M+1)}` with `X ∈ [X₁, X₂]` from a bracket of `log((M+1)²)` and
    `|Re ρ(M+1)| ≤ rhoBd M`. The datum `Cx.StirD` (`M`, the bracket of `log((M+1)²)`, the claimed `[c₁, c₂]`) is checked
    by `Cx.stOK` -- two exponential enclosures at `X/16`, `X ≈ (M+½) log(M+1) − M`, raised to the 16th power by four squarings
    (`Cx.sq2Q`, `Cx.exp_sq2`: the kernel's Taylor recursion overflows beyond about 1000 steps) against `M!/c₁`, `M!/c₂` -- and
    **`c₁ ≤ C ≤ c₂`** (`Cx.stir_box`). With `M = 1000`: `C ∈ [2.5064, 2.5073]` (`CxStirConst1000`).
  * **`Re log Γ` on the critical line**: `Re(φ(w) + ρ(w)) = −⅛ log(1/16 + t²/4) − (t/2) arctan(2t) − ¼ + Re ρ(w)` lies in
    the rational box `Cx.phReBox t D` computed from the phase datum `PhaseD` of W572 (`Cx.logGam_re_box`), the companion
    of `Cx.phase_box` for the modulus.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPhaseCert
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The real part of the Stirling series -/

/-- `|Re (dLim f)| ≤ G` from `Σ_k |Re f_k| ≤ G` for every partial sum. -/
theorem dLim_re_le_part {f : Nat → Cx} {K j : Nat} (hf : DBound f K j) {G : R}
    (h : ∀ M, R.Le (R.sumR (fun k => R.abs (f k).re) M) G) : R.Le (R.abs (dLim f hf).re) G := by
  refine R.le_of_le_add_small (c := 2) fun k => ?_
  have e := dLim_spec hf k (dμ K j k) (Nat.le_refl _)
  have e1 : R.Eqv (dLim f hf).re ((dsum f (dμ K j k)).re + -(dsum f (dμ K j k) + -dLim f hf).re) :=
    RE.eqv [(dsum f (dμ K j k)).re, (dLim f hf).re] (e1 := .var 1) (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1)))))
      fun v => by qrh2
  refine R.le_of_eqv_of_le (R.abs_respects e1) (R.le_trans (R.abs_add_le _ _) (R.add_le_add ?_ ?_))
  · exact R.le_of_eqv_of_le (R.abs_respects (dsum_re f _)) (R.le_trans (R.abs_sumR_le _ _) (h _))
  · exact R.le_of_eqv_of_le (R.abs_neg_eqv _) (R.le_trans (abs_re_le _) (R.le_of_le_of_eqv e (two_k_eqv k)))

section Re

variable {j : Nat} {w : Cx}

/-- `X²·|Re r(w+k)| ≤ 1/12` whenever `X² ≤ |w+k|²`. -/
theorem rk_re_X (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (k : Nat) {X : R}
    (hX : R.Le (X * X) (normSq (wk w k))) : R.Le (X * X * R.abs (rk w hd k).re) (R.ofQ (invSucc 11)) := by
  have h := rS_re_sharp (re_shift hd k) (norm_le_cxM (wk w k))
  have hn0 := normSq_nonneg (wk w k)
  have e : R.Eqv (normSq (wk w k) * R.abs (rk w hd k).re) (R.abs (normSq (wk w k) * (rS (wk w k) (re_shift hd k)).re)) :=
    R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.abs_respects (rk_eqv hd k).1))
      (R.eqv_symm (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.abs_of_nonneg hn0) (R.eqv_refl _))))
  exact R.le_trans (R.mul_le_mul_nonneg hX (R.abs_nonneg _)) (R.le_of_eqv_of_le e h)

theorem inv_sq_cancel (Y' : Nat) :
    R.Le (R.ofQ (invSucc 0)) (R.ofQ (mq (Y' + 1)) * R.ofQ (mq (Y' + 1))) := by
  have hY0 : R.Le (R.ofQ 0) (R.ofQ (mq (Y' + 1))) := R.ofQ_le (ofInt_nonneg _)
  exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 0)) (e2 := .mul (.const 1) (.const 1)) fun _ => by qrh2))
    (rmul_le2 (R.ofQ_le (by unfold Q.Le mq ofInt; simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega))
      (R.ofQ_le (by unfold Q.Le mq ofInt; simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega))
      hY0 (R.ofQ_le (by decide)))

theorem rk_re_of_sq (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (k : Nat) {Y' : Nat}
    (hX : R.Le (R.ofQ (mq (Y' + 1)) * R.ofQ (mq (Y' + 1))) (normSq (wk w k))) :
    R.Le (R.abs (rk w hd k).re) (R.ofQ (invSucc 11 * (invSucc Y' * invSucc Y'))) := by
  have h := rk_re_X hd k hX
  refine R.le_cancel (inv_sq_cancel Y') (R.le_trans h (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .const (invSucc 11)) (e2 := .mul (.mul (.const (mq (Y' + 1))) (.const (mq (Y' + 1))))
    (.const (invSucc 11 * (invSucc Y' * invSucc Y')))) fun _ => by qrh2

/-- `|Re r(w+k)| ≤ (1/12)/Y²` when `Im w ≥ Y ≥ 1`. -/
theorem rk_re_Y (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) {Y' : Nat} (hIm : R.Le (R.ofQ (mq (Y' + 1))) w.im) (k : Nat) :
    R.Le (R.abs (rk w hd k).re) (R.ofQ (invSucc 11 * (invSucc Y' * invSucc Y'))) := by
  have hY0 : R.Le (R.ofQ 0) (R.ofQ (mq (Y' + 1))) := R.ofQ_le (ofInt_nonneg _)
  have hi : R.Eqv (wk w k).im w.im := RE.eqv [w.im] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun v => by qrh2
  exact rk_re_of_sq hd k (R.le_trans (rmul_le2 hIm hIm (R.le_trans hY0 hIm) hY0)
    (R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_symm hi) (R.eqv_symm hi))) (im_sq_le _)))

/-- `|Re r(w+k)| ≤ (1/12)/Y²` when `Re w ≥ Y ≥ 1`. -/
theorem rk_re_Yre (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) {Y' : Nat} (hRe : R.Le (R.ofQ (mq (Y' + 1))) w.re) (k : Nat) :
    R.Le (R.abs (rk w hd k).re) (R.ofQ (invSucc 11 * (invSucc Y' * invSucc Y'))) := by
  have hY0 : R.Le (R.ofQ 0) (R.ofQ (mq (Y' + 1))) := R.ofQ_le (ofInt_nonneg _)
  have hre : R.Le (R.ofQ (mq (Y' + 1))) (wk w k).re := by
    show R.Le _ (w.re + R.ofQ (mq k))
    exact R.le_trans hRe (R.le_trans (R.le_of_eqv (R.eqv_symm (R.add_zero0 _))) (R.add_le_add (R.le_refl _) (R.ofQ_le (ofInt_nonneg _))))
  exact rk_re_of_sq hd k (R.le_trans (rmul_le2 hre hre (R.le_trans hY0 hre) hY0) (re_sq_le _))

/-- `|Re r(w + (m+1))| ≤ (1/12)/(m+1)²`. -/
theorem rk_re_k (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (m : Nat) :
    R.Le (R.abs (rk w hd (m + 1)).re) (R.ofQ (invSucc 11 * (invSucc m * invSucc m))) := by
  have h0 : R.Le (R.ofQ 0) w.re := R.le_trans (R.ofQ_le (invSucc_nonneg _)) hd
  have hm0 : R.Le (R.ofQ 0) (R.ofQ (mq (m + 1))) := R.ofQ_le (ofInt_nonneg _)
  have hre : R.Le (R.ofQ (mq (m + 1))) (wk w (m + 1)).re := by
    show R.Le _ (w.re + R.ofQ (mq (m + 1)))
    exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (m + 1))) (e2 := .add (.const 0) (.const (mq (m + 1)))) fun _ => by qrh2))
      (R.add_le_add h0 (R.le_refl _))
  exact rk_re_of_sq hd (m + 1) (R.le_trans (rmul_le2 hre hre (R.le_trans hm0 hre) hm0) (re_sq_le _))

/-- The assembly of the head and the tail. -/
theorem rhoA_re_bd_of (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) {Y' : Nat}
    (hhd : ∀ k, R.Le (R.abs (rk w hd k).re) (R.ofQ (invSucc 11 * (invSucc Y' * invSucc Y')))) :
    R.Le (R.abs (rhoA hd).re) (R.ofQ (rhoBd Y')) := by
  have hA : R.Le (R.ofQ 0) (R.ofQ (invSucc 11 * (invSucc Y' * invSucc Y'))) :=
    R.ofQ_le (Q.mul_nonneg (invSucc_nonneg _) (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _)))
  have hB : R.Le (R.ofQ 0) (R.ofQ (invSucc 11 * invSucc Y')) := R.ofQ_le (Q.mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _))
  have hhead : ∀ M, M ≤ Y' + 1 → R.Le (R.sumR (fun k => R.abs (rk w hd k).re) M)
      (R.ofQ (mq (Y' + 2)) * R.ofQ (invSucc 11 * (invSucc Y' * invSucc Y'))) := fun M hM => by
    refine R.le_trans (R.sumR_le fun i _ => hhd i) (R.le_trans (R.le_of_eqv (R.sumR_constR _ M)) ?_)
    exact R.mul_le_mul_nonneg (mq_cast_le (by omega)) hA
  show R.Le (R.abs (dLim (rk w hd) (rkS_dbound hd)).re) _
  refine dLim_re_le_part (rkS_dbound hd) fun M => ?_
  have eG : R.Eqv (R.ofQ (rhoBd Y')) (R.ofQ (mq (Y' + 2)) * R.ofQ (invSucc 11 * (invSucc Y' * invSucc Y')) + R.ofQ (invSucc 11 * invSucc Y')) :=
    RE.eqv [] (e1 := .const (rhoBd Y')) (e2 := .add (.mul (.const (mq (Y' + 2))) (.const (invSucc 11 * (invSucc Y' * invSucc Y'))))
      (.const (invSucc 11 * invSucc Y'))) fun _ => by unfold rhoBd; qrh2
  refine R.le_of_le_of_eqv ?_ (R.eqv_symm eG)
  rcases Nat.lt_or_ge M (Y' + 2) with hM | hM
  · exact R.le_trans (hhead M (by omega)) (ss_le_add_nn hB)
  · obtain ⟨q, rfl⟩ : ∃ q, M = (Y' + 1) + (q + 1) := ⟨M - (Y' + 2), by omega⟩
    refine R.le_of_eqv_of_le (R.sumR_split _ (Y' + 1) q) (R.add_le_add (hhead _ (Nat.le_refl _)) ?_)
    refine R.le_trans (R.sumR_le (c := fun i => R.ofQ (invSucc 11) * R.ofQ (invSucc (Y' + 1 + i) * invSucc (Y' + 1 + i))) fun i _ => ?_)
      (R.le_trans (R.le_of_eqv (R.sumR_smul (R.ofQ (invSucc 11)) (fun i => R.ofQ (invSucc (Y' + 1 + i) * invSucc (Y' + 1 + i))) q)) ?_)
    · rw [show Y' + 1 + 1 + i = Y' + 1 + i + 1 by omega]
      exact R.le_trans (rk_re_k hd (Y' + 1 + i)) (R.le_of_eqv (RE.eqv []
        (e1 := .const (invSucc 11 * (invSucc (Y' + 1 + i) * invSucc (Y' + 1 + i))))
        (e2 := .mul (.const (invSucc 11)) (.const (invSucc (Y' + 1 + i) * invSucc (Y' + 1 + i)))) fun _ => Q.eqv_refl _))
    · refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 11)) (R.le_trans (ss_le_add_nn (R.ofQ_le (invSucc_nonneg _))) (qsq_tail Y' q))) ?_
      exact R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (invSucc 11)) (.const (invSucc Y'))) (e2 := .const (invSucc 11 * invSucc Y')) fun _ => Q.eqv_refl _)

/-- **`|Re ρ(w)| ≤ (1/12)((Y+2)/Y² + 1/Y)`** for `Im w ≥ Y + 1` (`Y = Y' + 1`). -/
theorem rhoA_re_bd (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) {Y' : Nat} (hIm : R.Le (R.ofQ (mq (Y' + 1))) w.im) :
    R.Le (R.abs (rhoA hd).re) (R.ofQ (rhoBd Y')) :=
  rhoA_re_bd_of hd (rk_re_Y hd hIm)

/-- **`|Re ρ(w)| ≤ (1/12)((Y+2)/Y² + 1/Y)`** for `Re w ≥ Y + 1`. -/
theorem rhoA_re_bd' (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) {Y' : Nat} (hRe : R.Le (R.ofQ (mq (Y' + 1))) w.re) :
    R.Le (R.abs (rhoA hd).re) (R.ofQ (rhoBd Y')) :=
  rhoA_re_bd_of hd (rk_re_Yre hd hRe)

/-- At a real point the Stirling series is real. -/
theorem rhoA_im_real (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (hw : R.Eqv w.im (R.ofQ 0)) :
    R.Eqv (rhoA hd).im (R.ofQ 0) := by
  refine R.eqv_zero_of_abs_le ?_
  show R.Le (R.abs (dLim (rk w hd) (rkS_dbound hd)).im) _
  refine dLim_im_le_part (rkS_dbound hd) fun M => ?_
  refine R.le_trans (R.sumR_le (c := fun _ => R.ofQ 0) fun i _ => ?_) (R.le_of_eqv (R.eqv_trans (R.sumR_constR _ M)
    (RE.eqv [] (e1 := .mul (.const (mq (M + 1))) (.const 0)) (e2 := .const 0) fun _ => by qrh2)))
  exact R.le_of_eqv (R.eqv_trans (R.abs_respects (rk_im_real hd hw i)) R.abs_zero_eqv)

end Re

/-! ## The real part of `φ(w)` -/

theorem phs_re_alg (Z L : Cx) :
    R.Eqv (((Z + -ofR (R.ofQ qhalf)) * L + -Z).re)
      ((Z.re + -R.ofQ qhalf) * L.re + -(Z.im * L.im) + -Z.re) :=
  RE.eqv [Z.re, Z.im, L.re, L.im]
    (e1 := .add (.add (.mul (.add (.var 0) (.neg (.const qhalf))) (.var 2)) (.neg (.mul (.add (.var 1) (.neg (.const 0))) (.var 3)))) (.neg (.var 0)))
    (e2 := .add (.add (.mul (.add (.var 0) (.neg (.const qhalf))) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.neg (.var 0))) fun v => by qrh2

/-- `Re φ(w) = (Re w − ½) Re log w − Im w · Im log w − Re w`. -/
theorem phk0_re {j : Nat} {w : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) :
    R.Eqv (phk w hd 0).re ((w.re + -R.ofQ qhalf) * (lzk w hd 0).re + -(w.im * (lzk w hd 0).im) + -w.re) := by
  refine R.eqv_trans (phs_re_alg _ _) ?_
  exact RE.eqv [w.re, w.im, (lzk w hd 0).re, (lzk w hd 0).im]
    (e1 := .add (.add (.mul (.add (.add (.var 0) (.const (mq 0))) (.neg (.const qhalf))) (.var 2)) (.neg (.mul (.add (.var 1) (.const 0)) (.var 3))))
      (.neg (.add (.var 0) (.const (mq 0)))))
    (e2 := .add (.add (.mul (.add (.var 0) (.neg (.const qhalf))) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.neg (.var 0))) fun v => by qrh2

/-- At a real point: `Re φ(w) = (Re w − ½) Re log w − Re w`. -/
theorem phk0_re_real {j : Nat} {w : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (hw : R.Eqv w.im (R.ofQ 0)) :
    R.Eqv (phk w hd 0).re ((w.re + -R.ofQ qhalf) * (lzk w hd 0).re + -w.re) := by
  refine R.eqv_trans (phk0_re hd) ?_
  refine R.eqv_trans (R.add_respects (R.add_respects (R.eqv_refl _) (R.neg_respects (R.mul_respects hw (R.eqv_refl _)))) (R.eqv_refl _)) ?_
  exact RE.eqv [(w.re + -R.ofQ qhalf) * (lzk w hd 0).re, (lzk w hd 0).im, w.re]
    (e1 := .add (.add (.var 0) (.neg (.mul (.const 0) (.var 1)))) (.neg (.var 2))) (e2 := .add (.var 0) (.neg (.var 2))) fun v => by qrh2

/-! ## The constant -/

/-! ## Iterated squaring: large exponentials from small ones -/

/-- `sq2Q k q = q^{2^k}`, squaring first (linear work in the kernel). -/
def sq2Q : Nat → Q → Q
  | 0, q => q
  | k + 1, q => sq2Q k (q * q)

/-- `sq2 k x = x^{2^k}`. -/
def R.sq2 : Nat → R → R
  | 0, x => x
  | k + 1, x => R.sq2 k (x * x)

theorem R.sq2_respects : ∀ k {x y : R}, R.Eqv x y → R.Eqv (R.sq2 k x) (R.sq2 k y)
  | 0, _, _, h => h
  | k + 1, _, _, h => R.sq2_respects k (R.mul_respects h h)

theorem sq2_ofQ : ∀ k (q : Q), R.Eqv (R.ofQ (sq2Q k q)) (R.sq2 k (R.ofQ q))
  | 0, _ => R.eqv_refl _
  | k + 1, q => R.eqv_trans (sq2_ofQ k (q * q)) (R.sq2_respects k (ofQ_mul2 q q))

theorem R.sq2_nonneg : ∀ k {x : R}, R.Le (R.ofQ 0) x → R.Le (R.ofQ 0) (R.sq2 k x)
  | 0, _, h => h
  | k + 1, _, h => R.sq2_nonneg k (R.mul_nonneg h h)

theorem R.sq2_mono : ∀ k {a b : R}, R.Le (R.ofQ 0) a → R.Le a b → R.Le (R.sq2 k a) (R.sq2 k b)
  | 0, _, _, _, h => h
  | k + 1, _, _, h0, h => R.sq2_mono k (R.mul_nonneg h0 h0) (rmul_le2 h h (R.le_trans h0 h) h0)

/-- **`e^{2^k y} = (e^y)^{2^k}`.** -/
theorem exp_sq2 : ∀ k (y : R), R.Eqv (R.exp (R.ofQ (mq (2 ^ k)) * y)) (R.sq2 k (R.exp y))
  | 0, y => R.exp_respects (RE.eqv [y] (e1 := .mul (.const (mq (2 ^ 0))) (.var 0)) (e2 := .var 0) fun v => by
      simp only [RE.ev]; qeq)
  | k + 1, y => by
    have e1 : R.Eqv (R.ofQ (mq (2 ^ (k + 1))) * y) (R.ofQ (mq (2 ^ k)) * (y + y)) :=
      R.eqv_trans (R.mul_respects (mq_pow_succ k) (R.eqv_refl _))
        (RE.eqv [y] (e1 := .mul (.add (.const (mq (2 ^ k))) (.const (mq (2 ^ k)))) (.var 0))
          (e2 := .mul (.const (mq (2 ^ k))) (.add (.var 0) (.var 0))) fun v => by qring)
    exact R.eqv_trans (R.exp_respects e1) (R.eqv_trans (exp_sq2 k (y + y)) (R.sq2_respects k (R.exp_add y y)))

/-- `x = 16 · (x/16)`. -/
theorem q_div16 (x : Q) : Q.Eqv x (mq 16 * (x * invSucc 15)) := by
  unfold Q.Eqv; simp only [mul_num, mul_den, invSucc, mq, ofInt, Int.natCast_mul]; push_cast; iring

/-- Data: `M`, a bracket `[l₁, l₂]` of `log((M+1)²)`, the claimed bracket `[c₁, c₂]` of `C`. -/
structure StirD where
  M : Nat
  l1 : Q
  l2 : Q
  c1 : Q
  c2 : Q

/-- `X_i = (M + ½)·½ l_i − (M+1)`. -/
abbrev stX1 (D : StirD) : Q := (mq D.M + qhalf) * (qhalf * D.l1) + -(mq (D.M + 1))
abbrev stX2 (D : StirD) : Q := (mq D.M + qhalf) * (qhalf * D.l2) + -(mq (D.M + 1))

/-- The sixteenth parts of `X₂ + ε` and `X₁ − ε`. -/
abbrev stY2 (D : StirD) : Q := (stX2 D + rhoBd D.M) * invSucc 15
abbrev stY1 (D : StirD) : Q := (stX1 D + -rhoBd D.M) * invSucc 15

def stOK (D : StirD) : Bool :=
  expOK D.l1 (kE D.l1) && decide (Q.Le (expHi D.l1 (kE D.l1)) (mq ((D.M + 1) * (D.M + 1)))) &&
  expOK D.l2 (kE D.l2) && decide (Q.Le (mq ((D.M + 1) * (D.M + 1))) (expLo D.l2 (kE D.l2))) &&
  decide (Q.Le 0 D.c1) && decide (Q.Le 0 D.c2) &&
  expOK (stY2 D) (kE (stY2 D)) &&
  decide (Q.Le (D.c1 * sq2Q 4 (expHi (stY2 D) (kE (stY2 D)))) (mq (fact D.M))) &&
  expOK (stY1 D) (kE (stY1 D)) && decide (Q.Le 0 (expLo (stY1 D) (kE (stY1 D)))) &&
  decide (Q.Le (mq (fact D.M)) (D.c2 * sq2Q 4 (expLo (stY1 D) (kE (stY1 D)))))

/-- The argument of the logarithm at `w = M + 1` is `(M+1)²`. -/
theorem gpt_logarg (M : Nat) :
    R.Eqv ((wk (gpt M) 0).re * (wk (gpt M) 0).re + (wk (gpt M) 0).im * (wk (gpt M) 0).im) (R.ofQ (mq ((M + 1) * (M + 1)))) := by
  have hre : R.Eqv (wk (gpt M) 0).re (R.ofQ (mq (M + 1))) :=
    R.eqv_trans (R.add_respects (gpt_re M) (R.eqv_refl _)) (RE.eqv [] (e1 := .add (.const (mq (M + 1))) (.const (mq 0)))
      (e2 := .const (mq (M + 1))) fun _ => by qrh2)
  have him : R.Eqv (wk (gpt M) 0).im (R.ofQ 0) :=
    R.eqv_trans (R.add_respects (gpt_im M) (R.eqv_refl _)) (RE.eqv [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0) fun _ => by qrh2)
  refine R.eqv_trans (R.add_respects (R.mul_respects hre hre) (R.mul_respects him him)) ?_
  exact RE.eqv [] (e1 := .add (.mul (.const (mq (M + 1))) (.const (mq (M + 1)))) (.mul (.const 0) (.const 0)))
    (e2 := .const (mq ((M + 1) * (M + 1)))) fun _ => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring

theorem half_le_mq_succ' (M : Nat) : Q.Le qhalf (mq (M + 1)) := by
  unfold Q.Le qhalf mq ofInt; simp only; omega

theorem one_le_exp_of {x : Q} (hx : Q.Le 0 x) : R.Le (R.ofQ (invSucc 0)) (R.exp (R.ofQ x)) :=
  R.le_trans (R.le_of_eqv (R.ofQ_eqv (by decide : Q.Eqv (invSucc 0) 1)))
    (R.le_of_eqv_of_le (R.eqv_symm R.exp_zero) (R.exp_mono (R.ofQ_le hx)))

/-- **`c₁ ≤ C ≤ c₂`** for every checked datum. -/
theorem stir_box (D : StirD) (h : stOK D = true) : R.Le (R.ofQ D.c1) cStir ∧ R.Le cStir (R.ofQ D.c2) := by
  simp only [stOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hl1, hl2⟩, hl3⟩, hl4⟩, hc1⟩, hc2⟩, hx2⟩, hx2'⟩, hx1⟩, hx1n'⟩, hx1'⟩ := h
  have hd : R.Le (R.ofQ (invSucc (2 * 1 + 1))) (gpt D.M).re := gpt_re_ge (2 * 1 + 1) D.M
  have hS : R.Le (norm (gpt D.M)) (R.ofQ (mq (D.M + 1))) := gpt_norm_le D.M
  have hG := gam_gpt_fact (2 * 1 + 1) D.M hd hS
  have hs := stirling_all (j := 1) hd hS
  -- `D.M! = C · exp(E)` with `E` real
  have him : R.Eqv (phk (gpt D.M) hd 0 + rhoA hd).im (R.ofQ 0) :=
    R.eqv_trans (R.add_respects (phk0_im_real hd (gpt_im D.M)) (rhoA_im_real hd (gpt_im D.M)))
      (RE.eqv [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0) fun _ => by qrh2)
  have hreal : R.Eqv (R.ofQ (mq (fact D.M))) (cStir * R.exp (phk (gpt D.M) hd 0 + rhoA hd).re) := by
    have e1 : Eqv (ofR (R.ofQ (mq (fact D.M)))) (ofR cStir * exp (phk (gpt D.M) hd 0 + rhoA hd)) :=
      eqv_trans (eqv_symm hG) (eqv_trans hs (mul_respects stirC_real (eqv_refl _)))
    have e2 := e1.1
    show R.Eqv (R.ofQ (mq (fact D.M))) _
    refine R.eqv_trans e2 ?_
    show R.Eqv (cStir * (R.exp (phk (gpt D.M) hd 0 + rhoA hd).re * R.cos (phk (gpt D.M) hd 0 + rhoA hd).im) + -(R.ofQ 0 * (R.exp (phk (gpt D.M) hd 0 + rhoA hd).re * R.sin (phk (gpt D.M) hd 0 + rhoA hd).im))) _
    refine R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _)
      (R.eqv_trans (R.cos_respects him) R.cos_zero))) (R.eqv_refl _)) ?_
    exact RE.eqv [cStir, R.exp (phk (gpt D.M) hd 0 + rhoA hd).re, R.exp (phk (gpt D.M) hd 0 + rhoA hd).re * R.sin (phk (gpt D.M) hd 0 + rhoA hd).im] (e1 := .add (.mul (.var 0) (.mul (.var 1) (.const 1))) (.neg (.mul (.const 0) (.var 2))))
      (e2 := .mul (.var 0) (.var 1)) fun v => by qrh2
  -- the real part of `φ`: `(D.M + ½)·½ log((D.M+1)²) − (D.M+1)`
  have harg := gpt_logarg D.M
  have hpos : R.PosBound ((wk (gpt D.M) 0).re * (wk (gpt D.M) 0).re + (wk (gpt D.M) 0).im * (wk (gpt D.M) 0).im) :=
    (R.posBound_of_ge _ (re_shift hd 0)).sumSq _
  have hlog : R.Le (R.ofQ D.l1) (R.log ((wk (gpt D.M) 0).re * (wk (gpt D.M) 0).re + (wk (gpt D.M) 0).im * (wk (gpt D.M) 0).im) hpos) ∧ R.Le (R.log ((wk (gpt D.M) 0).re * (wk (gpt D.M) 0).re + (wk (gpt D.M) 0).im * (wk (gpt D.M) 0).im) hpos) (R.ofQ D.l2) :=
    ⟨log_lo _ hl1 hl2 (R.le_of_eqv (R.eqv_symm harg)), log_hi _ hl3 (R.le_of_eqv harg) hl4⟩
  have hre : R.Eqv (gpt D.M).re (R.ofQ (mq (D.M + 1))) := gpt_re D.M
  have hL : R.Eqv (lzk (gpt D.M) hd 0).re (R.ofQ qhalf * R.log ((wk (gpt D.M) 0).re * (wk (gpt D.M) 0).re + (wk (gpt D.M) 0).im * (wk (gpt D.M) 0).im) hpos) := by
    show R.Eqv (R.ofQ qhalf * R.log ((wk (gpt D.M) 0).re * (wk (gpt D.M) 0).re + (wk (gpt D.M) 0).im * (wk (gpt D.M) 0).im) _) _
    exact R.mul_respects (R.eqv_refl _) (R.log_respects _ _ (R.eqv_refl _))
  have hph : R.Eqv (phk (gpt D.M) hd 0).re ((R.ofQ (mq (D.M + 1)) + -R.ofQ qhalf) * (R.ofQ qhalf * R.log ((wk (gpt D.M) 0).re * (wk (gpt D.M) 0).re + (wk (gpt D.M) 0).im * (wk (gpt D.M) 0).im) hpos) + -R.ofQ (mq (D.M + 1))) :=
    R.eqv_trans (phk0_re_real hd (gpt_im D.M)) (R.add_respects (R.mul_respects (R.add_respects hre (R.eqv_refl _)) hL) (R.neg_respects hre))
  have hcoef : R.Le (R.ofQ 0) (R.ofQ (mq (D.M + 1)) + -R.ofQ qhalf) := R.sub_nonneg (R.ofQ_le (half_le_mq_succ' D.M))
  have hhalf : R.Le (R.ofQ 0) (R.ofQ qhalf) := R.ofQ_le (by unfold qhalf; decide)
  have hρ := rhoA_re_bd' hd (Y' := D.M) (R.le_of_eqv (R.eqv_symm hre))
  have hRe : R.Eqv (phk (gpt D.M) hd 0 + rhoA hd).re ((R.ofQ (mq (D.M + 1)) + -R.ofQ qhalf) * (R.ofQ qhalf * R.log ((wk (gpt D.M) 0).re * (wk (gpt D.M) 0).re + (wk (gpt D.M) 0).im * (wk (gpt D.M) 0).im) hpos) + -R.ofQ (mq (D.M + 1)) + (rhoA hd).re) :=
    R.add_respects hph (R.eqv_refl _)
  have ecoef : R.Eqv (R.ofQ (mq D.M + qhalf)) (R.ofQ (mq (D.M + 1)) + -R.ofQ qhalf) :=
    RE.eqv [] (e1 := .const (mq D.M + qhalf)) (e2 := .add (.const (mq (D.M + 1))) (.neg (.const qhalf))) fun _ => by
      simp only [RE.ev]; unfold qhalf; qeq
  -- `X₁ − ε ≤ Re E ≤ X₂ + ε`
  have hlo : R.Le (R.ofQ (stX1 D + -rhoBd D.M)) (phk (gpt D.M) hd 0 + rhoA hd).re := by
    refine R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (stX1 D + -rhoBd D.M))
      (e2 := .add (.add (.mul (.const (mq D.M + qhalf)) (.const (qhalf * D.l1))) (.neg (.const (mq (D.M + 1))))) (.const (-rhoBd D.M)))
      fun _ => Q.eqv_refl _) (R.le_of_le_of_eqv ?_ (R.eqv_symm hRe))
    refine R.add_le_add (R.add_le_add ?_ (R.le_refl _)) (R.neg_le_of_abs_le hρ)
    refine R.le_of_eqv_of_le (R.mul_respects ecoef (ofQ_mul2 _ _)) (R.mul_le_mul_left' hcoef (R.mul_le_mul_left' hhalf hlog.1))
  have hhi : R.Le (phk (gpt D.M) hd 0 + rhoA hd).re (R.ofQ (stX2 D + rhoBd D.M)) := by
    refine R.le_of_le_of_eqv (R.le_of_eqv_of_le hRe ?_) (RE.eqv [] (e2 := .const (stX2 D + rhoBd D.M))
      (e1 := .add (.add (.mul (.const (mq D.M + qhalf)) (.const (qhalf * D.l2))) (.neg (.const (mq (D.M + 1))))) (.const (rhoBd D.M)))
      fun _ => Q.eqv_refl _)
    refine R.add_le_add (R.add_le_add ?_ (R.le_refl _)) (R.le_trans (R.le_abs_self' _) hρ)
    refine R.le_of_le_of_eqv (R.mul_le_mul_left' hcoef (R.mul_le_mul_left' hhalf hlog.2)) (R.eqv_symm (R.mul_respects ecoef (ofQ_mul2 _ _)))
  have hx2n : Q.Le 0 (stY2 D) := by
    simp only [expOK, Bool.and_eq_true, decide_eq_true_eq] at hx2; exact hx2.1
  have hx1n : Q.Le 0 (stY1 D) := by
    simp only [expOK, Bool.and_eq_true, decide_eq_true_eq] at hx1; exact hx1.1
  have hC0 := cStir_nonneg
  -- `e^{X₂+ε} = (e^{Y₂})^{16}` and `e^{X₁−ε} = (e^{Y₁})^{16}`
  have e16a : R.Eqv (R.exp (R.ofQ (stX2 D + rhoBd D.M))) (R.sq2 4 (R.exp (R.ofQ (stY2 D)))) :=
    R.eqv_trans (R.exp_respects (R.eqv_trans (R.ofQ_eqv (q_div16 _)) (ofQ_mul2 _ _))) (exp_sq2 4 _)
  have e16b : R.Eqv (R.exp (R.ofQ (stX1 D + -rhoBd D.M))) (R.sq2 4 (R.exp (R.ofQ (stY1 D)))) :=
    R.eqv_trans (R.exp_respects (R.eqv_trans (R.ofQ_eqv (q_div16 _)) (ofQ_mul2 _ _))) (exp_sq2 4 _)
  have hup : R.Le (R.exp (R.ofQ (stX2 D + rhoBd D.M))) (R.ofQ (sq2Q 4 (expHi (stY2 D) (kE (stY2 D))))) :=
    R.le_of_eqv_of_le e16a (R.le_of_le_of_eqv (R.sq2_mono 4 (R.exp_nonneg _) (expEnc_spec hx2).2) (R.eqv_symm (sq2_ofQ 4 _)))
  have hdn : R.Le (R.ofQ (sq2Q 4 (expLo (stY1 D) (kE (stY1 D))))) (R.exp (R.ofQ (stX1 D + -rhoBd D.M))) :=
    R.le_of_eqv_of_le (sq2_ofQ 4 _) (R.le_of_le_of_eqv (R.sq2_mono 4 (R.ofQ_le hx1n') (expEnc_spec hx1).1) (R.eqv_symm e16b))
  have hpos2 : R.Le (R.ofQ (invSucc 0)) (R.exp (R.ofQ (stX2 D + rhoBd D.M))) :=
    one_le_exp_of (Q.le_of_le_of_eqv (Q.mul_nonneg hx2n (by decide : Q.Le 0 (mq 16))) (Q.eqv_symm (Q.eqv_trans (q_div16 _) (Q.mul_comm _ _))))
  have hpos1 : R.Le (R.ofQ (invSucc 0)) (R.exp (R.ofQ (stX1 D + -rhoBd D.M))) :=
    one_le_exp_of (Q.le_of_le_of_eqv (Q.mul_nonneg hx1n (by decide : Q.Le 0 (mq 16))) (Q.eqv_symm (Q.eqv_trans (q_div16 _) (Q.mul_comm _ _))))
  constructor
  · -- `c₁ e^{X₂+ε} ≤ M! = C e^{Re E} ≤ C e^{X₂+ε}`
    have h1 : R.Le (R.ofQ D.c1 * R.exp (R.ofQ (stX2 D + rhoBd D.M))) (R.ofQ (mq (fact D.M))) :=
      R.le_trans (R.mul_le_mul_left' (R.ofQ_le hc1) hup)
        (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))) (R.ofQ_le hx2'))
    have h2 : R.Le (R.ofQ (mq (fact D.M))) (cStir * R.exp (R.ofQ (stX2 D + rhoBd D.M))) :=
      R.le_of_eqv_of_le hreal (R.mul_le_mul_left' hC0 (R.exp_mono hhi))
    refine R.le_cancel hpos2 ?_
    exact R.le_of_eqv_of_le (R.mul_comm _ _) (R.le_of_le_of_eqv (R.le_trans h1 h2) (R.mul_comm _ _))
  · -- `C e^{X₁−ε} ≤ C e^{Re E} = M! ≤ c₂ e^{X₁−ε}`
    have h1 : R.Le (cStir * R.exp (R.ofQ (stX1 D + -rhoBd D.M))) (R.ofQ (mq (fact D.M))) :=
      R.le_of_le_of_eqv (R.mul_le_mul_left' hC0 (R.exp_mono hlo)) (R.eqv_symm hreal)
    have h2 : R.Le (R.ofQ (mq (fact D.M))) (R.ofQ D.c2 * R.exp (R.ofQ (stX1 D + -rhoBd D.M))) :=
      R.le_trans (R.ofQ_le hx1') (R.le_trans (R.le_of_eqv (ofQ_mul2 _ _)) (R.mul_le_mul_left' (R.ofQ_le hc2) hdn))
    refine R.le_cancel hpos1 ?_
    exact R.le_of_eqv_of_le (R.mul_comm _ _) (R.le_of_le_of_eqv (R.le_trans h1 h2) (R.mul_comm _ _))

/-! ## `Re log Γ` on the critical line -/

/-- The box of `Re(φ(w) + ρ(w))`, `w = ¼ + it/2`: `(¼ − ½)·½ log v − (t/2) arctan(2t) − ¼ ± rhoBd`. -/
def phReBox (t : Q) (D : PhaseD) : Q × Q :=
  ivAdd (ivAdd (ivAdd (ivS (invSucc 3 + -qhalf) (ivS qhalf (D.al, D.bl))) (ivS (-(invSucc 1 * t)) (phAt D)))
    (-(invSucc 3), -(invSucc 3))) (-rhoBd D.Y', rhoBd D.Y')

/-- **`Re(φ(w) + ρ(w)) ∈ phReBox`** for every rational `t` whose phase certificate checks. -/
theorem logGam_re_box {t : Q} (D : PhaseD) (h : phOK t D = true) :
    R.Le (R.ofQ (phReBox t D).1) (phk (wLine (R.ofQ t)) (wLine_hd (R.ofQ t)) 0 + rhoA (wLine_hd (R.ofQ t))).re ∧
      R.Le (phk (wLine (R.ofQ t)) (wLine_hd (R.ofQ t)) 0 + rhoA (wLine_hd (R.ofQ t))).re (R.ofQ (phReBox t D).2) := by
  simp only [phOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, hv⟩, hv1⟩, hl1⟩, hl2⟩, hl3⟩, hl4⟩, hu⟩, ht⟩, hat⟩, hY⟩ := h
  have hlog : R.Le (R.ofQ D.al) (R.log (R.ofQ D.v) (R.posBound_of_ge 0 (R.ofQ_le hv1))) ∧
      R.Le (R.log (R.ofQ D.v) (R.posBound_of_ge 0 (R.ofQ_le hv1))) (R.ofQ D.bl) :=
    ⟨log_lo _ hl1 hl2 (R.le_refl _), log_hi _ hl3 (R.le_refl _) hl4⟩
  have hatn := atan_near hat
  have hA : R.Le (R.ofQ (phAt D).1) (lzk (wLine (R.ofQ t)) (wLine_hd (R.ofQ t)) 0).im ∧
      R.Le (lzk (wLine (R.ofQ t)) (wLine_hd (R.ofQ t)) 0).im (R.ofQ (phAt D).2) :=
    iv_in_eqv (R.eqv_symm (wl_im_log hu ht)) ⟨zx_sub_lo piHalf_ge_cert2 hatn.2, zx_sub_hi piHalf_le_cert2 hatn.1⟩
  have hrho := rhoA_re_bd (wLine_hd (R.ofQ t)) (Y' := D.Y') (R.le_of_le_of_eqv (R.ofQ_le hY) (ofQ_mul2 _ _))
  have hR : R.Le (R.ofQ (-rhoBd D.Y')) (rhoA (wLine_hd (R.ofQ t))).re ∧ R.Le (rhoA (wLine_hd (R.ofQ t))).re (R.ofQ (rhoBd D.Y')) :=
    ⟨R.neg_le_of_abs_le hrho, R.le_trans (R.le_abs_self' _) hrho⟩
  show R.Le _ ((phk (wLine (R.ofQ t)) (wLine_hd (R.ofQ t)) 0).re + (rhoA (wLine_hd (R.ofQ t))).re) ∧
    R.Le ((phk (wLine (R.ofQ t)) (wLine_hd (R.ofQ t)) 0).re + (rhoA (wLine_hd (R.ofQ t))).re) _
  refine iv_in_add (iv_in_eqv (R.eqv_symm (phk0_re _)) (iv_in_add (iv_in_add ?_ ?_) ?_)) hR
  · exact iv_in_eqv (R.mul_respects (RE.eqv [] (e1 := .const (invSucc 3 + -qhalf)) (e2 := .add (.const (invSucc 3)) (.neg (.const qhalf)))
      fun v => by zq) (R.eqv_symm (wl_re_log hv hv1))) (iv_in_S _ (iv_in_S _ hlog))
  · exact iv_in_eqv (RE.eqv [(lzk (wLine (R.ofQ t)) (wLine_hd (R.ofQ t)) 0).im] (e1 := .mul (.const (-(invSucc 1 * t))) (.var 0))
      (e2 := .neg (.mul (.mul (.const (invSucc 1)) (.const t)) (.var 0))) fun v => by zq) (iv_in_S _ hA)
  · exact ⟨R.le_of_eqv (RE.eqv [] (e1 := .const (-(invSucc 3))) (e2 := .neg (.const (invSucc 3))) fun v => by zq),
      R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (invSucc 3))) (e2 := .const (-(invSucc 3))) fun v => by zq)⟩

end Cx

end TDLean.Constructive

/-
  TDLean.Constructive.CxBorelHolo -- **W385: the Borel–Carathéodory inequality for holomorphic functions**.

  For `F` holomorphic on the disk `DB z₀ m` (the hypotheses of `Cx.taylor_rep`) with `F(z₀) = 0`: the Taylor polynomial
  of degree `K` with its constant term dropped (`Cx.bcA`) is within `ε = 4c_R(m, B_S, K+1)` of `F` on the disk of
  radius `1/(4m+4)` (`Cx.bc_approx`). If `Re F ≤ λ` on `‖w − z₀‖ ≤ 2R₀`, the samples `R₀ω^j` give
  `Re P ≤ λ + ε`, so `‖a_l R₀^l‖ ≤ 4(λ + ε)` (`Cx.bc_coef`), and for `‖x − z₀‖ ≤ θR₀`, `θ + 1/(n+1) ≤ 1`:

    **`‖F(x)‖ ≤ 4(λ + ε)(n + 1) + ε`** (`Cx.holo_bc`).

  `ε` decays like `2^{−K}`: an upper bound for the real part bounds the whole function, with no lower bound needed.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBorelLow
import TDLean.Constructive.CxTaylorRep
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- Coefficients with the constant term dropped, truncated below `N`. -/
def bcA (c : Nat → Cx) (N k : Nat) : Cx := if k = 0 then ofR (R.ofQ 0) else if k < N then c k else ofR (R.ofQ 0)

theorem bcA_zero (c : Nat → Cx) (N : Nat) : Eqv (bcA c N 0) (ofR (R.ofQ 0)) := by
  unfold bcA; rw [if_pos rfl]; exact eqv_refl _

theorem bcA_mid (c : Nat → Cx) {N k : Nat} (h1 : 1 ≤ k) (h2 : k < N) : bcA c N k = c k := by
  unfold bcA; rw [if_neg (by omega), if_pos h2]

/-- **The dropped polynomial**: `Σ_k a_k uᵏ = Σ_n uⁿ c_n − c₀` (`1 ≤ n ≤ N`). -/
theorem bcA_esum (c : Nat → Cx) (N : Nat) (u : Cx) : ∀ n, 1 ≤ n → n ≤ N →
    Eqv (esum (fun k => bcA c N k * pow u k) n) (esum (fun k => pow u k * c k) n + -c 0)
  | 0, h, _ => absurd h (by omega)
  | 1, _, _ => by
    show Eqv (ofR (R.ofQ 0) + bcA c N 0 * pow u 0) (ofR (R.ofQ 0) + pow u 0 * c 0 + -c 0)
    refine eqv_trans (add_respects (eqv_refl _) (eqv_trans (mul_respects (bcA_zero c N) (eqv_refl _)) (zero_mul_eqv _)))
      (eqv_symm ?_)
    show Eqv (ofR (R.ofQ 0) + ofR (R.ofQ 1) * c 0 + -c 0) (ofR (R.ofQ 0) + ofR (R.ofQ 0))
    exact ⟨RE.eqv [(c 0).re, (c 0).im] (e1 := .add (.add (.const 0) (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1)))))
        (.neg (.var 0))) (e2 := .add (.const 0) (.const 0)) fun v => by qr2,
      RE.eqv [(c 0).re, (c 0).im] (e1 := .add (.add (.const 0) (.add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0))))
        (.neg (.var 1))) (e2 := .add (.const 0) (.const 0)) fun v => by qr2⟩
  | n + 2, _, hN => by
    have ih := bcA_esum c N u (n + 1) (by omega) (by omega)
    show Eqv (esum (fun k => bcA c N k * pow u k) (n + 1) + bcA c N (n + 1) * pow u (n + 1))
      (esum (fun k => pow u k * c k) (n + 1) + pow u (n + 1) * c (n + 1) + -c 0)
    rw [bcA_mid c (show 1 ≤ n + 1 by omega) (show n + 1 < N by omega)]
    refine eqv_trans (add_respects ih (mul_comm _ _)) ?_
    exact ⟨RE.eqv [(esum (fun k => pow u k * c k) (n + 1)).re, (c 0).re, (pow u (n + 1) * c (n + 1)).re]
        (e1 := .add (.add (.var 0) (.neg (.var 1))) (.var 2)) (e2 := .add (.add (.var 0) (.var 2)) (.neg (.var 1)))
        fun v => by qr2,
      RE.eqv [(esum (fun k => pow u k * c k) (n + 1)).im, (c 0).im, (pow u (n + 1) * c (n + 1)).im]
        (e1 := .add (.add (.var 0) (.neg (.var 1))) (.var 2)) (e2 := .add (.add (.var 0) (.var 2)) (.neg (.var 1)))
        fun v => by qr2⟩

/-- At `u = 0` the Taylor sum is `c₀`. -/
theorem tsum_zero (c : Nat → Cx) {u : Cx} (hu : Eqv u (ofR (R.ofQ 0))) : ∀ n,
    Eqv (esum (fun k => pow u k * c k) (n + 1)) (c 0)
  | 0 => by
    show Eqv (ofR (R.ofQ 0) + ofR (R.ofQ 1) * c 0) (c 0)
    exact ⟨RE.eqv [(c 0).re, (c 0).im] (e1 := .add (.const 0) (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1)))))
        (e2 := .var 0) fun v => by qr2,
      RE.eqv [(c 0).re, (c 0).im] (e1 := .add (.const 0) (.add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0))))
        (e2 := .var 1) fun v => by qr2⟩
  | n + 1 => by
    show Eqv (esum (fun k => pow u k * c k) (n + 1) + (pow u n * u) * c (n + 1)) (c 0)
    refine eqv_trans (add_respects (tsum_zero c hu n) (eqv_trans (mul_respects (eqv_trans (mul_respects (eqv_refl _) hu)
      (mz_alg _)) (eqv_refl _)) (zero_mul_eqv _))) (eqv_symm (cz_eqv _))
where
  mz_alg (w : Cx) : Eqv (w * ofR (R.ofQ 0)) (ofR (R.ofQ 0)) :=
    ⟨RE.eqv [w.re, w.im] (e1 := .add (.mul (.var 0) (.const 0)) (.neg (.mul (.var 1) (.const 0)))) (e2 := .const 0)
        fun v => by qr2,
     RE.eqv [w.re, w.im] (e1 := .add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 0))) (e2 := .const 0)
        fun v => by qr2⟩

/-- **`‖Σ_{k≤K} a_k xᵏ‖ ≤ C Σ_{k≤K} θᵏ`** from `a₀ = 0`, `‖a_k R₀ᵏ‖ ≤ C` and `‖x‖ ≤ θR₀`. -/
theorem poly_bd {a : Nat → Cx} {K : Nat} {x : Cx} {θ R0 C : R} (ha0 : Eqv (a 0) (ofR (R.ofQ 0)))
    (hθ : R.Le (R.ofQ 0) θ) (hR0 : R.Le (R.ofQ 0) R0) (hC : R.Le (R.ofQ 0) C) (hx : R.Le (norm x) (θ * R0))
    (hcoef : ∀ l, 1 ≤ l → l ≤ K → R.Le (norm (a l * pow (ofR R0) l)) C) :
    R.Le (norm (esum (fun k => a k * pow x k) (K + 1))) (C * gsR θ K) := by
  have key : ∀ K', K' ≤ K → R.Le (norm (esum (fun k => a k * pow x k) (K' + 1))) (C * gsR θ K') := by
    intro K'
    induction K' with
    | zero => intro _; exact R.le_of_eqv_of_le (R.eqv_trans (norm_respects (eqv_trans (add_respects (eqv_refl _)
        (eqv_trans (mul_respects ha0 (eqv_refl _)) (zero_mul_eqv _))) (bl_0add _)))
        (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.le_refl _)))) (R.le_of_eqv (RE.eqv [C] (e1 := .const 0)
          (e2 := .mul (.var 0) (.const 0)) fun v => by qringc))
    | succ K' ih =>
      intro hK'
      have hl := hcoef (K' + 1) (by omega) hK'
      have ht : R.Le (norm (a (K' + 1) * pow x (K' + 1))) (C * R.pw θ (K' + 1)) := by
        refine R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_left' (norm_nonneg _)
          (R.le_trans (norm_pow_le_pw _ _) (R.pw_mono (norm_nonneg _) hx _))) ?_)
        refine R.le_of_eqv_of_le (R.mul_respects (R.eqv_refl _) (R.pw_mul _ _ _)) ?_
        refine R.le_of_eqv_of_le (RE.eqv [norm (a (K' + 1)), R.pw θ (K' + 1), R.pw R0 (K' + 1)]
          (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 0) (.var 2)) (.var 1))
          fun v => by qringc) ?_
        exact R.mul_le_mul_nonneg (R.le_of_eqv_of_le (R.eqv_symm (norm_mul_pow_ofR _ hR0 _)) hl) (R.pw_nonneg hθ _)
      exact R.le_trans (norm_add_le _ _) (R.le_of_le_of_eqv (R.add_le_add (ih (by omega)) ht)
        (RE.eqv [C, gsR θ K', R.pw θ (K' + 1)] (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))
          (e2 := .mul (.var 0) (.add (.var 1) (.var 2))) fun v => by qringc))
  exact key K (Nat.le_refl _)

theorem norm_ωpow (m t : Nat) : R.Le (norm (pow (ωm m) t)) (R.ofQ (mq 2)) :=
  R.le_trans (R.add_le_add (ωpow_re_le m t) (ωpow_im_le m t)) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.const 1))
    (e2 := .const (mq 2)) fun v => by simp only [RE.ev]; unfold Q.Eqv mq ofInt; decide))

theorem zh_alg (Z H : Cx) : Eqv ((Z + H) + -Z) H :=
  ⟨RE.eqv [Z.re, H.re] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1) fun v => by qr2,
   RE.eqv [Z.im, H.im] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1) fun v => by qr2⟩

theorem atc_alg (A T c : Cx) : Eqv (A + -(T + -c)) ((A + -T) + c) :=
  ⟨RE.eqv [A.re, T.re, c.re] (e1 := .add (.var 0) (.neg (.add (.var 1) (.neg (.var 2)))))
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 2)) fun v => by qr2,
   RE.eqv [A.im, T.im, c.im] (e1 := .add (.var 0) (.neg (.add (.var 1) (.neg (.var 2)))))
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 2)) fun v => by qr2⟩

theorem ap_alg (A P : Cx) : Eqv A ((A + -P) + P) :=
  ⟨RE.eqv [A.re, P.re] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by qr2,
   RE.eqv [A.im, P.im] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by qr2⟩

theorem sample_re {Fz P P0 : Cx} {lam : R} {e : Q} (eP : Eqv P0 P) (ap : R.Le (norm (Fz + -P0)) (R.ofQ e))
    (hre : R.Le Fz.re lam) : R.Le P.re (lam + R.ofQ e) := by
  have ap' : R.Le (norm (Fz + -P)) (R.ofQ e) := R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _) (neg_respects (eqv_symm eP)))) ap
  have h1 : R.Le (-(Fz.re + -P.re)) (R.ofQ e) :=
    R.le_trans (R.le_abs_self' (-(Fz.re + -P.re))) (R.le_trans (R.le_of_eqv (R.abs_neg_eqv (Fz.re + -P.re)))
      (R.le_trans (abs_re_le (Fz + -P)) ap'))
  have h2 : R.Eqv P.re (Fz.re + -(Fz.re + -P.re)) :=
    RE.eqv [Fz.re, P.re] (e1 := .var 1) (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1))))) fun v => by qr2
  exact R.le_trans (R.le_of_eqv h2) (R.add_le_add hre h1)

/-- **Borel–Carathéodory for holomorphic functions**: `F(z₀) = 0` and `Re F ≤ λ` on `‖w − z₀‖ ≤ 2R₀` give
  `‖F(x)‖ ≤ 4(λ + ε)(n+1) + ε` on `‖x − z₀‖ ≤ θR₀`, `ε = 4c_R(m, B_S, K+1)`. -/
theorem holo_bc {m mB K n : Nat} {z0 : Cx} {F F' : Cx → Cx} {ωF ωu : Nat → Nat} {BF BF' BS : Nat}
    (hF : HasDerivOnD (DB z0 m) (fun w _ => F w) (fun w _ => F' w) ωF)
    (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b))
    (hF'e : ∀ {a b : Cx}, Eqv a b → Eqv (F' a) (F' b))
    (hBF : ∀ w, DB z0 m w → R.Le (norm (F w)) (R.ofQ (mq BF)))
    (hBF' : ∀ w, DB z0 m w → R.Le (norm (F' w)) (R.ofQ (mq BF')))
    (hFuc : ∀ k z w, DS z0 m z → DS z0 m w → R.Le (norm (z + -w)) (R.ofQ (invSucc (ωu k))) →
      R.Le (norm (F z + -F w)) (R.ofQ (invSucc k)))
    (hFB : ∀ w, DS z0 m w → R.Le (norm (F w)) (R.ofQ (mq BS)))
    (h0 : Eqv (F z0) (ofR (R.ofQ 0)))
    {R0 θ : Q} (hR00 : Q.Le 0 R0) (hR0 : Q.Le (mq 2 * R0) (invSucc (4 * m + 3))) (hθ0 : Q.Le 0 θ)
    (hθ : R.Le (R.ofQ θ + R.ofQ (invSucc n)) (R.ofQ 1)) (hθ1 : Q.Le θ 1)
    {lam : R} (hl0 : R.Le (R.ofQ 0) lam)
    (hre : ∀ w, R.Le (norm (w + -z0)) (R.ofQ (mq 2 * R0)) → R.Le (F w).re lam)
    (hK : 2 * K < 2 ^ mB) {x : Cx} (hx : R.Le (norm (x + -z0)) (R.ofQ θ * R.ofQ R0)) :
    R.Le (norm (F x)) (R.ofQ (mq 4) * (lam + R.ofQ ((cR m BS (K + 1) + cR m BS (K + 1)) + (cR m BS (K + 1) + cR m BS (K + 1))))
      * R.ofQ (mq (n + 1)) + R.ofQ ((cR m BS (K + 1) + cR m BS (K + 1)) + (cR m BS (K + 1) + cR m BS (K + 1)))) := by
  have hd : ∀ z, R.Le (norm (z + -z0)) (R.ofQ (mq 2 * R0)) → R.Le (norm (z + -z0)) (R.ofQ (invSucc (4 * m + 3))) :=
    fun z hz => R.le_trans hz (R.ofQ_le hR0)
  have tr : ∀ z, R.Le (norm (z + -z0)) (R.ofQ (invSucc (4 * m + 3))) →
      R.Le (norm (F z + -esum (fun k => pow (z + -z0) k * tcoef hFuc hFB k) (K + 1)))
        (R.ofQ (cR m BS (K + 1) + cR m BS (K + 1))) :=
    fun z hz => taylor_rep hz hF hFe hF'e hBF hBF' hFuc hFB (K + 1)
  -- `‖c₀‖ ≤ e₂`
  have hz00 : R.Le (norm (z0 + -z0)) (R.ofQ (invSucc (4 * m + 3))) :=
    R.le_trans (R.le_of_eqv (norm_zero_eqv (sub_self_zero _))) (R.ofQ_le (invSucc_nonneg _))
  have hc0 : R.Le (norm (tcoef hFuc hFB 0)) (R.ofQ (cR m BS (K + 1) + cR m BS (K + 1))) := by
    have t0 := tr z0 hz00
    refine R.le_of_eqv_of_le (R.eqv_symm (R.eqv_trans (norm_respects (add_respects h0 (neg_respects
      (tsum_zero _ (sub_self_zero z0) K)))) (R.eqv_trans (norm_respects (bl_0add _)) (norm_neg _)))) t0
  -- the approximation by the dropped polynomial
  have approx : ∀ z, R.Le (norm (z + -z0)) (R.ofQ (invSucc (4 * m + 3))) →
      R.Le (norm (F z + -esum (fun k => bcA (tcoef hFuc hFB) (K + 1) k * pow (z + -z0) k) (K + 1)))
        (R.ofQ ((cR m BS (K + 1) + cR m BS (K + 1)) + (cR m BS (K + 1) + cR m BS (K + 1)))) := fun z hz => by
    refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (eqv_refl _) (neg_respects
      (bcA_esum _ (K + 1) _ (K + 1) (by omega) (Nat.le_refl _)))) (atc_alg _ _ _))) (R.le_trans (norm_add_le _ _)
        (R.le_trans (R.add_le_add (tr z hz) hc0) (R.le_of_eqv R.ofQ_add)))
  -- the samples
  have hf : ∀ j, j < 2 ^ mB → R.Le (bcG (bcA (tcoef hFuc hFB) (K + 1)) K mB (R.ofQ R0) j).re
      (lam + R.ofQ ((cR m BS (K + 1) + cR m BS (K + 1)) + (cR m BS (K + 1) + cR m BS (K + 1)))) := fun j _ => by
    have hu : R.Le (norm (ofR (R.ofQ R0) * pow (ωm mB) j)) (R.ofQ (mq 2 * R0)) :=
      R.le_of_eqv_of_le (norm_ofR_mulE _ _) (R.le_trans (R.mul_le_mul_left' (R.abs_nonneg _) (norm_ωpow mB j))
        (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.abs_of_nonneg (R.ofQ_le hR00)) (R.eqv_refl _)) (RE.eqv []
          (e1 := .mul (.const R0) (.const (mq 2))) (e2 := .const (mq 2 * R0)) fun v => by
            simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den]; first | iring | (push_cast; iring)))))
    have hzj : R.Le (norm (z0 + ofR (R.ofQ R0) * pow (ωm mB) j + -z0)) (R.ofQ (mq 2 * R0)) :=
      R.le_of_eqv_of_le (norm_respects (zh_alg _ _)) hu
    have ap := approx _ (hd _ hzj)
    have eP : Eqv (esum (fun k => bcA (tcoef hFuc hFB) (K + 1) k * pow (z0 + ofR (R.ofQ R0) * pow (ωm mB) j + -z0) k) (K + 1))
        (bcG (bcA (tcoef hFuc hFB) (K + 1)) K mB (R.ofQ R0) j) :=
      esum_respects' (fun k _ => mul_respects (eqv_refl _) (pow_respects (zh_alg _ _) k))
    exact sample_re eP (approx _ (hd _ hzj)) (hre _ hzj)
  have hC : R.Le (R.ofQ 0) (R.ofQ (mq 4) * (lam + R.ofQ ((cR m BS (K + 1) + cR m BS (K + 1)) + (cR m BS (K + 1) + cR m BS (K + 1))))) :=
    R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.add_nn hl0 (R.ofQ_le (Q.add_nonneg (Q.add_nonneg (cR_nonneg _ _ _)
      (cR_nonneg _ _ _)) (Q.add_nonneg (cR_nonneg _ _ _) (cR_nonneg _ _ _)))))
  have hP := R.le_trans (poly_bd (a := bcA (tcoef hFuc hFB) (K + 1)) (bcA_zero _ _) (R.ofQ_le hθ0) (R.ofQ_le hR00) hC hx
    (fun l h1 h2 => bc_coef (bcA_zero _ _) h1 h2 hK hf)) (R.mul_le_mul_left' hC (gs_bd (R.ofQ_le hθ0) hθ K))
  have hR0' : Q.Le R0 (mq 2 * R0) := by
    have h := hR00; unfold Q.Le at h; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at h
    unfold Q.Le mq ofInt; simp only [mul_num, mul_den]; push_cast
    have hP : (0 : Int) ≤ R0.num * R0.den := Int.mul_nonneg (by omega) (Int.natCast_nonneg _)
    iring_nf; iring_nf at hP; omega
  have hxd : R.Le (norm (x + -z0)) (R.ofQ (invSucc (4 * m + 3))) :=
    R.le_trans hx (R.le_trans (R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le hθ1) (R.ofQ_le hR00)) (R.le_of_eqv
      (RE.eqv [] (e1 := .mul (.const 1) (.const R0)) (e2 := .const R0) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
          show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)))) (R.ofQ_le (Q.le_trans hR0' hR0)))
  refine R.le_of_eqv_of_le (norm_respects (ap_alg (F x) (esum (fun k => bcA (tcoef hFuc hFB) (K + 1) k * pow (x + -z0) k) (K + 1))))
    (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (approx x hxd) hP) (R.le_of_eqv ?_)))
  generalize lam + R.ofQ ((cR m BS (K + 1) + cR m BS (K + 1)) + (cR m BS (K + 1) + cR m BS (K + 1))) = Λ
  exact RE.eqv [Λ] (e1 := .add (.const ((cR m BS (K + 1) + cR m BS (K + 1)) + (cR m BS (K + 1) + cR m BS (K + 1))))
      (.mul (.mul (.const (mq 4)) (.var 0)) (.const (mq (n + 1)))))
    (e2 := .add (.mul (.mul (.const (mq 4)) (.var 0)) (.const (mq (n + 1))))
      (.const ((cR m BS (K + 1) + cR m BS (K + 1)) + (cR m BS (K + 1) + cR m BS (K + 1))))) fun v => by qr2

end Cx

end TDLean.Constructive

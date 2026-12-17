/-
  TDLean.Constructive.CxZetaConj -- **`ζ(s̄) = conj ζ(s)`** for the Euler–Maclaurin `ζ_E`.

  The conjugate passes through sums, products, inverses, `exp`, `n^{−s}`, power series with real
  coefficients and the limits `dLim` (`Cx.cj_lim`: a limit of conjugates is the conjugate of the limit).
  So `conj ζ_E(s) = ζ_E(s̄)` (`Cx.zetaE_conj`) and `|ζ_E(s̄)| = |ζ_E(s)|` (`Cx.norm_zetaE_conj`),
  which reflects lower bounds on a line `Im s = T` to `Im s = −T`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxASize
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace Cx

theorem cj_add (z w : Cx) : Eqv (conj (z + w)) (conj z + conj w) :=
  ⟨R.eqv_refl _, RE.eqv [z.im, w.im] (e1 := .neg (.add (.var 0) (.var 1))) (e2 := .add (.neg (.var 0)) (.neg (.var 1)))
    fun v => by qringc⟩

theorem cj_neg (z : Cx) : Eqv (conj (-z)) (-conj z) := eqv_refl _

theorem cj_ofR (r : R) : Eqv (conj (ofR r)) (ofR r) :=
  ⟨R.eqv_refl _, RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun _ => by show Q.Eqv (-(0 : Q)) 0; decide⟩

theorem cj_sub (z w : Cx) : Eqv (conj (z + -w)) (conj z + -conj w) := cj_add _ _

theorem cj_norm (z : Cx) : R.Eqv (norm (conj z)) (norm z) := R.add_respects (R.eqv_refl _) (R.abs_neg_eqv _)

theorem cj_add1 (s : Cx) : Eqv (conj (s + ofR (R.ofQ 1))) (conj s + ofR (R.ofQ 1)) :=
  eqv_trans (cj_add _ _) (add_respects (eqv_refl _) (cj_ofR _))

theorem cj_sub1 (s : Cx) : Eqv (conj (s + -ofR (R.ofQ 1))) (conj s + -ofR (R.ofQ 1)) :=
  eqv_trans (cj_sub _ _) (add_respects (eqv_refl _) (neg_respects (cj_ofR _)))

theorem cj_mulR (z : Cx) (r : R) : Eqv (conj (z * ofR r)) (conj z * ofR r) :=
  eqv_trans (ru_conjmul _ _) (mul_respects (eqv_refl _) (cj_ofR _))

theorem cj_Rmul (r : R) (z : Cx) : Eqv (conj (ofR r * z)) (ofR r * conj z) :=
  eqv_trans (ru_conjmul _ _) (mul_respects (cj_ofR _) (eqv_refl _))

theorem cj_npow (s : Cx) (n : Nat) : Eqv (conj (npow s n)) (npow (conj s) n) := by
  show Eqv (conj (exp (-(s * ofR (R.lnat n))))) (exp (-(conj s * ofR (R.lnat n))))
  exact eqv_trans (eqv_symm (Cx.exp_conj (-(s * ofR (R.lnat n))))) (exp_respects (eqv_trans (cj_neg _) (neg_respects (cj_mulR _ _))))

theorem cj_inv (z : Cx) (a : Apart0 z) (a' : Apart0 (conj z)) : Eqv (conj (inv z a)) (inv (conj z) a') :=
  inv_unique (eqv_trans (eqv_symm (ru_conjmul _ _)) (eqv_trans (conj_respects (mul_inv z a)) ru_conj1)) (mul_inv _ a')

theorem cj_psumN (a : Nat → Cx) (ha : ∀ n, Eqv (conj (a n)) (a n)) (z : Cx) :
    ∀ N, Eqv (conj (psumN a z N)) (psumN a (conj z) N)
  | 0 => eqv_trans (ru_conjmul _ _) (mul_respects (ha 0) (conj_pow z 0))
  | N + 1 => eqv_trans (cj_add _ _) (add_respects (cj_psumN a ha z N)
      (eqv_trans (ru_conjmul _ _) (mul_respects (ha _) (conj_pow z _))))

theorem cj_dsum (f : Nat → Cx) : ∀ N, Eqv (conj (dsum f N)) (dsum (fun n => conj (f n)) N)
  | 0 => eqv_refl _
  | N + 1 => eqv_trans (cj_add _ _) (add_respects (cj_dsum f N) (eqv_refl _))

/-- **A limit of conjugates is the conjugate of the limit.** -/
theorem cj_lim {X Y : Cx} {S T : Nat → Cx} (μ1 μ2 : Nat → Nat)
    (hX : ∀ k N, μ1 k ≤ N → R.Le (norm (S N + -X)) (R.ofQ (invSucc k + invSucc k)))
    (hY : ∀ k N, μ2 k ≤ N → R.Le (norm (T N + -Y)) (R.ofQ (invSucc k + invSucc k)))
    (hST : ∀ N, Eqv (T N) (conj (S N))) : Eqv (conj X) Y := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 4) fun k => ?_)
  have h1 := hX k (μ1 k + μ2 k) (Nat.le_add_right _ _)
  have h2 := R.le_of_eqv_of_le (norm_respects (add_respects (eqv_symm (hST _)) (eqv_refl _))) (hY k (μ1 k + μ2 k) (Nat.le_add_left _ _))
  generalize S (μ1 k + μ2 k) = A at h1 h2
  have e : Eqv (conj X + -Y) (conj (-(A + -X)) + (conj A + -Y)) :=
    ⟨RE.eqv [X.re, Y.re, A.re] (e1 := .add (.var 0) (.neg (.var 1)))
        (e2 := .add (.neg (.add (.var 2) (.neg (.var 0)))) (.add (.var 2) (.neg (.var 1)))) fun v => by qringc,
      RE.eqv [X.im, Y.im, A.im] (e1 := .add (.neg (.var 0)) (.neg (.var 1)))
        (e2 := .add (.neg (.neg (.add (.var 2) (.neg (.var 0))))) (.add (.neg (.var 2)) (.neg (.var 1)))) fun v => by qringc⟩
  refine R.le_trans (R.le_of_eqv (norm_respects e)) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add
    (R.le_of_eqv_of_le (R.eqv_trans (cj_norm _) (norm_neg _)) h1) h2) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.const (invSucc k + invSucc k)) (.const (invSucc k + invSucc k)))
    (e2 := .add (.const 0) (.const (ofInt ((4 : Nat) : Int) * invSucc k))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt, invSucc,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring

theorem cj_psum (a : Nat → Cx) {B : Nat} (hA : ExpCoeffs a B) (ha : ∀ n, Eqv (conj (a n)) (a n)) (z : Cx) :
    Eqv (conj (psum a B hA z)) (psum a B hA (conj z)) :=
  cj_lim (psumμ B (cxM z)) (psumμ B (cxM (conj z))) (fun k N h => psum_spec hA z k N h)
    (fun k N h => psum_spec hA (conj z) k N h) (fun N => eqv_symm (cj_psumN a ha z N))

theorem cj_dLim {f g : Nat → Cx} (hfg : ∀ n, Eqv (conj (f n)) (g n)) {K j K' j' : Nat} (hf : DBound f K j)
    (hg : DBound g K' j') : Eqv (conj (dLim f hf)) (dLim g hg) :=
  cj_lim (dμ K j) (dμ K' j') (dLim_spec hf) (dLim_spec hg)
    (fun N => eqv_trans (eqv_symm (dsum_respects hfg N)) (eqv_symm (cj_dsum f N)))

/-! ### The pieces of `ζ_E` -/

theorem cj_phi (w : Cx) : Eqv (conj (phi w)) (phi (conj w)) := cj_psum phiCoef phi_exp (fun _ => cj_ofR _) w

theorem cj_wgap (s : Cx) (n : Nat) : Eqv (conj (wgap s n)) (wgap (conj s) n) :=
  eqv_trans (cj_Rmul _ _) (mul_respects (eqv_refl _) (cj_sub1 s))

theorem cj_bracket (s : Cx) (n : Nat) : Eqv (conj (bracket s n)) (bracket (conj s) n) :=
  eqv_trans (cj_add _ _) (add_respects (cj_ofR _) (neg_respects (eqv_trans (cj_Rmul _ _)
    (mul_respects (eqv_refl _) (eqv_trans (cj_phi _) (phi_respects (cj_wgap s n)))))))

theorem cj_cterm (s : Cx) (n : Nat) : Eqv (conj (cterm s n)) (cterm (conj s) n) :=
  eqv_trans (ru_conjmul _ _) (mul_respects (cj_npow s n) (cj_bracket s n))

theorem cj_npow1 (s : Cx) (n : Nat) : Eqv (conj (npow (s + ofR (R.ofQ 1)) n)) (npow (conj s + ofR (R.ofQ 1)) n) :=
  eqv_trans (cj_npow _ n) (npow_respects (cj_add1 s) n)

theorem cj_emterm (s : Cx) (n : Nat) : Eqv (conj (emterm s n)) (emterm (conj s) n) :=
  eqv_trans (cj_add _ _) (add_respects (eqv_trans (cj_add _ _) (add_respects (cj_cterm s n)
    (neg_respects (eqv_trans (cj_Rmul _ _) (mul_respects (eqv_refl _) (eqv_trans (cj_sub _ _)
      (add_respects (cj_npow s n) (neg_respects (cj_npow s (n + 1)))))))))) (neg_respects
    (eqv_trans (ru_conjmul _ _) (mul_respects (cj_mulR _ _) (eqv_trans (cj_sub _ _)
      (add_respects (cj_npow1 s n) (neg_respects (cj_npow1 s (n + 1)))))))))

theorem cj_zsum (s : Cx) : ∀ N, Eqv (conj (zsum s N)) (zsum (conj s) N)
  | 0 => cj_npow s 0
  | N + 1 => eqv_trans (cj_add _ _) (add_respects (cj_zsum s N) (cj_npow s (N + 1)))

/-- **`conj ζ_E(s) = ζ_E(s̄)`.** -/
theorem zetaE_conj (N0 : Nat) {K j K' j' : Nat} (s : Cx) (a : Apart0 (s + -ofR (R.ofQ 1)))
    (a' : Apart0 (conj s + -ofR (R.ofQ 1))) (hD : DBound (fun m => emterm s (N0 + 1 + m)) K j)
    (hD' : DBound (fun m => emterm (conj s) (N0 + 1 + m)) K' j') :
    Eqv (conj (zetaE N0 s a hD)) (zetaE N0 (conj s) a' hD') := by
  have hinv : Eqv (conj (inv (s + -ofR (R.ofQ 1)) a)) (inv (conj s + -ofR (R.ofQ 1)) a') :=
    eqv_trans (cj_inv _ a ⟨a'.1, R.le_of_le_of_eqv a'.2 (norm_respects (eqv_symm (cj_sub1 s)))⟩)
      (inv_resp (cj_sub1 s) _ _)
  refine eqv_trans (cj_add _ _) (add_respects (eqv_trans (cj_add _ _) (add_respects (eqv_trans (cj_add _ _)
    (add_respects (eqv_trans (cj_add _ _) (add_respects (cj_zsum s N0) (eqv_trans (ru_conjmul _ _)
      (mul_respects (eqv_trans (cj_npow _ _) (npow_respects (cj_sub1 s) _)) hinv))))
      (eqv_trans (cj_Rmul _ _) (mul_respects (eqv_refl _) (cj_npow s _)))))
    (eqv_trans (ru_conjmul _ _) (mul_respects (cj_mulR _ _) (cj_npow1 s _))))) (cj_dLim (fun m => cj_emterm s _) hD hD'))

/-- **`|ζ_E(s̄)| = |ζ_E(s)|`.** -/
theorem norm_zetaE_conj (N0 : Nat) {K j K' j' : Nat} (s : Cx) (a : Apart0 (s + -ofR (R.ofQ 1)))
    (a' : Apart0 (conj s + -ofR (R.ofQ 1))) (hD : DBound (fun m => emterm s (N0 + 1 + m)) K j)
    (hD' : DBound (fun m => emterm (conj s) (N0 + 1 + m)) K' j') :
    R.Eqv (norm (zetaE N0 (conj s) a' hD')) (norm (zetaE N0 s a hD)) :=
  R.eqv_trans (norm_respects (eqv_symm (zetaE_conj N0 s a a' hD hD'))) (cj_norm _)

end Cx

end TDLean.Constructive

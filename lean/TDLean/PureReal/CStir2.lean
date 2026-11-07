/-
  TDLean.PureReal.CStir2 -- **H82: Stirling's telescoping with logarithms: `log Γ` up to the remainders, with no axioms
  at all** (the parts of `TDLean.Constructive.CxStirR`, `CxStirTel`, `CxStirAsym`, `CxStirSer` and `CxStirling` the RH
  chain uses that need the complex logarithm but not the line integrals; the rest is H53).

  * `lz z = log z` on `Re z > 0` (`C.lz`), the one-step remainder `rS z = (z + ½)(log (z+1) − log z) − 1` with
    `|rS z| ≤ rCst |1/z|²` in the regime `|1/z| ≤ 1/8` (`C.rS_bound`, from `log1p_sharp` and the cubic remainder);
  * the telescoping `Σ log (w+k) = φ(N+1) − φ(0) − Σ r_k` (`C.tel_sum`), `1/(w(w+1)⋯(w+N)) = exp(−Σ log(w+k))`
    (`C.IP_exp`), the Gauss product in exponential form (`C.gauss_exp`);
  * the asymptotics of `φ(m+1)` (`C.phk_asym`), the convergent remainder series `ρ = Σ r_k` (`C.rhoS`, `C.rk_dbound`),
    its tails `τ` (`C.tau_small`) and the assembled exponent (`C.Hn_exp`, `C.stir_dd`).
  `log (m+1) = R.lnat m` (`R.log_qn`), since the tower's `R.lnat` is not defined through `R.log`.

  Guards: `TDLean/Audit/PureRealWave122.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CLog1p2
import TDLean.PureReal.CPoisson3

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

/-- `log (m + 1) = lnat m`. -/
theorem R.log_qn (m : Nat) (h : R.PosBound (R.ofQ (qn (m + 1)))) : R.Eqv (R.log (R.ofQ (qn (m + 1))) h) (R.lnat m) :=
  R.eqv_of_exp_eqv (R.eqv_trans (R.exp_log _ _) (R.eqv_symm (R.exp_lnat m)))

namespace C

abbrev lz {e : Nat} (z : C) (hz : R.Le (R.ofQ (invSucc e)) z.re) : C := C.log z (R.posBound_of_ge e hz)
abbrev rS {e : Nat} (z : C) (hz : R.Le (R.ofQ (invSucc e)) z.re) : C :=
  (z + ofR (R.ofQ qhalf)) * (lz (z + ofR (R.ofQ 1)) (re_succ1 hz) + -lz z hz) + -ofR (R.ofQ 1)
theorem rS_bound {e : Nat} {z : C} (hz : R.Le (R.ofQ (invSucc e)) z.re)
    (hu : R.Le (n1 (invA z (apart_of_re hz))) (R.ofQ (invSucc 1)))
    (hK : R.Le (R.ofQ (qn (l1pK)) * n1 (invA z (apart_of_re hz))) (R.ofQ (invSucc 3))) :
    R.Le (n1 (rS z hz)) ((R.ofQ (qn 3) * (lcK (eB 1) * (R.ofQ (qn (l1pK)) * R.ofQ (qn (l1pK)) *
      R.ofQ (qn (l1pK)))) + R.ofQ (qn 1)) * (n1 (invA z (apart_of_re hz)) * n1 (invA z (apart_of_re hz)))) := by
  have hD := log_shift5 (R.posBound_of_ge e hz) (R.posBound_of_ge e (re_succ1 hz)) (apart_of_re hz) hu hK
  have hv := log1p_sharp hu (l1p_h8 hK)
  have hv1 : R.Le (n1 (lgD 1 2 (ofR (R.ofQ 1) + invA z (apart_of_re hz)) (ld1p hu))) (R.ofQ (qn 1)) :=
    R.le_trans hv (R.le_trans hK (R.ofQ_le (by decide)))
  have hexp : Eqv (cexp (lgD 1 2 (ofR (R.ofQ 1) + invA z (apart_of_re hz)) (ld1p hu)))
      (ofR (R.ofQ 1) + invA z (apart_of_re hz)) :=
    C.exp_log (ofR (R.ofQ 1) + invA z (apart_of_re hz)) (R.posBound_of_ge 1 (ld1p hu).1)
  have hcub := log_cubic hexp hv1
  have hzu : Eqv (z * invA z (apart_of_re hz) + -ofR (R.ofQ 1)) (ofR (R.ofQ 0)) :=
    eqv_trans (add_respects (mul_invA z _) (eqv_refl _)) (sub_self_zero _)
  have hhc : Eqv (ofR (R.ofQ qhalf) + -ecoef 2) (ofR (R.ofQ 0)) :=
    ⟨RE.eqv [] (e1 := .add (.const qhalf) (.neg (.const (tm (qn 1) 2)))) (e2 := .const 0) fun _ => show Q.Eqv (qhalf + -tm (qn 1) 2) 0 by decide,
      RE.eqv [] (e1 := .add (.const 0) (.neg (.const 0))) (e2 := .const 0) fun _ => show Q.Eqv (0 + -0) 0 by decide⟩
  have hA := rsi_alg z (invA z (apart_of_re hz)) (lgD 1 2 (ofR (R.ofQ 1) + invA z (apart_of_re hz)) (ld1p hu))
    (ofR (R.ofQ qhalf)) (ecoef 2)
  generalize lgD 1 2 (ofR (R.ofQ 1) + invA z (apart_of_re hz)) (ld1p hu) = v at hD hv hv1 hcub hA
  have hun := norm_mul_norm_inv z (apart_of_re hz)
  generalize invA z (apart_of_re hz) = u at hu hK hv hcub hzu hA hun ⊢
  have h1 : R.Le (R.ofQ 0) (R.ofQ (qn 1)) := R.ofQ_le (Q.ofNat_nonneg 1)
  have hDn : R.Le (n1 (-(ofR (R.ofQ qhalf) * (ecoef 2 * ((ofR (R.ofQ 1) * u) * u)))))
      (R.ofQ (qn 1) * (R.ofQ (qn 1) * ((R.ofQ (qn 1) * n1 u) * n1 u))) :=
    R.le_of_eqv_of_le (n1_neg _) (R.le_trans (n1_mul_le _ _) (rmul_le2 norm_qhalf_le
      (R.le_trans (n1_mul_le _ _) (rmul_le2 norm_ecoef2 (R.le_trans (n1_mul_le _ _)
        (rmul_le2 (R.le_trans (n1_mul_le _ _) (R.mul_le_mul_right_r n1_one_le (n1_nonneg _)))
          (R.le_refl _) (R.mul_nonneg h1 (n1_nonneg _)) (n1_nonneg _))) h1 (n1_nonneg _)))
      h1 (n1_nonneg _)))
  have hAn : R.Le (n1 ((z + ofR (R.ofQ qhalf)) * (v + -u + ecoef 2 * ((ofR (R.ofQ 1) * u) * u))))
      ((n1 z + R.ofQ (qn 1)) * n1 (v + -u + ecoef 2 * pow u 2)) :=
    R.le_trans (n1_mul_le _ _) (R.mul_le_mul_right_r (R.le_trans (n1_add_le _ _)
      (R.add_le_add (R.le_refl _) norm_qhalf_le)) (n1_nonneg _))
  refine R.le_of_eqv_of_le (n1_respects (eqv_trans (add_respects (mul_respects (eqv_refl _) hD)
    (eqv_refl _)) (eqv_trans hA (eqv_trans (add_respects (add_respects (add_respects (eqv_refl _)
      (mul_respects hzu (eqv_refl _))) (mul_respects hhc (eqv_refl _))) (eqv_refl _)) (z2_alg _ _ _ _)))))
    (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add hAn hDn) ?_))
  have fin := rS_real (n := n1 z) (b := n1 u) (vv := n1 v)
    (ev := n1 (v + -u + ecoef 2 * pow u 2)) (K := R.ofQ (qn (l1pK))) (L := lcK (eB 1))
    (n1_nonneg z) (n1_nonneg u) (n1_nonneg v) (R.ofQ_le (Q.ofNat_nonneg _))
    (lcK_nonneg _) (R.le_trans hu (R.ofQ_le (by decide))) hun hv hcub
  exact fin
theorem log_resp {z z' : C} (hz : R.PosBound z.re) (hz' : R.PosBound z'.re) (h : Eqv z z') :
    Eqv (C.log z hz) (C.log z' hz') := log_respects h hz hz'
abbrev lzk {j : Nat} (w : C) (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (k : Nat) : C :=
  lz (wk w k) (re_shift hd k)
abbrev phk {j : Nat} (w : C) (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (k : Nat) : C :=
  phS (wk w k) (lzk w hd k)
abbrev rk {j : Nat} (w : C) (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (k : Nat) : C :=
  (wk w k + ofR (R.ofQ qhalf)) * (lzk w hd (k + 1) + -lzk w hd k) + -ofR (R.ofQ 1)
theorem rk_eqv {j : Nat} {w : C} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (k : Nat) :
    Eqv (rk w hd k) (rS (wk w k) (re_shift hd k)) :=
  add_respects (mul_respects (eqv_refl _) (add_respects (log_resp _ _ (wk_succ w k)) (eqv_refl _)))
    (eqv_refl _)
theorem tel_step {j : Nat} {w : C} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (k : Nat) :
    Eqv (lzk w hd k) (phk w hd (k + 1) + -phk w hd k + -rk w hd k) := by
  have e := wk_succ w k
  refine eqv_trans (ts_alg (wk w k) (lzk w hd k) (lzk w hd (k + 1))) ?_
  exact add_respects (add_respects (add_respects (mul_respects (add_respects (eqv_symm e) (eqv_refl _))
    (eqv_refl _)) (neg_respects (eqv_symm e))) (eqv_refl _)) (eqv_refl _)
theorem tel_sum {j : Nat} {w : C} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) :
    ∀ N, Eqv (dsum (lzk w hd) N) (phk w hd (N + 1) + -phk w hd 0 + -dsum (rk w hd) N)
  | 0 => tel_step hd 0
  | N + 1 => eqv_trans (add_respects (tel_sum hd N) (tel_step hd (N + 1))) (tsum_alg _ _ _ _ _)
theorem IP_exp {j : Nat} {w : C} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) :
    ∀ N, Eqv (IP w hd N) (cexp (-(dsum (lzk w hd) N)))
  | 0 => eqv_symm (eqv_trans (exp_neg_log _ _ (apart_of_re (re_shift hd 0)))
      (inv_resp (wk_zero w) _ _))
  | N + 1 => by
    have e1 := IP_exp hd N
    have e2 : Eqv (invA (w + ofR (R.ofQ (qn (N + 1)))) (apart_of_re (re_shift hd (N + 1))))
        (cexp (-lzk w hd (N + 1))) := eqv_symm (exp_neg_log _ _ _)
    show Eqv (IP w hd N * invA (w + ofR (R.ofQ (qn (N + 1)))) (apart_of_re (re_shift hd (N + 1))))
      (cexp (-(dsum (lzk w hd) N + lzk w hd (N + 1))))
    refine eqv_trans (mul_respects e1 e2) (eqv_trans (eqv_symm (cexp_add _ _)) (cexp_respects ?_))
    generalize dsum (lzk w hd) N = A
    generalize lzk w hd (N + 1) = B
    exact ⟨RE.eqv [A.re, B.re] (e1 := .add (.neg (.var 0)) (.neg (.var 1))) (e2 := .neg (.add (.var 0) (.var 1))) fun v => by
          show Q.Eqv (-(v 0) + -(v 1)) (-((v 0) + (v 1)))
          generalize v 0 = x0; generalize v 1 = x1; pring,
      RE.eqv [A.im, B.im] (e1 := .add (.neg (.var 0)) (.neg (.var 1))) (e2 := .neg (.add (.var 0) (.var 1))) fun v => by
          show Q.Eqv (-(v 0) + -(v 1)) (-((v 0) + (v 1)))
          generalize v 0 = x0; generalize v 1 = x1; pring⟩
theorem gauss_exp {j : Nat} {w : C} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (n : Nat) :
    Eqv (cexp (w * ofR (R.lnat n)) * Pc w hd (n + 1))
      (cexp (w * ofR (R.lnat n) + dsum (fun m => ofR (R.lnat m)) n + -dsum (lzk w hd) (n + 1))) :=
  eqv_trans (mul_respects (eqv_refl _) (mul_respects (fact_exp n) (IP_exp hd (n + 1))))
    (eqv_trans (mul_respects (eqv_refl _) (eqv_symm (cexp_add _ _))) (eqv_trans (eqv_symm (cexp_add _ _))
      (cexp_respects (eqv_symm (add_assoc' _ _ _)))))
abbrev An {j : Nat} (w : C) (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (n : Nat) : C :=
  w * ofR (R.lnat n) + -phk w hd (n + 1 + 1)
theorem A_diff {j j0 S S0 : Nat} {w w0 : C} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hd0 : R.Le (R.ofQ (invSucc (2 * j0 + 1))) w0.re) (hS : R.Le (n1 w) (R.ofQ (qn S)))
    (hS0 : R.Le (n1 w0) (R.ofQ (qn S0))) (n : Nat) {B B0 : R}
    (hB : R.Le (n1 (phk w hd (n + 1 + 1) + -((wk w (n + 1 + 1) + -ofR (R.ofQ qhalf)) *
      ofR (R.lnat (n + 1)) + -ofR (R.ofQ (qn (n + 1 + 1)))))) B)
    (hB0 : R.Le (n1 (phk w0 hd0 (n + 1 + 1) + -((wk w0 (n + 1 + 1) + -ofR (R.ofQ qhalf)) *
      ofR (R.lnat (n + 1)) + -ofR (R.ofQ (qn (n + 1 + 1)))))) B0) :
    R.Le (n1 (An w hd n + -An w0 hd0 n))
      ((R.ofQ (qn S) + R.ofQ (qn S0)) * R.ofQ (invSucc n) + B + B0) := by
  have hl : R.Le (n1 (ofR (R.lnat n) + -ofR (R.lnat (n + 1)))) (R.ofQ (invSucc n)) :=
    R.le_trans (norm_ofR_sub _ _) (R.le_of_eqv_of_le (R.abs_respects (RE.eqv [R.lnat n, R.lnat (n + 1)] (e1 := .add (.var 0) (.neg (.var 1))) (e2 := .neg (.add (.var 1) (.neg (.var 0)))) fun v => by
          show Q.Eqv ((v 0) + -(v 1)) (-((v 1) + -(v 0)))
          generalize v 0 = x0; generalize v 1 = x1; pring))
      (R.le_of_eqv_of_le (R.abs_neg_eqv _) (R.le_of_eqv_of_le (R.abs_of_nonneg'
        (R.sub_nonneg (R.lnat_le (Nat.le_succ n)))) (R.lnat_inc_le n))))
  have hww : R.Le (n1 (w + -w0)) (R.ofQ (qn S) + R.ofQ (qn S0)) :=
    R.le_trans (n1_add_le _ _) (R.add_le_add hS (R.le_of_eqv_of_le (n1_neg _) hS0))
  refine R.le_of_eqv_of_le (n1_respects (ad_alg w w0 (ofR (R.lnat n)) (ofR (R.lnat (n + 1)))
    (phk w hd (n + 1 + 1)) (phk w0 hd0 (n + 1 + 1)) (ofR (R.ofQ (qn (n + 1 + 1))))))
    (R.le_trans (n1_add_le _ _) (R.add_le_add (R.le_trans (n1_add_le _ _) (R.add_le_add
      (R.le_trans (n1_mul_le _ _) (rmul_le2 hww hl (R.le_trans (n1_nonneg _) hww) (n1_nonneg _)))
      (R.le_of_eqv_of_le (n1_neg _) hB))) hB0))
theorem lz_scale {j : Nat} {w : C} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (m : Nat)
    (hu : R.Le (n1 (ofR (R.ofQ (invSucc m)) * w)) (R.ofQ (invSucc 1))) :
    Eqv (lzk w hd (m + 1)) (ofR (R.lnat m) + lgD 1 2 (ofR (R.ofQ 1) + ofR (R.ofQ (invSucc m)) * w) (ld1p hu)) := by
  have e := sc_alg w m
  have hMv : R.Le (R.ofQ (invSucc (2 * j + 1)))
      (ofR (R.ofQ (qn (m + 1))) * (ofR (R.ofQ 1) + ofR (R.ofQ (invSucc m)) * w)).re :=
    R.le_of_le_of_eqv (re_shift hd (m + 1)) e.1
  exact eqv_trans (log_resp _ (R.posBound_of_ge _ hMv) e) (eqv_trans (log_scale (R.posBound_of_ge 0 (R.ofQ_le (Q.ofZ_le (Z.ofNat_le (Nat.le_add_left 1 m))))) _ _) (add_respects (ofR_respects' (R.log_qn m _)) (eqv_refl _)))
theorem phk_asym {j S : Nat} {w : C} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hS : R.Le (n1 w) (R.ofQ (qn S))) (m : Nat)
    (hm1 : R.Le (R.ofQ (invSucc m) * R.ofQ (qn S)) (R.ofQ (invSucc 1)))
    (hm2 : R.Le (R.ofQ (qn (lgK 1 2)) * (R.ofQ (invSucc m) * R.ofQ (qn S))) (R.ofQ (qn 1))) :
    R.Le (n1 (phk w hd (m + 1) + -((wk w (m + 1) + -ofR (R.ofQ qhalf)) * ofR (R.lnat m) +
        -ofR (R.ofQ (qn (m + 1))))))
      (((R.ofQ (qn S) + R.ofQ (qn 1)) * R.ofQ (qn S) + (R.ofQ (qn S) + R.ofQ (qn 2)) *
        (R.ofQ (qn S) * R.ofQ (qn S)) + (R.ofQ (qn S) + R.ofQ (qn 2)) * (lcK (eB 1) *
          ((R.ofQ (qn (lgK 1 2)) * R.ofQ (qn S)) * (R.ofQ (qn (lgK 1 2)) * R.ofQ (qn S)) *
            (R.ofQ (qn (lgK 1 2)) * R.ofQ (qn S))))) * R.ofQ (invSucc m)) := by
  have hi0 : R.Le (R.ofQ 0) (R.ofQ (invSucc m)) := R.ofQ_le (Q.invSucc_nonneg m)
  have hni : R.Eqv (n1 (ofR (R.ofQ (invSucc m)))) (R.ofQ (invSucc m)) :=
    R.eqv_trans (n1_ofR _) (R.abs_of_nonneg' hi0)
  have hbu : R.Le (n1 (ofR (R.ofQ (invSucc m)) * w)) (R.ofQ (invSucc m) * n1 w) :=
    R.le_trans (n1_mul_le _ _) (R.le_of_eqv (R.mul_respects hni (R.eqv_refl _)))
  have hbS := R.le_trans hbu (R.mul_le_mul_left hi0 hS)
  have hu : R.Le (n1 (ofR (R.ofQ (invSucc m)) * w)) (R.ofQ (invSucc 1)) := R.le_trans hbS hm1
  have hL := lz_scale hd m hu
  have hv := log1p_lip hu
  have hv1 : R.Le (n1 (lgD 1 2 (ofR (R.ofQ 1) + ofR (R.ofQ (invSucc m)) * w) (ld1p hu))) (R.ofQ (qn 1)) :=
    R.le_trans hv (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) hbS) hm2)
  have hexp : Eqv (cexp (lgD 1 2 (ofR (R.ofQ 1) + ofR (R.ofQ (invSucc m)) * w) (ld1p hu)))
      (ofR (R.ofQ 1) + ofR (R.ofQ (invSucc m)) * w) :=
    C.exp_log _ (R.posBound_of_ge 1 (ld1p hu).1)
  have hcub := log_cubic hexp hv1
  have hP := ph_alg w (ofR (R.ofQ (invSucc m)) * w) (lgD 1 2 (ofR (R.ofQ 1) + ofR (R.ofQ (invSucc m)) * w) (ld1p hu))
    (ecoef 2) (ofR (R.ofQ (qn (m + 1)))) (ofR (R.lnat m))
  have hZ := mu_alg w m
  have hM1 : R.Le (R.ofQ 1) (R.ofQ (qn (m + 1))) := R.ofQ_le (Q.ofZ_le (Z.ofNat_le (Nat.le_add_left 1 m)))
  have hMn : R.Eqv (n1 (ofR (R.ofQ (qn (m + 1))))) (R.ofQ (qn (m + 1))) :=
    R.eqv_trans (n1_ofR _) (R.abs_of_nonneg' (R.ofQ_le (Q.ofNat_nonneg _)))
  have hMi : R.Eqv (R.ofQ (qn (m + 1)) * R.ofQ (invSucc m)) (R.ofQ 1) :=
    RE.eqv [] (e1 := .mul (.const (qn (m + 1))) (.const (invSucc m))) (e2 := .const 1) fun _ => by
          show Q.Eqv ((qn (m + 1)) * (invSucc m)) (1)
          pring
  generalize lgD 1 2 (ofR (R.ofQ 1) + ofR (R.ofQ (invSucc m)) * w) (ld1p hu) = v at hL hv hv1 hcub hP
  generalize ofR (R.ofQ (invSucc m)) * w = u at hbu hbS hu hv hcub hP hZ
  have hW : R.Le (n1 ((w + ofR (R.ofQ (qn (m + 1)))) + -ofR (R.ofQ qhalf)))
      (n1 w + R.ofQ (qn (m + 1)) + R.ofQ (qn 1)) :=
    R.le_trans (n1_add_le _ _) (R.add_le_add (R.le_trans (n1_add_le _ _) (R.add_le_add (R.le_refl _)
      (R.le_of_eqv hMn))) (R.le_of_eqv_of_le (n1_neg _) norm_qhalf_le))
  have T1 : R.Le (n1 ((w + -ofR (R.ofQ qhalf)) * u)) ((n1 w + R.ofQ (qn 1)) * n1 u) :=
    R.le_trans (n1_mul_le _ _) (R.mul_le_mul_right_r (R.le_trans (n1_add_le _ _) (R.add_le_add
      (R.le_refl _) (R.le_of_eqv_of_le (n1_neg _) norm_qhalf_le))) (n1_nonneg _))
  have h1 : R.Le (R.ofQ 0) (R.ofQ (qn 1)) := R.ofQ_le (Q.ofNat_nonneg 1)
  have T3 : R.Le (n1 (-(ecoef 2 * (((w + ofR (R.ofQ (qn (m + 1)))) + -ofR (R.ofQ qhalf)) *
      ((ofR (R.ofQ 1) * u) * u)))))
      (R.ofQ (qn 1) * ((n1 w + R.ofQ (qn (m + 1)) + R.ofQ (qn 1)) * ((R.ofQ (qn 1) * n1 u) * n1 u))) :=
    R.le_of_eqv_of_le (n1_neg _) (R.le_trans (n1_mul_le _ _) (rmul_le2 norm_ecoef2
      (R.le_trans (n1_mul_le _ _) (rmul_le2 hW (R.le_trans (n1_mul_le _ _) (R.mul_le_mul_right_r
        (R.le_trans (n1_mul_le _ _) (R.mul_le_mul_right_r n1_one_le (n1_nonneg _))) (n1_nonneg _)))
        (R.le_trans (n1_nonneg _) hW) (n1_nonneg _))) h1 (n1_nonneg _)))
  have T4 : R.Le (n1 (((w + ofR (R.ofQ (qn (m + 1)))) + -ofR (R.ofQ qhalf)) * (v + -u + ecoef 2 * pow u 2)))
      ((n1 w + R.ofQ (qn (m + 1)) + R.ofQ (qn 1)) * n1 (v + -u + ecoef 2 * pow u 2)) :=
    R.le_trans (n1_mul_le _ _) (R.mul_le_mul_right_r hW (n1_nonneg _))
  have hfin := phB_real (s := n1 w) (b := n1 u) (nv := n1 v) (e := n1 (v + -u + ecoef 2 * pow u 2))
    (i := R.ofQ (invSucc m)) (M := R.ofQ (qn (m + 1))) (K := R.ofQ (qn (lgK 1 2))) (L := lcK (eB 1))
    (S := R.ofQ (qn S)) (n1_nonneg _) hS (n1_nonneg _) hbu (n1_nonneg _) hv hcub (n1_nonneg _) hi0
    (R.ofQ_le (Q.invSucc_le_one m)) hM1 hMi (R.ofQ_le (Q.ofNat_nonneg _)) (lcK_nonneg _)
  refine R.le_of_eqv_of_le (n1_respects (eqv_trans (add_respects (add_respects (mul_respects (eqv_refl _) hL)
    (eqv_refl _)) (eqv_refl _)) (eqv_trans (add_respects hP (eqv_refl _)) (eqv_trans (ga_xb _ _)
      (eqv_trans (add_respects (add_respects (add_respects (eqv_refl _) hZ) (eqv_refl _)) (eqv_refl _))
        (ga_z3 _ _ _)))))) (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans
          (n1_add_le _ _) (R.add_le_add T1 T3)) T4) hfin))
theorem rk_bound {j : Nat} {w : C} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hZ : R.Le (R.ofQ (qn Z0)) (n1 w)) (k : Nat) :
    R.Le (n1 (rk w hd k)) ((R.ofQ (qn 3) * (lcK (eB 1) * (R.ofQ (qn (l1pK)) * R.ofQ (qn (l1pK)) *
      R.ofQ (qn (l1pK)))) + R.ofQ (qn 1)) * (n1 (invA (wk w k) (apart_of_re (re_shift hd k))) *
        n1 (invA (wk w k) (apart_of_re (re_shift hd k))))) :=
  R.le_of_eqv_of_le (n1_respects (rk_eqv hd k)) (rS_bound (re_shift hd k) (inv_wk_regime hd hZ k).1
    (inv_wk_regime hd hZ k).2)
/-- `rk_dbound` for an arbitrary bound `B` of `rCst`, so that the kernel never meets `R.bound rCst` inside the
algebra (evaluating it runs out of memory). -/
theorem rk_dbound_B {j : Nat} {w : C} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hZ : R.Le (R.ofQ (qn Z0)) (n1 w)) (B : Nat) (hCb : R.Le rCst (R.ofQ (qn B))) (k : Nat) :
    R.Le (n1 (rk w hd k)) (R.ofQ (qn (B * ((4 * j + 4) * (4 * j + 4)))) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc 0)) k) := by
  have hb := rk_bound hd hZ k
  have hx := inv_wk_k hd k
  have hx0 := n1_nonneg (invA (wk w k) (apart_of_re (re_shift hd k)))
  have hC : R.Le (R.ofQ 0) rCst := R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun _ => by
          show Q.Eqv (0) (0 + 0)
          pring)) (R.add_le_add (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _))
      (R.mul_nonneg (lcK_nonneg _) (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (Q.ofNat_nonneg _))
        (R.ofQ_le (Q.ofNat_nonneg _))) (R.ofQ_le (Q.ofNat_nonneg _))))) (R.ofQ_le (Q.ofNat_nonneg 1)))
  generalize n1 (invA (wk w k) (apart_of_re (re_shift hd k))) = x at hb hx hx0
  refine R.le_trans hb (R.le_trans (rmul_le2 hCb (rmul_le2 hx hx (R.ofQ_le (Q.mul_nonneg (Q.ofNat_nonneg _)
    (Q.invSucc_nonneg _))) hx0) (R.ofQ_le (Q.ofNat_nonneg _)) (R.sq_nonneg x)) (R.le_of_eqv ?_))
  refine R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (inv_sq_rpow k))
  exact RE.eqv [] (e1 := .mul (.const (qn B)) (.mul (.const (qn (4 * j + 4) * invSucc k))
      (.const (qn (4 * j + 4) * invSucc k)))) (e2 := .mul (.const (qn (B * ((4 * j + 4) * (4 * j + 4))))) (.const (invSucc k * invSucc k))) fun _ => by
          show Q.Eqv (qn B * ((qn (4 * j + 4) * invSucc k) * (qn (4 * j + 4) * invSucc k))) (qn (B * ((4 * j + 4) * (4 * j + 4))) * (invSucc k * invSucc k))
          generalize invSucc k = i; pring

theorem rk_dbound {j : Nat} {w : C} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hZ : R.Le (R.ofQ (qn Z0)) (n1 w)) : DBound (rk w hd) (rhoK j) 0 := by
  intro k
  rw [rhoK_eq]
  exact rk_dbound_B hd hZ (R.bound rCst) (R.le_trans (R.le_abs_self' _) (R.abs_le_bound _)) k

def rhoS {j : Nat} (w : C) (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hZ : R.Le (R.ofQ (qn Z0)) (n1 w)) : C :=
  dLim (rk w hd) (rk_dbound hd hZ)
theorem rhoS_bd {j : Nat} {w : C} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hZ : R.Le (R.ofQ (qn Z0)) (n1 w)) : R.Le (n1 (rhoS w hd hZ)) (R.ofQ (qn (rhoK j * 2 + 2))) :=
  dLim_bd _
abbrev tau {j : Nat} (w : C) (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hZ : R.Le (R.ofQ (qn Z0)) (n1 w)) (n : Nat) : C :=
  dsum (rk w hd) (n + 1) + -rhoS w hd hZ
theorem tau_small {j : Nat} {w : C} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hZ : R.Le (R.ofQ (qn Z0)) (n1 w)) (k n : Nat) (hn : dμ (rhoK j) 0 k ≤ n + 1) :
    R.Le (n1 (tau w hd hZ n)) (R.ofQ (invSucc k + invSucc k)) :=
  dLim_spec (rk_dbound hd hZ) k (n + 1) hn
abbrev Sx {j : Nat} (w : C) (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hZ : R.Le (R.ofQ (qn Z0)) (n1 w)) : C :=
  phk w hd 0 + rhoS w hd hZ
theorem Hn_exp {j : Nat} {w : C} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hZ : R.Le (R.ofQ (qn Z0)) (n1 w)) (n : Nat) :
    Eqv (Gn w hd n * cexp (-Sx w hd hZ)) (cexp (lFn n + An w hd n + tau w hd hZ n)) := by
  refine eqv_trans (mul_respects (gauss_exp hd n) (eqv_refl _)) (eqv_trans (eqv_symm (cexp_add _ _))
    (cexp_respects ?_))
  exact eqv_trans (add_respects (add_respects (eqv_refl _) (neg_respects (tel_sum hd (n + 1))))
    (eqv_refl _)) (exa_alg _ _ _ _ _ _)
theorem stir_dd {j j0 S S0 : Nat} {w w0 : C} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hd0 : R.Le (R.ofQ (invSucc (2 * j0 + 1))) w0.re) (hS : R.Le (n1 w) (R.ofQ (qn S)))
    (hS0 : R.Le (n1 w0) (R.ofQ (qn S0))) (hZ : R.Le (R.ofQ (qn Z0)) (n1 w))
    (hZ0 : R.Le (R.ofQ (qn Z0)) (n1 w0)) {CB CB0 : R} (hCB : R.Le (R.ofQ 0) CB)
    (hCB0 : R.Le (R.ofQ 0) CB0) (M1 : Nat)
    (hB : ∀ n, M1 ≤ n → R.Le (n1 (phk w hd (n + 1 + 1) + -((wk w (n + 1 + 1) + -ofR (R.ofQ qhalf)) *
      ofR (R.lnat (n + 1)) + -ofR (R.ofQ (qn (n + 1 + 1)))))) (CB * R.ofQ (invSucc (n + 1))))
    (hB0 : ∀ n, M1 ≤ n → R.Le (n1 (phk w0 hd0 (n + 1 + 1) + -((wk w0 (n + 1 + 1) + -ofR (R.ofQ qhalf)) *
      ofR (R.lnat (n + 1)) + -ofR (R.ofQ (qn (n + 1 + 1)))))) (CB0 * R.ofQ (invSucc (n + 1))))
    (k N : Nat) (hN1 : dμ (rhoK j) 0 (k + 7) ≤ N + 1) (hN2 : dμ (rhoK j0) 0 (k + 7) ≤ N + 1)
    (hNM : M1 ≤ N) (hNB : 2 * R.bound ((R.ofQ (qn S) + R.ofQ (qn S0)) + CB + CB0) + 2 ≤ N) (hNk : k ≤ N) :
    R.Le (n1 (An w hd N + -An w0 hd0 N + (tau w hd hZ N + -tau w0 hd0 hZ0 N)))
      (((R.ofQ (qn S) + R.ofQ (qn S0)) + CB + CB0) * R.ofQ (invSucc N) + R.ofQ (qn 4) * R.ofQ (invSucc (k + 7))) := by
  have hi0 : R.Le (R.ofQ 0) (R.ofQ (invSucc N)) := R.ofQ_le (Q.invSucc_nonneg N)
  have hi' : R.Le (R.ofQ (invSucc (N + 1))) (R.ofQ (invSucc N)) := R.ofQ_le (Q.invSucc_anti (Nat.le_succ N))
  have hAd := A_diff hd hd0 hS hS0 N (hB N hNM) (hB0 N hNM)
  have ht := tau_small hd hZ (k + 7) N hN1
  have ht0 := tau_small hd0 hZ0 (k + 7) N hN2
  have hdA : R.Le (n1 (An w hd N + -An w0 hd0 N)) (((R.ofQ (qn S) + R.ofQ (qn S0)) + CB + CB0) * R.ofQ (invSucc N)) :=
    R.le_trans hAd (R.le_trans (R.add_le_add (R.add_le_add (R.le_refl _) (R.mul_le_mul_left hCB hi'))
      (R.mul_le_mul_left hCB0 hi')) (R.le_of_eqv (RE.eqv [R.ofQ (qn S) + R.ofQ (qn S0), CB, CB0, R.ofQ (invSucc N)] (e1 := .add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 3))) (.mul (.var 2) (.var 3))) (e2 := .mul (.add (.add (.var 0) (.var 1)) (.var 2)) (.var 3)) fun v => by
          show Q.Eqv ((v 0) * (v 3) + (v 1) * (v 3) + (v 2) * (v 3)) (((v 0) + (v 1) + (v 2)) * (v 3))
          generalize v 0 = x0; generalize v 1 = x1; generalize v 2 = x2; generalize v 3 = x3; pring)))
  have hdt : R.Le (n1 (An w hd N + -An w0 hd0 N + (tau w hd hZ N + -tau w0 hd0 hZ0 N)))
      (((R.ofQ (qn S) + R.ofQ (qn S0)) + CB + CB0) * R.ofQ (invSucc N) + R.ofQ (qn 4) * R.ofQ (invSucc (k + 7))) :=
    R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add hdA (R.le_trans (n1_add_le _ _)
      (R.add_le_add ht (R.le_of_eqv_of_le (n1_neg _) ht0)))) (R.add_le_add (R.le_refl _) (R.le_of_eqv
        (RE.eqv [] (e1 := .add (.add (.const (invSucc (k + 7))) (.const (invSucc (k + 7))))
          (.add (.const (invSucc (k + 7))) (.const (invSucc (k + 7))))) (e2 := .mul (.const (qn 4)) (.const (invSucc (k + 7)))) fun _ => by
          show Q.Eqv ((invSucc (k + 7)) + (invSucc (k + 7)) + ((invSucc (k + 7)) + (invSucc (k + 7)))) ((qn 4) * (invSucc (k + 7)))
          pring))))
  exact hdt


end C

end TDLean.PureReal

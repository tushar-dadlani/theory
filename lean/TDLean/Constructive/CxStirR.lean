/-
  TDLean.Constructive.CxStirR -- **the Stirling remainder** `r(z) = (z + ½)(log(z+1) − log z) − 1`
  is `O(1/|z|²)`.

  With `u = 1/z` and `v = log(1 + u) = log(z+1) − log z` (`Cx.log_shift5`),
  `v = u − u²/2 + E`, `‖E‖ ≤ C‖v‖³ ≤ CK³‖u‖³` (`Cx.log_cubic`, `Cx.log1p_sharp`, `K = 5`), and since `zu = 1`,
  `r = (z + ½)E − ¼u²`; with `‖z‖‖u‖ ≤ 2` (`Cx.norm_mul_norm_inv`) this is `≤ C'‖u‖²`
  (`Cx.rS_bound`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLog1pSharp

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem st_abs_sq (x : R) : R.Eqv (R.abs x * R.abs x) (x * x) :=
  R.eqv_trans (R.eqv_symm (R.abs_mul_eqv _ _)) (R.abs_of_nonneg (R.mul_self_nonneg _))

/-- **`‖z‖ ‖1/z‖ ≤ 2`** in the `ℓ¹` norm. -/
theorem norm_mul_norm_inv (z : Cx) (a : Apart0 z) : R.Le (norm z * norm (inv z a)) (R.ofQ (mq 2)) := by
  have hI0 := R.inv_nonneg (normSq z) (normSqPB a)
  have hI := R.mul_inv (normSq z) (normSqPB a)
  have hn : R.Eqv (norm (inv z a)) (R.abs z.re * R.inv (normSq z) (normSqPB a) +
      R.abs z.im * R.inv (normSq z) (normSqPB a)) :=
    R.add_respects (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.eqv_refl _) (R.abs_of_nonneg hI0)))
      (R.eqv_trans (R.abs_neg_eqv _) (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.eqv_refl _)
        (R.abs_of_nonneg hI0))))
  have ex := st_abs_sq z.re
  have ey := st_abs_sq z.im
  change R.Eqv ((z.re * z.re + z.im * z.im) * R.inv (normSq z) (normSqPB a)) (R.ofQ 1) at hI
  have hY := R.mul_nonneg (R.mul_self_nonneg (R.abs z.re + -R.abs z.im)) hI0
  change R.Le ((R.abs z.re + R.abs z.im) * norm (inv z a)) _
  generalize R.inv (normSq z) (normSqPB a) = I at hn hI hY hI0
  refine R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_refl _) hn)) (R.le_trans (R.le_trans
    (R.le_of_eqv (RE.eqv [R.abs z.re, R.abs z.im, I] (e1 := .mul (.add (.var 0) (.var 1))
      (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2))))
      (e2 := .add (.mul (.add (.var 0) (.var 1)) (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2))))
        (.const 0)) fun v => by qringc)) (R.add_le_add (R.le_refl _) hY)) (R.le_of_eqv ?_))
  refine R.eqv_trans (RE.eqv [R.abs z.re, R.abs z.im, I]
    (e1 := .add (.mul (.add (.var 0) (.var 1)) (.add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2))))
      (.mul (.mul (.add (.var 0) (.neg (.var 1))) (.add (.var 0) (.neg (.var 1)))) (.var 2)))
    (e2 := .mul (.const (mq 2)) (.mul (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.var 2)))
    fun v => by qrh2) ?_
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.mul_respects (R.add_respects ex ey)
    (R.eqv_refl _)) hI)) (RE.eqv [] (e1 := .mul (.const (mq 2)) (.const 1)) (e2 := .const (mq 2))
      fun v => by qrh2)

/-- `log z` on `Re z ≥ 1/(e+1)`. -/
abbrev lz {e : Nat} (z : Cx) (hz : R.Le (R.ofQ (invSucc e)) z.re) : Cx := Cx.log z (R.posBound_of_ge e hz)

theorem re_succ1 {e : Nat} {z : Cx} (hz : R.Le (R.ofQ (invSucc e)) z.re) :
    R.Le (R.ofQ (invSucc e)) (z + ofR (R.ofQ 1)).re :=
  R.le_trans hz (R.le_trans (R.le_of_eqv (RE.eqv [z.re] (e1 := .var 0) (e2 := .add (.var 0) (.const 0))
    fun v => by qringc)) (R.add_le_add (R.le_refl _) (R.ofQ_le (by unfold Q.Le; decide))))

/-- **The Stirling remainder** `r(z) = (z + ½)(log(z+1) − log z) − 1`. -/
abbrev rS {e : Nat} (z : Cx) (hz : R.Le (R.ofQ (invSucc e)) z.re) : Cx :=
  (z + ofR (R.ofQ qhalf)) * (lz (z + ofR (R.ofQ 1)) (re_succ1 hz) + -lz z hz) + -ofR (R.ofQ 1)

theorem rsi_alg (z u v h c : Cx) :
    Eqv ((z + h) * v + -ofR (R.ofQ 1))
      ((z + h) * (v + -u + c * ((ofR (R.ofQ 1) * u) * u)) + (z * u + -ofR (R.ofQ 1)) *
        (ofR (R.ofQ 1) + -(c * u)) + (h + -c) * u + -(h * (c * ((ofR (R.ofQ 1) * u) * u)))) :=
  ⟨RE.eqv [z.re, z.im, u.re, u.im, v.re, v.im, h.re, h.im, c.re, c.im]
      (e1 := (.add (.add (.mul (.add (.var 0) (.var 6)) (.var 4)) (.neg (.mul (.add (.var 1) (.var 7)) (.var 5)))) (.neg (.const 1))))
      (e2 := (.add (.add (.add (.add (.mul (.add (.var 0) (.var 6)) (.add (.add (.var 4) (.neg (.var 2))) (.add (.mul (.var 8) (.add (.mul (.add (.mul (.const 1) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.var 2)) (.neg (.mul (.add (.mul (.const 1) (.var 3)) (.mul (.const 0) (.var 2))) (.var 3))))) (.neg (.mul (.var 9) (.add (.mul (.add (.mul (.const 1) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.var 3)) (.mul (.add (.mul (.const 1) (.var 3)) (.mul (.const 0) (.var 2))) (.var 2)))))))) (.neg (.mul (.add (.var 1) (.var 7)) (.add (.add (.var 5) (.neg (.var 3))) (.add (.mul (.var 8) (.add (.mul (.add (.mul (.const 1) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.var 3)) (.mul (.add (.mul (.const 1) (.var 3)) (.mul (.const 0) (.var 2))) (.var 2)))) (.mul (.var 9) (.add (.mul (.add (.mul (.const 1) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.var 2)) (.neg (.mul (.add (.mul (.const 1) (.var 3)) (.mul (.const 0) (.var 2))) (.var 3)))))))))) (.add (.mul (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.neg (.const 1))) (.add (.const 1) (.neg (.add (.mul (.var 8) (.var 2)) (.neg (.mul (.var 9) (.var 3))))))) (.neg (.mul (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.neg (.const 0))) (.add (.const 0) (.neg (.add (.mul (.var 8) (.var 3)) (.mul (.var 9) (.var 2))))))))) (.add (.mul (.add (.var 6) (.neg (.var 8))) (.var 2)) (.neg (.mul (.add (.var 7) (.neg (.var 9))) (.var 3))))) (.neg (.add (.mul (.var 6) (.add (.mul (.var 8) (.add (.mul (.add (.mul (.const 1) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.var 2)) (.neg (.mul (.add (.mul (.const 1) (.var 3)) (.mul (.const 0) (.var 2))) (.var 3))))) (.neg (.mul (.var 9) (.add (.mul (.add (.mul (.const 1) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.var 3)) (.mul (.add (.mul (.const 1) (.var 3)) (.mul (.const 0) (.var 2))) (.var 2))))))) (.neg (.mul (.var 7) (.add (.mul (.var 8) (.add (.mul (.add (.mul (.const 1) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.var 3)) (.mul (.add (.mul (.const 1) (.var 3)) (.mul (.const 0) (.var 2))) (.var 2)))) (.mul (.var 9) (.add (.mul (.add (.mul (.const 1) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.var 2)) (.neg (.mul (.add (.mul (.const 1) (.var 3)) (.mul (.const 0) (.var 2))) (.var 3)))))))))))) fun v => by qringc,
    RE.eqv [z.re, z.im, u.re, u.im, v.re, v.im, h.re, h.im, c.re, c.im]
      (e1 := (.add (.add (.mul (.add (.var 0) (.var 6)) (.var 5)) (.mul (.add (.var 1) (.var 7)) (.var 4))) (.neg (.const 0))))
      (e2 := (.add (.add (.add (.add (.mul (.add (.var 0) (.var 6)) (.add (.add (.var 5) (.neg (.var 3))) (.add (.mul (.var 8) (.add (.mul (.add (.mul (.const 1) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.var 3)) (.mul (.add (.mul (.const 1) (.var 3)) (.mul (.const 0) (.var 2))) (.var 2)))) (.mul (.var 9) (.add (.mul (.add (.mul (.const 1) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.var 2)) (.neg (.mul (.add (.mul (.const 1) (.var 3)) (.mul (.const 0) (.var 2))) (.var 3)))))))) (.mul (.add (.var 1) (.var 7)) (.add (.add (.var 4) (.neg (.var 2))) (.add (.mul (.var 8) (.add (.mul (.add (.mul (.const 1) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.var 2)) (.neg (.mul (.add (.mul (.const 1) (.var 3)) (.mul (.const 0) (.var 2))) (.var 3))))) (.neg (.mul (.var 9) (.add (.mul (.add (.mul (.const 1) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.var 3)) (.mul (.add (.mul (.const 1) (.var 3)) (.mul (.const 0) (.var 2))) (.var 2))))))))) (.add (.mul (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.neg (.const 1))) (.add (.const 0) (.neg (.add (.mul (.var 8) (.var 3)) (.mul (.var 9) (.var 2)))))) (.mul (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.neg (.const 0))) (.add (.const 1) (.neg (.add (.mul (.var 8) (.var 2)) (.neg (.mul (.var 9) (.var 3))))))))) (.add (.mul (.add (.var 6) (.neg (.var 8))) (.var 3)) (.mul (.add (.var 7) (.neg (.var 9))) (.var 2)))) (.neg (.add (.mul (.var 6) (.add (.mul (.var 8) (.add (.mul (.add (.mul (.const 1) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.var 3)) (.mul (.add (.mul (.const 1) (.var 3)) (.mul (.const 0) (.var 2))) (.var 2)))) (.mul (.var 9) (.add (.mul (.add (.mul (.const 1) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.var 2)) (.neg (.mul (.add (.mul (.const 1) (.var 3)) (.mul (.const 0) (.var 2))) (.var 3))))))) (.mul (.var 7) (.add (.mul (.var 8) (.add (.mul (.add (.mul (.const 1) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.var 2)) (.neg (.mul (.add (.mul (.const 1) (.var 3)) (.mul (.const 0) (.var 2))) (.var 3))))) (.neg (.mul (.var 9) (.add (.mul (.add (.mul (.const 1) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.var 3)) (.mul (.add (.mul (.const 1) (.var 3)) (.mul (.const 0) (.var 2))) (.var 2))))))))))) fun v => by qringc⟩

theorem z2_alg (A B C D : Cx) :
    Eqv (A + ofR (R.ofQ 0) * B + ofR (R.ofQ 0) * C + D) (A + D) :=
  ⟨RE.eqv [A.re, A.im, B.re, B.im, C.re, C.im, D.re, D.im]
      (e1 := (.add (.add (.add (.var 0) (.add (.mul (.const 0) (.var 2)) (.neg (.mul (.const 0) (.var 3))))) (.add (.mul (.const 0) (.var 4)) (.neg (.mul (.const 0) (.var 5))))) (.var 6)))
      (e2 := (.add (.var 0) (.var 6))) fun v => by qringc,
    RE.eqv [A.re, A.im, B.re, B.im, C.re, C.im, D.re, D.im]
      (e1 := (.add (.add (.add (.var 1) (.add (.mul (.const 0) (.var 3)) (.mul (.const 0) (.var 2)))) (.add (.mul (.const 0) (.var 5)) (.mul (.const 0) (.var 4)))) (.var 7)))
      (e2 := (.add (.var 1) (.var 7))) fun v => by qringc⟩

theorem lcK_nonneg (E : Nat) : R.Le (R.ofQ 0) (lcK E) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.add (.const 0) (.const 0)) (.const 0))
    fun v => by qr2)) (R.add_le_add (R.add_le_add (R.ofQ_le (ofInt_nonneg _)) (R.mul_nonneg
      (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (ofInt_nonneg _)))) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _))
        (R.ofQ_le (ofInt_nonneg _))))

theorem rS_real {n b vv ev K L : R} (hn : R.Le (R.ofQ 0) n) (hb : R.Le (R.ofQ 0) b)
    (hvv : R.Le (R.ofQ 0) vv) (hK0 : R.Le (R.ofQ 0) K) (hL0 : R.Le (R.ofQ 0) L)
    (hb1 : R.Le b (R.ofQ (mq 1))) (hnb : R.Le (n * b) (R.ofQ (mq 2)))
    (hv : R.Le vv (K * b)) (he : R.Le ev (L * (vv * vv * vv))) :
    R.Le ((n + R.ofQ (mq 1)) * ev + R.ofQ (mq 1) * (R.ofQ (mq 1) * ((R.ofQ (mq 1) * b) * b)))
      ((R.ofQ (mq 3) * (L * (K * K * K)) + R.ofQ (mq 1)) * (b * b)) := by
  have h3 : R.Le (vv * vv * vv) ((K * b) * (K * b) * (K * b)) :=
    R.le_trans (R.mul_le_mul_nonneg (R.le_trans (R.mul_le_mul_nonneg hv hvv) (R.mul_le_mul_left'
      (R.mul_nonneg hK0 hb) hv)) hvv) (R.mul_le_mul_left' (R.mul_nonneg (R.mul_nonneg hK0 hb)
        (R.mul_nonneg hK0 hb)) hv)
  have hKL := R.mul_nonneg hL0 (R.mul_nonneg (R.mul_nonneg hK0 hK0) hK0)
  have hn1 : R.Le (R.ofQ 0) (n + R.ofQ (mq 1)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0))
      fun v => by qr2)) (R.add_le_add hn (R.ofQ_le (ofInt_nonneg 1)))
  have t1 : R.Le ((n + R.ofQ (mq 1)) * ev) ((n + R.ofQ (mq 1)) * (L * ((K * b) * (K * b) * (K * b)))) :=
    R.mul_le_mul_left' hn1 (R.le_trans he (R.mul_le_mul_left' hL0 h3))
  refine R.le_trans (R.add_le_add t1 (R.le_refl _)) ?_
  have t2 : R.Le ((n * b) * (L * (K * K * K) * (b * b))) (R.ofQ (mq 2) * (L * (K * K * K) * (b * b))) :=
    R.mul_le_mul_nonneg hnb (R.mul_nonneg hKL (R.mul_self_nonneg b))
  have t3 : R.Le (b * (L * (K * K * K) * (b * b))) (R.ofQ (mq 1) * (L * (K * K * K) * (b * b))) :=
    R.mul_le_mul_nonneg hb1 (R.mul_nonneg hKL (R.mul_self_nonneg b))
  refine R.le_trans (R.le_of_eqv (RE.eqv [n, b, L, K]
    (e1 := .add (.mul (.add (.var 0) (.const (mq 1))) (.mul (.var 2) (.mul (.mul (.mul (.var 3) (.var 1))
      (.mul (.var 3) (.var 1))) (.mul (.var 3) (.var 1)))))
      (.mul (.const (mq 1)) (.mul (.const (mq 1)) (.mul (.mul (.const (mq 1)) (.var 1)) (.var 1)))))
    (e2 := .add (.add (.mul (.mul (.var 0) (.var 1)) (.mul (.mul (.var 2) (.mul (.mul (.var 3) (.var 3)) (.var 3)))
      (.mul (.var 1) (.var 1)))) (.mul (.var 1) (.mul (.mul (.var 2) (.mul (.mul (.var 3) (.var 3)) (.var 3)))
      (.mul (.var 1) (.var 1))))) (.mul (.var 1) (.var 1))) fun v => by qrh2))
    (R.le_trans (R.add_le_add (R.add_le_add t2 t3) (R.le_refl _)) (R.le_of_eqv ?_))
  exact RE.eqv [b, L, K]
    (e1 := .add (.add (.mul (.const (mq 2)) (.mul (.mul (.var 1) (.mul (.mul (.var 2) (.var 2)) (.var 2)))
      (.mul (.var 0) (.var 0)))) (.mul (.const (mq 1)) (.mul (.mul (.var 1) (.mul (.mul (.var 2) (.var 2)) (.var 2)))
      (.mul (.var 0) (.var 0))))) (.mul (.var 0) (.var 0)))
    (e2 := .mul (.add (.mul (.const (mq 3)) (.mul (.var 1) (.mul (.mul (.var 2) (.var 2)) (.var 2))))
      (.const (mq 1))) (.mul (.var 0) (.var 0))) fun v => by qrh2

theorem norm_qhalf_le : R.Le (norm (ofR (R.ofQ qhalf))) (R.ofQ (mq 1)) :=
  R.le_of_eqv_of_le (norm_ofR _) (R.le_of_eqv_of_le (R.abs_of_nonneg (R.ofQ_le (by unfold Q.Le qhalf; decide)))
    (R.ofQ_le (by unfold Q.Le qhalf mq ofInt; decide)))

/-- **`‖r(z)‖ ≤ C ‖1/z‖²`** for small `1/z`. -/
theorem rS_bound {e : Nat} {z : Cx} (hz : R.Le (R.ofQ (invSucc e)) z.re)
    (hu : R.Le (norm (inv z (apart_of_re hz))) (R.ofQ (invSucc 1)))
    (hK : R.Le (R.ofQ (mq (l1pK)) * norm (inv z (apart_of_re hz))) (R.ofQ (invSucc 3))) :
    R.Le (norm (rS z hz)) ((R.ofQ (mq 3) * (lcK (eB 1) * (R.ofQ (mq (l1pK)) * R.ofQ (mq (l1pK)) *
      R.ofQ (mq (l1pK)))) + R.ofQ (mq 1)) * (norm (inv z (apart_of_re hz)) * norm (inv z (apart_of_re hz)))) := by
  have hD := log_shift5 (R.posBound_of_ge e hz) (R.posBound_of_ge e (re_succ1 hz)) (apart_of_re hz) hu hK
  have hv := log1p_sharp hu (l1p_h8 hK)
  have hv1 : R.Le (norm (lgD 1 2 (ofR (R.ofQ 1) + inv z (apart_of_re hz)) (ld1p hu))) (R.ofQ (mq 1)) :=
    R.le_trans hv (R.le_trans hK (R.ofQ_le (by unfold Q.Le invSucc mq ofInt; decide)))
  have hexp : Eqv (exp (lgD 1 2 (ofR (R.ofQ 1) + inv z (apart_of_re hz)) (ld1p hu)))
      (ofR (R.ofQ 1) + inv z (apart_of_re hz)) :=
    Cx.exp_log (ofR (R.ofQ 1) + inv z (apart_of_re hz)) (R.posBound_of_ge 1 (ld1p hu).1)
  have hcub := log_cubic hexp hv1
  have hzu : Eqv (z * inv z (apart_of_re hz) + -ofR (R.ofQ 1)) (ofR (R.ofQ 0)) :=
    eqv_trans (add_respects (mul_inv z _) (eqv_refl _)) (sub_self_zero _)
  have hhc : Eqv (ofR (R.ofQ qhalf) + -ecoef 2) (ofR (R.ofQ 0)) :=
    ⟨RE.eqv [] (e1 := .add (.const qhalf) (.neg (.const (tm (mq 1) 2)))) (e2 := .const 0) fun v => by
        simp only [RE.ev]; unfold Q.Eqv qhalf tm mq ofInt invSucc; decide,
      RE.eqv [] (e1 := .add (.const 0) (.neg (.const 0))) (e2 := .const 0) fun v => by qr2⟩
  have hA := rsi_alg z (inv z (apart_of_re hz)) (lgD 1 2 (ofR (R.ofQ 1) + inv z (apart_of_re hz)) (ld1p hu))
    (ofR (R.ofQ qhalf)) (ecoef 2)
  generalize lgD 1 2 (ofR (R.ofQ 1) + inv z (apart_of_re hz)) (ld1p hu) = v at hD hv hv1 hcub hA
  have hun := norm_mul_norm_inv z (apart_of_re hz)
  generalize inv z (apart_of_re hz) = u at hu hK hv hcub hzu hA hun ⊢
  have h1 : R.Le (R.ofQ 0) (R.ofQ (mq 1)) := R.ofQ_le (ofInt_nonneg 1)
  have hDn : R.Le (norm (-(ofR (R.ofQ qhalf) * (ecoef 2 * ((ofR (R.ofQ 1) * u) * u)))))
      (R.ofQ (mq 1) * (R.ofQ (mq 1) * ((R.ofQ (mq 1) * norm u) * norm u))) :=
    R.le_of_eqv_of_le (norm_neg _) (R.le_trans (norm_mul_le _ _) (rmul_le2 norm_qhalf_le
      (R.le_trans (norm_mul_le _ _) (rmul_le2 norm_ecoef2 (R.le_trans (norm_mul_le _ _)
        (rmul_le2 (R.le_trans (norm_mul_le _ _) (R.mul_le_mul_nonneg norm_one_le (norm_nonneg _)))
          (R.le_refl _) (R.mul_nonneg h1 (norm_nonneg _)) (norm_nonneg _))) h1 (norm_nonneg _)))
      h1 (norm_nonneg _)))
  have hAn : R.Le (norm ((z + ofR (R.ofQ qhalf)) * (v + -u + ecoef 2 * ((ofR (R.ofQ 1) * u) * u))))
      ((norm z + R.ofQ (mq 1)) * norm (v + -u + ecoef 2 * pow u 2)) :=
    R.le_trans (norm_mul_le _ _) (R.mul_le_mul_nonneg (R.le_trans (norm_add_le _ _)
      (R.add_le_add (R.le_refl _) norm_qhalf_le)) (norm_nonneg _))
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (mul_respects (eqv_refl _) hD)
    (eqv_refl _)) (eqv_trans hA (eqv_trans (add_respects (add_respects (add_respects (eqv_refl _)
      (mul_respects hzu (eqv_refl _))) (mul_respects hhc (eqv_refl _))) (eqv_refl _)) (z2_alg _ _ _ _)))))
    (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hAn hDn) ?_))
  have fin := rS_real (n := norm z) (b := norm u) (vv := norm v)
    (ev := norm (v + -u + ecoef 2 * pow u 2)) (K := R.ofQ (mq (l1pK))) (L := lcK (eB 1))
    (norm_nonneg z) (norm_nonneg u) (norm_nonneg v) (R.ofQ_le (ofInt_nonneg _))
    (lcK_nonneg _) (R.le_trans hu (R.ofQ_le (by unfold Q.Le invSucc mq ofInt; decide))) hun hv hcub
  exact fin

end Cx

end TDLean.Constructive

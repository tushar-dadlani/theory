/-
  TDLean.Constructive.CxStirAsym -- **the `w`-dependence of `w log N − φ(w + N + 1)` dies out**.

  With `M = m + 1` and `u = w/M`: `w + M = M(1 + u)`, so `log(w + M) = log M + log(1 + u)`
  (`Cx.lz_scale`), and `log(1 + u) = u − u²/2 + O(u³)` gives
  `φ(w + M) = (w + M − ½) log M − M + O(1/M)` uniformly for `‖w‖ ≤ S` (`Cx.phk_asym`). Hence
  `A_n(w) = w log(n+1) − φ(w + n + 2)` satisfies `A_n(w) − A_n(w₀) = O(1/n)` (`Cx.A_diff`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxStirTel

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-- **`log(n+2) − log(n+1) ≤ 1/(n+1)`.** -/
theorem R.lnat_inc_le (n : Nat) : R.Le (R.lnat (n + 1) + -R.lnat n) (R.ofQ (invSucc n)) := by
  refine R.le_of_exp_le (R.le_trans (R.le_of_eqv (R.eqv_trans (R.exp_add _ _) (R.mul_respects
    (R.exp_lnat (n + 1)) (R.exp_neg_lnat n)))) (R.le_trans (R.le_of_eqv ?_)
      (R.one_add_le_exp (R.ofQ_le (invSucc_nonneg n)))))
  exact RE.eqv [] (e1 := .mul (.const (mq (n + 1 + 1))) (.const (invSucc n)))
    (e2 := .add (.const 1) (.const (invSucc n))) fun v => by qrh2

namespace Cx

theorem sc_alg (w : Cx) (m : Nat) :
    Eqv (w + ofR (R.ofQ (mq (m + 1)))) (ofR (R.ofQ (mq (m + 1))) * (ofR (R.ofQ 1) + ofR (R.ofQ (invSucc m)) * w)) :=
  ⟨RE.eqv [w.re, w.im]
      (e1 := (.add (.var 0) (.const (mq (m + 1)))))
      (e2 := (.add (.mul (.const (mq (m + 1))) (.add (.const 1) (.add (.mul (.const (invSucc m)) (.var 0)) (.neg (.mul (.const 0) (.var 1)))))) (.neg (.mul (.const 0) (.add (.const 0) (.add (.mul (.const (invSucc m)) (.var 1)) (.mul (.const 0) (.var 0)))))))) fun v => by qrh2,
    RE.eqv [w.re, w.im]
      (e1 := (.add (.var 1) (.const 0)))
      (e2 := (.add (.mul (.const (mq (m + 1))) (.add (.const 0) (.add (.mul (.const (invSucc m)) (.var 1)) (.mul (.const 0) (.var 0))))) (.mul (.const 0) (.add (.const 1) (.add (.mul (.const (invSucc m)) (.var 0)) (.neg (.mul (.const 0) (.var 1)))))))) fun v => by qrh2⟩

theorem mu_alg (w : Cx) (m : Nat) :
    Eqv (ofR (R.ofQ (mq (m + 1))) * (ofR (R.ofQ (invSucc m)) * w) + -w) (ofR (R.ofQ 0)) :=
  ⟨RE.eqv [w.re, w.im]
      (e1 := (.add (.add (.mul (.const (mq (m + 1))) (.add (.mul (.const (invSucc m)) (.var 0)) (.neg (.mul (.const 0) (.var 1))))) (.neg (.mul (.const 0) (.add (.mul (.const (invSucc m)) (.var 1)) (.mul (.const 0) (.var 0)))))) (.neg (.var 0))))
      (e2 := (.const 0)) fun v => by qrh2,
    RE.eqv [w.re, w.im]
      (e1 := (.add (.add (.mul (.const (mq (m + 1))) (.add (.mul (.const (invSucc m)) (.var 1)) (.mul (.const 0) (.var 0)))) (.mul (.const 0) (.add (.mul (.const (invSucc m)) (.var 0)) (.neg (.mul (.const 0) (.var 1)))))) (.neg (.var 1))))
      (e2 := (.const 0)) fun v => by qrh2⟩

/-- **`log(w + M) = log M + log(1 + w/M)`.** -/
theorem lz_scale {j : Nat} {w : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (m : Nat)
    (hu : R.Le (norm (ofR (R.ofQ (invSucc m)) * w)) (R.ofQ (invSucc 1))) :
    Eqv (lzk w hd (m + 1)) (ofR (R.lnat m) + lgD 1 2 (ofR (R.ofQ 1) + ofR (R.ofQ (invSucc m)) * w) (ld1p hu)) := by
  have e := sc_alg w m
  have hMv : R.Le (R.ofQ (invSucc (2 * j + 1)))
      (ofR (R.ofQ (mq (m + 1))) * (ofR (R.ofQ 1) + ofR (R.ofQ (invSucc m)) * w)).re :=
    R.le_of_le_of_eqv (re_shift hd (m + 1)) e.1
  exact eqv_trans (log_resp _ (R.posBound_of_ge _ hMv) e) (log_scale (R.natPB m) _ _)

theorem phB_real {s b nv e i M K L S : R} (hs0 : R.Le (R.ofQ 0) s) (hsS : R.Le s S)
    (hb0 : R.Le (R.ofQ 0) b) (hbi : R.Le b (i * s)) (hnv0 : R.Le (R.ofQ 0) nv) (hnv : R.Le nv (K * b))
    (he : R.Le e (L * (nv * nv * nv))) (he0 : R.Le (R.ofQ 0) e) (hi0 : R.Le (R.ofQ 0) i) (hi1 : R.Le i (R.ofQ 1))
    (hM1 : R.Le (R.ofQ 1) M) (hMi : R.Eqv (M * i) (R.ofQ 1)) (hK0 : R.Le (R.ofQ 0) K)
    (hL0 : R.Le (R.ofQ 0) L) :
    R.Le ((s + R.ofQ (mq 1)) * b + R.ofQ (mq 1) * ((s + M + R.ofQ (mq 1)) * ((R.ofQ (mq 1) * b) * b)) +
        (s + M + R.ofQ (mq 1)) * e)
      (((S + R.ofQ (mq 1)) * S + (S + R.ofQ (mq 2)) * (S * S) +
        (S + R.ofQ (mq 2)) * (L * ((K * S) * (K * S) * (K * S)))) * i) := by
  have hS0 : R.Le (R.ofQ 0) S := R.le_trans hs0 hsS
  have hM0 : R.Le (R.ofQ 0) M := R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) hM1
  have hbS : R.Le b (i * S) := R.le_trans hbi (R.mul_le_mul_left' hi0 hsS)
  have hiS := R.mul_nonneg hi0 hS0
  have hS1 : R.Le (R.ofQ 0) (S + R.ofQ (mq 1)) := R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0)
    (e2 := .add (.const 0) (.const 0)) fun v => by qr2)) (R.add_le_add hS0 (R.ofQ_le (ofInt_nonneg 1)))
  have hS2 : R.Le (R.ofQ 0) (S + R.ofQ (mq 2)) := R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0)
    (e2 := .add (.const 0) (.const 0)) fun v => by qr2)) (R.add_le_add hS0 (R.ofQ_le (ofInt_nonneg 2)))
  -- `s + M + 1 ≤ (S + 2) M`
  have hW : R.Le (s + M + R.ofQ (mq 1)) ((S + R.ofQ (mq 2)) * M) := by
    have a1 : R.Le (s + R.ofQ (mq 1)) ((S + R.ofQ (mq 1)) * M) :=
      R.le_trans (R.add_le_add hsS (R.le_refl _)) (R.le_trans (R.le_of_eqv (RE.eqv [S + R.ofQ (mq 1)]
        (e1 := .var 0) (e2 := .mul (.var 0) (.const 1)) fun v => by qringc)) (R.mul_le_mul_left' hS1 hM1))
    refine R.le_trans (R.le_of_eqv (RE.eqv [s, M] (e1 := .add (.add (.var 0) (.var 1)) (.const (mq 1)))
      (e2 := .add (.add (.var 0) (.const (mq 1))) (.var 1)) fun v => by qring)) (R.le_trans
      (R.add_le_add a1 (R.le_refl _)) (R.le_of_eqv (RE.eqv [S, M]
        (e1 := .add (.mul (.add (.var 0) (.const (mq 1))) (.var 1)) (.var 1))
        (e2 := .mul (.add (.var 0) (.const (mq 2))) (.var 1)) fun v => by qrh2)))
  -- `M b² ≤ i S²`
  have hb2 : R.Le (M * (b * b)) (i * (S * S)) := by
    refine R.le_trans (R.mul_le_mul_left' hM0 (rmul_le2 hbS hbS hiS hb0)) (R.le_of_eqv ?_)
    refine R.eqv_trans (RE.eqv [M, i, S] (e1 := .mul (.var 0) (.mul (.mul (.var 1) (.var 2)) (.mul (.var 1) (.var 2))))
      (e2 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 1) (.mul (.var 2) (.var 2)))) fun v => by qring)
      (R.eqv_trans (R.mul_respects hMi (R.eqv_refl _)) (RE.eqv [i * (S * S)] (e1 := .mul (.const 1) (.var 0))
        (e2 := .var 0) fun v => by qringc))
  -- `M e ≤ i L (KS)³`
  have he3 : R.Le (M * e) (i * (L * ((K * S) * (K * S) * (K * S)))) := by
    have hKb : R.Le nv (K * (i * S)) := R.le_trans hnv (R.mul_le_mul_left' hK0 hbS)
    have hKiS := R.mul_nonneg hK0 hiS
    have h3 : R.Le (nv * nv * nv) ((K * (i * S)) * (K * (i * S)) * (K * (i * S))) :=
      rmul_le2 (rmul_le2 hKb hKb hKiS hnv0) hKb (R.mul_nonneg hKiS hKiS) hnv0
    refine R.le_trans (R.mul_le_mul_left' hM0 (R.le_trans he (R.mul_le_mul_left' hL0 h3))) ?_
    have hii : R.Le (i * i) i := R.le_trans (R.mul_le_mul_left' hi0 hi1) (R.le_of_eqv (RE.eqv [i]
      (e1 := .mul (.var 0) (.const 1)) (e2 := .var 0) fun v => by qringc))
    have hX := R.mul_nonneg hL0 (R.mul_nonneg (R.mul_nonneg (R.mul_nonneg hK0 hS0) (R.mul_nonneg hK0 hS0))
      (R.mul_nonneg hK0 hS0))
    refine R.le_trans (R.le_of_eqv (RE.eqv [M, i, L, K, S]
      (e1 := .mul (.var 0) (.mul (.var 2) (.mul (.mul (.mul (.var 3) (.mul (.var 1) (.var 4)))
        (.mul (.var 3) (.mul (.var 1) (.var 4)))) (.mul (.var 3) (.mul (.var 1) (.var 4))))))
      (e2 := .mul (.mul (.var 0) (.var 1)) (.mul (.mul (.var 1) (.var 1)) (.mul (.var 2) (.mul (.mul
        (.mul (.var 3) (.var 4)) (.mul (.var 3) (.var 4))) (.mul (.var 3) (.var 4)))))) fun v => by qring))
      (R.le_trans (R.mul_le_mul_nonneg (R.le_of_eqv hMi) (R.mul_nonneg (R.mul_self_nonneg i) hX)) ?_)
    exact R.le_trans (R.le_of_eqv (RE.eqv [i, L * ((K * S) * (K * S) * (K * S))]
      (e1 := .mul (.const 1) (.mul (.mul (.var 0) (.var 0)) (.var 1)))
      (e2 := .mul (.mul (.var 0) (.var 0)) (.var 1)) fun v => by qringc)) (R.mul_le_mul_nonneg hii hX)
  have t1 : R.Le ((s + R.ofQ (mq 1)) * b) ((S + R.ofQ (mq 1)) * (i * S)) :=
    rmul_le2 (R.add_le_add hsS (R.le_refl _)) hbS hS1 hb0
  have t3 : R.Le (R.ofQ (mq 1) * ((s + M + R.ofQ (mq 1)) * ((R.ofQ (mq 1) * b) * b)))
      ((S + R.ofQ (mq 2)) * (i * (S * S))) := by
    refine R.le_trans (R.le_of_eqv (RE.eqv [s + M + R.ofQ (mq 1), b]
      (e1 := .mul (.const (mq 1)) (.mul (.var 0) (.mul (.mul (.const (mq 1)) (.var 1)) (.var 1))))
      (e2 := .mul (.var 0) (.mul (.var 1) (.var 1))) fun v => by qrh2)) ?_
    refine R.le_trans (R.mul_le_mul_nonneg hW (R.mul_self_nonneg b)) (R.le_trans (R.le_of_eqv
      (RE.eqv [S + R.ofQ (mq 2), M, b * b] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2))
        (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) fun v => by qring)) (R.mul_le_mul_left' hS2 hb2))
  have t4 : R.Le ((s + M + R.ofQ (mq 1)) * e) ((S + R.ofQ (mq 2)) * (i * (L * ((K * S) * (K * S) * (K * S))))) := by
    refine R.le_trans (R.mul_le_mul_nonneg hW he0) (R.le_trans (R.le_of_eqv
      (RE.eqv [S + R.ofQ (mq 2), M, e] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2))
        (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) fun v => by qring)) (R.mul_le_mul_left' hS2 he3))
  refine R.le_trans (R.add_le_add (R.add_le_add t1 t3) t4) (R.le_of_eqv ?_)
  exact RE.eqv [S, i, L * ((K * S) * (K * S) * (K * S))]
    (e1 := .add (.add (.mul (.add (.var 0) (.const (mq 1))) (.mul (.var 1) (.var 0)))
      (.mul (.add (.var 0) (.const (mq 2))) (.mul (.var 1) (.mul (.var 0) (.var 0)))))
      (.mul (.add (.var 0) (.const (mq 2))) (.mul (.var 1) (.var 2))))
    (e2 := .mul (.add (.add (.mul (.add (.var 0) (.const (mq 1))) (.var 0))
      (.mul (.add (.var 0) (.const (mq 2))) (.mul (.var 0) (.var 0))))
      (.mul (.add (.var 0) (.const (mq 2))) (.var 2))) (.var 1)) fun v => by qring

theorem ga_z3 (x y z : Cx) : Eqv (x + ofR (R.ofQ 0) + y + z) (x + y + z) :=
  ⟨RE.eqv [x.re, x.im, y.re, y.im, z.re, z.im]
      (e1 := (.add (.add (.add (.var 0) (.const 0)) (.var 2)) (.var 4)))
      (e2 := (.add (.add (.var 0) (.var 2)) (.var 4))) fun v => by qringc,
    RE.eqv [x.re, x.im, y.re, y.im, z.re, z.im]
      (e1 := (.add (.add (.add (.var 1) (.const 0)) (.var 3)) (.var 5)))
      (e2 := (.add (.add (.var 1) (.var 3)) (.var 5))) fun v => by qringc⟩

theorem ga_xb (X B : Cx) : Eqv (X + B + -X) B :=
  ⟨RE.eqv [X.re, X.im, B.re, B.im]
      (e1 := (.add (.add (.var 0) (.var 2)) (.neg (.var 0))))
      (e2 := (.var 2)) fun v => by qringc,
    RE.eqv [X.re, X.im, B.re, B.im]
      (e1 := (.add (.add (.var 1) (.var 3)) (.neg (.var 1))))
      (e2 := (.var 3)) fun v => by qringc⟩

theorem ph_alg (w u v c Mr Lr : Cx) :
    Eqv (((w + Mr) + -ofR (R.ofQ qhalf)) * (Lr + v) + -(w + Mr))
      (((w + Mr) + -ofR (R.ofQ qhalf)) * Lr + -Mr + ((w + -ofR (R.ofQ qhalf)) * u + (Mr * u + -w) +
        -(c * (((w + Mr) + -ofR (R.ofQ qhalf)) * ((ofR (R.ofQ 1) * u) * u))) +
        ((w + Mr) + -ofR (R.ofQ qhalf)) * (v + -u + c * ((ofR (R.ofQ 1) * u) * u)))) :=
  ⟨RE.eqv [w.re, w.im, u.re, u.im, v.re, v.im, c.re, c.im, Mr.re, Mr.im, Lr.re, Lr.im]
      (e1 := (.add (.add (.mul (.add (.add (.var 0) (.var 8)) (.neg (.const qhalf))) (.add (.var 10) (.var 4))) (.neg (.mul (.add (.add (.var 1) (.var 9)) (.neg (.const 0))) (.add (.var 11) (.var 5))))) (.neg (.add (.var 0) (.var 8)))))
      (e2 := (.add (.add (.add (.mul (.add (.add (.var 0) (.var 8)) (.neg (.const qhalf))) (.var 10)) (.neg (.mul (.add (.add (.var 1) (.var 9)) (.neg (.const 0))) (.var 11)))) (.neg (.var 8))) (.add (.add (.add (.add (.mul (.add (.var 0) (.neg (.const qhalf))) (.var 2)) (.neg (.mul (.add (.var 1) (.neg (.const 0))) (.var 3)))) (.add (.add (.mul (.var 8) (.var 2)) (.neg (.mul (.var 9) (.var 3)))) (.neg (.var 0)))) (.neg (.add (.mul (.var 6) (.add (.mul (.add (.add (.var 0) (.var 8)) (.neg (.const qhalf))) (.add (.mul (.add (.mul (.const 1) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.var 2)) (.neg (.mul (.add (.mul (.const 1) (.var 3)) (.mul (.const 0) (.var 2))) (.var 3))))) (.neg (.mul (.add (.add (.var 1) (.var 9)) (.neg (.const 0))) (.add (.mul (.add (.mul (.const 1) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.var 3)) (.mul (.add (.mul (.const 1) (.var 3)) (.mul (.const 0) (.var 2))) (.var 2))))))) (.neg (.mul (.var 7) (.add (.mul (.add (.add (.var 0) (.var 8)) (.neg (.const qhalf))) (.add (.mul (.add (.mul (.const 1) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.var 3)) (.mul (.add (.mul (.const 1) (.var 3)) (.mul (.const 0) (.var 2))) (.var 2)))) (.mul (.add (.add (.var 1) (.var 9)) (.neg (.const 0))) (.add (.mul (.add (.mul (.const 1) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.var 2)) (.neg (.mul (.add (.mul (.const 1) (.var 3)) (.mul (.const 0) (.var 2))) (.var 3))))))))))) (.add (.mul (.add (.add (.var 0) (.var 8)) (.neg (.const qhalf))) (.add (.add (.var 4) (.neg (.var 2))) (.add (.mul (.var 6) (.add (.mul (.add (.mul (.const 1) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.var 2)) (.neg (.mul (.add (.mul (.const 1) (.var 3)) (.mul (.const 0) (.var 2))) (.var 3))))) (.neg (.mul (.var 7) (.add (.mul (.add (.mul (.const 1) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.var 3)) (.mul (.add (.mul (.const 1) (.var 3)) (.mul (.const 0) (.var 2))) (.var 2)))))))) (.neg (.mul (.add (.add (.var 1) (.var 9)) (.neg (.const 0))) (.add (.add (.var 5) (.neg (.var 3))) (.add (.mul (.var 6) (.add (.mul (.add (.mul (.const 1) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.var 3)) (.mul (.add (.mul (.const 1) (.var 3)) (.mul (.const 0) (.var 2))) (.var 2)))) (.mul (.var 7) (.add (.mul (.add (.mul (.const 1) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.var 2)) (.neg (.mul (.add (.mul (.const 1) (.var 3)) (.mul (.const 0) (.var 2))) (.var 3))))))))))))) fun v => by qrhq,
    RE.eqv [w.re, w.im, u.re, u.im, v.re, v.im, c.re, c.im, Mr.re, Mr.im, Lr.re, Lr.im]
      (e1 := (.add (.add (.mul (.add (.add (.var 0) (.var 8)) (.neg (.const qhalf))) (.add (.var 11) (.var 5))) (.mul (.add (.add (.var 1) (.var 9)) (.neg (.const 0))) (.add (.var 10) (.var 4)))) (.neg (.add (.var 1) (.var 9)))))
      (e2 := (.add (.add (.add (.mul (.add (.add (.var 0) (.var 8)) (.neg (.const qhalf))) (.var 11)) (.mul (.add (.add (.var 1) (.var 9)) (.neg (.const 0))) (.var 10))) (.neg (.var 9))) (.add (.add (.add (.add (.mul (.add (.var 0) (.neg (.const qhalf))) (.var 3)) (.mul (.add (.var 1) (.neg (.const 0))) (.var 2))) (.add (.add (.mul (.var 8) (.var 3)) (.mul (.var 9) (.var 2))) (.neg (.var 1)))) (.neg (.add (.mul (.var 6) (.add (.mul (.add (.add (.var 0) (.var 8)) (.neg (.const qhalf))) (.add (.mul (.add (.mul (.const 1) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.var 3)) (.mul (.add (.mul (.const 1) (.var 3)) (.mul (.const 0) (.var 2))) (.var 2)))) (.mul (.add (.add (.var 1) (.var 9)) (.neg (.const 0))) (.add (.mul (.add (.mul (.const 1) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.var 2)) (.neg (.mul (.add (.mul (.const 1) (.var 3)) (.mul (.const 0) (.var 2))) (.var 3))))))) (.mul (.var 7) (.add (.mul (.add (.add (.var 0) (.var 8)) (.neg (.const qhalf))) (.add (.mul (.add (.mul (.const 1) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.var 2)) (.neg (.mul (.add (.mul (.const 1) (.var 3)) (.mul (.const 0) (.var 2))) (.var 3))))) (.neg (.mul (.add (.add (.var 1) (.var 9)) (.neg (.const 0))) (.add (.mul (.add (.mul (.const 1) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.var 3)) (.mul (.add (.mul (.const 1) (.var 3)) (.mul (.const 0) (.var 2))) (.var 2)))))))))) (.add (.mul (.add (.add (.var 0) (.var 8)) (.neg (.const qhalf))) (.add (.add (.var 5) (.neg (.var 3))) (.add (.mul (.var 6) (.add (.mul (.add (.mul (.const 1) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.var 3)) (.mul (.add (.mul (.const 1) (.var 3)) (.mul (.const 0) (.var 2))) (.var 2)))) (.mul (.var 7) (.add (.mul (.add (.mul (.const 1) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.var 2)) (.neg (.mul (.add (.mul (.const 1) (.var 3)) (.mul (.const 0) (.var 2))) (.var 3)))))))) (.mul (.add (.add (.var 1) (.var 9)) (.neg (.const 0))) (.add (.add (.var 4) (.neg (.var 2))) (.add (.mul (.var 6) (.add (.mul (.add (.mul (.const 1) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.var 2)) (.neg (.mul (.add (.mul (.const 1) (.var 3)) (.mul (.const 0) (.var 2))) (.var 3))))) (.neg (.mul (.var 7) (.add (.mul (.add (.mul (.const 1) (.var 2)) (.neg (.mul (.const 0) (.var 3)))) (.var 3)) (.mul (.add (.mul (.const 1) (.var 3)) (.mul (.const 0) (.var 2))) (.var 2)))))))))))) fun v => by qrhq⟩

/-- **`φ(w + M) = (w + M − ½) log M − M + O(1/M)`**, uniformly in `‖w‖ ≤ S`. -/
theorem phk_asym {j S : Nat} {w : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hS : R.Le (norm w) (R.ofQ (mq S))) (m : Nat)
    (hm1 : R.Le (R.ofQ (invSucc m) * R.ofQ (mq S)) (R.ofQ (invSucc 1)))
    (hm2 : R.Le (R.ofQ (mq (lgK 1 2)) * (R.ofQ (invSucc m) * R.ofQ (mq S))) (R.ofQ (mq 1))) :
    R.Le (norm (phk w hd (m + 1) + -((wk w (m + 1) + -ofR (R.ofQ qhalf)) * ofR (R.lnat m) +
        -ofR (R.ofQ (mq (m + 1))))))
      (((R.ofQ (mq S) + R.ofQ (mq 1)) * R.ofQ (mq S) + (R.ofQ (mq S) + R.ofQ (mq 2)) *
        (R.ofQ (mq S) * R.ofQ (mq S)) + (R.ofQ (mq S) + R.ofQ (mq 2)) * (lcK (eB 1) *
          ((R.ofQ (mq (lgK 1 2)) * R.ofQ (mq S)) * (R.ofQ (mq (lgK 1 2)) * R.ofQ (mq S)) *
            (R.ofQ (mq (lgK 1 2)) * R.ofQ (mq S))))) * R.ofQ (invSucc m)) := by
  have hi0 : R.Le (R.ofQ 0) (R.ofQ (invSucc m)) := R.ofQ_le (invSucc_nonneg m)
  have hni : R.Eqv (norm (ofR (R.ofQ (invSucc m)))) (R.ofQ (invSucc m)) :=
    R.eqv_trans (norm_ofR _) (R.abs_of_nonneg hi0)
  have hbu : R.Le (norm (ofR (R.ofQ (invSucc m)) * w)) (R.ofQ (invSucc m) * norm w) :=
    R.le_trans (norm_mul_le _ _) (R.le_of_eqv (R.mul_respects hni (R.eqv_refl _)))
  have hbS := R.le_trans hbu (R.mul_le_mul_left' hi0 hS)
  have hu : R.Le (norm (ofR (R.ofQ (invSucc m)) * w)) (R.ofQ (invSucc 1)) := R.le_trans hbS hm1
  have hL := lz_scale hd m hu
  have hv := log1p_lip hu
  have hv1 : R.Le (norm (lgD 1 2 (ofR (R.ofQ 1) + ofR (R.ofQ (invSucc m)) * w) (ld1p hu))) (R.ofQ (mq 1)) :=
    R.le_trans hv (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hbS) hm2)
  have hexp : Eqv (exp (lgD 1 2 (ofR (R.ofQ 1) + ofR (R.ofQ (invSucc m)) * w) (ld1p hu)))
      (ofR (R.ofQ 1) + ofR (R.ofQ (invSucc m)) * w) :=
    Cx.exp_log _ (R.posBound_of_ge 1 (ld1p hu).1)
  have hcub := log_cubic hexp hv1
  have hP := ph_alg w (ofR (R.ofQ (invSucc m)) * w) (lgD 1 2 (ofR (R.ofQ 1) + ofR (R.ofQ (invSucc m)) * w) (ld1p hu))
    (ecoef 2) (ofR (R.ofQ (mq (m + 1)))) (ofR (R.lnat m))
  have hZ := mu_alg w m
  have hM1 : R.Le (R.ofQ 1) (R.ofQ (mq (m + 1))) := R.ofQ_le (ofInt_le (Int.ofNat_le.2 (Nat.le_add_left 1 m)))
  have hMn : R.Eqv (norm (ofR (R.ofQ (mq (m + 1))))) (R.ofQ (mq (m + 1))) :=
    R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg _)))
  have hMi : R.Eqv (R.ofQ (mq (m + 1)) * R.ofQ (invSucc m)) (R.ofQ 1) :=
    RE.eqv [] (e1 := .mul (.const (mq (m + 1))) (.const (invSucc m))) (e2 := .const 1) fun v => by qrh2
  generalize lgD 1 2 (ofR (R.ofQ 1) + ofR (R.ofQ (invSucc m)) * w) (ld1p hu) = v at hL hv hv1 hcub hP
  generalize ofR (R.ofQ (invSucc m)) * w = u at hbu hbS hu hv hcub hP hZ
  have hW : R.Le (norm ((w + ofR (R.ofQ (mq (m + 1)))) + -ofR (R.ofQ qhalf)))
      (norm w + R.ofQ (mq (m + 1)) + R.ofQ (mq 1)) :=
    R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_refl _)
      (R.le_of_eqv hMn))) (R.le_of_eqv_of_le (norm_neg _) norm_qhalf_le))
  have T1 : R.Le (norm ((w + -ofR (R.ofQ qhalf)) * u)) ((norm w + R.ofQ (mq 1)) * norm u) :=
    R.le_trans (norm_mul_le _ _) (R.mul_le_mul_nonneg (R.le_trans (norm_add_le _ _) (R.add_le_add
      (R.le_refl _) (R.le_of_eqv_of_le (norm_neg _) norm_qhalf_le))) (norm_nonneg _))
  have h1 : R.Le (R.ofQ 0) (R.ofQ (mq 1)) := R.ofQ_le (ofInt_nonneg 1)
  have T3 : R.Le (norm (-(ecoef 2 * (((w + ofR (R.ofQ (mq (m + 1)))) + -ofR (R.ofQ qhalf)) *
      ((ofR (R.ofQ 1) * u) * u)))))
      (R.ofQ (mq 1) * ((norm w + R.ofQ (mq (m + 1)) + R.ofQ (mq 1)) * ((R.ofQ (mq 1) * norm u) * norm u))) :=
    R.le_of_eqv_of_le (norm_neg _) (R.le_trans (norm_mul_le _ _) (rmul_le2 norm_ecoef2
      (R.le_trans (norm_mul_le _ _) (rmul_le2 hW (R.le_trans (norm_mul_le _ _) (R.mul_le_mul_nonneg
        (R.le_trans (norm_mul_le _ _) (R.mul_le_mul_nonneg norm_one_le (norm_nonneg _))) (norm_nonneg _)))
        (R.le_trans (norm_nonneg _) hW) (norm_nonneg _))) h1 (norm_nonneg _)))
  have T4 : R.Le (norm (((w + ofR (R.ofQ (mq (m + 1)))) + -ofR (R.ofQ qhalf)) * (v + -u + ecoef 2 * pow u 2)))
      ((norm w + R.ofQ (mq (m + 1)) + R.ofQ (mq 1)) * norm (v + -u + ecoef 2 * pow u 2)) :=
    R.le_trans (norm_mul_le _ _) (R.mul_le_mul_nonneg hW (norm_nonneg _))
  have hfin := phB_real (s := norm w) (b := norm u) (nv := norm v) (e := norm (v + -u + ecoef 2 * pow u 2))
    (i := R.ofQ (invSucc m)) (M := R.ofQ (mq (m + 1))) (K := R.ofQ (mq (lgK 1 2))) (L := lcK (eB 1))
    (S := R.ofQ (mq S)) (norm_nonneg _) hS (norm_nonneg _) hbu (norm_nonneg _) hv hcub (norm_nonneg _) hi0
    (R.ofQ_le (invSucc_le_one m)) hM1 hMi (R.ofQ_le (ofInt_nonneg _)) (lcK_nonneg _)
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (add_respects (mul_respects (eqv_refl _) hL)
    (eqv_refl _)) (eqv_refl _)) (eqv_trans (add_respects hP (eqv_refl _)) (eqv_trans (ga_xb _ _)
      (eqv_trans (add_respects (add_respects (add_respects (eqv_refl _) hZ) (eqv_refl _)) (eqv_refl _))
        (ga_z3 _ _ _)))))) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans
          (norm_add_le _ _) (R.add_le_add T1 T3)) T4) hfin))

theorem ad_alg (w w0 Ln Ln1 P P0 Mr : Cx) :
    Eqv ((w * Ln + -P) + -(w0 * Ln + -P0))
      ((w + -w0) * (Ln + -Ln1) + -(P + -(((w + Mr) + -ofR (R.ofQ qhalf)) * Ln1 + -Mr)) +
        (P0 + -(((w0 + Mr) + -ofR (R.ofQ qhalf)) * Ln1 + -Mr))) :=
  ⟨RE.eqv [w.re, w.im, w0.re, w0.im, Ln.re, Ln.im, Ln1.re, Ln1.im, P.re, P.im, P0.re, P0.im, Mr.re, Mr.im]
      (e1 := (.add (.add (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.neg (.var 8))) (.neg (.add (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))) (.neg (.var 10))))))
      (e2 := (.add (.add (.add (.mul (.add (.var 0) (.neg (.var 2))) (.add (.var 4) (.neg (.var 6)))) (.neg (.mul (.add (.var 1) (.neg (.var 3))) (.add (.var 5) (.neg (.var 7)))))) (.neg (.add (.var 8) (.neg (.add (.add (.mul (.add (.add (.var 0) (.var 12)) (.neg (.const qhalf))) (.var 6)) (.neg (.mul (.add (.add (.var 1) (.var 13)) (.neg (.const 0))) (.var 7)))) (.neg (.var 12))))))) (.add (.var 10) (.neg (.add (.add (.mul (.add (.add (.var 2) (.var 12)) (.neg (.const qhalf))) (.var 6)) (.neg (.mul (.add (.add (.var 3) (.var 13)) (.neg (.const 0))) (.var 7)))) (.neg (.var 12))))))) fun v => by qrhq,
    RE.eqv [w.re, w.im, w0.re, w0.im, Ln.re, Ln.im, Ln1.re, Ln1.im, P.re, P.im, P0.re, P0.im, Mr.re, Mr.im]
      (e1 := (.add (.add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.neg (.var 9))) (.neg (.add (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))) (.neg (.var 11))))))
      (e2 := (.add (.add (.add (.mul (.add (.var 0) (.neg (.var 2))) (.add (.var 5) (.neg (.var 7)))) (.mul (.add (.var 1) (.neg (.var 3))) (.add (.var 4) (.neg (.var 6))))) (.neg (.add (.var 9) (.neg (.add (.add (.mul (.add (.add (.var 0) (.var 12)) (.neg (.const qhalf))) (.var 7)) (.mul (.add (.add (.var 1) (.var 13)) (.neg (.const 0))) (.var 6))) (.neg (.var 13))))))) (.add (.var 11) (.neg (.add (.add (.mul (.add (.add (.var 2) (.var 12)) (.neg (.const qhalf))) (.var 7)) (.mul (.add (.add (.var 3) (.var 13)) (.neg (.const 0))) (.var 6))) (.neg (.var 13))))))) fun v => by qrhq⟩

/-- `A_n(w) = w log(n+1) − φ(w + n + 2)`. -/
abbrev An {j : Nat} (w : Cx) (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re) (n : Nat) : Cx :=
  w * ofR (R.lnat n) + -phk w hd (n + 1 + 1)

/-- **`A_n(w) − A_n(w₀) = O(1/n)`**, from the two expansions of `φ(· + n + 2)`. -/
theorem A_diff {j j0 S S0 : Nat} {w w0 : Cx} (hd : R.Le (R.ofQ (invSucc (2 * j + 1))) w.re)
    (hd0 : R.Le (R.ofQ (invSucc (2 * j0 + 1))) w0.re) (hS : R.Le (norm w) (R.ofQ (mq S)))
    (hS0 : R.Le (norm w0) (R.ofQ (mq S0))) (n : Nat) {B B0 : R}
    (hB : R.Le (norm (phk w hd (n + 1 + 1) + -((wk w (n + 1 + 1) + -ofR (R.ofQ qhalf)) *
      ofR (R.lnat (n + 1)) + -ofR (R.ofQ (mq (n + 1 + 1)))))) B)
    (hB0 : R.Le (norm (phk w0 hd0 (n + 1 + 1) + -((wk w0 (n + 1 + 1) + -ofR (R.ofQ qhalf)) *
      ofR (R.lnat (n + 1)) + -ofR (R.ofQ (mq (n + 1 + 1)))))) B0) :
    R.Le (norm (An w hd n + -An w0 hd0 n))
      ((R.ofQ (mq S) + R.ofQ (mq S0)) * R.ofQ (invSucc n) + B + B0) := by
  have hl : R.Le (norm (ofR (R.lnat n) + -ofR (R.lnat (n + 1)))) (R.ofQ (invSucc n)) :=
    R.le_trans (norm_ofR_sub _ _) (R.le_of_eqv_of_le (R.abs_respects (RE.eqv [R.lnat n, R.lnat (n + 1)]
      (e1 := .add (.var 0) (.neg (.var 1))) (e2 := .neg (.add (.var 1) (.neg (.var 0)))) fun v => by qring))
      (R.le_of_eqv_of_le (R.abs_neg_eqv _) (R.le_of_eqv_of_le (R.abs_of_nonneg
        (R.sub_nonneg (R.lnat_le (Nat.le_succ n)))) (R.lnat_inc_le n))))
  have hww : R.Le (norm (w + -w0)) (R.ofQ (mq S) + R.ofQ (mq S0)) :=
    R.le_trans (norm_add_le _ _) (R.add_le_add hS (R.le_of_eqv_of_le (norm_neg _) hS0))
  refine R.le_of_eqv_of_le (norm_respects (ad_alg w w0 (ofR (R.lnat n)) (ofR (R.lnat (n + 1)))
    (phk w hd (n + 1 + 1)) (phk w0 hd0 (n + 1 + 1)) (ofR (R.ofQ (mq (n + 1 + 1))))))
    (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add
      (R.le_trans (norm_mul_le _ _) (rmul_le2 hww hl (R.le_trans (norm_nonneg _) hww) (norm_nonneg _)))
      (R.le_of_eqv_of_le (norm_neg _) hB))) hB0))

end Cx

end TDLean.Constructive

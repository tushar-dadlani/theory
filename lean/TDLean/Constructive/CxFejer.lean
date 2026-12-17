/-
  TDLean.Constructive.CxFejer -- **Fejér's kernel** `K_M(u) = |Σ_{j<M} e(ju)|²`.

  `(e(u) − 1) Σ_{j<M} e(ju) = e(Mu) − 1` and `|e(u) − 1|² = 4 sin²(πu)`, so on `[δ, 1 − δ]`,
  `δ = 1/(d+1)`, the kernel is `≤ 4(d+1)²`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxGaussFT
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `|e(t) − 1|² = 2 − 2 cos 2πt`. -/
theorem normSq_ee_sub (t : R) :
    R.Eqv (normSq (ee t + -ofR (R.ofQ 1)))
      (R.ofQ 2 + -(R.ofQ 2 * R.cos (R.ofQ 2 * R.pi * t))) := by
  refine R.eqv_trans (normSq_respects (add_respects (ee_trig t) (eqv_refl _))) ?_
  generalize R.ofQ 2 * R.pi * t = θ
  refine R.eqv_trans (RE.eqv [R.cos θ, R.sin θ]
    (e1 := .add (.mul (.add (.var 0) (.neg (.const 1))) (.add (.var 0) (.neg (.const 1))))
      (.mul (.add (.var 1) (.neg (.const 0))) (.add (.var 1) (.neg (.const 0)))))
    (e2 := .add (.add (.mul (.var 1) (.var 1)) (.mul (.var 0) (.var 0)))
      (.add (.const 1) (.neg (.mul (.const 2) (.var 0))))) fun v => by
        simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; unfold Q.Eqv
        simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
          show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring))
    (R.eqv_trans (R.add_respects (R.pyth θ) (R.eqv_refl _)) ?_)
  exact RE.eqv [R.cos θ] (e1 := .add (.const 1) (.add (.const 1) (.neg (.mul (.const 2) (.var 0)))))
    (e2 := .add (.const 2) (.neg (.mul (.const 2) (.var 0)))) fun v => by
      simp only [RE.ev]; generalize v 0 = a; unfold Q.Eqv
      simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
        show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; iring

theorem normSq_ee_sub_le (t : R) : R.Le (normSq (ee t + -ofR (R.ofQ 1))) (R.ofQ 4) := by
  refine R.le_trans (R.le_of_eqv (normSq_ee_sub t)) ?_
  have hc : R.Le (-R.cos (R.ofQ 2 * R.pi * t)) (R.ofQ 1) :=
    R.le_trans (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _))) (R.abs_cos_le_one _)
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.cos (R.ofQ 2 * R.pi * t)]
    (e1 := .add (.const 2) (.neg (.mul (.const 2) (.var 0))))
    (e2 := .add (.const 2) (.mul (.const 2) (.neg (.var 0)))) fun v => by qring)) ?_
  refine R.le_trans (R.add_le_add (R.le_refl _) (R.mul_le_mul_left' (R.ofQ_le (by unfold Q.Le; decide))
    hc)) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 2) (.mul (.const 2) (.const 1)))
      (e2 := .const 4) fun v => by qr2))

/-- `|e(t) − 1|² = 4 sin²(πt)`. -/
theorem normSq_ee_sin (t : R) :
    R.Eqv (normSq (ee t + -ofR (R.ofQ 1))) (R.ofQ 4 * (R.sin (R.pi * t) * R.sin (R.pi * t))) := by
  refine R.eqv_trans (normSq_ee_sub t) (R.eqv_trans (R.add_respects (R.eqv_refl _)
    (R.neg_respects (R.mul_respects (R.eqv_refl _) (R.eqv_trans (R.cos_respects (RE.eqv [R.pi, t]
      (e1 := .mul (.mul (.const 2) (.var 0)) (.var 1))
      (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) fun v => by
        simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; unfold Q.Eqv
        simp only [add_num, add_den, mul_num, mul_den, show (2 : Q).num = 2 from rfl,
          show (2 : Q).den = 1 from rfl]; first | iring | (push_cast; iring))) (R.cos_two_sin _))))) ?_)
  exact RE.eqv [R.sin (R.pi * t)]
    (e1 := .add (.const 2) (.neg (.mul (.const 2) (.add (.const 1) (.neg (.mul (.const 2)
      (.mul (.var 0) (.var 0))))))))
    (e2 := .mul (.const 4) (.mul (.var 0) (.var 0))) fun v => by
      simp only [RE.ev]; generalize v 0 = a; unfold Q.Eqv
      simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
        show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl,
        show (4 : Q).num = 4 from rfl, show (4 : Q).den = 1 from rfl]; iring

/-! ## The kernel -/

/-- `e(ju)`. -/
abbrev fe (j : Nat) (u : R) : Cx := ee (R.ofQ (mq j) * u)
/-- `Σ_{j<M} e(ju)`. -/
abbrev FS (M : Nat) (u : R) : Cx := esum (fun j => fe j u) M
/-- **Fejér's kernel** (times `M`): `|Σ_{j<M} e(ju)|²`. -/
abbrev FKr (M : Nat) (u : R) : R := normSq (FS M u)

theorem fgeo_alg (a S f : Cx) (h : Eqv ((a + -ofR (R.ofQ 1)) * S) (f + -ofR (R.ofQ 1))) :
    Eqv ((a + -ofR (R.ofQ 1)) * (S + f)) (a * f + -ofR (R.ofQ 1)) := by
  have d : Eqv ((a + -ofR (R.ofQ 1)) * (S + f))
      ((a + -ofR (R.ofQ 1)) * S + (a + -ofR (R.ofQ 1)) * f) :=
    ⟨RE.eqv [a.re, a.im, S.re, S.im, f.re, f.im]
        (e1 := .add (.mul (.add (.var 0) (.neg (.const 1))) (.add (.var 2) (.var 4)))
          (.neg (.mul (.add (.var 1) (.neg (.const 0))) (.add (.var 3) (.var 5)))))
        (e2 := .add (.add (.mul (.add (.var 0) (.neg (.const 1))) (.var 2))
          (.neg (.mul (.add (.var 1) (.neg (.const 0))) (.var 3))))
          (.add (.mul (.add (.var 0) (.neg (.const 1))) (.var 4))
          (.neg (.mul (.add (.var 1) (.neg (.const 0))) (.var 5))))) fun v => by qringc,
     RE.eqv [a.re, a.im, S.re, S.im, f.re, f.im]
        (e1 := .add (.mul (.add (.var 0) (.neg (.const 1))) (.add (.var 3) (.var 5)))
          (.mul (.add (.var 1) (.neg (.const 0))) (.add (.var 2) (.var 4))))
        (e2 := .add (.add (.mul (.add (.var 0) (.neg (.const 1))) (.var 3))
          (.mul (.add (.var 1) (.neg (.const 0))) (.var 2)))
          (.add (.mul (.add (.var 0) (.neg (.const 1))) (.var 5))
          (.mul (.add (.var 1) (.neg (.const 0))) (.var 4)))) fun v => by qringc⟩
  refine eqv_trans d (eqv_trans (add_respects h (eqv_refl _)) ?_)
  exact ⟨RE.eqv [a.re, a.im, f.re, f.im]
      (e1 := .add (.add (.var 2) (.neg (.const 1))) (.add (.mul (.add (.var 0) (.neg (.const 1)))
        (.var 2)) (.neg (.mul (.add (.var 1) (.neg (.const 0))) (.var 3)))))
      (e2 := .add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.neg (.const 1)))
      fun v => by qringc,
    RE.eqv [a.re, a.im, f.re, f.im]
      (e1 := .add (.add (.var 3) (.neg (.const 0))) (.add (.mul (.add (.var 0) (.neg (.const 1)))
        (.var 3)) (.mul (.add (.var 1) (.neg (.const 0))) (.var 2))))
      (e2 := .add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.neg (.const 0)))
      fun v => by qringc⟩

/-- **The geometric sum**: `(e(u) − 1) Σ_{j<M} e(ju) = e(Mu) − 1`. -/
theorem fejer_geom (u : R) : ∀ M,
    Eqv ((fe 1 u + -ofR (R.ofQ 1)) * FS M u) (fe M u + -ofR (R.ofQ 1))
  | 0 => by
    have e0 : Eqv (fe 0 u) (ofR (R.ofQ 1)) := eqv_trans (ee_respects (RE.eqv [u]
      (e1 := .mul (.const (mq 0)) (.var 0)) (e2 := .const 0) fun v => by qringc)) ee_zero
    exact eqv_trans (mul_zero_eqv _) (eqv_symm (eqv_trans (add_respects e0 (eqv_refl _))
      (sub_self_zero _)))
  | M + 1 => by
    refine eqv_trans (fgeo_alg _ _ _ (fejer_geom u M)) (add_respects (eqv_trans (ee_add _ _)
      (ee_respects (RE.eqv [u] (e1 := .add (.mul (.const (mq 1)) (.var 0)) (.mul (.const (mq M))
        (.var 0))) (e2 := .mul (.const (mq (M + 1))) (.var 0)) fun v => by
          simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt
          simp only [add_num, add_den, mul_num, mul_den]; first | iring | (push_cast; iring)))) (eqv_refl _))

theorem FKr_nonneg (M : Nat) (u : R) : R.Le (R.ofQ 0) (FKr M u) := normSq_nonneg _

/-- `K_M(u) · 4 sin²(πu) ≤ 4`. -/
theorem FKr_sin (M : Nat) (u : R) :
    R.Le (FKr M u * (R.ofQ 4 * (R.sin (R.pi * (R.ofQ (mq 1) * u)) *
      R.sin (R.pi * (R.ofQ (mq 1) * u))))) (R.ofQ 4) :=
  R.le_trans (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_refl _)
    (R.eqv_symm (normSq_ee_sin _))) (R.eqv_trans (R.mul_comm _ _) (R.eqv_trans
      (R.eqv_symm (normSq_mul _ _)) (normSq_respects (fejer_geom u M))))))
    (normSq_ee_sub_le _)

/-- **The kernel away from `0` and `1`**: `K_M(u) ≤ 4(d+1)²` on `[1/(d+1), 1 − 1/(d+1)]`. -/
theorem FKr_le {d : Nat} (hd : 1 ≤ d) (M : Nat) {u : R} (h1 : R.Le (R.ofQ (invSucc d)) u)
    (h2 : R.Le u (R.ofQ 1 + -R.ofQ (invSucc d))) :
    R.Le (FKr M u) (R.ofQ (mq (4 * ((d + 1) * (d + 1))))) := by
  have hδ : Q.Le (invSucc d) qhalf := by unfold Q.Le invSucc qhalf; simp only; push_cast; omega
  have hδ0 := invSucc_nonneg d
  have hu1 : R.Eqv (R.ofQ (mq 1) * u) u := RE.eqv [u] (e1 := .mul (.const (mq 1)) (.var 0))
    (e2 := .var 0) fun v => by qr2
  have hpi1 : R.Le (R.ofQ 1) R.pi := R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) R.two_le_pi
  have hu0 : R.Le (R.ofQ 0) u := R.le_trans (R.ofQ_le hδ0) h1
  have t1 : R.Le (R.ofQ (invSucc d)) (R.pi * (R.ofQ (mq 1) * u)) :=
    R.le_trans h1 (R.le_trans (R.le_of_eqv (RE.eqv [u] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0))
      fun v => by qringc)) (R.le_trans (R.mul_le_mul_nonneg hpi1 hu0) (R.le_of_eqv
        (R.mul_respects (R.eqv_refl _) (R.eqv_symm hu1)))))
  have t2 : R.Le (R.pi * (R.ofQ (mq 1) * u)) (R.pi + -R.ofQ (invSucc d)) := by
    have h1u : R.Le (R.ofQ (invSucc d)) (R.ofQ 1 + -u) :=
      R.le_trans (R.le_of_eqv (RE.eqv [u] (e1 := .const (invSucc d))
        (e2 := .add (.add (.const 1) (.neg (.var 0))) (.neg (.add (.add (.const 1)
          (.neg (.const (invSucc d)))) (.neg (.var 0))))) fun v => by qringc))
        (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.sub_nonneg h2)))
          (R.le_of_eqv (RE.eqv [R.ofQ 1 + -u] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0)
            fun v => by qringc)))
    have h1u0 : R.Le (R.ofQ 0) (R.ofQ 1 + -u) := R.le_trans (R.ofQ_le hδ0) h1u
    have hm : R.Le (R.ofQ (invSucc d)) (R.pi * (R.ofQ 1 + -u)) :=
      R.le_trans h1u (R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ 1 + -u] (e1 := .var 0)
        (e2 := .mul (.const 1) (.var 0)) fun v => by qringc)) (R.mul_le_mul_nonneg hpi1 h1u0))
    exact R.le_trans (R.le_of_eqv (RE.eqv [R.pi, u]
      (e1 := .mul (.var 0) (.mul (.const (mq 1)) (.var 1)))
      (e2 := .add (.var 0) (.neg (.mul (.var 0) (.add (.const 1) (.neg (.var 1)))))) fun v => by
        qringc)) (R.add_le_add (R.le_refl _) (R.neg_le_neg hm))
  have hK := FKr_sin M u
  have hK0 := FKr_nonneg M u
  have hs := R.sin_ge_mid hδ0 hδ t1 t2
  generalize R.sin (R.pi * (R.ofQ (mq 1) * u)) = sn at hs hK
  generalize FKr M u = K at hK hK0 ⊢
  have hq0 : Q.Le 0 (invSucc d * qhalf) := Q.mul_nonneg hδ0 (by unfold Q.Le qhalf; decide)
  have hss : R.Le (R.ofQ (invSucc d * qhalf) * R.ofQ (invSucc d * qhalf)) (sn * sn) :=
    rmul_le2 hs hs (R.le_trans (R.ofQ_le hq0) hs) (R.ofQ_le hq0)
  have h4 : R.Le (R.ofQ (invSucc d * invSucc d)) (R.ofQ 4 * (sn * sn)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc d * invSucc d))
      (e2 := .mul (.const 4) (.mul (.const (invSucc d * qhalf)) (.const (invSucc d * qhalf))))
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv invSucc qhalf; simp only [mul_num, mul_den,
          show (4 : Q).num = 4 from rfl, show (4 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)))
      (R.mul_le_mul_left' (R.ofQ_le (by unfold Q.Le; decide)) hss)
  have hKd : R.Le (K * R.ofQ (invSucc d * invSucc d)) (R.ofQ 4) :=
    R.le_trans (R.mul_le_mul_left' hK0 h4) hK
  have e1 : Q.Eqv (invSucc d * invSucc d * mq ((d + 1) * (d + 1))) 1 := by
    unfold Q.Eqv invSucc mq ofInt; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (RE.eqv [K] (e1 := .var 0)
    (e2 := .mul (.var 0) (.const 1)) fun v => by qringc) (R.eqv_trans (R.mul_respects
      (R.eqv_refl K) (R.ofQ_eqv (Q.eqv_symm e1))) (RE.eqv [K]
        (e1 := .mul (.var 0) (.const (invSucc d * invSucc d * mq ((d + 1) * (d + 1)))))
        (e2 := .mul (.mul (.var 0) (.const (invSucc d * invSucc d))) (.const (mq ((d + 1) *
          (d + 1))))) fun v => by qring)))) (R.le_trans (R.mul_le_mul_nonneg hKd
            (R.ofQ_le (ofInt_nonneg _))) (R.le_of_eqv (RE.eqv []
              (e1 := .mul (.const 4) (.const (mq ((d + 1) * (d + 1)))))
              (e2 := .const (mq (4 * ((d + 1) * (d + 1))))) fun v => by
                simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den,
                  show (4 : Q).num = 4 from rfl, show (4 : Q).den = 1 from rfl, Int.natCast_mul]
                first | iring | (push_cast; iring))))

/-! ## Orthogonality -/

theorem eeS_uc {κ : R} {K : Nat} (hκ : R.Le (R.abs κ) (R.ofQ (mq K))) :
    UC01 (fun t => ee (κ * t)) (fun k => eeSω K 0 + (16 * K + 1) * (k + 1)) :=
  uc_of_lip (lip_eeS hκ)

theorem abs_mq_R (n : Nat) : R.Le (R.abs (R.ofQ (mq n))) (R.ofQ (mq n)) :=
  R.le_of_eqv_of_le (R.abs_of_nonneg (R.ofQ_le (ofInt_nonneg _))) (R.le_refl _)

theorem abs_negmq_R (n : Nat) : R.Le (R.abs (-R.ofQ (mq n))) (R.ofQ (mq n)) :=
  R.le_of_eqv_of_le (R.abs_neg_eqv _) (abs_mq_R n)

/-- **`∫₀¹ e(nt) dt = 0`** for `n ≥ 1`, by the reflection `t ↦ 1 − t`. -/
theorem int_eeS_pos (n : Nat) (hn : 1 ≤ n) {ω : Nat → Nat}
    (hg : UC01 (fun t => ee (R.ofQ (mq n) * t)) ω) : Eqv (int01 _ hg) (ofR (R.ofQ 0)) := by
  have hneg := eeS_uc (abs_negmq_R n)
  have pt : ∀ x, Eqv (ee (-R.ofQ (mq n) * x)) (ee (R.ofQ (mq n) * (R.ofQ 1 + -x))) := fun x =>
    eqv_trans (eqv_symm (eqv_trans (mul_respects (ee_nat n) (eqv_refl _)) (one_mul_eqv' _)))
      (eqv_trans (ee_add _ _) (ee_respects (RE.eqv [R.ofQ (mq n), x]
        (e1 := .add (.var 0) (.mul (.neg (.var 0)) (.var 1)))
        (e2 := .mul (.var 0) (.add (.const 1) (.neg (.var 1)))) fun v => by qringc)))
  have hg' : UCI (fun x => ee (R.ofQ (mq n) * (R.ofQ 1 + -x))) 1 _ := uci_congr hneg pt
  have h11 : Q.Le (Q.abs (1 - 1)) (mq 1) := by unfold Q.Le; decide
  have h10 : Q.Le (Q.abs (1 - 0)) (mq 1) := by unfold Q.Le; decide
  have r := intI_refl 1 hg hg' (fun x y h => ee_respects (R.mul_respects (R.eqv_refl _) h))
    (by unfold Q.Le; decide) q_abs0 q_abs1 h11 h10
  have en := intI_endpoints hg hg (fun x y h => ee_respects (R.mul_respects (R.eqv_refl _) h))
    (by unfold Q.Eqv; decide : Q.Eqv (1 - 1) 0) (by unfold Q.Eqv; decide : Q.Eqv (1 - 0) 1)
    h11 h10 q_abs0 q_abs1
  have c := intI_congr hg' hneg q_abs0 q_abs1 q_abs0 q_abs1 fun x => eqv_symm (pt x)
  exact eqv_trans (eqv_symm (eqv_trans r en)) (eqv_trans c (int_eeS_zero n hn hneg))

/-- `e(−lu)`. -/
abbrev fc (l : Nat) (u : R) : Cx := ee (-(R.ofQ (mq l) * u))

theorem fefc (j l : Nat) (u : R) :
    Eqv (fe j u * fc l u) (ee ((R.ofQ (mq j) + -R.ofQ (mq l)) * u)) :=
  eqv_trans (ee_add _ _) (ee_respects (RE.eqv [R.ofQ (mq j), R.ofQ (mq l), u]
    (e1 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 2))))
    (e2 := .mul (.add (.var 0) (.neg (.var 1))) (.var 2)) fun v => by qring))

/-- **Orthogonality**: `∫₀¹ e(ju) e(−lu) du = [j = l]`. -/
theorem ortho {ω : Nat → Nat} (j l : Nat) (hg : UC01 (fun u => fe j u * fc l u) ω) :
    Eqv (int01 _ hg) (if j = l then ofR (R.ofQ 1) else ofR (R.ofQ 0)) := by
  by_cases hjl : j = l
  · subst hjl
    rw [if_pos rfl]
    have e : ∀ u, Eqv (fe j u * fc j u) (ofR (R.ofQ 1)) := fun u =>
      eqv_trans (fefc j j u) (eqv_trans (ee_respects (RE.eqv [R.ofQ (mq j), u]
        (e1 := .mul (.add (.var 0) (.neg (.var 0))) (.var 1)) (e2 := .const 0) fun v => by qringc))
        ee_zero)
    exact eqv_trans (int01_congr hg (uc_const _) e) (int01_const _ _)
  · rw [if_neg hjl]
    rcases Nat.lt_or_gt_of_ne hjl with h | h
    · obtain ⟨n, rfl⟩ : ∃ n, l = j + (n + 1) := ⟨l - j - 1, by omega⟩
      have hκ := abs_negmq_R (n + 1)
      have e : ∀ u, Eqv (fe j u * fc (j + (n + 1)) u) (ee (-R.ofQ (mq (n + 1)) * u)) := fun u =>
        eqv_trans (fefc _ _ u) (ee_respects (R.mul_respects (RE.eqv []
          (e1 := .add (.const (mq j)) (.neg (.const (mq (j + (n + 1))))))
          (e2 := .neg (.const (mq (n + 1)))) fun v => by
            simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, neg_num,
              neg_den]; first | iring | (push_cast; iring)) (R.eqv_refl u)))
      exact eqv_trans (int01_congr hg (eeS_uc hκ) e) (int_eeS_zero (n + 1) (by omega) _)
    · obtain ⟨n, rfl⟩ : ∃ n, j = l + (n + 1) := ⟨j - l - 1, by omega⟩
      have hκ := abs_mq_R (n + 1)
      have e : ∀ u, Eqv (fe (l + (n + 1)) u * fc l u) (ee (R.ofQ (mq (n + 1)) * u)) := fun u =>
        eqv_trans (fefc _ _ u) (ee_respects (R.mul_respects (RE.eqv []
          (e1 := .add (.const (mq (l + (n + 1)))) (.neg (.const (mq l))))
          (e2 := .const (mq (n + 1))) fun v => by
            simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, neg_num,
              neg_den]; first | iring | (push_cast; iring)) (R.eqv_refl u)))
      exact eqv_trans (int01_congr hg (eeS_uc hκ) e) (int_eeS_pos (n + 1) (by omega) _)

/-! ## `∫₀¹ K_M = M` -/

/-- `Σ_{l<M} e(−lu)`. -/
abbrev FSc (M : Nat) (u : R) : Cx := esum (fun l => fc l u) M

theorem rdist_alg (x y z : Cx) : Eqv ((x + y) * z) (x * z + y * z) :=
  ⟨RE.eqv [x.re, x.im, y.re, y.im, z.re, z.im]
      (e1 := .add (.mul (.add (.var 0) (.var 2)) (.var 4)) (.neg (.mul (.add (.var 1) (.var 3)) (.var 5))))
      (e2 := .add (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))
        (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) fun v => by qring,
   RE.eqv [x.re, x.im, y.re, y.im, z.re, z.im]
      (e1 := .add (.mul (.add (.var 0) (.var 2)) (.var 5)) (.mul (.add (.var 1) (.var 3)) (.var 4)))
      (e2 := .add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))
        (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) fun v => by qring⟩

theorem mul_esum' (c : Cx) (b : Nat → Cx) : ∀ N, Eqv (c * esum b N) (esum (fun l => c * b l) N)
  | 0 => mul_zero_eqv _
  | N + 1 => eqv_trans (eqv_symm (cadd_alg _ _ _)) (add_respects (mul_esum' c b N) (eqv_refl _))

theorem esum_mul_esum (a b : Nat → Cx) (N : Nat) : ∀ M,
    Eqv (esum a M * esum b N) (esum (fun j => esum (fun l => a j * b l) N) M)
  | 0 => zero_mul_eqv _
  | M + 1 => eqv_trans (rdist_alg _ _ _) (add_respects (esum_mul_esum a b N M) (mul_esum' _ _ N))

theorem esum_respects' {f g : Nat → Cx} : ∀ {M : Nat}, (∀ j, j < M → Eqv (f j) (g j)) →
    Eqv (esum f M) (esum g M)
  | 0, _ => eqv_refl _
  | _ + 1, h => add_respects (esum_respects' fun j hj => h j (by omega)) (h _ (by omega))

theorem esum_delta (j : Nat) : ∀ M, j < M →
    Eqv (esum (fun l => if j = l then ofR (R.ofQ 1) else ofR (R.ofQ 0)) M) (ofR (R.ofQ 1))
  | 0, h => absurd h (Nat.not_lt_zero _)
  | M + 1, h => by
    change Eqv (esum _ M + (if j = M then ofR (R.ofQ 1) else ofR (R.ofQ 0))) _
    by_cases hj : j = M
    · rw [if_pos hj]
      have z : ∀ M', M' ≤ M → Eqv (esum (fun l => if j = l then ofR (R.ofQ 1) else ofR (R.ofQ 0)) M')
          (ofR (R.ofQ 0)) := by
        intro M' hM'
        induction M' with
        | zero => exact eqv_refl _
        | succ M'' ih =>
          change Eqv (esum _ M'' + (if j = M'' then ofR (R.ofQ 1) else ofR (R.ofQ 0))) _
          rw [if_neg (by omega)]
          exact eqv_trans (add_respects (ih (by omega)) (eqv_refl _)) (zero_add' _)
      exact eqv_trans (add_respects (z M (Nat.le_refl _)) (eqv_refl _)) (zero_add' _)
    · rw [if_neg hj]
      exact eqv_trans (eqv_symm (add_zero' _)) (esum_delta j M (by omega))

theorem esum_ones : ∀ M, Eqv (esum (fun _ => ofR (R.ofQ 1)) M) (ofR (R.ofQ (mq M)))
  | 0 => ⟨RE.eqv [] (e1 := .const 0) (e2 := .const (mq 0)) fun v => by qr2, R.eqv_refl _⟩
  | M + 1 => eqv_trans (add_respects (esum_ones M) (eqv_refl _))
      ⟨RE.eqv [] (e1 := .add (.const (mq M)) (.const 1)) (e2 := .const (mq (M + 1))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den,
            show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring,
        RE.eqv [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0) fun v => by qr2⟩

theorem fefc_uc (j l : Nat) :
    UC01 (fun u => fe j u * fc l u) (fun k => eeSω (j + l) 0 + (16 * (j + l) + 1) * (k + 1)) := by
  have hκ : R.Le (R.abs (R.ofQ (mq j) + -R.ofQ (mq l))) (R.ofQ (mq (j + l))) :=
    R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (abs_mq_R j) (abs_negmq_R l))
      (R.le_of_eqv (mq_add _ _)))
  exact uci_congr (eeS_uc hκ) fun u => eqv_symm (fefc j l u)

/-- **`∫₀¹ |Σ_{j<M} e(ju)|² du = M`.** -/
theorem int_FK (M : Nat) {ω : Nat → Nat} (hg : UC01 (fun u => FS M u * FSc M u) ω) :
    Eqv (int01 _ hg) (ofR (R.ofQ (mq M))) := by
  have hin : ∀ j, UC01 (fun u => esum (fun l => fe j u * fc l u) M)
      (ωsum (fun l => fun k => eeSω (j + l) 0 + (16 * (j + l) + 1) * (k + 1)) M) := fun j =>
    uc_esum (f := fun l u => fe j u * fc l u) (fun l => fefc_uc j l) M
  have hout := uc_esum (f := fun j u => esum (fun l => fe j u * fc l u) M) hin M
  have e1 := int01_congr hg hout fun u => esum_mul_esum (fun j => fe j u) (fun l => fc l u) M M
  have e2 := int01_esum (f := fun j u => esum (fun l => fe j u * fc l u) M) hin M
  refine eqv_trans e1 (eqv_trans e2 (eqv_trans (esum_respects' fun j hj => ?_) (esum_ones M)))
  refine eqv_trans (int01_esum (f := fun l u => fe j u * fc l u) (fun l => fefc_uc j l) M)
    (eqv_trans (esum_respects' fun l _ => ortho j l _) (esum_delta j M hj))

/-! ## `Σ · conj Σ = |Σ|²` -/

theorem fc_conj (l : Nat) (u : R) : Eqv (fc l u) (conj (fe l u)) := by
  refine eqv_trans (ee_trig _) (eqv_trans ?_ (eqv_symm (show Eqv (conj (fe l u))
    (conj ⟨R.cos (R.ofQ 2 * R.pi * (R.ofQ (mq l) * u)), R.sin (R.ofQ 2 * R.pi * (R.ofQ (mq l) * u))⟩)
    from ⟨(ee_trig _).1, R.neg_respects (ee_trig _).2⟩)))
  have hn : R.Eqv (R.ofQ 2 * R.pi * -(R.ofQ (mq l) * u)) (-(R.ofQ 2 * R.pi * (R.ofQ (mq l) * u))) :=
    RE.eqv [R.pi, R.ofQ (mq l) * u] (e1 := .mul (.mul (.const 2) (.var 0)) (.neg (.var 1)))
      (e2 := .neg (.mul (.mul (.const 2) (.var 0)) (.var 1))) fun v => by qring
  exact ⟨R.eqv_trans (R.cos_respects hn) (R.cos_neg _),
    R.eqv_trans (R.sin_respects hn) (R.sin_neg _)⟩

theorem conj_esum (f : Nat → Cx) : ∀ M, Eqv (conj (esum f M)) (esum (fun j => conj (f j)) M)
  | 0 => ⟨R.eqv_refl _, RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qr2⟩
  | M + 1 => eqv_trans (show Eqv (conj (esum f M + f M)) (conj (esum f M) + conj (f M)) from
      ⟨R.eqv_refl _, RE.eqv [(esum f M).im, (f M).im]
      (e1 := .neg (.add (.var 0) (.var 1))) (e2 := .add (.neg (.var 0)) (.neg (.var 1)))
      fun v => by qring⟩) (add_respects (conj_esum f M) (eqv_refl _))

theorem mul_conj_self (z : Cx) : Eqv (z * conj z) (ofR (normSq z)) :=
  ⟨RE.eqv [z.re, z.im] (e1 := .add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.neg (.var 1)))))
      (e2 := .add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) fun v => by qring,
   RE.eqv [z.re, z.im] (e1 := .add (.mul (.var 0) (.neg (.var 1))) (.mul (.var 1) (.var 0)))
      (e2 := .const 0) fun v => by qringc⟩

/-- `Σ_{j<M} e(ju) · Σ_{l<M} e(−lu) = K_M(u)`. -/
theorem FS_FSc (M : Nat) (u : R) : Eqv (FS M u * FSc M u) (ofR (FKr M u)) :=
  eqv_trans (mul_respects (eqv_refl _) (eqv_trans (esum_respects' fun l _ => fc_conj l u)
    (eqv_symm (conj_esum _ M)))) (mul_conj_self _)

/-! ## Data for the kernel -/

theorem esum_norm_c {f : Nat → Cx} {c : Nat} (hf : ∀ j, R.Le (norm (f j)) (R.ofQ (mq c))) :
    ∀ M, R.Le (norm (esum f M)) (R.ofQ (mq (M * c)))
  | 0 => R.le_trans (R.le_of_eqv (R.eqv_trans (norm_ofR _) R.abs_zero_eqv))
      (R.ofQ_le (ofInt_nonneg _))
  | M + 1 => R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (esum_norm_c hf M) (hf M))
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq (M * c))) (.const (mq c)))
        (e2 := .const (mq ((M + 1) * c))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, Int.natCast_mul]
          first | iring | (push_cast; iring))))

theorem fc_eq (l : Nat) (u : R) : Eqv (ee (-R.ofQ (mq l) * u)) (fc l u) :=
  ee_respects (RE.eqv [R.ofQ (mq l), u] (e1 := .mul (.neg (.var 0)) (.var 1))
    (e2 := .neg (.mul (.var 0) (.var 1))) fun v => by qring)

theorem FS_uc (M : Nat) :
    UC01 (FS M) (ωsum (fun j k => eeSω j 0 + (16 * j + 1) * (k + 1)) M) :=
  uc_esum (f := fun j u => fe j u) (fun j => eeS_uc (abs_mq_R j)) M

theorem FSc_uc (M : Nat) :
    UC01 (FSc M) (ωsum (fun l k => eeSω l 0 + (16 * l + 1) * (k + 1)) M) :=
  uc_esum (f := fun l u => fc l u) (fun l => uci_congr (eeS_uc (abs_negmq_R l)) (fc_eq l)) M

theorem FS_bd (M : Nat) (u : R) : R.Le (norm (FS M u)) (R.ofQ (mq (M * 2))) :=
  esum_norm_c (f := fun j => fe j u) (fun j => norm_ee_le _) M

theorem FSc_bd (M : Nat) (u : R) : R.Le (norm (FSc M u)) (R.ofQ (mq (M * 2))) :=
  esum_norm_c (f := fun l => fc l u) (fun l => norm_ee_le _) M

theorem FK_uc (M : Nat) : UC01 (fun u => FS M u * FSc M u) (fun k =>
    ωsum (fun j k => eeSω j 0 + (16 * j + 1) * (k + 1)) M ((M * 2) * (2 * k + 1 + 1)) +
    ωsum (fun l k => eeSω l 0 + (16 * l + 1) * (k + 1)) M ((M * 2) * (2 * k + 1 + 1))) :=
  uc_mul (FS_uc M) (FSc_uc M) (fun t _ => FS_bd M t) (fun t _ => FSc_bd M t)

/-! ## Fejér's theorem -/

theorem uc_clamp {g : R → Cx} {ω : Nat → Nat} (hg : UC01 g ω) :
    UC01 (fun u => g (R.clampQ 0 1 u)) ω := fun k x y _ _ h =>
  hg k _ _ (clamp01_abs x) (clamp01_abs y) (R.le_trans (R.abs_clampQ_sub _ _ x y) h)

/-- The middle constant `2B · 4(d+1)²`. -/
abbrev fejC (B d : Nat) : Nat := 2 * B * (4 * ((d + 1) * (d + 1)))

section
variable {H : R → Cx} {ωH : Nat → Nat} (hH : UC01 H ωH) {B : Nat}
  (hB : ∀ t, R.Le (R.abs t) (R.ofQ (mq 1)) → R.Le (norm (H t)) (R.ofQ (mq B)))
  (hper : Eqv (H (R.ofQ 1)) (H (R.ofQ 0)))

theorem abs01 : R.Le (R.abs (R.ofQ 0)) (R.ofQ (mq 1)) := R.abs_ofQ_le q_abs0
theorem abs11 : R.Le (R.abs (R.ofQ 1)) (R.ofQ (mq 1)) := R.abs_ofQ_le q_abs1

include hH hB hper in
/-- **The pointwise bound**: `‖(H(u) − H(0)) K_M(u)‖ ≤ K_M(u)/(k+1) + 8B(d+1)²`, `d = ω k + 1`. -/
theorem fejer_pt (k M : Nat) (u : R) :
    R.Le (norm ((H (R.clampQ 0 1 u) + -H (R.ofQ 0)) *
        (FS M (R.clampQ 0 1 u) * FSc M (R.clampQ 0 1 u))))
      (R.ofQ (invSucc k) * FKr M (R.clampQ 0 1 u) + R.ofQ (mq (fejC B (ωH k + 1)))) := by
  have hc0 := R.clampQ_lo 0 1 u
  have hc1 := R.clampQ_hi (show Q.Le 0 1 by unfold Q.Le; decide) u
  have hca := clamp01_abs u
  generalize R.clampQ 0 1 u = c at hc0 hc1 hca ⊢
  have hF0 := FKr_nonneg M c
  have hK : R.Eqv (norm (FS M c * FSc M c)) (FKr M c) :=
    R.eqv_trans (norm_respects (FS_FSc M c)) (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg hF0))
  have hX0 := norm_nonneg (H c + -H (R.ofQ 0))
  have hC0 : R.Le (R.ofQ 0) (R.ofQ (mq (fejC B (ωH k + 1)))) := R.ofQ_le (ofInt_nonneg _)
  have hε0 : R.Le (R.ofQ 0) (R.ofQ (invSucc k)) := R.ofQ_le (invSucc_nonneg _)
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_left' hX0 (R.le_of_eqv hK)) ?_)
  have small : R.Le (norm (H c + -H (R.ofQ 0))) (R.ofQ (invSucc k)) →
      R.Le (norm (H c + -H (R.ofQ 0)) * (FKr M c)) (R.ofQ (invSucc k) * (FKr M c) + R.ofQ (mq (fejC B (ωH k + 1)))) :=
    fun hX => R.le_trans (R.mul_le_mul_nonneg hX hF0) (R.le_trans (R.le_of_eqv (RE.eqv
      [R.ofQ (invSucc k) * (FKr M c)] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qringc))
      (R.add_le_add (R.le_refl _) hC0))
  have hδ : Q.Le (invSucc (ωH k + 1)) (invSucc (ωH k)) := invSucc_anti (Nat.le_succ _)
  refine R.le_cases (c + -R.ofQ (invSucc (ωH k + 1))) (fun hA => small ?_) (fun hB' => ?_)
  · -- `c ≤ δ`
    refine hH k c (R.ofQ 0) hca abs01 (R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects
      (RE.eqv [c] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by qringc))
      (R.abs_of_nonneg hc0))) (R.le_trans (R.le_of_sub_nonpos' hA) (R.ofQ_le hδ)))
  · refine R.le_cases (c + -(R.ofQ 1 + -R.ofQ (invSucc (ωH k + 1)))) (fun hB1 => ?_)
      (fun hB2 => small ?_)
    · -- the middle
      have hF := FKr_le (d := ωH k + 1) (by omega) M (R.ge_of_sub_nonneg' hB') (R.le_of_sub_nonpos' hB1)
      have hX : R.Le (norm (H c + -H (R.ofQ 0))) (R.ofQ (mq (2 * B))) :=
        R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (hB c hca)
          (R.le_of_eqv_of_le (norm_neg _) (hB _ abs01))) (R.le_of_eqv (RE.eqv []
            (e1 := .add (.const (mq B)) (.const (mq B))) (e2 := .const (mq (2 * B))) fun v => by
              simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den,
                Int.natCast_mul]; first | iring | (push_cast; iring))))
      refine R.le_trans (rmul_le2 hX hF (R.ofQ_le (ofInt_nonneg _)) hF0) (R.le_trans
        (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (2 * B)))
          (.const (mq (4 * ((ωH k + 1 + 1) * (ωH k + 1 + 1))))))
          (e2 := .const (mq (fejC B (ωH k + 1)))) fun v => by
            simp only [RE.ev]; unfold fejC Q.Eqv mq ofInt; simp only [mul_num, mul_den,
              Int.natCast_mul]; first | iring | (push_cast; iring)))
        (R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (invSucc k) * (FKr M c)] (e1 := .const (mq (fejC B (ωH k + 1))))
          (e2 := .add (.const 0) (.const (mq (fejC B (ωH k + 1))))) fun v => by qringc))
          (R.add_le_add (R.mul_nonneg hε0 hF0) (R.le_refl _))))
    · -- `c ≥ 1 − δ`: compare with `H(1) = H(0)`
      have hd1 : R.Le (R.abs (c + -R.ofQ 1)) (R.ofQ (invSucc (ωH k))) := by
        refine R.abs_le_of_both (R.le_trans (R.add_le_add hc1 (R.le_refl _)) (R.le_trans
          (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.neg (.const 1))) (e2 := .const 0)
            fun v => by qr2)) (R.ofQ_le (invSucc_nonneg _)))) ?_
        have h := R.ge_of_sub_nonneg' hB2
        refine R.le_trans (R.le_of_eqv (RE.eqv [c] (e1 := .neg (.add (.var 0) (.neg (.const 1))))
          (e2 := .add (.const 1) (.neg (.var 0))) fun v => by qring)) (R.le_trans (R.add_le_add
            (R.le_refl _) (R.neg_le_neg h)) (R.le_trans (R.le_of_eqv (RE.eqv []
              (e1 := .add (.const 1) (.neg (.add (.const 1) (.neg (.const (invSucc (ωH k + 1)))))))
              (e2 := .const (invSucc (ωH k + 1))) fun v => by qr2)) (R.ofQ_le hδ)))
      exact R.le_of_eqv_of_le (norm_respects (add_respects (eqv_refl _) (neg_respects
        (eqv_symm hper)))) (hH k c (R.ofQ 1) hca abs11 hd1)

end

theorem uc01_respects {g : R → Cx} {ω : Nat → Nat} (hg : UC01 g ω) {x y : R}
    (hx : R.Le (R.abs x) (R.ofQ (mq 1))) (hy : R.Le (R.abs y) (R.ofQ (mq 1))) (h : R.Eqv x y) :
    Eqv (g x) (g y) := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 1) fun k => ?_)
  have hxy : R.Le (R.abs (x + -y)) (R.ofQ (invSucc (ω k))) :=
    R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects (R.eqv_trans (R.add_respects h
      (R.eqv_refl _)) (R.add_neg_eqv y))) R.abs_zero_eqv)) (R.ofQ_le (invSucc_nonneg _))
  exact R.le_trans (hg k x y hx hy hxy) (R.le_of_eqv (RE.eqv []
    (e1 := .const (invSucc k)) (e2 := .add (.const 0) (.const (ofInt ((1 : Nat) : Int) * invSucc k)))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv ofInt invSucc
      simp only [add_num, add_den, mul_num, mul_den, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)))

theorem FS_respects (M : Nat) {x y : R} (h : R.Eqv x y) : Eqv (FS M x) (FS M y) :=
  esum_respects' fun _ _ => ee_respects (R.mul_respects (R.eqv_refl _) h)

theorem FSc_respects (M : Nat) {x y : R} (h : R.Eqv x y) : Eqv (FSc M x) (FSc M y) :=
  esum_respects' fun _ _ => ee_respects (R.neg_respects (R.mul_respects (R.eqv_refl _) h))

theorem fej_alg (A B K : Cx) : Eqv (A * K + -(B * K)) ((A + -B) * K) :=
  ⟨RE.eqv [A.re, A.im, B.re, B.im, K.re, K.im]
      (e1 := .add (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))
        (.neg (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))))
      (e2 := .add (.mul (.add (.var 0) (.neg (.var 2))) (.var 4))
        (.neg (.mul (.add (.var 1) (.neg (.var 3))) (.var 5)))) fun v => by qring,
   RE.eqv [A.re, A.im, B.re, B.im, K.re, K.im]
      (e1 := .add (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))
        (.neg (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))
      (e2 := .add (.mul (.add (.var 0) (.neg (.var 2))) (.var 5))
        (.mul (.add (.var 1) (.neg (.var 3))) (.var 4))) fun v => by qring⟩

section
variable {H : R → Cx} {ωH : Nat → Nat} (hH : UC01 H ωH) {B : Nat}
  (hB : ∀ t, R.Le (R.abs t) (R.ofQ (mq 1)) → R.Le (norm (H t)) (R.ofQ (mq B)))
  (hper : Eqv (H (R.ofQ 1)) (H (R.ofQ 0)))

include hH hB hper in
/-- **Fejér's theorem** at `0`: `‖∫₀¹ H K_M − M H(0)‖ ≤ 2(M/(k+1) + 8B(d+1)²)`, `d = ω k + 1`. -/
theorem fejer (k M : Nat) {ω : Nat → Nat} (hG : UC01 (fun u => H u * (FS M u * FSc M u)) ω) :
    R.Le (norm (int01 _ hG + -(ofR (R.ofQ (mq M)) * H (R.ofQ 0))))
      (R.ofQ (mq 2) * (R.ofQ (invSucc k) * R.ofQ (mq M) + R.ofQ (mq (fejC B (ωH k + 1))))) := by
  have hKc := uc_clamp (FK_uc M)
  have hHc := uc_clamp hH
  have bH : ∀ t, R.Le (R.abs t) (R.ofQ (mq 1)) → R.Le (norm (H (R.clampQ 0 1 t))) (R.ofQ (mq B)) :=
    fun t _ => hB _ (clamp01_abs t)
  have bK : ∀ t, R.Le (R.abs t) (R.ofQ (mq 1)) →
      R.Le (norm (FS M (R.clampQ 0 1 t) * FSc M (R.clampQ 0 1 t))) (R.ofQ (mq (M * 2 * (M * 2)))) :=
    fun t _ => bd_mul (FS_bd M _) (FSc_bd M _)
  have hHK := uc_mul hHc hKc bH bK
  have hH0K := uci_cmul (H (R.ofQ 0)) hKc
  have hnH0K := uc_neg hH0K
  have hφ := uc_add hHK hnH0K
  have cl : ∀ q : Q, Q.Le 0 q → Q.Le q 1 → R.Eqv (R.ofQ q) (R.clampQ 0 1 (R.ofQ q)) :=
    fun q h0 h1 => R.eqv_symm (clamp_self h0 h1)
  have qabs : ∀ q : Q, Q.Le 0 q → Q.Le q 1 → R.Le (R.abs (R.ofQ q)) (R.ofQ (mq 1)) := fun q h0 h1 =>
    R.abs_ofQ_le (qabs_le h0 (Q.le_trans h1 (by unfold Q.Le mq ofInt; decide)))
  have e1 : Eqv (int01 _ hG) (int01 _ hHK) :=
    intI_congr_on hG hHK q_abs0 q_abs1 q_abs0 q_abs1 (by unfold Q.Le; decide) fun q h0 h1 =>
      mul_respects (uc01_respects hH (qabs q h0 h1) (clamp01_abs _) (cl q h0 h1))
        (mul_respects (FS_respects M (cl q h0 h1)) (FSc_respects M (cl q h0 h1)))
  have eK : Eqv (int01 _ hKc) (ofR (R.ofQ (mq M))) :=
    eqv_trans (intI_congr_on hKc (FK_uc M) q_abs0 q_abs1 q_abs0 q_abs1 (by unfold Q.Le; decide)
      fun q h0 h1 => mul_respects (FS_respects M (R.eqv_symm (cl q h0 h1)))
        (FSc_respects M (R.eqv_symm (cl q h0 h1)))) (int_FK M (FK_uc M))
  have e3 := int01_cmul (H (R.ofQ 0)) hKc hH0K
  have e4 := int01_add hHK hnH0K hφ
  have e5 := int01_neg hH0K hnH0K
  have hM : Eqv (ofR (R.ofQ (mq M)) * H (R.ofQ 0)) (int01 _ hH0K) :=
    eqv_trans (mul_comm _ _) (eqv_trans (mul_respects (eqv_refl _) (eqv_symm eK)) (eqv_symm e3))
  have hmain : Eqv (int01 _ hG + -(ofR (R.ofQ (mq M)) * H (R.ofQ 0))) (int01 _ hφ) :=
    eqv_trans (add_respects e1 (neg_respects hM)) (eqv_symm (eqv_trans e4
      (add_respects (eqv_refl _) e5)))
  -- the comparison function `ε K + C`
  have hεK := uci_cmul (ofR (R.ofQ (invSucc k))) hKc
  have hGg := uc_add hεK (uc_const (ofR (R.ofQ (mq (fejC B (ωH k + 1))))))
  have eG : R.Eqv (int01 _ hGg).re (R.ofQ (invSucc k) * R.ofQ (mq M) + R.ofQ (mq (fejC B (ωH k + 1)))) :=
    (eqv_trans (int01_add hεK (uc_const _) hGg) (add_respects (eqv_trans (int01_cmul _ hKc hεK)
      (mul_respects (eqv_refl _) eK)) (int01_const _ _))).1 |> fun h => R.eqv_trans h
      (RE.eqv [] (e1 := .add (.add (.mul (.const (invSucc k)) (.const (mq M)))
        (.neg (.mul (.const 0) (.const 0)))) (.const (mq (fejC B (ωH k + 1)))))
        (e2 := .add (.mul (.const (invSucc k)) (.const (mq M))) (.const (mq (fejC B (ωH k + 1)))))
        fun v => by qringc)
  have pt : ∀ y, R.Le (norm (H (R.clampQ 0 1 y) * (FS M (R.clampQ 0 1 y) * FSc M (R.clampQ 0 1 y)) +
      -(H (R.ofQ 0) * (FS M (R.clampQ 0 1 y) * FSc M (R.clampQ 0 1 y))))) (ofR (R.ofQ (invSucc k)) *
        (FS M (R.clampQ 0 1 y) * FSc M (R.clampQ 0 1 y)) + ofR (R.ofQ (mq (fejC B (ωH k + 1))))).re := by
    intro y
    have hre : R.Eqv (FS M (R.clampQ 0 1 y) * FSc M (R.clampQ 0 1 y)).re (FKr M (R.clampQ 0 1 y)) :=
      (FS_FSc M _).1
    refine R.le_of_eqv_of_le (norm_respects (fej_alg _ _ _)) (R.le_trans (fejer_pt hH hB hper k M y)
      (R.le_of_eqv ?_))
    generalize FS M (R.clampQ 0 1 y) * FSc M (R.clampQ 0 1 y) = Kz at hre
    refine R.eqv_symm (R.eqv_trans (RE.eqv [Kz.re, Kz.im]
      (e1 := .add (.add (.mul (.const (invSucc k)) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
        (.const (mq (fejC B (ωH k + 1)))))
      (e2 := .add (.mul (.const (invSucc k)) (.var 0)) (.const (mq (fejC B (ωH k + 1)))))
      fun v => by qringc) (R.add_respects (R.mul_respects (R.eqv_refl _) hre) (R.eqv_refl _)))
  have cre := R.integral_abs_le_int (reUC hφ) (reUC hGg)
    (fun y _ => R.le_trans (abs_re_le _) (pt y)) (by unfold Q.Le; decide) q_abs0 q_abs1
  have cim := R.integral_abs_le_int (imUC hφ) (reUC hGg)
    (fun y _ => R.le_trans (abs_im_le _) (pt y)) (by unfold Q.Le; decide) q_abs0 q_abs1
  refine R.le_of_eqv_of_le (norm_respects hmain) (R.le_trans (R.add_le_add cre cim) ?_)
  refine R.le_of_eqv (R.eqv_trans (R.add_respects eG eG) ?_)
  exact RE.eqv [R.ofQ (invSucc k) * R.ofQ (mq M) + R.ofQ (mq (fejC B (ωH k + 1)))]
    (e1 := .add (.var 0) (.var 0)) (e2 := .mul (.const (mq 2)) (.var 0)) fun v => by
      simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt
      simp only [add_num, add_den, mul_num, mul_den]; first | iring | (push_cast; iring)

end

end Cx

end TDLean.Constructive

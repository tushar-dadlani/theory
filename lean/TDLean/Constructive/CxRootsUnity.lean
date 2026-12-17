/-
  TDLean.Constructive.CxRootsUnity -- **`2^m`-th roots of unity and discrete orthogonality**, toward
  Borel–Carathéodory by finite sums.

  `ω_m = e(1/2^m)` (`Cx.ωm`) satisfies `ω_{m+1}² = ω_m` and `ω_1 = −1`, hence `ω_{m+1}^{2^m} = −1` and
  `ω_m^{2^m} = 1`.  From `Σ_{j<2M} zʲ = (Σ_{j<M} zʲ)(1 + z^M)` and induction on `m`:
  **`Σ_{j<2^m} ω_m^{nj} = 0` unless `2^m ∣ n`** (`Cx.dft_zero`), and `= 2^m` if it does (`Cx.dft_full`).
  Also `conj(ω_m^t) = ω_m^{t(2^m−1)}` (`Cx.conj_ωpow`) and `|Re ω_m^t|, |Im ω_m^t| ≤ 1` (`Cx.ωpow_re_le`).
  All exact algebra: no division by `ω^n − 1`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLogPoly
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem ru_assoc (A B z : Cx) : Eqv ((A * B) * z) (A * (B * z)) :=
  ⟨RE.eqv [A.re, A.im, B.re, B.im, z.re, z.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5)))))
    (e2 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))))) fun v => by first | qr2 | qrh2 | qringc,
  RE.eqv [A.re, A.im, B.re, B.im, z.re, z.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 5)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4))))
    (e2 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))))) fun v => by first | qr2 | qrh2 | qringc⟩
theorem ru_sq (z : Cx) : Eqv ((ofR (R.ofQ 1) * z) * z) (z * z) :=
  ⟨RE.eqv [z.re, z.im]
    (e1 := (.add (.mul (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.var 0)) (.neg (.mul (.add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0))) (.var 1)))))
    (e2 := (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1))))) fun v => by first | qr2 | qrh2 | qringc,
  RE.eqv [z.re, z.im]
    (e1 := (.add (.mul (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.var 1)) (.mul (.add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0))) (.var 0))))
    (e2 := (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0)))) fun v => by first | qr2 | qrh2 | qringc⟩
theorem ru_fac (S P : Cx) : Eqv (S + P * S) (S * (ofR (R.ofQ 1) + P)) :=
  ⟨RE.eqv [S.re, S.im, P.re, P.im]
    (e1 := (.add (.var 0) (.add (.mul (.var 2) (.var 0)) (.neg (.mul (.var 3) (.var 1))))))
    (e2 := (.add (.mul (.var 0) (.add (.const 1) (.var 2))) (.neg (.mul (.var 1) (.add (.const 0) (.var 3)))))) fun v => by first | qr2 | qrh2 | qringc,
  RE.eqv [S.re, S.im, P.re, P.im]
    (e1 := (.add (.var 1) (.add (.mul (.var 2) (.var 1)) (.mul (.var 3) (.var 0)))))
    (e2 := (.add (.mul (.var 0) (.add (.const 0) (.var 3))) (.mul (.var 1) (.add (.const 1) (.var 2))))) fun v => by first | qr2 | qrh2 | qringc⟩
theorem ru_nn : Eqv ((-ofR (R.ofQ 1)) * (-ofR (R.ofQ 1))) (ofR (R.ofQ 1)) :=
  ⟨RE.eqv []
    (e1 := (.add (.mul (.neg (.const 1)) (.neg (.const 1))) (.neg (.mul (.neg (.const 0)) (.neg (.const 0))))))
    (e2 := (.const 1)) fun v => by first | qr2 | qrh2 | qringc,
  RE.eqv []
    (e1 := (.add (.mul (.neg (.const 1)) (.neg (.const 0))) (.mul (.neg (.const 0)) (.neg (.const 1)))))
    (e2 := (.const 0)) fun v => by first | qr2 | qrh2 | qringc⟩
theorem ru_nnn : Eqv (((-ofR (R.ofQ 1)) * (-ofR (R.ofQ 1))) * (-ofR (R.ofQ 1))) (-ofR (R.ofQ 1)) :=
  ⟨RE.eqv []
    (e1 := (.add (.mul (.add (.mul (.neg (.const 1)) (.neg (.const 1))) (.neg (.mul (.neg (.const 0)) (.neg (.const 0))))) (.neg (.const 1))) (.neg (.mul (.add (.mul (.neg (.const 1)) (.neg (.const 0))) (.mul (.neg (.const 0)) (.neg (.const 1)))) (.neg (.const 0))))))
    (e2 := (.neg (.const 1))) fun v => by first | qr2 | qrh2 | qringc,
  RE.eqv []
    (e1 := (.add (.mul (.add (.mul (.neg (.const 1)) (.neg (.const 1))) (.neg (.mul (.neg (.const 0)) (.neg (.const 0))))) (.neg (.const 0))) (.mul (.add (.mul (.neg (.const 1)) (.neg (.const 0))) (.mul (.neg (.const 0)) (.neg (.const 1)))) (.neg (.const 1)))))
    (e2 := (.neg (.const 0))) fun v => by first | qr2 | qrh2 | qringc⟩
theorem ru_1m1 : Eqv (ofR (R.ofQ 1) + -ofR (R.ofQ 1)) (ofR (R.ofQ 0)) :=
  ⟨RE.eqv []
    (e1 := (.add (.const 1) (.neg (.const 1))))
    (e2 := (.const 0)) fun v => by first | qr2 | qrh2 | qringc,
  RE.eqv []
    (e1 := (.add (.const 0) (.neg (.const 0))))
    (e2 := (.const 0)) fun v => by first | qr2 | qrh2 | qringc⟩
theorem ru_conjmul (A z : Cx) : Eqv (conj (A * z)) (conj A * conj z) :=
  ⟨RE.eqv [A.re, A.im, z.re, z.im]
    (e1 := (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))))
    (e2 := (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.neg (.var 1)) (.neg (.var 3)))))) fun v => by first | qr2 | qrh2 | qringc,
  RE.eqv [A.re, A.im, z.re, z.im]
    (e1 := (.neg (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))))
    (e2 := (.add (.mul (.var 0) (.neg (.var 3))) (.mul (.neg (.var 1)) (.var 2)))) fun v => by first | qr2 | qrh2 | qringc⟩
theorem ru_conj1 : Eqv (conj (ofR (R.ofQ 1))) (ofR (R.ofQ 1)) :=
  ⟨RE.eqv []
    (e1 := (.const 1))
    (e2 := (.const 1)) fun v => by first | qr2 | qrh2 | qringc,
  RE.eqv []
    (e1 := (.neg (.const 0)))
    (e2 := (.const 0)) fun v => by first | qr2 | qrh2 | qringc⟩
theorem ru_m1 (X : Cx) : Eqv X (X * ofR (R.ofQ 1)) :=
  ⟨RE.eqv [X.re, X.im]
    (e1 := (.var 0))
    (e2 := (.add (.mul (.var 0) (.const 1)) (.neg (.mul (.var 1) (.const 0))))) fun v => by first | qr2 | qrh2 | qringc,
  RE.eqv [X.re, X.im]
    (e1 := (.var 1))
    (e2 := (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 1)))) fun v => by first | qr2 | qrh2 | qringc⟩
theorem ru_rot (e P w : Cx) : Eqv (e * (P * w)) (P * (e * w)) :=
  ⟨RE.eqv [e.re, e.im, P.re, P.im, w.re, w.im]
    (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))))
    (e2 := (.add (.mul (.var 2) (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))) (.neg (.mul (.var 3) (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))))))) fun v => by first | qr2 | qrh2 | qringc,
  RE.eqv [e.re, e.im, P.re, P.im, w.re, w.im]
    (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))))
    (e2 := (.add (.mul (.var 2) (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))) (.mul (.var 3) (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))))) fun v => by first | qr2 | qrh2 | qringc⟩

theorem pow_addN (z : Cx) (a : Nat) : ∀ b, Eqv (pow z (a + b)) (pow z a * pow z b)
  | 0 => eqv_symm (mul_one_eqv _)
  | b + 1 => eqv_trans (mul_respects (pow_addN z a b) (eqv_refl _)) (ru_assoc _ _ _)

theorem pow_mulN (z : Cx) (a : Nat) : ∀ b, Eqv (pow z (a * b)) (pow (pow z a) b)
  | 0 => eqv_refl _
  | b + 1 => eqv_trans (pow_addN z (a * b) a) (mul_respects (pow_mulN z a b) (eqv_refl _))

/-- `1/2^m`. -/
abbrev hpw2 (m : Nat) : Q := qpw (invSucc 1) m

/-- **`ω_m = e(1/2^m)`**. -/
abbrev ωm (m : Nat) : Cx := ee (R.ofQ (hpw2 m))

theorem ωm_sq (m : Nat) : Eqv (pow (ωm (m + 1)) 2) (ωm m) :=
  eqv_trans (ru_sq _) (eqv_trans (ee_add _ _) (ee_respects (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by
    unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, hpw2, qpw, invSucc]; first | iring | (push_cast; iring))))))

theorem ωm_one : Eqv (ωm 1) (-ofR (R.ofQ 1)) := by
  have h : R.Eqv (R.ofQ 2 * R.pi * R.ofQ (hpw2 1)) R.pi :=
    RE.eqv [R.pi] (e1 := .mul (.mul (.const 2) (.var 0)) (.const (hpw2 1))) (e2 := .var 0) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, hpw2, qpw, invSucc,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
        show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)
  refine eqv_trans (ee_trig _) ⟨R.eqv_trans (R.cos_respects h) R.cos_pi, R.eqv_trans (R.sin_respects h)
    (R.eqv_trans R.sin_pi (RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun v => by
      first | qr2 | qrh2 | qringc))⟩

theorem ωm_half : ∀ m, Eqv (pow (ωm (m + 1)) (2 ^ m)) (-ofR (R.ofQ 1))
  | 0 => eqv_trans (one_mul_eqv' _) ωm_one
  | m + 1 => by
    rw [show 2 ^ (m + 1) = 2 * 2 ^ m by rw [Nat.pow_succ, Nat.mul_comm]]
    exact eqv_trans (pow_mulN _ 2 _) (eqv_trans (pow_respects (ωm_sq (m + 1)) _) (ωm_half m))

theorem ωm_period : ∀ m, Eqv (pow (ωm m) (2 ^ m)) (ofR (R.ofQ 1))
  | 0 => eqv_trans (one_mul_eqv' _) ee_one
  | m + 1 => by
    rw [← two_pow_add]
    exact eqv_trans (pow_addN _ _ _) (eqv_trans (mul_respects (ωm_half m) (ωm_half m)) ru_nn)

theorem geo_dbl (z : Cx) (M : Nat) :
    Eqv (esum (pow z) (M + M)) (esum (pow z) M * (ofR (R.ofQ 1) + pow z M)) :=
  eqv_trans (esum_add (pow z) M M) (eqv_trans (add_respects (eqv_refl _) (eqv_trans
    (esum_respects' (fun t _ => pow_addN z M t)) (eqv_symm (mul_esum' _ _ M)))) (ru_fac _ _))

theorem pow_neg_one_odd : ∀ k, Eqv (pow (-ofR (R.ofQ 1)) (2 * k + 1)) (-ofR (R.ofQ 1))
  | 0 => one_mul_eqv' _
  | k + 1 => eqv_trans (ru_assoc _ _ _) (eqv_trans (mul_respects (pow_neg_one_odd k) ru_nn) (eqv_symm (ru_m1 _)))

theorem esum_zero_of {f : Nat → Cx} {M : Nat} (h : ∀ j, j < M → Eqv (f j) (ofR (R.ofQ 0))) :
    Eqv (esum f M) (ofR (R.ofQ 0)) :=
  eqv_trans (esum_respects' h) (esum_zero (fun _ _ => eqv_refl _) M (Nat.le_refl _))

/-- **Discrete orthogonality**: `Σ_{j<2^m} ω_m^{nj} = 0` unless `2^m ∣ n`. -/
theorem dft_zero : ∀ m n, ¬ (2 ^ m ∣ n) → Eqv (esum (fun j => pow (ωm m) (n * j)) (2 ^ m)) (ofR (R.ofQ 0))
  | 0, n, h => absurd (Nat.one_dvd n) h
  | m + 1, n, h => by
    refine eqv_trans (esum_respects' (fun j _ => pow_mulN _ n j)) ?_
    rw [← two_pow_add]
    refine eqv_trans (geo_dbl _ _) ?_
    obtain ⟨n', hn | hn⟩ : ∃ n', n = 2 * n' ∨ n = 2 * n' + 1 := ⟨n / 2, by omega⟩
    · have h' : ¬ 2 ^ m ∣ n' := fun hd => h (by
        rw [hn, Nat.pow_succ, Nat.mul_comm (2 ^ m) 2]; exact Nat.mul_dvd_mul_left 2 hd)
      subst hn
      have e : ∀ j, j < 2 ^ m → Eqv (pow (pow (ωm (m + 1)) (2 * n')) j) (pow (ωm m) (n' * j)) := fun j _ =>
        eqv_trans (pow_respects (eqv_trans (pow_mulN _ 2 n') (pow_respects (ωm_sq m) n')) j)
          (eqv_symm (pow_mulN _ n' j))
      exact eqv_trans (mul_respects (eqv_trans (esum_respects' e) (dft_zero m n' h')) (eqv_refl _))
        (zero_mul_eqv _)
    · subst hn
      have e : Eqv (pow (pow (ωm (m + 1)) (2 * n' + 1)) (2 ^ m)) (-ofR (R.ofQ 1)) := by
        refine eqv_trans (eqv_symm (pow_mulN _ _ _)) ?_
        rw [Nat.mul_comm]
        exact eqv_trans (pow_mulN _ _ _) (eqv_trans (pow_respects (ωm_half m) _) (pow_neg_one_odd n'))
      exact eqv_trans (mul_respects (eqv_refl _) (eqv_trans (add_respects (eqv_refl _) e) ru_1m1))
        (mul_zero_eqv _)

theorem esum_cones : ∀ M, Eqv (esum (fun _ => ofR (R.ofQ 1)) M) (ofR (R.ofQ (mq M)))
  | 0 => ⟨RE.eqv [] (e1 := .const 0) (e2 := .const (mq 0)) fun v => by first | qr2 | qrh2 | qringc,
      R.eqv_refl _⟩
  | M + 1 => eqv_trans (add_respects (esum_cones M) (eqv_refl _))
      ⟨R.eqv_trans R.ofQ_add (R.ofQ_eqv (by unfold Q.Eqv mq ofInt; simp only [add_num, add_den,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring))),
       RE.eqv [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0) fun v => by first | qr2 | qrh2 | qringc⟩

theorem pow_one_base : ∀ n, Eqv (pow (ofR (R.ofQ 1)) n) (ofR (R.ofQ 1))
  | 0 => eqv_refl _
  | n + 1 => eqv_trans (mul_respects (pow_one_base n) (eqv_refl _)) (mul_one_eqv _)

/-- `Σ_{j<2^m} ω_m^{nj} = 2^m` when `2^m ∣ n`. -/
theorem dft_full {m n : Nat} (h : 2 ^ m ∣ n) :
    Eqv (esum (fun j => pow (ωm m) (n * j)) (2 ^ m)) (ofR (R.ofQ (mq (2 ^ m)))) := by
  obtain ⟨c, rfl⟩ := h
  refine eqv_trans (esum_respects' (fun j _ => ?_)) (esum_cones _)
  rw [Nat.mul_assoc]
  exact eqv_trans (pow_mulN _ _ _) (eqv_trans (pow_respects (ωm_period m) _) (pow_one_base _))

theorem conj_pow (z : Cx) : ∀ t, Eqv (conj (pow z t)) (pow (conj z) t)
  | 0 => ru_conj1
  | t + 1 => eqv_trans (ru_conjmul _ _) (mul_respects (conj_pow z t) (eqv_refl _))

theorem conj_ee (x : R) : Eqv (conj (ee x)) (ee (-x)) := by
  have h : R.Eqv (R.ofQ 2 * R.pi * -x) (-(R.ofQ 2 * R.pi * x)) :=
    RE.eqv [R.pi, x] (e1 := .mul (.mul (.const 2) (.var 0)) (.neg (.var 1)))
      (e2 := .neg (.mul (.mul (.const 2) (.var 0)) (.var 1))) fun v => by qr2
  have t1 := ee_trig x
  have t2 := ee_trig (-x)
  exact ⟨R.eqv_trans t1.1 (R.eqv_symm (R.eqv_trans t2.1 (R.eqv_trans (R.cos_respects h) (R.cos_neg _)))),
    R.eqv_trans (R.neg_respects t1.2) (R.eqv_symm (R.eqv_trans t2.2 (R.eqv_trans (R.sin_respects h) (R.sin_neg _))))⟩

theorem conj_ωm (m : Nat) : Eqv (conj (ωm m)) (pow (ωm m) (2 ^ m - 1)) := by
  have hp : Eqv (pow (ωm m) (2 ^ m - 1) * ωm m) (ofR (R.ofQ 1)) := by
    have e : 2 ^ m - 1 + 1 = 2 ^ m := Nat.sub_add_cancel (Nat.one_le_two_pow)
    have := ωm_period m
    rw [← e] at this
    exact this
  have hc : Eqv (ee (-R.ofQ (hpw2 m)) * ωm m) (ofR (R.ofQ 1)) :=
    eqv_trans (ee_add _ _) (eqv_trans (ee_respects (RE.eqv [R.ofQ (hpw2 m)] (e1 := .add (.neg (.var 0)) (.var 0))
      (e2 := .const 0) fun v => by qringc)) ee_zero)
  refine eqv_trans (conj_ee _) (eqv_trans (ru_m1 _) (eqv_trans (mul_respects (eqv_refl _) (eqv_symm hp))
    (eqv_trans (ru_rot _ _ _) (eqv_trans (mul_respects (eqv_refl _) hc) (mul_one_eqv _)))))

/-- **`conj(ω_m^t) = ω_m^{t(2^m − 1)}`**. -/
theorem conj_ωpow (m t : Nat) : Eqv (conj (pow (ωm m) t)) (pow (ωm m) (t * (2 ^ m - 1))) := by
  rw [Nat.mul_comm]
  exact eqv_trans (conj_pow _ t) (eqv_trans (pow_respects (conj_ωm m) t) (eqv_symm (pow_mulN _ _ _)))

theorem ωpow_re_le (m t : Nat) : R.Le (R.abs (pow (ωm m) t).re) (R.ofQ 1) :=
  R.le_of_eqv_of_le (R.abs_respects (R.eqv_trans (pow_ee _ t).1 (ee_trig _).1)) (R.abs_cos_le_one _)

theorem ωpow_im_le (m t : Nat) : R.Le (R.abs (pow (ωm m) t).im) (R.ofQ 1) :=
  R.le_of_eqv_of_le (R.abs_respects (R.eqv_trans (pow_ee _ t).2 (ee_trig _).2)) (R.abs_sin_le_one _)

end Cx

end TDLean.Constructive

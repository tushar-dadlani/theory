/-
  TDLean.PureReal.CRootsUnity308 -- **H352: roots of unity of order `2^m` and discrete orthogonality, with no axioms
  at all** (the parts of `TDLean.Constructive.CxRootsUnity` that the Hurwitz chain uses): `ω_m = e(1/2^m)` with
  `ω_{m+1}² = ω_m`, `ω_{m+1}^{2^m} = −1`, `ω_m^{2^m} = 1` (`C.ωm_period`); **discrete orthogonality**
  `Σ_{j<2^m} ω_m^{nj} = 0` unless `2^m ∣ n` (`C.dft_zero`) and `= 2^m` when `2^m ∣ n` (`C.dft_full`); and
  `conj(ω_m^t) = ω_m^{t(2^m − 1)}` (`C.conj_ωpow`). The parity split and `2^m − 1 + 1 = 2^m` are proved by structural
  recursion (the library lemmas carry `propext`).

  Guards: `TDLean/Audit/PureRealWave452.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CLogPoly308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-- Every natural number is `2k` or `2k + 1`. -/
theorem ru_parity : ∀ n : Nat, ∃ k, n = 2 * k ∨ n = 2 * k + 1
  | 0 => ⟨0, Or.inl rfl⟩
  | n + 1 => match ru_parity n with
    | ⟨k, Or.inl h⟩ => ⟨k, Or.inr (congrArg (· + 1) h)⟩
    | ⟨k, Or.inr h⟩ => ⟨k + 1, Or.inl ((congrArg (· + 1) h).trans (by nring))⟩

theorem ru_sub1 : ∀ n : Nat, 1 ≤ n → n - 1 + 1 = n
  | 0, h => absurd h (by decide)
  | _ + 1, _ => rfl

theorem ru_two_pow_pos : ∀ m : Nat, 1 ≤ 2 ^ m
  | 0 => Nat.le_refl 1
  | m + 1 => Nat.le_trans (ru_two_pow_pos m) (Nat.le_trans (Nat.le_add_right (2 ^ m) (2 ^ m))
      (Nat.le_of_eq (Nat.mul_two (2 ^ m)).symm))

theorem ru_assoc (A B z : C) : Eqv ((A * B) * z) (A * (B * z)) :=
  ⟨RE.eqvQ [A.re, A.im, B.re, B.im, z.re, z.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5)))))
    (e2 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))))) (by decide +kernel),
  RE.eqvQ [A.re, A.im, B.re, B.im, z.re, z.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 5)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4))))
    (e2 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))))) (by decide +kernel)⟩
theorem ru_sq (z : C) : Eqv ((ofR (R.ofQ 1) * z) * z) (z * z) :=
  ⟨RE.eqvQ [z.re, z.im]
    (e1 := (.add (.mul (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.var 0)) (.neg (.mul (.add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0))) (.var 1)))))
    (e2 := (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.var 1) (.var 1))))) (by decide +kernel),
  RE.eqvQ [z.re, z.im]
    (e1 := (.add (.mul (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.var 1)) (.mul (.add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0))) (.var 0))))
    (e2 := (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0)))) (by decide +kernel)⟩
theorem ru_fac (S P : C) : Eqv (S + P * S) (S * (ofR (R.ofQ 1) + P)) :=
  ⟨RE.eqvQ [S.re, S.im, P.re, P.im]
    (e1 := (.add (.var 0) (.add (.mul (.var 2) (.var 0)) (.neg (.mul (.var 3) (.var 1))))))
    (e2 := (.add (.mul (.var 0) (.add (.const 1) (.var 2))) (.neg (.mul (.var 1) (.add (.const 0) (.var 3)))))) (by decide +kernel),
  RE.eqvQ [S.re, S.im, P.re, P.im]
    (e1 := (.add (.var 1) (.add (.mul (.var 2) (.var 1)) (.mul (.var 3) (.var 0)))))
    (e2 := (.add (.mul (.var 0) (.add (.const 0) (.var 3))) (.mul (.var 1) (.add (.const 1) (.var 2))))) (by decide +kernel)⟩
theorem ru_nn : Eqv ((-ofR (R.ofQ 1)) * (-ofR (R.ofQ 1))) (ofR (R.ofQ 1)) :=
  ⟨RE.eqvQ []
    (e1 := (.add (.mul (.neg (.const 1)) (.neg (.const 1))) (.neg (.mul (.neg (.const 0)) (.neg (.const 0))))))
    (e2 := (.const 1)) (by decide +kernel),
  RE.eqvQ []
    (e1 := (.add (.mul (.neg (.const 1)) (.neg (.const 0))) (.mul (.neg (.const 0)) (.neg (.const 1)))))
    (e2 := (.const 0)) (by decide +kernel)⟩
theorem ru_1m1 : Eqv (ofR (R.ofQ 1) + -ofR (R.ofQ 1)) (ofR (R.ofQ 0)) :=
  ⟨RE.eqvQ []
    (e1 := (.add (.const 1) (.neg (.const 1))))
    (e2 := (.const 0)) (by decide +kernel),
  RE.eqvQ []
    (e1 := (.add (.const 0) (.neg (.const 0))))
    (e2 := (.const 0)) (by decide +kernel)⟩
theorem ru_m1 (X : C) : Eqv X (X * ofR (R.ofQ 1)) :=
  ⟨RE.eqvQ [X.re, X.im]
    (e1 := (.var 0))
    (e2 := (.add (.mul (.var 0) (.const 1)) (.neg (.mul (.var 1) (.const 0))))) (by decide +kernel),
  RE.eqvQ [X.re, X.im]
    (e1 := (.var 1))
    (e2 := (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 1)))) (by decide +kernel)⟩
theorem ru_rot (e P w : C) : Eqv (e * (P * w)) (P * (e * w)) :=
  ⟨RE.eqvQ [e.re, e.im, P.re, P.im, w.re, w.im]
    (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))))
    (e2 := (.add (.mul (.var 2) (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))) (.neg (.mul (.var 3) (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))))))) (by decide +kernel),
  RE.eqvQ [e.re, e.im, P.re, P.im, w.re, w.im]
    (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))))
    (e2 := (.add (.mul (.var 2) (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))) (.mul (.var 3) (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))))) (by decide +kernel)⟩

theorem pow_addN (z : C) (a : Nat) : ∀ b, Eqv (pow z (a + b)) (pow z a * pow z b)
  | 0 => eqv_symm (mul_one_eqv _)
  | b + 1 => eqv_trans (mul_respects (pow_addN z a b) (eqv_refl _)) (ru_assoc _ _ _)

theorem pow_mulN (z : C) (a : Nat) : ∀ b, Eqv (pow z (a * b)) (pow (pow z a) b)
  | 0 => eqv_refl _
  | b + 1 => eqv_trans (pow_addN z (a * b) a) (mul_respects (pow_mulN z a b) (eqv_refl _))

/-- `1/2^m`. -/
abbrev hpw2 (m : Nat) : Q := qpw (invSucc 1) m

/-- **`ω_m = e(1/2^m)`**. -/
abbrev ωm (m : Nat) : C := ee (R.ofQ (hpw2 m))

theorem ωm_sq (m : Nat) : Eqv (pow (ωm (m + 1)) 2) (ωm m) :=
  eqv_trans (ru_sq _) (eqv_trans (ee_add _ _) (ee_respects (R.eqv_trans R.ofQ_add (R.ofQ_eqv (by show Q.Eqv (qpw (invSucc 1) m * invSucc 1 + qpw (invSucc 1) m * invSucc 1) (qpw (invSucc 1) m); generalize qpw (invSucc 1) m = P; pring)))))

theorem ωm_one : Eqv (ωm 1) (-ofR (R.ofQ 1)) := by
  have h : R.Eqv (R.twoPi * R.ofQ (hpw2 1)) R.pi :=
    RE.eqv [R.pi] (e1 := .mul (.add (.var 0) (.var 0)) (.const (hpw2 1))) (e2 := .var 0) fun v => by
      show Q.Eqv ((v 0 + v 0) * (1 * invSucc 1)) (v 0); generalize v 0 = u; pring
  exact eqv_trans (ee_trig _) ⟨R.eqv_trans (R.cos_respects h) R.cos_pi, R.eqv_trans (R.sin_respects h)
    (R.eqv_trans R.sin_pi (RE.eqvQ [] (e1 := .const 0) (e2 := .neg (.const 0)) (by decide +kernel)))⟩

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

theorem geo_dbl (z : C) (M : Nat) :
    Eqv (esum (pow z) (M + M)) (esum (pow z) M * (ofR (R.ofQ 1) + pow z M)) :=
  eqv_trans (esum_add (pow z) M M) (eqv_trans (add_respects (eqv_refl _) (eqv_trans
    (esum_respects' (fun t _ => pow_addN z M t)) (eqv_symm (mul_esum' _ _ M)))) (ru_fac _ _))

theorem pow_neg_one_odd : ∀ k, Eqv (pow (-ofR (R.ofQ 1)) (2 * k + 1)) (-ofR (R.ofQ 1))
  | 0 => one_mul_eqv' _
  | k + 1 => eqv_trans (ru_assoc _ _ _) (eqv_trans (mul_respects (pow_neg_one_odd k) ru_nn) (eqv_symm (ru_m1 _)))

/-- **Discrete orthogonality**: `Σ_{j<2^m} ω_m^{nj} = 0` unless `2^m ∣ n`. -/
theorem dft_zero : ∀ m n, ¬ (2 ^ m ∣ n) → Eqv (esum (fun j => pow (ωm m) (n * j)) (2 ^ m)) (ofR (R.ofQ 0))
  | 0, n, h => absurd (Nat.one_dvd n) h
  | m + 1, n, h => by
    refine eqv_trans (esum_respects' (fun j _ => pow_mulN _ n j)) ?_
    rw [← two_pow_add]
    refine eqv_trans (geo_dbl _ _) ?_
    obtain ⟨n', hn | hn⟩ := ru_parity n
    · have h' : ¬ 2 ^ m ∣ n' := fun ⟨c, hc⟩ => by
        have e : n = 2 ^ (m + 1) * c := by
          rw [hn, hc]; show 2 * (2 ^ m * c) = 2 ^ m * 2 * c; generalize 2 ^ m = P; nring
        exact h ⟨c, e⟩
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

theorem zzdroo_re2  :
    Q.Eqv (0) (qn 0) := by pring

theorem esum_cones : ∀ M, Eqv (esum (fun _ => ofR (R.ofQ 1)) M) (ofR (R.ofQ (qn M)))
  | 0 => ⟨RE.eqv [] (e1 := .const 0) (e2 := .const (qn 0)) fun v => zzdroo_re2 ,
      R.eqv_refl _⟩
  | M + 1 => eqv_trans (add_respects (esum_cones M) (eqv_refl _))
      ⟨R.eqv_trans R.ofQ_add (R.ofQ_eqv (by pring)),
       RE.eqvQ [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0) (by decide +kernel)⟩

theorem pow_one_base : ∀ n, Eqv (pow (ofR (R.ofQ 1)) n) (ofR (R.ofQ 1))
  | 0 => eqv_refl _
  | n + 1 => eqv_trans (mul_respects (pow_one_base n) (eqv_refl _)) (mul_one_eqv _)

/-- `Σ_{j<2^m} ω_m^{nj} = 2^m` when `2^m ∣ n`. -/
theorem dft_full {m n : Nat} (h : 2 ^ m ∣ n) :
    Eqv (esum (fun j => pow (ωm m) (n * j)) (2 ^ m)) (ofR (R.ofQ (qn (2 ^ m)))) := by
  obtain ⟨c, rfl⟩ := h
  refine eqv_trans (esum_respects' (fun j _ => ?_)) (esum_cones _)
  rw [show 2 ^ m * c * j = 2 ^ m * (c * j) by generalize 2 ^ m = P; nring]
  exact eqv_trans (pow_mulN _ _ _) (eqv_trans (pow_respects (ωm_period m) _) (pow_one_base _))

theorem conj_ee (x : R) : Eqv (conj (ee x)) (ee (-x)) := by
  have h : R.Eqv (R.twoPi * -x) (-(R.twoPi * x)) :=
    RE.eqvQ [R.pi, x] (e1 := .mul (.add (.var 0) (.var 0)) (.neg (.var 1)))
      (e2 := .neg (.mul (.add (.var 0) (.var 0)) (.var 1))) (by decide +kernel)
  have t1 := ee_trig x
  have t2 := ee_trig (-x)
  exact ⟨R.eqv_trans t1.1 (R.eqv_symm (R.eqv_trans t2.1 (R.eqv_trans (R.cos_respects h) (R.cos_neg _)))),
    R.eqv_trans (R.neg_respects t1.2) (R.eqv_symm (R.eqv_trans t2.2 (R.eqv_trans (R.sin_respects h) (R.sin_neg _))))⟩

theorem conj_ωm (m : Nat) : Eqv (conj (ωm m)) (pow (ωm m) (2 ^ m - 1)) := by
  have hp : Eqv (pow (ωm m) (2 ^ m - 1) * ωm m) (ofR (R.ofQ 1)) := by
    have e : 2 ^ m - 1 + 1 = 2 ^ m := ru_sub1 _ (ru_two_pow_pos m)
    have := ωm_period m
    rw [← e] at this
    exact this
  have hc : Eqv (ee (-R.ofQ (hpw2 m)) * ωm m) (ofR (R.ofQ 1)) :=
    eqv_trans (ee_add _ _) (eqv_trans (ee_respects (RE.eqvQ [R.ofQ (hpw2 m)] (e1 := .add (.neg (.var 0)) (.var 0))
      (e2 := .const 0) (by decide +kernel))) ee_zero)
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

end C

end TDLean.PureReal

/-
  TDLean.Constructive.CxTaylorSum -- **the Taylor polynomial of a finite Dirichlet sum**, toward approximating
  `ζ_E` by one polynomial on a large box.

  `(n+1)^{−(c+u)} = (n+1)^{−c} e^{−u log(n+1)}`, so `Σ_{n ≤ N} (n+1)^{−(c+u)}` has the explicit Taylor polynomial
  in `u` of degree `D` with coefficients `Σ_{n≤N} (n+1)^{−c} (−log(n+1))ᵏ/k!` (`Cx.tpoly`, `Cx.peval_tpoly`), and
  for `‖u‖ ≤ R`, `Re c ≥ 0`: **`‖Σ_{n≤N}(n+1)^{−(c+u)} − P(u)‖ ≤ (N+1)·2·(R log(N+1))^{D+1}/(D+1)!·(N+1)^R`**
  (`Cx.tpoly_err`), from the factorial remainder `Cx.exp_remKs`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEMBd

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem ts0_alg (A e : Cx) : Eqv (ofR (R.ofQ 0) + ofR (R.ofQ 1) * (A * (e * ofR (R.ofQ 1)))) (A * (e * ofR (R.ofQ 1))) :=
  ⟨RE.eqv [A.re, A.im, e.re, e.im]
    (e1 := (.add (.const 0) (.add (.mul (.const 1) (.add (.mul (.var 0) (.add (.mul (.var 2) (.const 1)) (.neg (.mul (.var 3) (.const 0))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.const 0)) (.mul (.var 3) (.const 1))))))) (.neg (.mul (.const 0) (.add (.mul (.var 0) (.add (.mul (.var 2) (.const 0)) (.mul (.var 3) (.const 1)))) (.mul (.var 1) (.add (.mul (.var 2) (.const 1)) (.neg (.mul (.var 3) (.const 0)))))))))))
    (e2 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.const 1)) (.neg (.mul (.var 3) (.const 0))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.const 0)) (.mul (.var 3) (.const 1))))))) fun v => by qringc,
  RE.eqv [A.re, A.im, e.re, e.im]
    (e1 := (.add (.const 0) (.add (.mul (.const 1) (.add (.mul (.var 0) (.add (.mul (.var 2) (.const 0)) (.mul (.var 3) (.const 1)))) (.mul (.var 1) (.add (.mul (.var 2) (.const 1)) (.neg (.mul (.var 3) (.const 0))))))) (.mul (.const 0) (.add (.mul (.var 0) (.add (.mul (.var 2) (.const 1)) (.neg (.mul (.var 3) (.const 0))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.const 0)) (.mul (.var 3) (.const 1))))))))))
    (e2 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.const 0)) (.mul (.var 3) (.const 1)))) (.mul (.var 1) (.add (.mul (.var 2) (.const 1)) (.neg (.mul (.var 3) (.const 0))))))) fun v => by qringc⟩
theorem ts1_alg (pu A e pb : Cx) : Eqv (pu * (A * (e * pb))) (A * (e * (pb * pu))) :=
  ⟨RE.eqv [pu.re, pu.im, A.re, A.im, e.re, e.im, pb.re, pb.im]
    (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.neg (.mul (.var 3) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.mul (.var 3) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))))))))
    (e2 := (.add (.mul (.var 2) (.add (.mul (.var 4) (.add (.mul (.var 6) (.var 0)) (.neg (.mul (.var 7) (.var 1))))) (.neg (.mul (.var 5) (.add (.mul (.var 6) (.var 1)) (.mul (.var 7) (.var 0))))))) (.neg (.mul (.var 3) (.add (.mul (.var 4) (.add (.mul (.var 6) (.var 1)) (.mul (.var 7) (.var 0)))) (.mul (.var 5) (.add (.mul (.var 6) (.var 0)) (.neg (.mul (.var 7) (.var 1)))))))))) fun v => by qringc,
  RE.eqv [pu.re, pu.im, A.re, A.im, e.re, e.im, pb.re, pb.im]
    (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.mul (.var 3) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))))) (.mul (.var 1) (.add (.mul (.var 2) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.neg (.mul (.var 3) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))))))))
    (e2 := (.add (.mul (.var 2) (.add (.mul (.var 4) (.add (.mul (.var 6) (.var 1)) (.mul (.var 7) (.var 0)))) (.mul (.var 5) (.add (.mul (.var 6) (.var 0)) (.neg (.mul (.var 7) (.var 1))))))) (.mul (.var 3) (.add (.mul (.var 4) (.add (.mul (.var 6) (.var 0)) (.neg (.mul (.var 7) (.var 1))))) (.neg (.mul (.var 5) (.add (.mul (.var 6) (.var 1)) (.mul (.var 7) (.var 0))))))))) fun v => by qringc⟩
theorem ts2_alg (A P t : Cx) : Eqv (A * P + A * t) (A * (P + t)) :=
  ⟨RE.eqv [A.re, A.im, P.re, P.im, t.re, t.im]
    (e1 := (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))))
    (e2 := (.add (.mul (.var 0) (.add (.var 2) (.var 4))) (.neg (.mul (.var 1) (.add (.var 3) (.var 5)))))) fun v => by qringc,
  RE.eqv [A.re, A.im, P.re, P.im, t.re, t.im]
    (e1 := (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))))
    (e2 := (.add (.mul (.var 0) (.add (.var 3) (.var 5))) (.mul (.var 1) (.add (.var 2) (.var 4))))) fun v => by qringc⟩
theorem ts3_alg (c u L : Cx) : Eqv (-((c + u) * L)) (-(c * L) + -L * u) :=
  ⟨RE.eqv [c.re, c.im, u.re, u.im, L.re, L.im]
    (e1 := (.neg (.add (.mul (.add (.var 0) (.var 2)) (.var 4)) (.neg (.mul (.add (.var 1) (.var 3)) (.var 5))))))
    (e2 := (.add (.neg (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))) (.add (.mul (.neg (.var 4)) (.var 2)) (.neg (.mul (.neg (.var 5)) (.var 3)))))) fun v => by qringc,
  RE.eqv [c.re, c.im, u.re, u.im, L.re, L.im]
    (e1 := (.neg (.add (.mul (.add (.var 0) (.var 2)) (.var 5)) (.mul (.add (.var 1) (.var 3)) (.var 4)))))
    (e2 := (.add (.neg (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))) (.add (.mul (.neg (.var 4)) (.var 3)) (.mul (.neg (.var 5)) (.var 2))))) fun v => by qringc⟩
theorem ts4_alg (A E T : Cx) : Eqv (A * E + -(A * T)) (A * (E + -T)) :=
  ⟨RE.eqv [A.re, A.im, E.re, E.im, T.re, T.im]
    (e1 := (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.neg (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))))))
    (e2 := (.add (.mul (.var 0) (.add (.var 2) (.neg (.var 4)))) (.neg (.mul (.var 1) (.add (.var 3) (.neg (.var 5))))))) fun v => by qringc,
  RE.eqv [A.re, A.im, E.re, E.im, T.re, T.im]
    (e1 := (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.neg (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))))))
    (e2 := (.add (.mul (.var 0) (.add (.var 3) (.neg (.var 5)))) (.mul (.var 1) (.add (.var 2) (.neg (.var 4)))))) fun v => by qringc⟩
/-- The `k`-th Taylor coefficient of the `n`-th term. -/
abbrev tcoefN (c : Cx) (n k : Nat) : Cx := npow c n * (ecoef k * pow (-ofR (R.lnat n)) k)

/-- **The Taylor polynomial in `u` of `Σ_{n ≤ N} (n+1)^{−(c+u)}`.** -/
def tpoly (c : Cx) (D : Nat) : Nat → List Cx
  | 0 => tlist (tcoefN c 0) (D + 1)
  | N + 1 => padd (tpoly c D N) (tlist (tcoefN c (N + 1)) (D + 1))

theorem esum_psum (A b u : Cx) : ∀ D,
    Eqv (esum (fun k => pow u k * (A * (ecoef k * pow b k))) (D + 1)) (A * psumN ecoef (b * u) D)
  | 0 => ts0_alg _ _
  | D + 1 => eqv_trans (add_respects (esum_psum A b u D) (eqv_trans (ts1_alg _ _ _ _)
      (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (eqv_symm (pow_mulC b u (D + 1)))))))
      (ts2_alg _ _ _)

theorem peval_term (c u : Cx) (n D : Nat) :
    Eqv (peval (tlist (tcoefN c n) (D + 1)) u) (npow c n * psumN ecoef (-ofR (R.lnat n) * u) D) :=
  eqv_trans (peval_tlist _ u (D + 1)) (esum_psum _ _ _ D)

/-- **`P(u) = Σ_{n≤N} (n+1)^{−c} T_D(−u log(n+1))`.** -/
theorem peval_tpoly (c u : Cx) (D : Nat) : ∀ N,
    Eqv (peval (tpoly c D N) u) (dsum (fun n => npow c n * psumN ecoef (-ofR (R.lnat n) * u) D) N)
  | 0 => peval_term c u 0 D
  | N + 1 => eqv_trans (peval_padd _ _ u) (add_respects (peval_tpoly c u D N) (peval_term c u (N + 1) D))

theorem npow_split (c u : Cx) (n : Nat) : Eqv (npow (c + u) n) (npow c n * exp (-ofR (R.lnat n) * u)) :=
  eqv_trans (exp_respects (ts3_alg _ _ _)) (exp_add _ _)

/-- **The Taylor error of the finite sum.** -/
theorem tpoly_err {c u : Cx} {Rr N D : Nat} (hc : R.Le (R.ofQ 0) c.re) (hu : R.Le (norm u) (R.ofQ (mq Rr))) :
    R.Le (norm (zsum (c + u) N + -peval (tpoly c D N) u))
      (R.ofQ (mq (N + 1)) * (R.ofQ (mq 2) * (R.ofQ (tm (mq 1) (D + 1)) *
        (R.pw (R.ofQ (mq Rr) * R.lnat N) (D + 1) * R.ofQ (mq ((N + 1) ^ Rr)))))) := by
  refine R.le_of_eqv_of_le (norm_respects (add_respects (eqv_symm (dsum_npow _ N))
    (neg_respects (peval_tpoly c u D N)))) (R.le_of_eqv_of_le (norm_respects (dsum_sub _ _ N)) (dsum_norm_const N ?_))
  intro n hn
  have hL := R.lnat_nonneg n
  have hLN := R.lnat_le hn
  have hw : R.Le (norm (-ofR (R.lnat n) * u)) (R.ofQ (mq Rr) * R.lnat N) :=
    R.le_trans (norm_mul_le _ _) (R.le_trans (R.le_of_eqv (R.mul_respects (R.eqv_trans (norm_neg _)
      (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg hL))) (R.eqv_refl _))) (R.le_trans (rmul_le2 hLN hu
        (R.le_trans hL hLN) (norm_nonneg _)) (R.le_of_eqv (R.mul_comm _ _))))
  have hr := exp_remKs (-ofR (R.lnat n) * u) D
  have hnp : R.Le (norm (npow c n)) (R.ofQ (mq 2)) :=
    R.le_trans (norm_npow_le c n) (R.le_of_le_of_eqv (R.mul_le_mul_ofQ (ofInt_nonneg _) (rpow_le_one _ hc n))
      (RE.eqv [] (e1 := .mul (.const (mq 2)) (.const 1)) (e2 := .const (mq 2)) fun v => by first | qr2 | qrh2 | qringc))
  have he : R.Le (R.exp (norm (-ofR (R.lnat n) * u))) (R.ofQ (mq ((N + 1) ^ Rr))) :=
    R.le_trans (R.exp_mono hw) (R.le_of_eqv (R.eqv_trans (R.exp_respects (R.eqv_refl _)) (R.exp_mul_lnat N Rr)))
  have h0w := norm_nonneg (-ofR (R.lnat n) * u)
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects (npow_split c u n) (eqv_refl _)) (ts4_alg _ _ _)))
    (R.le_trans (norm_mul_le _ _) (rmul_le2 hnp (R.le_trans hr (R.mul_le_mul_left' (R.ofQ_le (tm_nonneg 1 _))
      (rmul_le2 (R.pw_mono h0w hw _) he (R.pw_nonneg (R.le_trans h0w hw) _) (R.exp_nonneg _))))
      (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)))

end Cx

end TDLean.Constructive

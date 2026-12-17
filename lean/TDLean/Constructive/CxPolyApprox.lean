/-
  TDLean.Constructive.CxPolyApprox -- **monic polynomial approximation** of a holomorphic function,
  toward Backlund's bound.

  From the Taylor expansion (`Cx.taylor_rep`): the Taylor sum as a coefficient list (`Cx.tlist`,
  `Cx.peval_tlist`), and **a monic polynomial `q` with `F(z) ≈ η q(z − z₀)`**, `η = 1/(K+1)`, on
  `‖z − z₀‖ ≤ 1/(4m+4)`, within `2 c_R(m, B, N) + η` (`Cx.poly_approx`): add `η uᴺ` and scale by `K+1`.
  `q` has length `N + 1` and leading coefficient `1` (`Cx.mpoly_length`, `Cx.mpoly_lead`), so its roots are
  computed by `Cx.pfactor`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxArgSeg
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem pa1 (c x : Cx) : Eqv (c + x * ofR (R.ofQ 0)) (c * ofR (R.ofQ 1)) :=
  ⟨RE.eqv [c.re, c.im, x.re, x.im]
    (e1 := (.add (.var 0) (.add (.mul (.var 2) (.const 0)) (.neg (.mul (.var 3) (.const 0))))))
    (e2 := (.add (.mul (.var 0) (.const 1)) (.neg (.mul (.var 1) (.const 0))))) fun v => by qringc,
  RE.eqv [c.re, c.im, x.re, x.im]
    (e1 := (.add (.var 1) (.add (.mul (.var 2) (.const 0)) (.mul (.var 3) (.const 0)))))
    (e2 := (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 1)))) fun v => by qringc⟩

theorem pa2 (b x P c X : Cx) : Eqv (b + x * (P + c * X)) ((b + x * P) + c * (X * x)) :=
  ⟨RE.eqv [b.re, b.im, x.re, x.im, P.re, P.im, c.re, c.im, X.re, X.im]
    (e1 := (.add (.var 0) (.add (.mul (.var 2) (.add (.var 4) (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9)))))) (.neg (.mul (.var 3) (.add (.var 5) (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8)))))))))
    (e2 := (.add (.add (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.add (.mul (.var 6) (.add (.mul (.var 8) (.var 2)) (.neg (.mul (.var 9) (.var 3))))) (.neg (.mul (.var 7) (.add (.mul (.var 8) (.var 3)) (.mul (.var 9) (.var 2)))))))) fun v => by qringc,
  RE.eqv [b.re, b.im, x.re, x.im, P.re, P.im, c.re, c.im, X.re, X.im]
    (e1 := (.add (.var 1) (.add (.mul (.var 2) (.add (.var 5) (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8))))) (.mul (.var 3) (.add (.var 4) (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9)))))))))
    (e2 := (.add (.add (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.add (.mul (.var 6) (.add (.mul (.var 8) (.var 3)) (.mul (.var 9) (.var 2)))) (.mul (.var 7) (.add (.mul (.var 8) (.var 2)) (.neg (.mul (.var 9) (.var 3)))))))) fun v => by qringc⟩

theorem pa3 (A E Y : Cx) : Eqv (A + -(E + Y)) ((A + -E) + -Y) :=
  ⟨RE.eqv [A.re, A.im, E.re, E.im, Y.re, Y.im]
    (e1 := (.add (.var 0) (.neg (.add (.var 2) (.var 4)))))
    (e2 := (.add (.add (.var 0) (.neg (.var 2))) (.neg (.var 4)))) fun v => by qringc,
  RE.eqv [A.re, A.im, E.re, E.im, Y.re, Y.im]
    (e1 := (.add (.var 1) (.neg (.add (.var 3) (.var 5)))))
    (e2 := (.add (.add (.var 1) (.neg (.var 3))) (.neg (.var 5)))) fun v => by qringc⟩

theorem pa4 (e k P X : Cx) : Eqv (e * (k * P + ofR (R.ofQ 1) * X)) ((e * k) * P + e * X) :=
  ⟨RE.eqv [e.re, e.im, k.re, k.im, P.re, P.im, X.re, X.im]
    (e1 := (.add (.mul (.var 0) (.add (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))) (.add (.mul (.const 1) (.var 6)) (.neg (.mul (.const 0) (.var 7)))))) (.neg (.mul (.var 1) (.add (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))) (.add (.mul (.const 1) (.var 7)) (.mul (.const 0) (.var 6))))))))
    (e2 := (.add (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5)))) (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))))) fun v => by qringc,
  RE.eqv [e.re, e.im, k.re, k.im, P.re, P.im, X.re, X.im]
    (e1 := (.add (.mul (.var 0) (.add (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))) (.add (.mul (.const 1) (.var 7)) (.mul (.const 0) (.var 6))))) (.mul (.var 1) (.add (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))) (.add (.mul (.const 1) (.var 6)) (.neg (.mul (.const 0) (.var 7))))))))
    (e2 := (.add (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 5)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4))) (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var 6))))) fun v => by qringc⟩

theorem peval_snoc : ∀ (L : List Cx) (c x : Cx), Eqv (peval (L ++ [c]) x) (peval L x + c * pow x L.length)
  | [], c, x => eqv_trans (pa1 c x) (eqv_symm (pi1 _))
  | b :: L, c, x => by
    show Eqv (b + x * peval (L ++ [c]) x) ((b + x * peval L x) + c * (pow x L.length * x))
    exact eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (peval_snoc L c x))) (pa2 _ _ _ _ _)

theorem pcoef_snoc : ∀ (L : List Cx) (c : Cx), pcoef (L ++ [c]) L.length = c
  | [], _ => rfl
  | _ :: L, c => pcoef_snoc L c

/-- The Taylor sum `Σ_{n<N} aₙ uⁿ` as a coefficient list. -/
def tlist (a : Nat → Cx) : Nat → List Cx
  | 0 => []
  | N + 1 => tlist a N ++ [a N]

theorem tlist_length (a : Nat → Cx) : ∀ N, (tlist a N).length = N
  | 0 => rfl
  | N + 1 => by show (tlist a N ++ [a N]).length = N + 1; rw [List.length_append, tlist_length a N]; rfl

theorem peval_tlist (a : Nat → Cx) (x : Cx) : ∀ N, Eqv (peval (tlist a N) x) (esum (fun n => pow x n * a n) N)
  | 0 => eqv_refl _
  | N + 1 => by
    have e := peval_snoc (tlist a N) (a N) x
    rw [tlist_length] at e
    exact eqv_trans e (add_respects (peval_tlist a x N) (mul_comm _ _))

/-- **The monic polynomial** `(K+1) Σ_{n<N} aₙ uⁿ + uᴺ`. -/
def mpoly (a : Nat → Cx) (K N : Nat) : List Cx := pscale (ofR (R.ofQ (mq (K + 1)))) (tlist a N) ++ [ofR (R.ofQ 1)]

theorem mpoly_length (a : Nat → Cx) (K N : Nat) : (mpoly a K N).length = N + 1 := by
  unfold mpoly; rw [List.length_append, pscale_length, tlist_length]; rfl

theorem mpoly_lead (a : Nat → Cx) (K N : Nat) : Eqv (pcoef (mpoly a K N) N) (ofR (R.ofQ 1)) := by
  unfold mpoly
  have h := pcoef_snoc (pscale (ofR (R.ofQ (mq (K + 1)))) (tlist a N)) (ofR (R.ofQ 1))
  rw [pscale_length, tlist_length] at h
  rw [h]; exact eqv_refl _

theorem eta_k (K : Nat) : Eqv (ofR (R.ofQ (invSucc K)) * ofR (R.ofQ (mq (K + 1)))) (ofR (R.ofQ 1)) :=
  ⟨RE.eqv [] (e1 := .add (.mul (.const (invSucc K)) (.const (mq (K + 1)))) (.neg (.mul (.const 0) (.const 0))))
      (e2 := .const 1) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, invSucc,
          mq, ofInt, Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring,
   RE.eqv [] (e1 := .add (.mul (.const (invSucc K)) (.const 0)) (.mul (.const 0) (.const (mq (K + 1)))))
      (e2 := .const 0) fun v => by qringc⟩

/-- `η q(u) = Σ_{n<N} aₙ uⁿ + η uᴺ`. -/
theorem peval_mpoly (a : Nat → Cx) (K N : Nat) (x : Cx) :
    Eqv (ofR (R.ofQ (invSucc K)) * peval (mpoly a K N) x)
      (esum (fun n => pow x n * a n) N + ofR (R.ofQ (invSucc K)) * pow x N) := by
  have e := peval_snoc (pscale (ofR (R.ofQ (mq (K + 1)))) (tlist a N)) (ofR (R.ofQ 1)) x
  rw [pscale_length, tlist_length] at e
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans e (add_respects (peval_pscale _ _ x) (eqv_refl _))))
    (eqv_trans (pa4 _ _ _ _) (add_respects ?_ (eqv_refl _)))
  exact eqv_trans (mul_respects (eta_k K) (eqv_refl _)) (eqv_trans (one_mul_eqv' _) (peval_tlist a x N))

/-- **Monic polynomial approximation**: on `‖z − z₀‖ ≤ 1/(4m+4)`,
  `‖F(z) − η q(z − z₀)‖ ≤ 2 c_R(m, B, N) + η` with `q` monic of degree `N`. -/
theorem poly_approx {m : Nat} {z0 z : Cx}
    (hz4 : R.Le (norm (z + -z0)) (R.ofQ (invSucc (4 * m + 3)))) {F F' : Cx → Cx}
    {ωF ωu : Nat → Nat} {BF BF' BS : Nat}
    (hF : HasDerivOnD (DB z0 m) (fun w _ => F w) (fun w _ => F' w) ωF)
    (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b))
    (hF'e : ∀ {a b : Cx}, Eqv a b → Eqv (F' a) (F' b))
    (hBF : ∀ w, DB z0 m w → R.Le (norm (F w)) (R.ofQ (mq BF)))
    (hBF' : ∀ w, DB z0 m w → R.Le (norm (F' w)) (R.ofQ (mq BF')))
    (hFuc : ∀ k z w, DS z0 m z → DS z0 m w → R.Le (norm (z + -w)) (R.ofQ (invSucc (ωu k))) →
      R.Le (norm (F z + -F w)) (R.ofQ (invSucc k)))
    (hFB : ∀ w, DS z0 m w → R.Le (norm (F w)) (R.ofQ (mq BS))) (K N : Nat) :
    R.Le (norm (F z + -(ofR (R.ofQ (invSucc K)) * peval (mpoly (tcoef hFuc hFB) K N) (z + -z0))))
      (R.ofQ (cR m BS N + cR m BS N) + R.ofQ (invSucc K)) := by
  have tr := taylor_rep hz4 hF hFe hF'e hBF hBF' hFuc hFB N
  have hu1 : R.Le (norm (z + -z0)) (R.ofQ 1) := R.le_trans hz4 (R.ofQ_le (invSucc_le_one _))
  have hpw : R.Le (norm (pow (z + -z0) N)) (R.ofQ 1) :=
    R.le_trans (norm_pow_le_pw _ N) (R.pw_le_one (norm_nonneg _) hu1 N)
  have hη : R.Le (norm (ofR (R.ofQ (invSucc K)) * pow (z + -z0) N)) (R.ofQ (invSucc K)) :=
    R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (R.le_of_eqv (R.eqv_trans (norm_ofR _)
      (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg K))))) hpw (R.ofQ_le (invSucc_nonneg K)) (norm_nonneg _))
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (invSucc K)) (.const 1)) (e2 := .const (invSucc K)) fun v => by qringc)))
  exact R.le_trans (R.le_of_eqv (norm_respects (eqv_trans (add_respects (eqv_refl _) (neg_respects (peval_mpoly _ K N _)))
    (pa3 _ _ _)))) (R.le_trans (norm_add_le _ _) (R.add_le_add tr (R.le_trans (R.le_of_eqv (norm_neg _)) hη)))

end Cx

end TDLean.Constructive

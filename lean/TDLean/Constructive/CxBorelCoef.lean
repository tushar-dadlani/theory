/-
  TDLean.Constructive.CxBorelCoef -- **the Borel–Carathéodory coefficient bound by finite sums**.

  For `g(u) = Σ_{k≤K} a_k uᵏ` with `a₀ = 0`, sample at `u_j = R₀ ω_m^j`, `j < 2^m`, `2K < 2^m`.  Discrete
  orthogonality (`Cx.dft_zero`, `Cx.dft_full`) gives `Σ_j Re g(u_j) = 0` and
  `Σ_j Re g(u_j) ω^{−jl} = 2^{m−1} a_l R₀^l` (the conjugate half vanishes).  If `Re g(u_j) ≤ λ` at every
  sample, the nonnegative weights `1 + Re(s ω^{−jl})`, `s ∈ {±1, ±i}`, give `Re(s a_l R₀^l) ≤ 2λ`, so
  **`‖a_l R₀^l‖ ≤ 4λ`** (`Cx.bc_coef`) for `1 ≤ l ≤ K`.  Finite algebra only: no integrals, no logarithms.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRootsUnity
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem bc_re (G : Cx) : Eqv (ofR G.re) (ofR (R.ofQ (invSucc 1)) * (G + conj G)) :=
  ⟨RE.eqv [G.re, G.im]
    (e1 := (.var 0))
    (e2 := (.add (.mul (.const (invSucc 1)) (.add (.var 0) (.var 0))) (.neg (.mul (.const 0) (.add (.var 1) (.neg (.var 1))))))) fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, invSucc, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring,
  RE.eqv [G.re, G.im]
    (e1 := (.const 0))
    (e2 := (.add (.mul (.const (invSucc 1)) (.add (.var 1) (.neg (.var 1)))) (.mul (.const 0) (.add (.var 0) (.var 0))))) fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, invSucc, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring⟩
theorem bc_fE (G X : Cx) : Eqv (ofR G.re * X) (ofR (R.ofQ (invSucc 1)) * (G * X + conj G * X)) :=
  ⟨RE.eqv [G.re, G.im, X.re, X.im]
    (e1 := (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.const 0) (.var 3)))))
    (e2 := (.add (.mul (.const (invSucc 1)) (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.neg (.var 1)) (.var 3)))))) (.neg (.mul (.const 0) (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 0) (.var 3)) (.mul (.neg (.var 1)) (.var 2)))))))) fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, invSucc, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring,
  RE.eqv [G.re, G.im, X.re, X.im]
    (e1 := (.add (.mul (.var 0) (.var 3)) (.mul (.const 0) (.var 2))))
    (e2 := (.add (.mul (.const (invSucc 1)) (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 0) (.var 3)) (.mul (.neg (.var 1)) (.var 2))))) (.mul (.const 0) (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.neg (.var 1)) (.var 3)))))))) fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, invSucc, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring⟩
theorem bc_X (L F : R) (s E : Cx) : Eqv (ofR (L + -F) * (ofR (R.ofQ 1) + s * E)) ((ofR L + s * (ofR L * E)) + -(ofR F + s * (ofR F * E))) :=
  ⟨RE.eqv [L, F, s.re, s.im, E.re, E.im]
    (e1 := (.add (.mul (.add (.var 0) (.neg (.var 1))) (.add (.const 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))) (.neg (.mul (.const 0) (.add (.const 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))))))
    (e2 := (.add (.add (.var 0) (.add (.mul (.var 2) (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.const 0) (.var 5))))) (.neg (.mul (.var 3) (.add (.mul (.var 0) (.var 5)) (.mul (.const 0) (.var 4))))))) (.neg (.add (.var 1) (.add (.mul (.var 2) (.add (.mul (.var 1) (.var 4)) (.neg (.mul (.const 0) (.var 5))))) (.neg (.mul (.var 3) (.add (.mul (.var 1) (.var 5)) (.mul (.const 0) (.var 4)))))))))) fun v => by first | qr2 | qrh2 | qringc,
  RE.eqv [L, F, s.re, s.im, E.re, E.im]
    (e1 := (.add (.mul (.add (.var 0) (.neg (.var 1))) (.add (.const 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))) (.mul (.const 0) (.add (.const 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))))))
    (e2 := (.add (.add (.const 0) (.add (.mul (.var 2) (.add (.mul (.var 0) (.var 5)) (.mul (.const 0) (.var 4)))) (.mul (.var 3) (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.const 0) (.var 5))))))) (.neg (.add (.const 0) (.add (.mul (.var 2) (.add (.mul (.var 1) (.var 5)) (.mul (.const 0) (.var 4)))) (.mul (.var 3) (.add (.mul (.var 1) (.var 4)) (.neg (.mul (.const 0) (.var 5)))))))))) fun v => by first | qr2 | qrh2 | qringc⟩
theorem bc_assoc (a P Q : Cx) : Eqv (a * (P * Q)) ((a * P) * Q) :=
  ⟨RE.eqv [a.re, a.im, P.re, P.im, Q.re, Q.im]
    (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))))))
    (e2 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5))))) fun v => by first | qr2 | qrh2 | qringc,
  RE.eqv [a.re, a.im, P.re, P.im, Q.re, Q.im]
    (e1 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))))
    (e2 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 5)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4)))) fun v => by first | qr2 | qrh2 | qringc⟩
theorem bc_assoc2 (c A B : Cx) : Eqv ((c * A) * B) (c * (A * B)) :=
  ⟨RE.eqv [c.re, c.im, A.re, A.im, B.re, B.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5)))))
    (e2 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))))) fun v => by first | qr2 | qrh2 | qringc,
  RE.eqv [c.re, c.im, A.re, A.im, B.re, B.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 5)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4))))
    (e2 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))))) fun v => by first | qr2 | qrh2 | qringc⟩
theorem bc_conjc (a P Q : Cx) : Eqv (conj ((a * P) * Q)) (conj (a * P) * conj Q) :=
  ⟨RE.eqv [a.re, a.im, P.re, P.im, Q.re, Q.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5)))))
    (e2 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4)) (.neg (.mul (.neg (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))) (.neg (.var 5)))))) fun v => by first | qr2 | qrh2 | qringc,
  RE.eqv [a.re, a.im, P.re, P.im, Q.re, Q.im]
    (e1 := (.neg (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 5)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4)))))
    (e2 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.neg (.var 5))) (.mul (.neg (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))) (.var 4)))) fun v => by first | qr2 | qrh2 | qringc⟩
theorem bc_conj0 : Eqv (conj (ofR (R.ofQ 0))) (ofR (R.ofQ 0)) :=
  ⟨RE.eqv []
    (e1 := (.const 0))
    (e2 := (.const 0)) fun v => by first | qr2 | qrh2 | qringc,
  RE.eqv []
    (e1 := (.neg (.const 0)))
    (e2 := (.const 0)) fun v => by first | qr2 | qrh2 | qringc⟩
theorem bc_h0 : Eqv (ofR (R.ofQ (invSucc 1)) * (ofR (R.ofQ 0) + ofR (R.ofQ 0))) (ofR (R.ofQ 0)) :=
  ⟨RE.eqv []
    (e1 := (.add (.mul (.const (invSucc 1)) (.add (.const 0) (.const 0))) (.neg (.mul (.const 0) (.add (.const 0) (.const 0))))))
    (e2 := (.const 0)) fun v => by first | qr2 | qrh2 | (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, invSucc, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)),
  RE.eqv []
    (e1 := (.add (.mul (.const (invSucc 1)) (.add (.const 0) (.const 0))) (.mul (.const 0) (.add (.const 0) (.const 0)))))
    (e2 := (.const 0)) fun v => by first | qr2 | qrh2 | (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, invSucc, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring))⟩
theorem bc_h1 (Y : Cx) : Eqv (ofR (R.ofQ (invSucc 1)) * (Y + ofR (R.ofQ 0))) (ofR (R.ofQ (invSucc 1)) * Y) :=
  ⟨RE.eqv [Y.re, Y.im]
    (e1 := (.add (.mul (.const (invSucc 1)) (.add (.var 0) (.const 0))) (.neg (.mul (.const 0) (.add (.var 1) (.const 0))))))
    (e2 := (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.var 1))))) fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, invSucc, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring,
  RE.eqv [Y.re, Y.im]
    (e1 := (.add (.mul (.const (invSucc 1)) (.add (.var 1) (.const 0))) (.mul (.const 0) (.add (.var 0) (.const 0)))))
    (e2 := (.add (.mul (.const (invSucc 1)) (.var 1)) (.mul (.const 0) (.var 0)))) fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, invSucc, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring⟩
theorem bc_lin (A B C D : Cx) : Eqv ((A + B) + -(C + D)) ((A + B) + -(C + D)) :=
  ⟨RE.eqv [A.re, A.im, B.re, B.im, C.re, C.im, D.re, D.im]
    (e1 := (.add (.add (.var 0) (.var 2)) (.neg (.add (.var 4) (.var 6)))))
    (e2 := (.add (.add (.var 0) (.var 2)) (.neg (.add (.var 4) (.var 6))))) fun v => by first | qr2 | qrh2 | qringc,
  RE.eqv [A.re, A.im, B.re, B.im, C.re, C.im, D.re, D.im]
    (e1 := (.add (.add (.var 1) (.var 3)) (.neg (.add (.var 5) (.var 7)))))
    (e2 := (.add (.add (.var 1) (.var 3)) (.neg (.add (.var 5) (.var 7))))) fun v => by first | qr2 | qrh2 | qringc⟩
theorem bc_neg0 : Eqv (-ofR (R.ofQ 0)) (ofR (R.ofQ 0)) :=
  ⟨RE.eqv []
    (e1 := (.neg (.const 0)))
    (e2 := (.const 0)) fun v => by first | qr2 | qrh2 | qringc,
  RE.eqv []
    (e1 := (.neg (.const 0)))
    (e2 := (.const 0)) fun v => by first | qr2 | qrh2 | qringc⟩
theorem bc_add2 (A B C D : Cx) : Eqv ((A + B) + (C + D)) ((A + C) + (B + D)) :=
  ⟨RE.eqv [A.re, A.im, B.re, B.im, C.re, C.im, D.re, D.im]
    (e1 := (.add (.add (.var 0) (.var 2)) (.add (.var 4) (.var 6))))
    (e2 := (.add (.add (.var 0) (.var 4)) (.add (.var 2) (.var 6)))) fun v => by first | qr2 | qrh2 | qringc,
  RE.eqv [A.re, A.im, B.re, B.im, C.re, C.im, D.re, D.im]
    (e1 := (.add (.add (.var 1) (.var 3)) (.add (.var 5) (.var 7))))
    (e2 := (.add (.add (.var 1) (.var 5)) (.add (.var 3) (.var 7)))) fun v => by first | qr2 | qrh2 | qringc⟩
theorem bc_m1 (c : Cx) : Eqv (c * ofR (R.ofQ 1)) c :=
  ⟨RE.eqv [c.re, c.im]
    (e1 := (.add (.mul (.var 0) (.const 1)) (.neg (.mul (.var 1) (.const 0)))))
    (e2 := (.var 0)) fun v => by first | qr2 | qrh2 | qringc,
  RE.eqv [c.re, c.im]
    (e1 := (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 1))))
    (e2 := (.var 1)) fun v => by first | qr2 | qrh2 | qringc⟩
theorem bc_negadd (A B : Cx) : Eqv (-A + -B) (-(A + B)) :=
  ⟨RE.eqv [A.re, A.im, B.re, B.im]
    (e1 := (.add (.neg (.var 0)) (.neg (.var 2))))
    (e2 := (.neg (.add (.var 0) (.var 2)))) fun v => by first | qr2 | qrh2 | qringc,
  RE.eqv [A.re, A.im, B.re, B.im]
    (e1 := (.add (.neg (.var 1)) (.neg (.var 3))))
    (e2 := (.neg (.add (.var 1) (.var 3)))) fun v => by first | qr2 | qrh2 | qringc⟩
theorem bc_sub (A B : Cx) : Eqv (A + -B) (A + -B) :=
  ⟨RE.eqv [A.re, A.im, B.re, B.im]
    (e1 := (.add (.var 0) (.neg (.var 2))))
    (e2 := (.add (.var 0) (.neg (.var 2)))) fun v => by first | qr2 | qrh2 | qringc,
  RE.eqv [A.re, A.im, B.re, B.im]
    (e1 := (.add (.var 1) (.neg (.var 3))))
    (e2 := (.add (.var 1) (.neg (.var 3)))) fun v => by first | qr2 | qrh2 | qringc⟩
theorem bc_fin_re (lam : R) (s c : Cx) (M : Nat) :
    R.Eqv (((ofR lam * ofR (R.ofQ (mq M)) + s * (ofR lam * ofR (R.ofQ 0))) +
      -(ofR (R.ofQ 0) + s * (ofR (R.ofQ (invSucc 1)) * (ofR (R.ofQ (mq M)) * c)))).re)
      (R.ofQ (mq M) * (lam + -(R.ofQ (invSucc 1) * (s * c).re))) :=
  RE.eqv [lam, s.re, s.im, c.re, c.im]
    (e1 := (.add (.add (.add (.mul (.var 0) (.const (mq M))) (.neg (.mul (.const 0) (.const 0)))) (.add (.mul (.var 1) (.add (.mul (.var 0) (.const 0)) (.neg (.mul (.const 0) (.const 0))))) (.neg (.mul (.var 2) (.add (.mul (.var 0) (.const 0)) (.mul (.const 0) (.const 0))))))) (.neg (.add (.const 0) (.add (.mul (.var 1) (.add (.mul (.const (invSucc 1)) (.add (.mul (.const (mq M)) (.var 3)) (.neg (.mul (.const 0) (.var 4))))) (.neg (.mul (.const 0) (.add (.mul (.const (mq M)) (.var 4)) (.mul (.const 0) (.var 3))))))) (.neg (.mul (.var 2) (.add (.mul (.const (invSucc 1)) (.add (.mul (.const (mq M)) (.var 4)) (.mul (.const 0) (.var 3)))) (.mul (.const 0) (.add (.mul (.const (mq M)) (.var 3)) (.neg (.mul (.const 0) (.var 4)))))))))))))
    (e2 := (.mul (.const (mq M)) (.add (.var 0) (.neg (.mul (.const (invSucc 1)) (.add (.mul (.var 1) (.var 3)) (.neg (.mul (.var 2) (.var 4))))))))) fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, invSucc, mq, ofInt, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)

/-- The sample `g(R₀ ω^j)` of `g(u) = Σ_{k≤K} a_k uᵏ`. -/
abbrev bcG (a : Nat → Cx) (K m : Nat) (R0 : R) (j : Nat) : Cx :=
  esum (fun k => a k * pow (ofR R0 * pow (ωm m) j) k) (K + 1)

/-- `c_k = a_k R₀ᵏ`. -/
abbrev bcc (a : Nat → Cx) (R0 : R) (k : Nat) : Cx := a k * pow (ofR R0) k

theorem cj_respects {a b : Cx} (h : Eqv a b) : Eqv (conj a) (conj b) := ⟨h.1, R.neg_respects h.2⟩

theorem bc_term (a : Nat → Cx) (m : Nat) (R0 : R) (j k : Nat) :
    Eqv (a k * pow (ofR R0 * pow (ωm m) j) k) (bcc a R0 k * pow (ωm m) (k * j)) := by
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans (pow_mul _ _ k) (mul_respects (eqv_refl _)
    (eqv_symm (pow_mulN _ j k))))) ?_
  rw [Nat.mul_comm j k]; exact bc_assoc _ _ _

theorem esum_single1 {F : Nat → Cx} {l : Nat} : ∀ {N : Nat}, l < N →
    (∀ k, k < N → k ≠ l → Eqv (F k) (ofR (R.ofQ 0))) → Eqv (esum F N) (F l)
  | 0, hl, _ => absurd hl (Nat.not_lt_zero _)
  | N + 1, hl, h => by
    rcases Nat.lt_or_ge l N with hlN | hlN
    · exact eqv_trans (add_respects (esum_single1 hlN (fun k hk hkl => h k (by omega) hkl))
        (h N (by omega) (by omega))) (pi6 _)
    · have e : l = N := by omega
      subst e
      exact eqv_trans (add_respects (esum_zero_of (fun k hk => h k (by omega) (by omega))) (eqv_refl _)) (pi1 _)

theorem esum_negC (u : Nat → Cx) : ∀ M, Eqv (esum (fun j => -u j) M) (-esum u M)
  | 0 => eqv_symm bc_neg0
  | M + 1 => eqv_trans (add_respects (esum_negC u M) (eqv_refl _)) (bc_negadd _ _)

theorem esum_lin (u v : Nat → Cx) (s : Cx) (M : Nat) :
    Eqv (esum (fun j => u j + s * v j) M) (esum u M + s * esum v M) :=
  eqv_trans (esum_add2 _ _ M) (add_respects (eqv_refl _) (eqv_symm (mul_esum' s v M)))

theorem esum_subC (u v : Nat → Cx) (M : Nat) :
    Eqv (esum (fun j => u j + -v j) M) (esum u M + -esum v M) :=
  eqv_trans (esum_add2 _ _ M) (add_respects (eqv_refl _) (esum_negC v M))

theorem esum_re_nonneg {X : Nat → Cx} : ∀ M, (∀ j, j < M → R.Le (R.ofQ 0) (X j).re) →
    R.Le (R.ofQ 0) (esum X M).re
  | 0, _ => R.le_refl _
  | M + 1, h => R.add_nn (esum_re_nonneg M (fun j hj => h j (by omega))) (h M (by omega))

theorem nd_lemma {M x : Nat} (h0 : 0 < x) (h1 : x < M + M) (h2 : x ≠ M) : ¬ M ∣ x := by
  rintro ⟨c, rfl⟩
  rcases c with _ | _ | c
  · simp at h0
  · simp at h2
  · have h3 := Nat.mul_le_mul_left M (show 2 ≤ c + 1 + 1 by omega)
    generalize M * (c + 1 + 1) = P at *
    omega

theorem nd_conj {M k l K : Nat} (hl1 : 1 ≤ l) (hlK : l ≤ K) (hk : k ≤ K) (hK : 2 * K < M) :
    ¬ M ∣ k * (M - 1) + (M - l) := by
  intro hd
  have h1 : k * (M - 1) + k = k * M := by
    rw [Nat.mul_sub_one, Nat.sub_add_cancel (Nat.le_mul_of_pos_right k (by omega))]
  have e : k * (M - 1) + (M - l) + (k + l) = (k + 1) * M := by
    rw [Nat.succ_mul]; generalize k * M = P at *; generalize k * (M - 1) = Q at *; omega
  have hd2 : M ∣ k + l := (Nat.dvd_add_right hd).mp (e ▸ Nat.dvd_mul_left M (k + 1))
  have := Nat.le_of_dvd (by omega) hd2
  omega

section
variable {a : Nat → Cx} {K m : Nat} {R0 : R}

theorem bcG_expand (j : Nat) :
    Eqv (bcG a K m R0 j) (esum (fun k => bcc a R0 k * pow (ωm m) (k * j)) (K + 1)) :=
  esum_respects' (fun k _ => bc_term a m R0 j k)

theorem bc_sum_swap (F : Nat → Nat → Cx) (c : Nat → Cx) (M : Nat) :
    Eqv (esum (fun j => esum (fun k => c k * F k j) (K + 1)) M)
      (esum (fun k => c k * esum (fun j => F k j) M) (K + 1)) :=
  eqv_trans (esum_swap (fun j k => c k * F k j) (K + 1) M)
    (esum_respects' (fun k _ => eqv_symm (mul_esum' _ _ M)))

theorem bcc_zero (ha0 : Eqv (a 0) (ofR (R.ofQ 0))) : Eqv (bcc a R0 0) (ofR (R.ofQ 0)) :=
  eqv_trans (mul_respects ha0 (eqv_refl _)) (zero_mul_eqv _)

/-- `Σ_j g(u_j) = 0`. -/
theorem bc_sumG (ha0 : Eqv (a 0) (ofR (R.ofQ 0))) (hK : K < 2 ^ m) :
    Eqv (esum (bcG a K m R0) (2 ^ m)) (ofR (R.ofQ 0)) := by
  refine eqv_trans (esum_respects' (fun j _ => bcG_expand j)) (eqv_trans (bc_sum_swap
    (fun k j => pow (ωm m) (k * j)) (bcc a R0) _) (esum_zero_of (fun k hk => ?_)))
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h; exact eqv_trans (mul_respects (bcc_zero ha0) (eqv_refl _)) (zero_mul_eqv _)
  · exact eqv_trans (mul_respects (eqv_refl _) (dft_zero m k (fun hd => by
      have := Nat.le_of_dvd h hd; omega))) (mul_zero_eqv _)

/-- `Σ_j ω^{−jl} = 0`. -/
theorem bc_sumE {l : Nat} (hl1 : 1 ≤ l) (hlM : l < 2 ^ m) :
    Eqv (esum (fun j => pow (ωm m) ((2 ^ m - l) * j)) (2 ^ m)) (ofR (R.ofQ 0)) :=
  dft_zero m _ (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega)

/-- `Σ_j g(u_j) ω^{−jl} = 2^m a_l R₀^l`. -/
theorem bc_sumGE {l : Nat} (hl1 : 1 ≤ l) (hlK : l ≤ K) (hK : 2 * K < 2 ^ m) :
    Eqv (esum (fun j => bcG a K m R0 j * pow (ωm m) ((2 ^ m - l) * j)) (2 ^ m))
      (ofR (R.ofQ (mq (2 ^ m))) * bcc a R0 l) := by
  have e1 : ∀ j, j < 2 ^ m → Eqv (bcG a K m R0 j * pow (ωm m) ((2 ^ m - l) * j))
      (esum (fun k => bcc a R0 k * pow (ωm m) ((k + (2 ^ m - l)) * j)) (K + 1)) := fun j _ => by
    refine eqv_trans (mul_respects (bcG_expand j) (eqv_refl _)) (eqv_trans (eqv_symm (esum_mul_right _ _ _))
      (esum_respects' (fun k _ => ?_)))
    refine eqv_trans (bc_assoc2 _ _ _) (mul_respects (eqv_refl _) (eqv_trans (eqv_symm (pow_addN _ _ _)) ?_))
    rw [Nat.add_mul]; exact eqv_refl _
  refine eqv_trans (esum_respects' e1) (eqv_trans (bc_sum_swap
    (fun k j => pow (ωm m) ((k + (2 ^ m - l)) * j)) (bcc a R0) _) ?_)
  refine eqv_trans (esum_single1 (F := fun k => bcc a R0 k * esum (fun j => pow (ωm m) ((k + (2 ^ m - l)) * j)) (2 ^ m)) (l := l) (by omega) (fun k hk hkl => eqv_trans (mul_respects (eqv_refl _)
    (dft_zero m _ (nd_lemma (by omega) (by omega) (by omega)))) (mul_zero_eqv _))) ?_
  have e2 : l + (2 ^ m - l) = 2 ^ m := by omega
  show Eqv (bcc a R0 l * esum (fun j => pow (ωm m) ((l + (2 ^ m - l)) * j)) (2 ^ m)) _
  rw [e2]
  exact eqv_trans (mul_respects (eqv_refl _) (dft_full (Nat.dvd_refl _))) (mul_comm _ _)

/-- `Σ_j conj g(u_j) ω^{−jl} = 0`. -/
theorem bc_sumcGE {l : Nat} (hl1 : 1 ≤ l) (hlK : l ≤ K) (hK : 2 * K < 2 ^ m) :
    Eqv (esum (fun j => conj (bcG a K m R0 j) * pow (ωm m) ((2 ^ m - l) * j)) (2 ^ m)) (ofR (R.ofQ 0)) := by
  have e1 : ∀ j, j < 2 ^ m → Eqv (conj (bcG a K m R0 j) * pow (ωm m) ((2 ^ m - l) * j))
      (esum (fun k => conj (bcc a R0 k) * pow (ωm m) ((k * (2 ^ m - 1) + (2 ^ m - l)) * j)) (K + 1)) := fun j _ => by
    refine eqv_trans (mul_respects (eqv_trans (cj_respects (bcG_expand j)) (conj_esum _ _)) (eqv_refl _))
      (eqv_trans (eqv_symm (esum_mul_right _ _ _)) (esum_respects' (fun k _ => ?_)))
    refine eqv_trans (mul_respects (eqv_trans (ru_conjmul _ _) (mul_respects (eqv_refl _) (conj_ωpow m _)))
      (eqv_refl _)) (eqv_trans (bc_assoc2 _ _ _) (mul_respects (eqv_refl _) (eqv_trans (eqv_symm (pow_addN _ _ _)) ?_)))
    rw [show k * j * (2 ^ m - 1) + (2 ^ m - l) * j = (k * (2 ^ m - 1) + (2 ^ m - l)) * j by iring]
    exact eqv_refl _
  refine eqv_trans (esum_respects' e1) (eqv_trans (bc_sum_swap
    (fun k j => pow (ωm m) ((k * (2 ^ m - 1) + (2 ^ m - l)) * j)) (fun k => conj (bcc a R0 k)) _) ?_)
  exact esum_zero_of (fun k hk => eqv_trans (mul_respects (eqv_refl _)
    (dft_zero m _ (nd_conj hl1 hlK (by omega) hK))) (mul_zero_eqv _))

/-- `Σ_j Re g(u_j) = 0`. -/
theorem bc_sumf (ha0 : Eqv (a 0) (ofR (R.ofQ 0))) (hK : K < 2 ^ m) :
    Eqv (esum (fun j => ofR (bcG a K m R0 j).re) (2 ^ m)) (ofR (R.ofQ 0)) :=
  eqv_trans (esum_respects' (fun j _ => bc_re _)) (eqv_trans (eqv_symm (mul_esum' _ _ _))
    (eqv_trans (mul_respects (eqv_refl _) (eqv_trans (esum_add2 _ _ _) (add_respects (bc_sumG ha0 hK)
      (eqv_trans (eqv_symm (conj_esum _ _)) (eqv_trans (cj_respects (bc_sumG ha0 hK)) bc_conj0))))) bc_h0))

/-- `Σ_j Re g(u_j) ω^{−jl} = 2^{m−1} a_l R₀^l`. -/
theorem bc_sumfE {l : Nat} (hl1 : 1 ≤ l) (hlK : l ≤ K) (hK : 2 * K < 2 ^ m) :
    Eqv (esum (fun j => ofR (bcG a K m R0 j).re * pow (ωm m) ((2 ^ m - l) * j)) (2 ^ m))
      (ofR (R.ofQ (invSucc 1)) * (ofR (R.ofQ (mq (2 ^ m))) * bcc a R0 l)) :=
  eqv_trans (esum_respects' (fun j _ => bc_fE _ _)) (eqv_trans (eqv_symm (mul_esum' _ _ _))
    (eqv_trans (mul_respects (eqv_refl _) (eqv_trans (esum_add2 _ _ _) (add_respects (bc_sumGE hl1 hlK hK)
      (bc_sumcGE hl1 hlK hK)))) (bc_h1 _)))

theorem nonneg_of_mq_mul {N : Nat} {x : R} (h : R.Le (R.ofQ 0) (R.ofQ (mq (N + 1)) * x)) : R.Le (R.ofQ 0) x :=
  R.le_of_le_of_eqv (R.mul_nonneg (R.ofQ_le (invSucc_nonneg N)) h)
    (RE.eqv [x] (e1 := .mul (.const (invSucc N)) (.mul (.const (mq (N + 1))) (.var 0))) (e2 := .var 0) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc]; first | iring | (push_cast; iring))

/-- **One direction**: `½ Re(s a_l R₀^l) ≤ λ` when `|Re(s ω^t)| ≤ 1`. -/
theorem bc_dir {l : Nat} {lam : R} (ha0 : Eqv (a 0) (ofR (R.ofQ 0))) (hl1 : 1 ≤ l) (hlK : l ≤ K)
    (hK : 2 * K < 2 ^ m) (hf : ∀ j, j < 2 ^ m → R.Le (bcG a K m R0 j).re lam)
    (s : Cx) (hs : ∀ t, R.Le (R.abs (s * pow (ωm m) t).re) (R.ofQ 1)) :
    R.Le (R.ofQ (invSucc 1) * (s * bcc a R0 l).re) lam := by
  have hX : ∀ j, j < 2 ^ m → R.Le (R.ofQ 0) (ofR (lam + -(bcG a K m R0 j).re) *
      (ofR (R.ofQ 1) + s * pow (ωm m) ((2 ^ m - l) * j))).re := fun j hj => by
    have h1 := R.sub_nonneg (hf j hj)
    have h2 : R.Le (R.ofQ 0) (R.ofQ 1 + (s * pow (ωm m) ((2 ^ m - l) * j)).re) :=
      R.le_of_le_of_eqv (R.sub_nonneg (R.le_trans (R.neg_le_abs _) (hs _)))
        (RE.eqv [(s * pow (ωm m) ((2 ^ m - l) * j)).re] (e1 := .add (.const 1) (.neg (.neg (.var 0))))
          (e2 := .add (.const 1) (.var 0)) fun v => by qringc)
    exact R.le_of_le_of_eqv (R.mul_nonneg h1 h2) (RE.eqv [lam + -(bcG a K m R0 j).re,
      R.ofQ 1 + (s * pow (ωm m) ((2 ^ m - l) * j)).re, (ofR (R.ofQ 1) + s * pow (ωm m) ((2 ^ m - l) * j)).im]
      (e1 := .mul (.var 0) (.var 1)) (e2 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.var 2))))
      fun v => by qringc)
  have hsum : Eqv (esum (fun j => ofR (lam + -(bcG a K m R0 j).re) *
      (ofR (R.ofQ 1) + s * pow (ωm m) ((2 ^ m - l) * j))) (2 ^ m))
      ((ofR lam * ofR (R.ofQ (mq (2 ^ m))) + s * (ofR lam * ofR (R.ofQ 0))) +
        -(ofR (R.ofQ 0) + s * (ofR (R.ofQ (invSucc 1)) * (ofR (R.ofQ (mq (2 ^ m))) * bcc a R0 l)))) := by
    refine eqv_trans (esum_respects' (fun j _ => bc_X _ _ _ _)) (eqv_trans (esum_subC _ _ _) (add_respects ?_
      (neg_respects ?_)))
    · refine eqv_trans (esum_lin _ _ _ _) (add_respects ?_ (mul_respects (eqv_refl _) (eqv_trans
        (eqv_symm (mul_esum' _ _ _)) (mul_respects (eqv_refl _) (bc_sumE hl1 (by omega))))))
      exact eqv_trans (esum_respects' (fun j _ => eqv_symm (bc_m1 _))) (eqv_trans (eqv_symm (mul_esum' _ _ _))
        (mul_respects (eqv_refl _) (esum_cones _)))
    · exact eqv_trans (esum_lin _ _ _ _) (add_respects (bc_sumf ha0 (by omega))
        (mul_respects (eqv_refl _) (bc_sumfE hl1 hlK hK)))
  have h0 := R.le_of_le_of_eqv (esum_re_nonneg _ hX) (R.eqv_trans hsum.1 (bc_fin_re lam s (bcc a R0 l) (2 ^ m)))
  obtain ⟨N, hN⟩ : ∃ N, 2 ^ m = N + 1 := ⟨2 ^ m - 1, by have := @Nat.one_le_two_pow m; omega⟩
  rw [hN] at h0
  exact R.le_of_sub_nonneg (nonneg_of_mq_mul h0)

theorem two_half_le {x lam : R} (h : R.Le (R.ofQ (invSucc 1) * x) lam) : R.Le x (R.ofQ 2 * lam) :=
  R.le_of_eqv_of_le (RE.eqv [x] (e1 := .var 0) (e2 := .mul (.const 2) (.mul (.const (invSucc 1)) (.var 0)))
    fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, invSucc,
      show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; first | iring | (push_cast; iring))
    (R.mul_le_mul_left' (R.ofQ_le (by unfold Q.Le; decide)) h)

/-- **The Borel–Carathéodory coefficient bound**: `Re g ≤ λ` at the `2^m` samples gives `‖a_l R₀^l‖ ≤ 4λ`. -/
theorem bc_coef {l : Nat} {lam : R} (ha0 : Eqv (a 0) (ofR (R.ofQ 0))) (hl1 : 1 ≤ l) (hlK : l ≤ K)
    (hK : 2 * K < 2 ^ m) (hf : ∀ j, j < 2 ^ m → R.Le (bcG a K m R0 j).re lam) :
    R.Le (norm (bcc a R0 l)) (R.ofQ (mq 4) * lam) := by
  have d1 := bc_dir ha0 hl1 hlK hK hf (ofR (R.ofQ 1)) (fun t => R.le_of_eqv_of_le (R.abs_respects
    (RE.eqv [(pow (ωm m) t).re, (pow (ωm m) t).im] (e1 := .add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
      (e2 := .var 0) fun v => by qringc)) (ωpow_re_le m t))
  have d2 := bc_dir ha0 hl1 hlK hK hf (-ofR (R.ofQ 1)) (fun t => R.le_of_eqv_of_le (R.eqv_trans (R.abs_respects
    (RE.eqv [(pow (ωm m) t).re, (pow (ωm m) t).im] (e1 := .add (.mul (.neg (.const 1)) (.var 0)) (.neg (.mul (.neg (.const 0)) (.var 1))))
      (e2 := .neg (.var 0)) fun v => by qringc)) (R.abs_neg_eqv _)) (ωpow_re_le m t))
  have d3 := bc_dir ha0 hl1 hlK hK hf cI (fun t => R.le_of_eqv_of_le (R.eqv_trans (R.abs_respects
    (RE.eqv [(pow (ωm m) t).re, (pow (ωm m) t).im] (e1 := .add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.var 1))))
      (e2 := .neg (.var 1)) fun v => by qringc)) (R.abs_neg_eqv _)) (ωpow_im_le m t))
  have d4 := bc_dir ha0 hl1 hlK hK hf (-cI) (fun t => R.le_of_eqv_of_le (R.abs_respects
    (RE.eqv [(pow (ωm m) t).re, (pow (ωm m) t).im] (e1 := .add (.mul (.neg (.const 0)) (.var 0)) (.neg (.mul (.neg (.const 1)) (.var 1))))
      (e2 := .var 1) fun v => by qringc)) (ωpow_im_le m t))
  have hre : R.Le (R.abs (bcc a R0 l).re) (R.ofQ 2 * lam) := R.abs_le_of_both
    (R.le_of_eqv_of_le (RE.eqv [(bcc a R0 l).re, (bcc a R0 l).im] (e1 := .var 0)
      (e2 := .add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) fun v => by qringc) (two_half_le d1))
    (R.le_of_eqv_of_le (RE.eqv [(bcc a R0 l).re, (bcc a R0 l).im] (e1 := .neg (.var 0))
      (e2 := .add (.mul (.neg (.const 1)) (.var 0)) (.neg (.mul (.neg (.const 0)) (.var 1)))) fun v => by qringc) (two_half_le d2))
  have him : R.Le (R.abs (bcc a R0 l).im) (R.ofQ 2 * lam) := R.abs_le_of_both
    (R.le_of_eqv_of_le (RE.eqv [(bcc a R0 l).re, (bcc a R0 l).im] (e1 := .var 1)
      (e2 := .add (.mul (.neg (.const 0)) (.var 0)) (.neg (.mul (.neg (.const 1)) (.var 1)))) fun v => by qringc) (two_half_le d4))
    (R.le_of_eqv_of_le (RE.eqv [(bcc a R0 l).re, (bcc a R0 l).im] (e1 := .neg (.var 1))
      (e2 := .add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.var 1)))) fun v => by qringc) (two_half_le d3))
  exact R.le_trans (R.add_le_add hre him) (R.le_of_eqv (RE.eqv [lam] (e1 := .add (.mul (.const 2) (.var 0))
    (.mul (.const 2) (.var 0))) (e2 := .mul (.const (mq 4)) (.var 0)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt,
        show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)))

end

end Cx

end TDLean.Constructive

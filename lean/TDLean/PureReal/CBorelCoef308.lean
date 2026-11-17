/-
  TDLean.PureReal.CBorelCoef308 -- **H353: the Borel–Carathéodory coefficient bound by discrete Fourier analysis,
  with no axioms at all** (the parts of `TDLean.Constructive.CxBorelCoef` that the Hurwitz chain uses): for
  `g(u) = Σ_{k≤K} a_k uᵏ` with `a₀ = 0` sampled at `u_j = R₀ ω_m^j` (`2K < 2^m`), the sums `Σ_j g(u_j) = 0`
  (`C.bc_sumG`), `Σ_j g(u_j) ω^{−jl} = 2^m a_l R₀^l` (`C.bc_sumGE`), `Σ_j conj g(u_j) ω^{−jl} = 0` (`C.bc_sumcGE`), and
  **`C.bc_coef`**: `Re g ≤ λ` at the samples gives `‖a_l R₀^l‖ ≤ 4λ`. The divisibility facts (`C.nd_lemma`,
  `C.nd_conj`, `C.bc_nd`) are proved without `omega` (the core lemmas on `Nat` subtraction carry `propext`).

  Guards: `TDLean/Audit/PureRealWave453.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CRootsUnity308
import TDLean.PureReal.CFdPoint
import TDLean.Factor.EuclidLoop
import TDLean.Factor.PureUnique

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

theorem bc_re (G : C) : Eqv (ofR G.re) (ofR (R.ofQ (invSucc 1)) * (G + conj G)) :=
  ⟨RE.eqvQ [G.re, G.im]
    (e1 := (.var 0))
    (e2 := (.add (.mul (.const (invSucc 1)) (.add (.var 0) (.var 0))) (.neg (.mul (.const 0) (.add (.var 1) (.neg (.var 1))))))) (by decide +kernel),
  RE.eqvQ [G.re, G.im]
    (e1 := (.const 0))
    (e2 := (.add (.mul (.const (invSucc 1)) (.add (.var 1) (.neg (.var 1)))) (.mul (.const 0) (.add (.var 0) (.var 0))))) (by decide +kernel)⟩
theorem bc_fE (G X : C) : Eqv (ofR G.re * X) (ofR (R.ofQ (invSucc 1)) * (G * X + conj G * X)) :=
  ⟨RE.eqvQ [G.re, G.im, X.re, X.im]
    (e1 := (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.const 0) (.var 3)))))
    (e2 := (.add (.mul (.const (invSucc 1)) (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.neg (.var 1)) (.var 3)))))) (.neg (.mul (.const 0) (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 0) (.var 3)) (.mul (.neg (.var 1)) (.var 2)))))))) (by decide +kernel),
  RE.eqvQ [G.re, G.im, X.re, X.im]
    (e1 := (.add (.mul (.var 0) (.var 3)) (.mul (.const 0) (.var 2))))
    (e2 := (.add (.mul (.const (invSucc 1)) (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 0) (.var 3)) (.mul (.neg (.var 1)) (.var 2))))) (.mul (.const 0) (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.neg (.var 1)) (.var 3)))))))) (by decide +kernel)⟩
theorem bc_X (L F : R) (s E : C) : Eqv (ofR (L + -F) * (ofR (R.ofQ 1) + s * E)) ((ofR L + s * (ofR L * E)) + -(ofR F + s * (ofR F * E))) :=
  ⟨RE.eqvQ [L, F, s.re, s.im, E.re, E.im]
    (e1 := (.add (.mul (.add (.var 0) (.neg (.var 1))) (.add (.const 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))) (.neg (.mul (.const 0) (.add (.const 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))))))
    (e2 := (.add (.add (.var 0) (.add (.mul (.var 2) (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.const 0) (.var 5))))) (.neg (.mul (.var 3) (.add (.mul (.var 0) (.var 5)) (.mul (.const 0) (.var 4))))))) (.neg (.add (.var 1) (.add (.mul (.var 2) (.add (.mul (.var 1) (.var 4)) (.neg (.mul (.const 0) (.var 5))))) (.neg (.mul (.var 3) (.add (.mul (.var 1) (.var 5)) (.mul (.const 0) (.var 4)))))))))) (by decide +kernel),
  RE.eqvQ [L, F, s.re, s.im, E.re, E.im]
    (e1 := (.add (.mul (.add (.var 0) (.neg (.var 1))) (.add (.const 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))) (.mul (.const 0) (.add (.const 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))))))
    (e2 := (.add (.add (.const 0) (.add (.mul (.var 2) (.add (.mul (.var 0) (.var 5)) (.mul (.const 0) (.var 4)))) (.mul (.var 3) (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.const 0) (.var 5))))))) (.neg (.add (.const 0) (.add (.mul (.var 2) (.add (.mul (.var 1) (.var 5)) (.mul (.const 0) (.var 4)))) (.mul (.var 3) (.add (.mul (.var 1) (.var 4)) (.neg (.mul (.const 0) (.var 5)))))))))) (by decide +kernel)⟩
theorem bc_assoc2 (c A B : C) : Eqv ((c * A) * B) (c * (A * B)) :=
  ⟨RE.eqvQ [c.re, c.im, A.re, A.im, B.re, B.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5)))))
    (e2 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))))) (by decide +kernel),
  RE.eqvQ [c.re, c.im, A.re, A.im, B.re, B.im]
    (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 5)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 4))))
    (e2 := (.add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))))) (by decide +kernel)⟩
theorem bc_conj0 : Eqv (conj (ofR (R.ofQ 0))) (ofR (R.ofQ 0)) :=
  ⟨RE.eqvQ []
    (e1 := (.const 0))
    (e2 := (.const 0)) (by decide +kernel),
  RE.eqvQ []
    (e1 := (.neg (.const 0)))
    (e2 := (.const 0)) (by decide +kernel)⟩
theorem bc_h0 : Eqv (ofR (R.ofQ (invSucc 1)) * (ofR (R.ofQ 0) + ofR (R.ofQ 0))) (ofR (R.ofQ 0)) :=
  ⟨RE.eqvQ []
    (e1 := (.add (.mul (.const (invSucc 1)) (.add (.const 0) (.const 0))) (.neg (.mul (.const 0) (.add (.const 0) (.const 0))))))
    (e2 := (.const 0)) (by decide +kernel),
  RE.eqvQ []
    (e1 := (.add (.mul (.const (invSucc 1)) (.add (.const 0) (.const 0))) (.mul (.const 0) (.add (.const 0) (.const 0)))))
    (e2 := (.const 0)) (by decide +kernel)⟩
theorem bc_h1 (Y : C) : Eqv (ofR (R.ofQ (invSucc 1)) * (Y + ofR (R.ofQ 0))) (ofR (R.ofQ (invSucc 1)) * Y) :=
  ⟨RE.eqvQ [Y.re, Y.im]
    (e1 := (.add (.mul (.const (invSucc 1)) (.add (.var 0) (.const 0))) (.neg (.mul (.const 0) (.add (.var 1) (.const 0))))))
    (e2 := (.add (.mul (.const (invSucc 1)) (.var 0)) (.neg (.mul (.const 0) (.var 1))))) (by decide +kernel),
  RE.eqvQ [Y.re, Y.im]
    (e1 := (.add (.mul (.const (invSucc 1)) (.add (.var 1) (.const 0))) (.mul (.const 0) (.add (.var 0) (.const 0)))))
    (e2 := (.add (.mul (.const (invSucc 1)) (.var 1)) (.mul (.const 0) (.var 0)))) (by decide +kernel)⟩
theorem bc_neg0 : Eqv (-ofR (R.ofQ 0)) (ofR (R.ofQ 0)) :=
  ⟨RE.eqvQ []
    (e1 := (.neg (.const 0)))
    (e2 := (.const 0)) (by decide +kernel),
  RE.eqvQ []
    (e1 := (.neg (.const 0)))
    (e2 := (.const 0)) (by decide +kernel)⟩
theorem bc_m1 (c : C) : Eqv (c * ofR (R.ofQ 1)) c :=
  ⟨RE.eqvQ [c.re, c.im]
    (e1 := (.add (.mul (.var 0) (.const 1)) (.neg (.mul (.var 1) (.const 0)))))
    (e2 := (.var 0)) (by decide +kernel),
  RE.eqvQ [c.re, c.im]
    (e1 := (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 1))))
    (e2 := (.var 1)) (by decide +kernel)⟩
theorem bc_negadd (A B : C) : Eqv (-A + -B) (-(A + B)) :=
  ⟨RE.eqvQ [A.re, A.im, B.re, B.im]
    (e1 := (.add (.neg (.var 0)) (.neg (.var 2))))
    (e2 := (.neg (.add (.var 0) (.var 2)))) (by decide +kernel),
  RE.eqvQ [A.re, A.im, B.re, B.im]
    (e1 := (.add (.neg (.var 1)) (.neg (.var 3))))
    (e2 := (.neg (.add (.var 1) (.var 3)))) (by decide +kernel)⟩
theorem zzdbor_re1 (v0 v1 v2 v3 v4 : Q) (M : Nat) :
    Q.Eqv (((((v0) * (qn M)) + (-((0) * (0)))) + (((v1) * (((v0) * (0)) + (-((0) * (0))))) + (-((v2) * (((v0) * (0)) + ((0) * (0))))))) + (-((0) + (((v1) * (((invSucc 1) * (((qn M) * (v3)) + (-((0) * (v4))))) + (-((0) * (((qn M) * (v4)) + ((0) * (v3))))))) + (-((v2) * (((invSucc 1) * (((qn M) * (v4)) + ((0) * (v3)))) + ((0) * (((qn M) * (v3)) + (-((0) * (v4)))))))))))) ((qn M) * ((v0) + (-((invSucc 1) * (((v1) * (v3)) + (-((v2) * (v4)))))))) := by pring

theorem bc_fin_re (lam : R) (s c : C) (M : Nat) :
    R.Eqv (((ofR lam * ofR (R.ofQ (qn M)) + s * (ofR lam * ofR (R.ofQ 0))) +
      -(ofR (R.ofQ 0) + s * (ofR (R.ofQ (invSucc 1)) * (ofR (R.ofQ (qn M)) * c)))).re)
      (R.ofQ (qn M) * (lam + -(R.ofQ (invSucc 1) * (s * c).re))) :=
  RE.eqv [lam, s.re, s.im, c.re, c.im]
    (e1 := (.add (.add (.add (.mul (.var 0) (.const (qn M))) (.neg (.mul (.const 0) (.const 0)))) (.add (.mul (.var 1) (.add (.mul (.var 0) (.const 0)) (.neg (.mul (.const 0) (.const 0))))) (.neg (.mul (.var 2) (.add (.mul (.var 0) (.const 0)) (.mul (.const 0) (.const 0))))))) (.neg (.add (.const 0) (.add (.mul (.var 1) (.add (.mul (.const (invSucc 1)) (.add (.mul (.const (qn M)) (.var 3)) (.neg (.mul (.const 0) (.var 4))))) (.neg (.mul (.const 0) (.add (.mul (.const (qn M)) (.var 4)) (.mul (.const 0) (.var 3))))))) (.neg (.mul (.var 2) (.add (.mul (.const (invSucc 1)) (.add (.mul (.const (qn M)) (.var 4)) (.mul (.const 0) (.var 3)))) (.mul (.const 0) (.add (.mul (.const (qn M)) (.var 3)) (.neg (.mul (.const 0) (.var 4)))))))))))))
    (e2 := (.mul (.const (qn M)) (.add (.var 0) (.neg (.mul (.const (invSucc 1)) (.add (.mul (.var 1) (.var 3)) (.neg (.mul (.var 2) (.var 4))))))))) fun v => zzdbor_re1 (v 0) (v 1) (v 2) (v 3) (v 4) M

/-- The sample `g(R₀ ω^j)` of `g(u) = Σ_{k≤K} a_k uᵏ`. -/
abbrev bcG (a : Nat → C) (K m : Nat) (R0 : R) (j : Nat) : C :=
  esum (fun k => a k * pow (ofR R0 * pow (ωm m) j) k) (K + 1)

/-- `c_k = a_k R₀ᵏ`. -/
abbrev bcc (a : Nat → C) (R0 : R) (k : Nat) : C := a k * pow (ofR R0) k

theorem cj_respects {a b : C} (h : Eqv a b) : Eqv (conj a) (conj b) := ⟨h.1, R.neg_respects h.2⟩

theorem bc_term (a : Nat → C) (m : Nat) (R0 : R) (j k : Nat) :
    Eqv (a k * pow (ofR R0 * pow (ωm m) j) k) (bcc a R0 k * pow (ωm m) (k * j)) := by
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans (pow_mul _ _ k) (mul_respects (eqv_refl _)
    (eqv_symm (pow_mulN _ j k))))) ?_
  rw [Nat.mul_comm j k]; exact bc_assoc _ _ _

theorem esum_single1 {F : Nat → C} {l : Nat} : ∀ {N : Nat}, l < N →
    (∀ k, k < N → k ≠ l → Eqv (F k) (ofR (R.ofQ 0))) → Eqv (esum F N) (F l)
  | 0, hl, _ => absurd hl (Nat.not_lt_zero _)
  | N + 1, hl, h => by
    rcases Nat.lt_or_ge l N with hlN | hlN
    · exact eqv_trans (add_respects (esum_single1 hlN (fun k hk hkl => h k (Nat.lt_succ_of_lt hk) hkl))
        (h N (Nat.lt_succ_self N) (fun e => Nat.lt_irrefl N (e ▸ hlN)))) (pi6 _)
    · have e : l = N := Nat.le_antisymm (Nat.le_of_lt_succ hl) hlN
      subst e
      exact eqv_trans (add_respects (esum_zero_of (fun k hk => h k (Nat.lt_succ_of_lt hk) (Nat.ne_of_lt hk)))
        (eqv_refl _)) (pi1 _)

theorem esum_negC (u : Nat → C) : ∀ M, Eqv (esum (fun j => -u j) M) (-esum u M)
  | 0 => eqv_symm bc_neg0
  | M + 1 => eqv_trans (add_respects (esum_negC u M) (eqv_refl _)) (bc_negadd _ _)

theorem esum_lin (u v : Nat → C) (s : C) (M : Nat) :
    Eqv (esum (fun j => u j + s * v j) M) (esum u M + s * esum v M) :=
  eqv_trans (esum_add2 _ _ M) (add_respects (eqv_refl _) (eqv_symm (mul_esum' s v M)))

theorem esum_subC (u v : Nat → C) (M : Nat) :
    Eqv (esum (fun j => u j + -v j) M) (esum u M + -esum v M) :=
  eqv_trans (esum_add2 _ _ M) (add_respects (eqv_refl _) (esum_negC v M))

theorem esum_re_nonneg {X : Nat → C} : ∀ M, (∀ j, j < M → R.Le (R.ofQ 0) (X j).re) →
    R.Le (R.ofQ 0) (esum X M).re
  | 0, _ => R.le_refl _
  | M + 1, h => R.add_nn (esum_re_nonneg M (fun j hj => h j (Nat.lt_succ_of_lt hj))) (h M (Nat.lt_succ_self M))

theorem bc_add_rc {a b : Nat} : ∀ {d : Nat}, a + d = b + d → a = b
  | 0, h => h
  | _ + 1, h => bc_add_rc (Nat.succ.inj h)

theorem nd_lemma {M x : Nat} (h0 : 0 < x) (h1 : x < M + M) (h2 : x ≠ M) : ¬ M ∣ x := by
  rintro ⟨c, rfl⟩
  match c with
  | 0 => exact Nat.lt_irrefl 0 h0
  | 1 => exact h2 (Nat.mul_one M)
  | c + 2 =>
    have h3 : M * 2 ≤ M * (c + 2) := Nat.mul_le_mul_left M (Nat.le_add_left 2 c)
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le h1 (Nat.le_trans (Nat.le_of_eq (Nat.mul_two M).symm) h3))

theorem nd_conj {M k l K : Nat} (hl1 : 1 ≤ l) (hlK : l ≤ K) (hk : k ≤ K) (hK : 2 * K < M) :
    ¬ M ∣ k * (M - 1) + (M - l) := by
  intro hd
  have hKM : K < M := Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left K K) (Nat.le_of_eq (Nat.two_mul K).symm)) hK
  have hM1 : 1 ≤ M := Nat.le_trans hl1 (Nat.le_of_lt (Nat.lt_of_le_of_lt hlK hKM))
  have ha : M - 1 + 1 = M := ru_sub1 M hM1
  have hd' : l + (M - l) = M := TDLean.Factor.Pure.add_sub_of_le' (Nat.le_of_lt (Nat.lt_of_le_of_lt hlK hKM))
  generalize M - 1 = a at hd ha
  generalize M - l = d at hd hd'
  have e : (k * a + d) + (k + l) = (k + 1) * M := by
    have e1 : (k * a + d) + (k + l) = k * a + k + (l + d) := by nring
    rw [e1, hd', ← ha]
    show k * a + k + (a + 1) = (k + 1) * (a + 1)
    nring
  have hd2 : M ∣ k + l := TDLean.Factor.Pure.dvd_of_dvd_add (e ▸ ⟨k + 1, Nat.mul_comm (k + 1) M⟩) hd
  have hkl : 0 < k + l := Nat.lt_of_lt_of_le hl1 (Nat.le_add_left l k)
  have h4 := TDLean.Factor.EuclidLoop.le_of_dvd' hkl hd2
  have h5 : k + l ≤ 2 * K := Nat.le_trans (Nat.add_le_add hk hlK) (Nat.le_of_eq (Nat.two_mul K).symm)
  exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (Nat.le_trans h4 h5) hK)

theorem bc_lt {l K M : Nat} (hlK : l ≤ K) (hK : 2 * K < M) : l < M :=
  Nat.lt_of_le_of_lt (Nat.le_trans hlK (Nat.le_trans (Nat.le_add_left K K) (Nat.le_of_eq (Nat.two_mul K).symm))) hK

/-- `k + (M − l)` is not a multiple of `M` for `k ≠ l`, `k, l ≤ K`, `1 ≤ l`, `2K < M`. -/
theorem bc_nd {k l K M : Nat} (hl1 : 1 ≤ l) (hlK : l ≤ K) (hK : 2 * K < M) (hk : k ≤ K) (hkl : k ≠ l) :
    ¬ M ∣ k + (M - l) := by
  have hlM := bc_lt hlK hK
  have hkM := bc_lt hk hK
  have hd' : l + (M - l) = M := TDLean.Factor.Pure.add_sub_of_le' (Nat.le_of_lt hlM)
  generalize M - l = d at hd' ⊢
  refine nd_lemma ?_ ?_ ?_
  · rcases Nat.eq_zero_or_pos d with h | h
    · subst h; exact absurd (Nat.lt_of_lt_of_le hlM (Nat.le_of_eq hd'.symm)) (Nat.lt_irrefl _)
    · exact Nat.lt_of_lt_of_le h (Nat.le_add_left d k)
  · exact Nat.add_lt_add_of_lt_of_le hkM (Nat.le_trans (Nat.le_add_left d l) (Nat.le_of_eq hd'))
  · intro e
    exact hkl (bc_add_rc (e.trans hd'.symm))

section
variable {a : Nat → C} {K m : Nat} {R0 : R}

theorem bcG_expand (j : Nat) :
    Eqv (bcG a K m R0 j) (esum (fun k => bcc a R0 k * pow (ωm m) (k * j)) (K + 1)) :=
  esum_respects' (fun k _ => bc_term a m R0 j k)

theorem bc_sum_swap (F : Nat → Nat → C) (c : Nat → C) (M : Nat) :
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
  · exact eqv_trans (mul_respects (eqv_refl _) (dft_zero m k (fun hd => Nat.lt_irrefl _
      (Nat.lt_of_le_of_lt (Nat.le_trans (TDLean.Factor.EuclidLoop.le_of_dvd' h hd) (Nat.le_of_lt_succ hk)) hK))))
      (mul_zero_eqv _)

/-- `Σ_j ω^{−jl} = 0`. -/
theorem bc_sumE {l : Nat} (hl1 : 1 ≤ l) (hlM : l < 2 ^ m) :
    Eqv (esum (fun j => pow (ωm m) ((2 ^ m - l) * j)) (2 ^ m)) (ofR (R.ofQ 0)) :=
  dft_zero m _ (fun hd => by
    have hd' : l + (2 ^ m - l) = 2 ^ m := TDLean.Factor.Pure.add_sub_of_le' (Nat.le_of_lt hlM)
    generalize 2 ^ m - l = d at hd hd'
    match d, hd, hd' with
    | 0, _, hd' => exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hlM (Nat.le_of_eq hd'.symm))
    | d + 1, hd, hd' =>
      have h4 := TDLean.Factor.EuclidLoop.le_of_dvd' (Nat.zero_lt_succ d) hd
      exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt h4 (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_left hl1)
        (Nat.le_of_eq hd'))))

/-- `Σ_j g(u_j) ω^{−jl} = 2^m a_l R₀^l`. -/
theorem bc_sumGE {l : Nat} (hl1 : 1 ≤ l) (hlK : l ≤ K) (hK : 2 * K < 2 ^ m) :
    Eqv (esum (fun j => bcG a K m R0 j * pow (ωm m) ((2 ^ m - l) * j)) (2 ^ m))
      (ofR (R.ofQ (qn (2 ^ m))) * bcc a R0 l) := by
  have e1 : ∀ j, j < 2 ^ m → Eqv (bcG a K m R0 j * pow (ωm m) ((2 ^ m - l) * j))
      (esum (fun k => bcc a R0 k * pow (ωm m) ((k + (2 ^ m - l)) * j)) (K + 1)) := fun j _ => by
    refine eqv_trans (mul_respects (bcG_expand j) (eqv_refl _)) (eqv_trans (eqv_symm (esum_mul_right _ _ _))
      (esum_respects' (fun k _ => ?_)))
    refine eqv_trans (bc_assoc2 _ _ _) (mul_respects (eqv_refl _) (eqv_trans (eqv_symm (pow_addN _ _ _)) ?_))
    rw [show (k + (2 ^ m - l)) * j = k * j + (2 ^ m - l) * j by generalize 2 ^ m - l = d; nring]
    exact eqv_refl _
  refine eqv_trans (esum_respects' e1) (eqv_trans (bc_sum_swap
    (fun k j => pow (ωm m) ((k + (2 ^ m - l)) * j)) (bcc a R0) _) ?_)
  refine eqv_trans (esum_single1 (F := fun k => bcc a R0 k * esum (fun j => pow (ωm m) ((k + (2 ^ m - l)) * j)) (2 ^ m)) (l := l) (Nat.lt_succ_of_le hlK) (fun k hk hkl => eqv_trans (mul_respects (eqv_refl _)
    (dft_zero m _ (bc_nd hl1 hlK hK (Nat.le_of_lt_succ hk) hkl))) (mul_zero_eqv _))) ?_
  have e2 : l + (2 ^ m - l) = 2 ^ m := TDLean.Factor.Pure.add_sub_of_le' (Nat.le_of_lt (bc_lt hlK hK))
  show Eqv (bcc a R0 l * esum (fun j => pow (ωm m) ((l + (2 ^ m - l)) * j)) (2 ^ m)) _
  rw [e2]
  exact eqv_trans (mul_respects (eqv_refl _) (dft_full ⟨1, (Nat.mul_one _).symm⟩)) (mul_comm _ _)

/-- `Σ_j conj g(u_j) ω^{−jl} = 0`. -/
theorem bc_sumcGE {l : Nat} (hl1 : 1 ≤ l) (hlK : l ≤ K) (hK : 2 * K < 2 ^ m) :
    Eqv (esum (fun j => conj (bcG a K m R0 j) * pow (ωm m) ((2 ^ m - l) * j)) (2 ^ m)) (ofR (R.ofQ 0)) := by
  have e1 : ∀ j, j < 2 ^ m → Eqv (conj (bcG a K m R0 j) * pow (ωm m) ((2 ^ m - l) * j))
      (esum (fun k => conj (bcc a R0 k) * pow (ωm m) ((k * (2 ^ m - 1) + (2 ^ m - l)) * j)) (K + 1)) := fun j _ => by
    refine eqv_trans (mul_respects (eqv_trans (cj_respects (bcG_expand j)) (conj_esum _ _)) (eqv_refl _))
      (eqv_trans (eqv_symm (esum_mul_right _ _ _)) (esum_respects' (fun k _ => ?_)))
    refine eqv_trans (mul_respects (eqv_trans (ru_conjmul _ _) (mul_respects (eqv_refl _) (conj_ωpow m _)))
      (eqv_refl _)) (eqv_trans (bc_assoc2 _ _ _) (mul_respects (eqv_refl _) (eqv_trans (eqv_symm (pow_addN _ _ _)) ?_)))
    rw [show k * j * (2 ^ m - 1) + (2 ^ m - l) * j = (k * (2 ^ m - 1) + (2 ^ m - l)) * j by
      generalize 2 ^ m - 1 = a; generalize 2 ^ m - l = d; nring]
    exact eqv_refl _
  refine eqv_trans (esum_respects' e1) (eqv_trans (bc_sum_swap
    (fun k j => pow (ωm m) ((k * (2 ^ m - 1) + (2 ^ m - l)) * j)) (fun k => conj (bcc a R0 k)) _) ?_)
  exact esum_zero_of (fun k hk => eqv_trans (mul_respects (eqv_refl _)
    (dft_zero m _ (nd_conj hl1 hlK (Nat.le_of_lt_succ hk) hK))) (mul_zero_eqv _))

/-- `Σ_j Re g(u_j) = 0`. -/
theorem bc_sumf (ha0 : Eqv (a 0) (ofR (R.ofQ 0))) (hK : K < 2 ^ m) :
    Eqv (esum (fun j => ofR (bcG a K m R0 j).re) (2 ^ m)) (ofR (R.ofQ 0)) :=
  eqv_trans (esum_respects' (fun j _ => bc_re _)) (eqv_trans (eqv_symm (mul_esum' _ _ _))
    (eqv_trans (mul_respects (eqv_refl _) (eqv_trans (esum_add2 _ _ _) (add_respects (bc_sumG ha0 hK)
      (eqv_trans (eqv_symm (conj_esum _ _)) (eqv_trans (cj_respects (bc_sumG ha0 hK)) bc_conj0))))) bc_h0))

/-- `Σ_j Re g(u_j) ω^{−jl} = 2^{m−1} a_l R₀^l`. -/
theorem bc_sumfE {l : Nat} (hl1 : 1 ≤ l) (hlK : l ≤ K) (hK : 2 * K < 2 ^ m) :
    Eqv (esum (fun j => ofR (bcG a K m R0 j).re * pow (ωm m) ((2 ^ m - l) * j)) (2 ^ m))
      (ofR (R.ofQ (invSucc 1)) * (ofR (R.ofQ (qn (2 ^ m))) * bcc a R0 l)) :=
  eqv_trans (esum_respects' (fun j _ => bc_fE _ _)) (eqv_trans (eqv_symm (mul_esum' _ _ _))
    (eqv_trans (mul_respects (eqv_refl _) (eqv_trans (esum_add2 _ _ _) (add_respects (bc_sumGE hl1 hlK hK)
      (bc_sumcGE hl1 hlK hK)))) (bc_h1 _)))

theorem zzdbor_re2 (v0 : Q) (N : Nat) :
    Q.Eqv ((invSucc N) * ((qn (N + 1)) * (v0))) (v0) := by pring

theorem nonneg_of_mq_mul {N : Nat} {x : R} (h : R.Le (R.ofQ 0) (R.ofQ (qn (N + 1)) * x)) : R.Le (R.ofQ 0) x :=
  R.le_of_le_of_eqv (R.mul_nonneg (R.ofQ_le (Q.invSucc_nonneg N)) h)
    (RE.eqv [x] (e1 := .mul (.const (invSucc N)) (.mul (.const (qn (N + 1))) (.var 0))) (e2 := .var 0) fun v => zzdbor_re2 (v 0) N)

/-- **One direction**: `½ Re(s a_l R₀^l) ≤ λ` when `|Re(s ω^t)| ≤ 1`. -/
theorem bc_dir {l : Nat} {lam : R} (ha0 : Eqv (a 0) (ofR (R.ofQ 0))) (hl1 : 1 ≤ l) (hlK : l ≤ K)
    (hK : 2 * K < 2 ^ m) (hf : ∀ j, j < 2 ^ m → R.Le (bcG a K m R0 j).re lam)
    (s : C) (hs : ∀ t, R.Le (R.abs (s * pow (ωm m) t).re) (R.ofQ 1)) :
    R.Le (R.ofQ (invSucc 1) * (s * bcc a R0 l).re) lam := by
  have hX : ∀ j, j < 2 ^ m → R.Le (R.ofQ 0) (ofR (lam + -(bcG a K m R0 j).re) *
      (ofR (R.ofQ 1) + s * pow (ωm m) ((2 ^ m - l) * j))).re := fun j hj => by
    have h1 := R.sub_nonneg (hf j hj)
    have h2 : R.Le (R.ofQ 0) (R.ofQ 1 + (s * pow (ωm m) ((2 ^ m - l) * j)).re) :=
      R.le_of_le_of_eqv (R.sub_nonneg (R.le_trans (R.neg_le_abs _) (hs _)))
        (RE.eqvQ [(s * pow (ωm m) ((2 ^ m - l) * j)).re] (e1 := .add (.const 1) (.neg (.neg (.var 0))))
          (e2 := .add (.const 1) (.var 0)) (by decide +kernel))
    exact R.le_of_le_of_eqv (R.mul_nonneg h1 h2) (RE.eqvQ [lam + -(bcG a K m R0 j).re,
      R.ofQ 1 + (s * pow (ωm m) ((2 ^ m - l) * j)).re, (ofR (R.ofQ 1) + s * pow (ωm m) ((2 ^ m - l) * j)).im]
      (e1 := .mul (.var 0) (.var 1)) (e2 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.var 2))))
      (by decide +kernel))
  have hsum : Eqv (esum (fun j => ofR (lam + -(bcG a K m R0 j).re) *
      (ofR (R.ofQ 1) + s * pow (ωm m) ((2 ^ m - l) * j))) (2 ^ m))
      ((ofR lam * ofR (R.ofQ (qn (2 ^ m))) + s * (ofR lam * ofR (R.ofQ 0))) +
        -(ofR (R.ofQ 0) + s * (ofR (R.ofQ (invSucc 1)) * (ofR (R.ofQ (qn (2 ^ m))) * bcc a R0 l)))) := by
    refine eqv_trans (esum_respects' (fun j _ => bc_X _ _ _ _)) (eqv_trans (esum_subC _ _ _) (add_respects ?_
      (neg_respects ?_)))
    · refine eqv_trans (esum_lin _ _ _ _) (add_respects ?_ (mul_respects (eqv_refl _) (eqv_trans
        (eqv_symm (mul_esum' _ _ _)) (mul_respects (eqv_refl _) (bc_sumE hl1 (bc_lt hlK hK))))))
      exact eqv_trans (esum_respects' (fun j _ => eqv_symm (bc_m1 _))) (eqv_trans (eqv_symm (mul_esum' _ _ _))
        (mul_respects (eqv_refl _) (esum_cones _)))
    · exact eqv_trans (esum_lin _ _ _ _) (add_respects (bc_sumf ha0 (bc_lt (Nat.le_refl K) hK))
        (mul_respects (eqv_refl _) (bc_sumfE hl1 hlK hK)))
  have h0 := R.le_of_le_of_eqv (esum_re_nonneg _ hX) (R.eqv_trans hsum.1 (bc_fin_re lam s (bcc a R0 l) (2 ^ m)))
  obtain ⟨N, hN⟩ : ∃ N, 2 ^ m = N + 1 := ⟨2 ^ m - 1, (ru_sub1 _ (ru_two_pow_pos m)).symm⟩
  rw [hN] at h0
  exact R.le_of_sub_nonneg (nonneg_of_mq_mul h0)

theorem two_half_le {x lam : R} (h : R.Le (R.ofQ (invSucc 1) * x) lam) : R.Le x (R.ofQ 2 * lam) :=
  R.le_of_eqv_of_le (RE.eqvQ [x] (e1 := .var 0) (e2 := .mul (.const 2) (.mul (.const (invSucc 1)) (.var 0)))
    (by decide +kernel))
    (R.mul_le_mul_left (R.ofQ_le (by decide)) h)

/-- **The Borel–Carathéodory coefficient bound**: `Re g ≤ λ` at the `2^m` samples gives `‖a_l R₀^l‖ ≤ 4λ`. -/
theorem zzdbor_re3 (v0 : Q) :
    Q.Eqv (((2) * (v0)) + ((2) * (v0))) ((qn 4) * (v0)) := by pring

theorem bc_coef {l : Nat} {lam : R} (ha0 : Eqv (a 0) (ofR (R.ofQ 0))) (hl1 : 1 ≤ l) (hlK : l ≤ K)
    (hK : 2 * K < 2 ^ m) (hf : ∀ j, j < 2 ^ m → R.Le (bcG a K m R0 j).re lam) :
    R.Le (n1 (bcc a R0 l)) (R.ofQ (qn 4) * lam) := by
  have d1 := bc_dir ha0 hl1 hlK hK hf (ofR (R.ofQ 1)) (fun t => R.le_of_eqv_of_le (R.abs_respects
    (RE.eqvQ [(pow (ωm m) t).re, (pow (ωm m) t).im] (e1 := .add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1))))
      (e2 := .var 0) (by decide +kernel))) (ωpow_re_le m t))
  have d2 := bc_dir ha0 hl1 hlK hK hf (-ofR (R.ofQ 1)) (fun t => R.le_of_eqv_of_le (R.eqv_trans (R.abs_respects
    (RE.eqvQ [(pow (ωm m) t).re, (pow (ωm m) t).im] (e1 := .add (.mul (.neg (.const 1)) (.var 0)) (.neg (.mul (.neg (.const 0)) (.var 1))))
      (e2 := .neg (.var 0)) (by decide +kernel))) (R.abs_neg_eqv _)) (ωpow_re_le m t))
  have d3 := bc_dir ha0 hl1 hlK hK hf I (fun t => R.le_of_eqv_of_le (R.eqv_trans (R.abs_respects
    (RE.eqvQ [(pow (ωm m) t).re, (pow (ωm m) t).im] (e1 := .add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.var 1))))
      (e2 := .neg (.var 1)) (by decide +kernel))) (R.abs_neg_eqv _)) (ωpow_im_le m t))
  have d4 := bc_dir ha0 hl1 hlK hK hf (-I) (fun t => R.le_of_eqv_of_le (R.abs_respects
    (RE.eqvQ [(pow (ωm m) t).re, (pow (ωm m) t).im] (e1 := .add (.mul (.neg (.const 0)) (.var 0)) (.neg (.mul (.neg (.const 1)) (.var 1))))
      (e2 := .var 1) (by decide +kernel))) (ωpow_im_le m t))
  have hre : R.Le (R.abs (bcc a R0 l).re) (R.ofQ 2 * lam) := R.abs_le_of_both'
    (R.le_of_eqv_of_le (RE.eqvQ [(bcc a R0 l).re, (bcc a R0 l).im] (e1 := .var 0)
      (e2 := .add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (by decide +kernel)) (two_half_le d1))
    (R.le_of_eqv_of_le (RE.eqvQ [(bcc a R0 l).re, (bcc a R0 l).im] (e1 := .neg (.var 0))
      (e2 := .add (.mul (.neg (.const 1)) (.var 0)) (.neg (.mul (.neg (.const 0)) (.var 1)))) (by decide +kernel)) (two_half_le d2))
  have him : R.Le (R.abs (bcc a R0 l).im) (R.ofQ 2 * lam) := R.abs_le_of_both'
    (R.le_of_eqv_of_le (RE.eqvQ [(bcc a R0 l).re, (bcc a R0 l).im] (e1 := .var 1)
      (e2 := .add (.mul (.neg (.const 0)) (.var 0)) (.neg (.mul (.neg (.const 1)) (.var 1)))) (by decide +kernel)) (two_half_le d4))
    (R.le_of_eqv_of_le (RE.eqvQ [(bcc a R0 l).re, (bcc a R0 l).im] (e1 := .neg (.var 1))
      (e2 := .add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.var 1)))) (by decide +kernel)) (two_half_le d3))
  exact R.le_trans (R.add_le_add hre him) (R.le_of_eqv (RE.eqv [lam] (e1 := .add (.mul (.const 2) (.var 0))
    (.mul (.const 2) (.var 0))) (e2 := .mul (.const (qn 4)) (.var 0)) fun v => zzdbor_re3 (v 0)))

end

end C

end TDLean.PureReal

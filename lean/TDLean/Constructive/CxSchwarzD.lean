/-
  TDLean.Constructive.CxSchwarzD -- **the discrete Schwarz formula at roots of unity** (W718, sharp Turing sides,
  part 1: the Poisson–Jensen route).

  For `g(u) = Σ_{k≤K} a_k uᵏ` with `a₀ = 0` and `2K < 2^m`, the samples `u_j = R₀ω^j` determine `g` through their
  real parts alone: `Σ_j Re g(u_j) ω^{−jl} = 2^{m−1} a_l R₀^l` (`Cx.bc_sumfE`), so
  **`g(R₀z) = Σ_j Re g(u_j) · H_j(z)`**, `H_j(z) = (2/2^m) Σ_{l=1}^{K} ω^{−jl} z^l` (`Cx.swK`, `Cx.schwarz_d`), and for
  the real parts `Re g(R₀z) = Σ_j Re g(u_j) · Re H_j(z)` (`Cx.schwarz_re`). Exact: no aliasing, because the kernel
  stops at the degree `K`. This replaces the coefficient bound of Borel–Carathéodory (`Cx.bc_coef`) in the side
  integrals: integrated along a segment, the kernel becomes a weight per sample.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBorelCoef
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **The discrete Schwarz kernel against a coefficient functional** `c`:
  `H_j[c] = (2/2^m) Σ_{l<K} ω^{−j(l+1)} c_{l+1}`; at `c_l = z^l` it is the kernel `H_j(z)` (`Cx.swK`). -/
def swKc (K m j : Nat) (c : Nat → Cx) : Cx :=
  ofR (R.ofQ (mq 2 * invSucc (2 ^ m - 1))) *
    esum (fun l => pow (ωm m) ((2 ^ m - (l + 1)) * j) * c (l + 1)) K

/-- **The discrete Schwarz kernel** `H_j(z) = (2/2^m) Σ_{l<K} ω^{−j(l+1)} z^{l+1}`. -/
abbrev swK (K m j : Nat) (z : Cx) : Cx := swKc K m j (pow z)

theorem sw_scal (N : Nat) (b Z : Cx) :
    Eqv (ofR (R.ofQ (mq 2 * invSucc N)) * ((ofR (R.ofQ (invSucc 1)) * (ofR (R.ofQ (mq (N + 1))) * b)) * Z)) (b * Z) :=
  ⟨RE.eqv [b.re, b.im, Z.re, Z.im]
    (e1 := .add (.mul (.const (mq 2 * invSucc N)) (.add (.mul (.add (.mul (.const (invSucc 1)) (.add (.mul (.const (mq (N + 1))) (.var 0)) (.neg (.mul (.const 0) (.var 1))))) (.neg (.mul (.const 0) (.add (.mul (.const (mq (N + 1))) (.var 1)) (.mul (.const 0) (.var 0)))))) (.var 2)) (.neg (.mul (.add (.mul (.const (invSucc 1)) (.add (.mul (.const (mq (N + 1))) (.var 1)) (.mul (.const 0) (.var 0)))) (.mul (.const 0) (.add (.mul (.const (mq (N + 1))) (.var 0)) (.neg (.mul (.const 0) (.var 1)))))) (.var 3))))) (.neg (.mul (.const 0) (.add (.mul (.add (.mul (.const (invSucc 1)) (.add (.mul (.const (mq (N + 1))) (.var 0)) (.neg (.mul (.const 0) (.var 1))))) (.neg (.mul (.const 0) (.add (.mul (.const (mq (N + 1))) (.var 1)) (.mul (.const 0) (.var 0)))))) (.var 3)) (.mul (.add (.mul (.const (invSucc 1)) (.add (.mul (.const (mq (N + 1))) (.var 1)) (.mul (.const 0) (.var 0)))) (.mul (.const 0) (.add (.mul (.const (mq (N + 1))) (.var 0)) (.neg (.mul (.const 0) (.var 1)))))) (.var 2))))))
    (e2 := .add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, invSucc, mq, ofInt,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring,
  RE.eqv [b.re, b.im, Z.re, Z.im]
    (e1 := .add (.mul (.const (mq 2 * invSucc N)) (.add (.mul (.add (.mul (.const (invSucc 1)) (.add (.mul (.const (mq (N + 1))) (.var 0)) (.neg (.mul (.const 0) (.var 1))))) (.neg (.mul (.const 0) (.add (.mul (.const (mq (N + 1))) (.var 1)) (.mul (.const 0) (.var 0)))))) (.var 3)) (.mul (.add (.mul (.const (invSucc 1)) (.add (.mul (.const (mq (N + 1))) (.var 1)) (.mul (.const 0) (.var 0)))) (.mul (.const 0) (.add (.mul (.const (mq (N + 1))) (.var 0)) (.neg (.mul (.const 0) (.var 1)))))) (.var 2)))) (.mul (.const 0) (.add (.mul (.add (.mul (.const (invSucc 1)) (.add (.mul (.const (mq (N + 1))) (.var 0)) (.neg (.mul (.const 0) (.var 1))))) (.neg (.mul (.const 0) (.add (.mul (.const (mq (N + 1))) (.var 1)) (.mul (.const 0) (.var 0)))))) (.var 2)) (.neg (.mul (.add (.mul (.const (invSucc 1)) (.add (.mul (.const (mq (N + 1))) (.var 1)) (.mul (.const 0) (.var 0)))) (.mul (.const 0) (.add (.mul (.const (mq (N + 1))) (.var 0)) (.neg (.mul (.const 0) (.var 1)))))) (.var 3))))))
    (e2 := .add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, invSucc, mq, ofInt,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring⟩

/-- Real parts of finite sums respect termwise equality of real parts. -/
theorem esum_re_respects {f g : Nat → Cx} : ∀ {M : Nat}, (∀ j, j < M → R.Eqv (f j).re (g j).re) →
    R.Eqv (esum f M).re (esum g M).re
  | 0, _ => R.eqv_refl _
  | M + 1, h => R.add_respects (esum_re_respects (fun j hj => h j (by omega))) (h M (by omega))

theorem esum_re_le {f g : Nat → Cx} : ∀ {M : Nat}, (∀ j, j < M → R.Le (f j).re (g j).re) →
    R.Le (esum f M).re (esum g M).re
  | 0, _ => R.le_refl _
  | M + 1, h => R.add_le_add (esum_re_le (fun j hj => h j (by omega))) (h M (by omega))

theorem sl_term (x y D : R) : Eqv (ofR (x * y)) (ofR (x * (y + -D)) + ofR D * ofR x) :=
  ⟨RE.eqv [x, y, D] (e1 := .mul (.var 0) (.var 1)) (e2 := .add (.mul (.var 0) (.add (.var 1) (.neg (.var 2))))
      (.add (.mul (.var 2) (.var 0)) (.neg (.mul (.const 0) (.const 0))))) fun v => by qringc,
    RE.eqv [x, y, D] (e1 := .const 0)
      (e2 := .add (.const 0) (.add (.mul (.var 2) (.const 0)) (.mul (.const 0) (.var 0)))) fun v => by qringc⟩

section
variable {a : Nat → Cx} {K m : Nat} {R0 : R}

/-- **The discrete Schwarz formula against a functional**: `Σ_k a_k R₀^k c_k = Σ_j Re g(R₀ω^j) · H_j[c]` for
  `a₀ = 0`, `2K < 2^m`. -/
theorem schwarz_c (ha0 : Eqv (a 0) (ofR (R.ofQ 0))) (hK : 2 * K < 2 ^ m) (c : Nat → Cx) :
    Eqv (esum (fun k => bcc a R0 k * c k) (K + 1))
      (esum (fun j => ofR (bcG a K m R0 j).re * swKc K m j c) (2 ^ m)) := by
  obtain ⟨N, hN⟩ : ∃ N, 2 ^ m = N + 1 := ⟨2 ^ m - 1, by have := @Nat.one_le_two_pow m; omega⟩
  -- the right side, rearranged
  have e1 : ∀ j, j < 2 ^ m → Eqv (ofR (bcG a K m R0 j).re * swKc K m j c)
      (ofR (R.ofQ (mq 2 * invSucc (2 ^ m - 1))) * esum (fun l => (ofR (bcG a K m R0 j).re *
        pow (ωm m) ((2 ^ m - (l + 1)) * j)) * c (l + 1)) K) := fun j _ =>
    eqv_trans (ru_rot _ _ _) (mul_respects (eqv_refl _) (eqv_trans (mul_esum' _ _ K)
      (esum_respects' (fun l _ => bc_assoc _ _ _))))
  refine eqv_symm (eqv_trans (esum_respects' e1) (eqv_trans (eqv_symm (mul_esum' _ _ _)) ?_))
  refine eqv_trans (mul_respects (eqv_refl _) (esum_swap _ K (2 ^ m))) ?_
  have e2 : ∀ l, l < K → Eqv (esum (fun j => (ofR (bcG a K m R0 j).re * pow (ωm m) ((2 ^ m - (l + 1)) * j)) *
      c (l + 1)) (2 ^ m))
      ((ofR (R.ofQ (invSucc 1)) * (ofR (R.ofQ (mq (2 ^ m))) * bcc a R0 (l + 1))) * c (l + 1)) := fun l hl =>
    eqv_trans (esum_mul_right _ _ _) (mul_respects (bc_sumfE (by omega) (by omega) hK) (eqv_refl _))
  refine eqv_trans (mul_respects (eqv_refl _) (esum_respects' e2)) (eqv_trans (mul_esum' _ _ K) ?_)
  have e3 : ∀ l, l < K → Eqv (ofR (R.ofQ (mq 2 * invSucc (2 ^ m - 1))) *
      ((ofR (R.ofQ (invSucc 1)) * (ofR (R.ofQ (mq (2 ^ m))) * bcc a R0 (l + 1))) * c (l + 1)))
      (bcc a R0 (l + 1) * c (l + 1)) := fun l _ => by
    rw [hN, Nat.add_sub_cancel]; exact sw_scal N _ _
  refine eqv_trans (esum_respects' e3) (eqv_symm (eqv_trans (esum_shift1 _ K) ?_))
  exact eqv_trans (add_respects (eqv_trans (mul_respects (bcc_zero ha0) (eqv_refl _)) (zero_mul_eqv _)) (eqv_refl _))
    (pi1 _)

/-- **The discrete Schwarz formula**: `g(R₀z) = Σ_j Re g(R₀ω^j) · H_j(z)` for `a₀ = 0`, `2K < 2^m`. -/
theorem schwarz_d (ha0 : Eqv (a 0) (ofR (R.ofQ 0))) (hK : 2 * K < 2 ^ m) (z : Cx) :
    Eqv (esum (fun k => bcc a R0 k * pow z k) (K + 1))
      (esum (fun j => ofR (bcG a K m R0 j).re * swK K m j z) (2 ^ m)) :=
  schwarz_c ha0 hK (pow z)

/-- **Real parts**: `Re Σ_k a_k R₀^k c_k = Σ_j Re g(R₀ω^j) · Re H_j[c]`. -/
theorem schwarz_re (ha0 : Eqv (a 0) (ofR (R.ofQ 0))) (hK : 2 * K < 2 ^ m) (c : Nat → Cx) :
    R.Eqv (esum (fun k => bcc a R0 k * c k) (K + 1)).re
      (esum (fun j => ofR ((bcG a K m R0 j).re * (swKc K m j c).re)) (2 ^ m)).re := by
  refine R.eqv_trans (schwarz_c ha0 hK c).1 (esum_re_respects ?_)
  intro j _
  exact RE.eqv [(bcG a K m R0 j).re, (swKc K m j c).re, (swKc K m j c).im]
    (e1 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.var 2)))) (e2 := .mul (.var 0) (.var 1))
    fun v => by qringc

/-- **The Poisson lower bound**: if `Re g ≤ λ_j` at the samples and `Re H_j[c] ≤ D` for every `j`, then
  `Σ_j (Re H_j[c] − D) λ_j ≤ Re Σ_k a_k R₀^k c_k`. Since `Σ_j Re g(u_j) = 0`, the constant `D` can be subtracted from
  every weight; the weights then have a sign, and only upper bounds at the samples are needed. -/
theorem schwarz_low (ha0 : Eqv (a 0) (ofR (R.ofQ 0))) (hK : 2 * K < 2 ^ m) (c : Nat → Cx) {D : R}
    {lam : Nat → R} (hg : ∀ j, j < 2 ^ m → R.Le (bcG a K m R0 j).re (lam j))
    (hD : ∀ j, j < 2 ^ m → R.Le (swKc K m j c).re D) :
    R.Le (esum (fun j => ofR (((swKc K m j c).re + -D) * lam j)) (2 ^ m)).re
      (esum (fun k => bcc a R0 k * c k) (K + 1)).re := by
  -- `Re g_j H_j = Re g_j (H_j − D) + D Re g_j`, and `Σ_j Re g_j = 0`
  have e1 : Eqv (esum (fun j => ofR ((bcG a K m R0 j).re * (swKc K m j c).re)) (2 ^ m))
      (esum (fun j => ofR ((bcG a K m R0 j).re * ((swKc K m j c).re + -D))) (2 ^ m) +
        ofR D * esum (fun j => ofR (bcG a K m R0 j).re) (2 ^ m)) := by
    refine eqv_trans (esum_respects' (g := fun j => ofR ((bcG a K m R0 j).re * ((swKc K m j c).re + -D)) +
      ofR D * ofR (bcG a K m R0 j).re) (fun j _ => sl_term _ _ _)) (eqv_trans (esum_add2 _ _ _) (add_respects (eqv_refl _)
      (eqv_symm (mul_esum' _ _ _))))
  have e2 : R.Eqv (esum (fun k => bcc a R0 k * c k) (K + 1)).re
      (esum (fun j => ofR ((bcG a K m R0 j).re * ((swKc K m j c).re + -D))) (2 ^ m)).re := by
    refine R.eqv_trans (schwarz_re ha0 hK c) (R.eqv_trans e1.1 ?_)
    exact (eqv_trans (add_respects (eqv_refl _) (eqv_trans (mul_respects (eqv_refl (ofR D))
      (bc_sumf (R0 := R0) ha0 (by omega))) (mul_zero_eqv _))) (pi6 _)).1
  refine R.le_of_le_of_eqv (esum_re_le (fun j hj => ?_)) (R.eqv_symm e2)
  -- `(H − D) λ ≤ (H − D) Re g` since `H − D ≤ 0` and `Re g ≤ λ`
  have h1 := R.mul_le_mul_left' (R.sub_nonneg (hD j hj)) (hg j hj)
  exact R.le_of_eqv_of_le (RE.eqv [D, (swKc K m j c).re, lam j]
      (e1 := .mul (.add (.var 1) (.neg (.var 0))) (.var 2)) (e2 := .neg (.mul (.add (.var 0) (.neg (.var 1))) (.var 2)))
      fun v => by qringc)
    (R.le_of_le_of_eqv (R.neg_le_neg h1) (RE.eqv [D, (swKc K m j c).re, (bcG a K m R0 j).re]
      (e1 := .neg (.mul (.add (.var 0) (.neg (.var 1))) (.var 2))) (e2 := .mul (.var 2) (.add (.var 1) (.neg (.var 0))))
      fun v => by qringc))

end

end Cx

end TDLean.Constructive

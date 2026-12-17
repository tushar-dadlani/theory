/-
  TDLean.Constructive.CxJgDef -- **W1070: the Taylor coefficients of ξ at s = 1/2 and γ(n)** (move 15, P0).

  In the coordinate `w = s/2` of `Cx.Xi` the centre `s = 1/2` is `w = 1/4` (`Cx.jq`). With `Λ(h) = I(1/4 + h) + I(1/4 − h)`
  (`Lz (1/4 + h)`) and the moments `m_k = m_k(1/4)` of `Cx.liMom` (W1031) at `v = 1/4`, the odd moments drop out:

      Λ(h) = Σ_j P_j h^{2j},   P_j = 2 m_{2j}/(2j)!,   Xi(1/4 + h) = 1/2 + (2h² − 1/8)·Λ(h) = Σ_n b_n h^{2n},

  `b_0 = 1/2 − P_0/8`, `b_{n+1} = 2P_n − P_{n+1}/8` (`Cx.jb`). In `z = 2h` (`ξ(1/2 + z) = Xi(1/4 + z/2)`) the coefficient of
  `z^{2n}` is `b_n/4ⁿ`, so the **GORZ coefficients** (`8ξ(1/2 + z) = Σ γ(n) z^{2n}/n!`) are

      **`Cx.jgam n = 8·n!·b_n/4ⁿ`**.

  * `Cx.jg_lz_ser`: `‖Λ(h) − Σ_{j≤N} P_j h^{2j}‖ ≤ 8·K_{3U}·2^{−(2N+2)}` on `‖h‖ ≤ U` (from `Cx.ls_iw_ser` at `v₀ = 1/4`);
  * **`Cx.jg_ser`**: `‖Xi(1/4 + h) − Σ_{n ≤ N+1} b_n h^{2n}‖ ≤ jgC U · 2^{−(2N+2)}` on `‖h‖ ≤ U`, i.e.
    **`ξ(1/2 + z) = Σ_n (b_n/4ⁿ) z^{2n}` on every disc**;
  * **`Cx.jb_bd`**: `|b_n| ≤ A_p·(p+1)^{−2n}` for every `p` (`ξ` is entire, explicit constants).

  RH is open; nothing here bears on it. Definitions and series only. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLiCoef
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Definitions -/

/-- The centre `w = 1/4` (`s = 1/2`). -/
abbrev jq : Cx := ofR (R.ofQ (invSucc 3))

/-- The moments `m_k(1/4)` (real). -/
def jM (k : Nat) : R := (liMom jq k).re

/-- `P_j = 2 m_{2j}(1/4)/(2j)!`, the coefficient of `h^{2j}` in `Λ(h) = I(1/4 + h) + I(1/4 − h)`. -/
def jP (j : Nat) : R := R.ofQ (mq 2 * tm (mq 1) (2 * j)) * jM (2 * j)

/-- **The Taylor coefficients of `Xi` at `w = 1/4`** in `h = w − 1/4`: `Xi(1/4 + h) = Σ b_n h^{2n}`. -/
def jb : Nat → R
  | 0 => R.ofQ (invSucc 1) + -(R.ofQ (invSucc 7) * jP 0)
  | n + 1 => R.ofQ (mq 2) * jP n + -(R.ofQ (invSucc 7) * jP (n + 1))

/-- **The GORZ coefficients** `γ(n) = 8·n!·b_n/4ⁿ`: `8ξ(1/2 + z) = Σ γ(n) z^{2n}/n!`. -/
def jgam (n : Nat) : R := R.ofQ (mq (8 * fact n) * liPq (invSucc 3) n) * jb n

/-! ## Even and odd powers -/

theorem jg_pow2 (z : Cx) : ∀ j, Eqv (pow z (2 * j)) (pow (z * z) j)
  | 0 => eqv_refl _
  | j + 1 => by
    rw [Nat.mul_succ]
    show Eqv (pow z (2 * j) * z * z) (pow (z * z) j * (z * z))
    exact eqv_trans (CE.eqv [pow z (2 * j), z] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 1))
      (e2 := .mul (.var 0) (.mul (.var 1) (.var 1))) (fun v => by cering) (fun v => by cering))
      (mul_respects (jg_pow2 z j) (eqv_refl _))

theorem jg_negsq (h : Cx) : Eqv ((-h) * (-h)) (h * h) :=
  CE.eqv [h] (e1 := .mul (.neg (.var 0)) (.neg (.var 0))) (e2 := .mul (.var 0) (.var 0))
    (fun v => by cering) (fun v => by cering)

theorem jg_even (h c : Cx) (j : Nat) :
    Eqv (lsC h (2 * j) * c + lsC (-h) (2 * j) * c)
      ((ecoef (2 * j) * c + ecoef (2 * j) * c) * pow (h * h) j) := by
  have p1 := jg_pow2 h j
  have p2 := eqv_trans (jg_pow2 (-h) j) (pow_respects (jg_negsq h) j)
  refine eqv_trans (add_respects (mul_respects (mul_respects (eqv_refl _) p1) (eqv_refl _))
    (mul_respects (mul_respects (eqv_refl _) p2) (eqv_refl _))) ?_
  exact CE.eqv [ecoef (2 * j), pow (h * h) j, c]
    (e1 := .add (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.mul (.mul (.var 0) (.var 1)) (.var 2)))
    (e2 := .mul (.add (.mul (.var 0) (.var 2)) (.mul (.var 0) (.var 2))) (.var 1))
    (fun v => by cering) (fun v => by cering)

theorem jg_odd (h c : Cx) (j : Nat) :
    Eqv (lsC h (2 * j + 1) * c + lsC (-h) (2 * j + 1) * c) (ofR (R.ofQ 0)) := by
  have p1 := jg_pow2 h j
  have p2 := eqv_trans (jg_pow2 (-h) j) (pow_respects (jg_negsq h) j)
  show Eqv ((ecoef (2 * j + 1) * (pow h (2 * j) * h)) * c + (ecoef (2 * j + 1) * (pow (-h) (2 * j) * -h)) * c) _
  refine eqv_trans (add_respects (mul_respects (mul_respects (eqv_refl _) (mul_respects p1 (eqv_refl _)))
    (eqv_refl _)) (mul_respects (mul_respects (eqv_refl _) (mul_respects p2 (eqv_refl _))) (eqv_refl _))) ?_
  exact CE.eqv [ecoef (2 * j + 1), pow (h * h) j, h, c]
    (e1 := .add (.mul (.mul (.var 0) (.mul (.var 1) (.var 2))) (.var 3))
      (.mul (.mul (.var 0) (.mul (.var 1) (.neg (.var 2)))) (.var 3)))
    (e2 := .const 0) (fun v => by cering) (fun v => by cering)

theorem jg_add0 (a b : Cx) (hb : Eqv b (ofR (R.ofQ 0))) : Eqv (a + b) a :=
  eqv_trans (add_respects (eqv_refl a) hb) (CE.eqv [a] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0)
    (fun v => by cering) (fun v => by cering))

/-- **Pairing**: the odd terms of `Σ_m (hᵐ + (−h)ᵐ)/m!·c_m` cancel. -/
theorem jg_pair (h : Cx) (c : Nat → Cx) : ∀ N,
    Eqv (dsum (fun m => lsC h m * c m + lsC (-h) m * c m) (2 * N + 1))
      (dsum (fun j => (ecoef (2 * j) * c (2 * j) + ecoef (2 * j) * c (2 * j)) * pow (h * h) j) N)
  | 0 => by
    show Eqv ((lsC h (2 * 0) * c (2 * 0) + lsC (-h) (2 * 0) * c (2 * 0)) +
      (lsC h (2 * 0 + 1) * c (2 * 0 + 1) + lsC (-h) (2 * 0 + 1) * c (2 * 0 + 1))) _
    exact eqv_trans (jg_add0 _ _ (jg_odd h _ 0)) (jg_even h _ 0)
  | N + 1 => by
    have ih := jg_pair h c N
    rw [show 2 * (N + 1) + 1 = 2 * N + 1 + 1 + 1 from by omega]
    show Eqv (dsum (fun m => lsC h m * c m + lsC (-h) m * c m) (2 * N + 1) +
      (lsC h (2 * (N + 1)) * c (2 * (N + 1)) + lsC (-h) (2 * (N + 1)) * c (2 * (N + 1))) +
      (lsC h (2 * (N + 1) + 1) * c (2 * (N + 1) + 1) + lsC (-h) (2 * (N + 1) + 1) * c (2 * (N + 1) + 1))) _
    exact eqv_trans (jg_add0 _ _ (jg_odd h _ (N + 1))) (add_respects ih (jg_even h _ (N + 1)))

/-! ## The series of `Λ` at `h = 0` -/

theorem jg_arg (h : Cx) : Eqv (hf + -(jq + h)) (jq + -h) :=
  CE.eqv [h] (e1 := .add (.const (invSucc 1)) (.neg (.add (.const (invSucc 3)) (.var 0))))
    (e2 := .add (.const (invSucc 3)) (.neg (.var 0))) (fun v => by cering) (fun v => by cering)

theorem jg_coefG (t : Q) (M : R) :
    Eqv (ofR (R.ofQ t) * ofR M + ofR (R.ofQ t) * ofR M) (ofR (R.ofQ (mq 2 * t) * M)) :=
  ⟨RE.eqv [M] (e1 := .add (.add (.mul (.const t) (.var 0)) (.neg (.mul (.const 0) (.const 0))))
      (.add (.mul (.const t) (.var 0)) (.neg (.mul (.const 0) (.const 0)))))
    (e2 := .mul (.const (mq 2 * t)) (.var 0)) fun v => by qrc,
   RE.eqv [M] (e1 := .add (.add (.mul (.const t) (.const 0)) (.mul (.const 0) (.var 0)))
      (.add (.mul (.const t) (.const 0)) (.mul (.const 0) (.var 0))))
    (e2 := .const 0) fun v => by qrc⟩

/-- `ecoef(2j)·m_{2j} + ecoef(2j)·m_{2j} = P_j`. -/
theorem jg_coefP (j : Nat) : Eqv (ecoef (2 * j) * liMom jq (2 * j) + ecoef (2 * j) * liMom jq (2 * j)) (ofR (jP j)) := by
  have m := lx_mom_real (R.ofQ (invSucc 3)) (2 * j)
  exact eqv_trans (add_respects (mul_respects (eqv_refl _) m) (mul_respects (eqv_refl _) m))
    (jg_coefG (tm (mq 1) (2 * j)) (jM (2 * j)))

/-- The decay constant of the moments of `G_{1/4}` on `‖h‖ ≤ U`. -/
abbrev jK (U : Nat) : Nat := gvK (cxM jq) (3 * U)

/-- **`Λ(h) = Σ_j P_j h^{2j}`** with remainder `8·K_{3U}·2^{−(2N+2)}` on `‖h‖ ≤ U`. -/
theorem jg_lz_ser (h : Cx) {U : Nat} (hU : R.Le (norm h) (R.ofQ (mq U))) (N : Nat) :
    R.Le (norm (Lz (jq + h) + -dsum (fun j => ofR (jP j) * pow (h * h) j) N))
      (R.ofQ (liPq (invSucc 1) (2 * N + 1 + 1) * mq (jK U)) * R.ofQ (mq 8)) := by
  have hM : R.Le (norm (-h)) (R.ofQ (mq U)) := R.le_of_eqv_of_le (norm_neg h) hU
  have s1 := ls_iw_ser jq h hU (2 * N + 1)
  have s2 := ls_iw_ser jq (-h) hM (2 * N + 1)
  have eL : Eqv (Lz (jq + h)) (Iw (jq + h) + Iw (jq + -h)) := add_respects (eqv_refl _) (Iw_respects (jg_arg h))
  have eS : Eqv (dsum (fun j => ofR (jP j) * pow (h * h) j) N)
      (dsum (fun m => lsC h m * liMom jq m) (2 * N + 1) + dsum (fun m => lsC (-h) m * liMom jq m) (2 * N + 1)) :=
    eqv_trans (dsum_respects (fun j => mul_respects (eqv_symm (jg_coefP j)) (eqv_refl _)) N)
      (eqv_trans (eqv_symm (jg_pair h (liMom jq) N)) (dsum_add' _ _ _))
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects eL (neg_respects eS)) (lx_split_alg _ _ _ _)))
    (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add s1 s2) (R.le_of_eqv ?_)))
  refine RE.eqv [] (e1 := .add (.mul (.const (liPq (invSucc 1) (2 * N + 1 + 1) * mq (jK U))) (.const (mq 4)))
      (.mul (.const (liPq (invSucc 1) (2 * N + 1 + 1) * mq (jK U))) (.const (mq 4))))
    (e2 := .mul (.const (liPq (invSucc 1) (2 * N + 1 + 1) * mq (jK U))) (.const (mq 8))) fun v => ?_
  simp only [RE.ev]; generalize liPq (invSucc 1) (2 * N + 1 + 1) = p; generalize jK U = g
  unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]
  push_cast; iring

/-! ## The series of `ξ` at `s = 1/2` -/

theorem jg_b0G (a : R) : Eqv (ofR (R.ofQ (invSucc 1) + -(R.ofQ (invSucc 7) * a)))
    (hf + -(ofR (R.ofQ (invSucc 7)) * ofR a)) :=
  ⟨RE.eqv [a] (e1 := .add (.const (invSucc 1)) (.neg (.mul (.const (invSucc 7)) (.var 0))))
      (e2 := .add (.const (invSucc 1)) (.neg (.add (.mul (.const (invSucc 7)) (.var 0)) (.neg (.mul (.const 0) (.const 0))))))
      fun v => by qrc,
    RE.eqv [a] (e1 := .const 0)
      (e2 := .add (.const 0) (.neg (.add (.mul (.const (invSucc 7)) (.const 0)) (.mul (.const 0) (.var 0)))))
      fun v => by qrc⟩

theorem jg_bSG (a b : R) : Eqv (ofR (R.ofQ (mq 2) * a + -(R.ofQ (invSucc 7) * b)))
    (ofR (R.ofQ (mq 2)) * ofR a + -(ofR (R.ofQ (invSucc 7)) * ofR b)) :=
  ⟨RE.eqv [a, b] (e1 := .add (.mul (.const (mq 2)) (.var 0)) (.neg (.mul (.const (invSucc 7)) (.var 1))))
      (e2 := .add (.add (.mul (.const (mq 2)) (.var 0)) (.neg (.mul (.const 0) (.const 0))))
        (.neg (.add (.mul (.const (invSucc 7)) (.var 1)) (.neg (.mul (.const 0) (.const 0))))))
      fun v => by qrc,
    RE.eqv [a, b] (e1 := .const 0)
      (e2 := .add (.add (.mul (.const (mq 2)) (.const 0)) (.mul (.const 0) (.var 0)))
        (.neg (.add (.mul (.const (invSucc 7)) (.const 0)) (.mul (.const 0) (.var 1)))))
      fun v => by qrc⟩

theorem jg_b0 : Eqv (ofR (jb 0)) (hf + -(ofR (R.ofQ (invSucc 7)) * ofR (jP 0))) := jg_b0G (jP 0)

theorem jg_bS (n : Nat) : Eqv (ofR (jb (n + 1)))
    (ofR (R.ofQ (mq 2)) * ofR (jP n) + -(ofR (R.ofQ (invSucc 7)) * ofR (jP (n + 1)))) := jg_bSG (jP n) (jP (n + 1))

/-- **The partial sums of `Xi` from those of `Λ`**: with `x = h²`,
`Σ_{n ≤ N+1} b_n xⁿ = 1/2 + (2x − 1/8)·Σ_{j ≤ N} P_j xʲ − (1/8)·P_{N+1}x^{N+1}`. -/
theorem jg_part (x : Cx) : ∀ N, Eqv (dsum (fun n => ofR (jb n) * pow x n) (N + 1))
    (hf + ((x + x) + -ofR (R.ofQ (invSucc 7))) * dsum (fun j => ofR (jP j) * pow x j) N +
      -(ofR (R.ofQ (invSucc 7)) * (ofR (jP (N + 1)) * pow x (N + 1))))
  | 0 => by
    show Eqv (ofR (jb 0) * pow x 0 + ofR (jb 1) * (pow x 0 * x))
      (hf + ((x + x) + -ofR (R.ofQ (invSucc 7))) * (ofR (jP 0) * pow x 0) +
        -(ofR (R.ofQ (invSucc 7)) * (ofR (jP 1) * (pow x 0 * x))))
    refine eqv_trans (add_respects (mul_respects jg_b0 (eqv_refl _)) (mul_respects (jg_bS 0) (eqv_refl _))) ?_
    exact CE.eqv [ofR (jP 0), ofR (jP 1), x]
      (e1 := .add (.mul (.add (.const (invSucc 1)) (.neg (.mul (.const (invSucc 7)) (.var 0)))) (.const 1))
        (.mul (.add (.mul (.const (mq 2)) (.var 0)) (.neg (.mul (.const (invSucc 7)) (.var 1)))) (.mul (.const 1) (.var 2))))
      (e2 := .add (.add (.const (invSucc 1)) (.mul (.add (.add (.var 2) (.var 2)) (.neg (.const (invSucc 7))))
        (.mul (.var 0) (.const 1)))) (.neg (.mul (.const (invSucc 7)) (.mul (.var 1) (.mul (.const 1) (.var 2))))))
      (fun v => by cering) (fun v => by cering)
  | N + 1 => by
    have ih := jg_part x N
    show Eqv (dsum (fun n => ofR (jb n) * pow x n) (N + 1) + ofR (jb (N + 1 + 1)) * (pow x (N + 1) * x))
      (hf + ((x + x) + -ofR (R.ofQ (invSucc 7))) * (dsum (fun j => ofR (jP j) * pow x j) N + ofR (jP (N + 1)) * pow x (N + 1))
        + -(ofR (R.ofQ (invSucc 7)) * (ofR (jP (N + 1 + 1)) * (pow x (N + 1) * x))))
    refine eqv_trans (add_respects ih (mul_respects (jg_bS (N + 1)) (eqv_refl _))) ?_
    exact CE.eqv [dsum (fun j => ofR (jP j) * pow x j) N, pow x (N + 1), ofR (jP (N + 1)), ofR (jP (N + 1 + 1)), x]
      (e1 := .add (.add (.add (.const (invSucc 1)) (.mul (.add (.add (.var 4) (.var 4)) (.neg (.const (invSucc 7)))) (.var 0)))
        (.neg (.mul (.const (invSucc 7)) (.mul (.var 2) (.var 1)))))
        (.mul (.add (.mul (.const (mq 2)) (.var 2)) (.neg (.mul (.const (invSucc 7)) (.var 3)))) (.mul (.var 1) (.var 4))))
      (e2 := .add (.add (.const (invSucc 1)) (.mul (.add (.add (.var 4) (.var 4)) (.neg (.const (invSucc 7))))
        (.add (.var 0) (.mul (.var 2) (.var 1))))) (.neg (.mul (.const (invSucc 7)) (.mul (.var 3) (.mul (.var 1) (.var 4))))))
      (fun v => by cering) (fun v => by cering)

theorem jg_xi_alg (h L D T : Cx) :
    Eqv ((ofR (R.ofQ 2) * ((jq + h) * ((jq + h) + -hf))) * L + hf +
        -(hf + ((h * h + h * h) + -ofR (R.ofQ (invSucc 7))) * D + -(ofR (R.ofQ (invSucc 7)) * T)))
      (((h * h + h * h) + -ofR (R.ofQ (invSucc 7))) * (L + -D) +
        ofR (R.ofQ (invSucc 7)) * ((L + -D) + -(L + -(D + T)))) :=
  CE.eqv [h, L, D, T]
    (e1 := .add (.add (.mul (.mul (.const 2) (.mul (.add (.const (invSucc 3)) (.var 0))
      (.add (.add (.const (invSucc 3)) (.var 0)) (.neg (.const (invSucc 1)))))) (.var 1)) (.const (invSucc 1)))
      (.neg (.add (.add (.const (invSucc 1)) (.mul (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 0) (.var 0)))
        (.neg (.const (invSucc 7)))) (.var 2))) (.neg (.mul (.const (invSucc 7)) (.var 3))))))
    (e2 := .add (.mul (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 0) (.var 0))) (.neg (.const (invSucc 7))))
      (.add (.var 1) (.neg (.var 2))))
      (.mul (.const (invSucc 7)) (.add (.add (.var 1) (.neg (.var 2))) (.neg (.add (.var 1) (.neg (.add (.var 2) (.var 3))))))))
    (fun v => by cering) (fun v => by cering)

/-- The constant of the series at `s = 1/2`. -/
abbrev jgC (U : Nat) : Q := mq (8 * (2 * (U * U) + 3) * jK U)

theorem jg_one_le : R.Le (norm (ofR (R.ofQ (invSucc 7)))) (R.ofQ 1) :=
  R.le_of_eqv_of_le (norm_ofR _) (R.abs_ofQ_le (by decide))

/-- **`ξ(1/2 + z) = Σ_n (b_n/4ⁿ) z^{2n}` on every disc**, in `h = z/2`:
`‖Xi(1/4 + h) − Σ_{n ≤ N+1} b_n h^{2n}‖ ≤ jgC U · 2^{−(2N+2)}` for `‖h‖ ≤ U`. -/
theorem jg_ser (h : Cx) {U : Nat} (hU : R.Le (norm h) (R.ofQ (mq U))) (N : Nat) :
    R.Le (norm (Xi (jq + h) + -dsum (fun n => ofR (jb n) * pow (h * h) n) (N + 1)))
      (R.ofQ (jgC U * liPq (invSucc 1) (2 * N + 1 + 1))) := by
  have e := eqv_trans (add_respects (eqv_refl _) (neg_respects (jg_part (h * h) N)))
    (jg_xi_alg h (Lz (jq + h)) (dsum (fun j => ofR (jP j) * pow (h * h) j) N)
      (ofR (jP (N + 1)) * pow (h * h) (N + 1)))
  have s0 := jg_lz_ser h hU N
  have s1 := jg_lz_ser h hU (N + 1)
  have hu0 := norm_nonneg h
  have hhh : R.Le (norm (h * h)) (R.ofQ (mq U) * R.ofQ (mq U)) :=
    R.le_trans (norm_mul_le _ _) (rmul_le2 hU hU (R.ofQ_le (ofInt_nonneg _)) hu0)
  have hA : R.Le (norm ((h * h + h * h) + -ofR (R.ofQ (invSucc 7))))
      ((R.ofQ (mq U) * R.ofQ (mq U) + R.ofQ (mq U) * R.ofQ (mq U)) + R.ofQ 1) :=
    R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add hhh hhh))
      (R.le_of_eqv_of_le (norm_neg _) jg_one_le))
  have hp0 : Q.Le 0 (liPq (invSucc 1) (2 * N + 1 + 1) * mq (jK U)) :=
    Q.mul_nonneg (ls_pq_nonneg (invSucc_nonneg 1) _) (ofInt_nonneg _)
  have h10 : R.Le (R.ofQ (liPq (invSucc 1) (2 * (N + 1) + 1 + 1) * mq (jK U)) * R.ofQ (mq 8))
      (R.ofQ (liPq (invSucc 1) (2 * N + 1 + 1) * mq (jK U)) * R.ofQ (mq 8)) := by
    rw [show 2 * (N + 1) + 1 + 1 = (2 * N + 1 + 1) + 1 + 1 from by omega]
    refine R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (liPq (invSucc 1) (2 * N + 1 + 1) * invSucc 1 * invSucc 1 * mq (jK U))) (.const (mq 8)))
      (e2 := .mul (.mul (.const (liPq (invSucc 1) (2 * N + 1 + 1) * mq (jK U))) (.const (mq 8)))
        (.const (invSucc 3))) fun v => by qrc)) ?_
    refine R.le_trans (R.mul_le_mul_left' (R.mul_nonneg (R.ofQ_le hp0) (R.ofQ_le (ofInt_nonneg 8)))
      (R.ofQ_le (by decide : Q.Le (invSucc 3) 1))) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .mul (.mul (.const (liPq (invSucc 1) (2 * N + 1 + 1) * mq (jK U))) (.const (mq 8))) (.const 1))
      (e2 := .mul (.const (liPq (invSucc 1) (2 * N + 1 + 1) * mq (jK U))) (.const (mq 8))) fun v => by qrc
  refine R.le_of_eqv_of_le (norm_respects e) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add
    (R.le_trans (norm_mul_le _ _) (rmul_le2 hA s0 (R.le_trans (norm_nonneg _) hA) (norm_nonneg _)))
    (R.le_trans (lx_half_le _ (by decide) _) (R.le_trans (norm_add_le _ _)
      (R.add_le_add s0 (R.le_of_eqv_of_le (norm_neg _) (R.le_trans s1 h10)))))) (R.le_of_eqv ?_)))
  refine RE.eqv [] (e1 := .add (.mul (.add (.add (.mul (.const (mq U)) (.const (mq U))) (.mul (.const (mq U)) (.const (mq U))))
      (.const 1)) (.mul (.const (liPq (invSucc 1) (2 * N + 1 + 1) * mq (jK U))) (.const (mq 8))))
      (.add (.mul (.const (liPq (invSucc 1) (2 * N + 1 + 1) * mq (jK U))) (.const (mq 8)))
        (.mul (.const (liPq (invSucc 1) (2 * N + 1 + 1) * mq (jK U))) (.const (mq 8)))))
    (e2 := .const (mq (8 * (2 * (U * U) + 3) * jK U) * liPq (invSucc 1) (2 * N + 1 + 1))) fun v => ?_
  simp only [RE.ev]; generalize liPq (invSucc 1) (2 * N + 1 + 1) = p; generalize jK U = g
  unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul, Int.natCast_add,
    show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
  push_cast; iring

/-! ## Coefficient bounds -/

/-- `mq 2·t·(F!·l·g·4) = 8g·l` when `F!·t = 1`. -/
theorem jg_q8 (t l : Q) (F g : Nat) (h : Q.Eqv (mq F * t) 1) :
    Q.Eqv (mq 2 * t * (mq F * l * mq g * mq 4)) (mq (8 * g) * l) := by
  have e1 : Q.Eqv (mq 2 * t * (mq F * l * mq g * mq 4)) ((mq F * t) * (mq (8 * g) * l)) := by
    unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring
  refine Q.eqv_trans e1 (Q.eqv_trans (Q.mul_respects h (Q.eqv_refl _)) ?_)
  unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring

theorem jg_absx {a : R} {q c : Q} (hq : Q.Le 0 q) (h : R.Le (R.abs a) (R.ofQ c)) :
    R.Le (R.abs (R.ofQ q * a)) (R.ofQ (q * c)) :=
  R.le_of_eqv_of_le (R.eqv_trans (R.abs_mul_eqv _ _) (R.mul_respects (R.abs_of_nonneg (R.ofQ_le hq))
    (R.eqv_refl _))) (R.le_trans (R.mul_le_mul_left' (R.ofQ_le hq) h) (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))))

/-- **`|P_j| ≤ 8·K_{p+1}·(p+1)^{−2j}`.** -/
theorem jP_bd (p j : Nat) :
    R.Le (R.abs (jP j)) (R.ofQ (mq (8 * gvK (cxM jq) (p + 1)) * liPq (invSucc p) (2 * j))) := by
  have hm := R.le_trans (lc_re_le _) (lc_mom_bd jq p (2 * j))
  have hm' := R.le_trans hm (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _)))
  have h2 : Q.Le 0 (mq 2 * tm (mq 1) (2 * j)) := Q.mul_nonneg (ofInt_nonneg _) (tm_nonneg 1 (2 * j))
  exact R.le_trans (jg_absx h2 hm') (R.le_of_eqv (R.ofQ_eqv (jg_q8 _ _ _ _ (tm_fact (2 * j)))))

/-- The constant of the coefficient bound. -/
abbrev jbA (p : Nat) : Nat := 17 * ((p + 1) * (p + 1) * gvK (cxM jq) (p + 1)) + gvK (cxM jq) (p + 1) + 1

theorem jg_mq_le {a b : Nat} (h : a ≤ b) {x : Q} (hx : Q.Le 0 x) : R.Le (R.ofQ (mq a * x)) (R.ofQ (mq b * x)) :=
  R.le_trans (R.le_of_eqv (ofQ_mul2 _ _)) (R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le (by
    unfold Q.Le mq ofInt; simp only [show ((1 : Nat) : Int) = 1 from rfl]; push_cast; omega)) (R.ofQ_le hx))
    (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))))

theorem jg_nle0 (X g : Nat) : g + 1 ≤ 17 * X + g + 1 := by omega
theorem jg_nle1 (X g : Nat) : 16 * X + g ≤ 17 * X + g + 1 := by omega

theorem jg_q0 (g : Nat) : Q.Eqv (1 + invSucc 7 * (mq (8 * g) * 1)) (mq (g + 1) * 1) := by
  unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul,
    show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring

theorem jg_q1 (p g : Nat) (l : Q) :
    Q.Eqv (mq 2 * (mq (8 * g) * l) + invSucc 7 * (mq (8 * g) * (l * invSucc p * invSucc p)))
      (mq (16 * ((p + 1) * (p + 1) * g) + g) * (l * invSucc p * invSucc p)) := by
  unfold Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul, Int.natCast_add]
  push_cast; iring

/-- **`|b_n| ≤ A_p·(p+1)^{−2n}`** for every `p`: the Taylor coefficients of `ξ` at `s = 1/2` decay faster than any
geometric sequence, with explicit constants. -/
theorem jb_bd (p : Nat) : ∀ n, R.Le (R.abs (jb n)) (R.ofQ (mq (jbA p) * liPq (invSucc p) (2 * n)))
  | 0 => by
    have b0 := jP_bd p 0
    refine R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (R.abs_ofQ_le (by decide : Q.Le (Q.abs (invSucc 1)) 1))
      (R.le_of_eqv_of_le (R.abs_neg_eqv _) (jg_absx (invSucc_nonneg 7) b0))) ?_)
    refine R.le_trans (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (jg_q0 _))))
      (jg_mq_le (jg_nle0 _ _) (by decide))
  | n + 1 => by
    have b0 := jP_bd p n
    have b1 := jP_bd p (n + 1)
    refine R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add (jg_absx (ofInt_nonneg 2) b0)
      (R.le_of_eqv_of_le (R.abs_neg_eqv _) (jg_absx (invSucc_nonneg 7) b1))) ?_)
    have hl : Q.Le 0 (liPq (invSucc p) (2 * n) * invSucc p * invSucc p) :=
      Q.mul_nonneg (Q.mul_nonneg (ls_pq_nonneg (invSucc_nonneg p) _) (invSucc_nonneg p)) (invSucc_nonneg p)
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 from by omega]
    exact R.le_trans (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (jg_q1 p _ _))))
      (jg_mq_le (jg_nle1 _ _) hl)

end Cx

end TDLean.Constructive

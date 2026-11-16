/-
  TDLean.PureReal.CCount515308 -- **H335: the counting helpers of the box at 51.5, with no axioms at all** (the parts of
  `TDLean.Constructive.CxCount515` the height-308 chain uses): `log π ≤ 1.145` (`C.lpi_le_B`), the edge phase respects
  equality (`C.wLine_resp`, `C.phE_resp`), products of reciprocals (`C.qinv_mul`, `C.qinv_anti`, `C.invSucc_prod_le`),
  `|ξ|` is symmetric under `x ↦ ½ − x` (`C.xi_refl_norm`), and `2/(4w+5) < 1/(2w+2)` (`C.two_invSucc_lt`).

  Guards: `TDLean/Audit/PureRealWave435.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CCountSides308
import TDLean.PureReal.CPhaseCert308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-- `1.145`. -/
abbrev lpiB : Q := Q.frac 1145 999

theorem lpi_le_B : R.Le R.lpi (R.ofQ lpiB) := lpi_hi (K := kE lpiB) (by decide +kernel) (by decide +kernel)

theorem wLine_resp {t t' : R} (h : R.Eqv t t') : Eqv (wLine t) (wLine t') :=
  ⟨R.eqv_refl _, R.mul_respects (R.eqv_refl _) h⟩

theorem phE_resp {t t' : R} (h : R.Eqv t t') : Eqv (phE t) (phE t') :=
  add_respects (neg_respects (mul_respects (wLine_resp h) (eqv_refl _)))
    (add_respects (phk_resp (wLine_hd t) (wLine_hd t') (wLine_resp h)) (rhoA_resp (wLine_hd t) (wLine_hd t') (wLine_resp h)))

/-- `1/n` for `n > 0`; `invSucc a = qinvN (a+1)`. -/
abbrev qinvN (n : Nat) (h : 0 < n) : Q := ⟨1, Z.ofNat n, show 0 + 0 < n + 0 from h⟩

theorem qinv_mul {m n : Nat} (hm : 0 < m) (hn : 0 < n) :
    Q.Eqv (qinvN m hm * qinvN n hn) (qinvN (m * n) (Nat.mul_pos hm hn)) := by
  show Z.Eqv ((1 * 1) * Z.ofNat (m * n)) (1 * (Z.ofNat m * Z.ofNat n))
  pring

theorem qinv_anti {m n : Nat} (hm : 0 < m) (hn : 0 < n) (h : m ≤ n) : Q.Le (qinvN n hn) (qinvN m hm) := by
  show Z.Le (1 * Z.ofNat m) (1 * Z.ofNat n)
  exact Z.le_respects (by pring) (by pring) (Z.ofNat_le h)

/-- `1/(P+1) ≤ ∏ 1/(aᵢ+1)` once `∏ (aᵢ+1) ≤ P + 1`. -/
theorem invSucc_prod_le {a b c d e f P : Nat}
    (hP : (a + 1) * ((b + 1) * ((c + 1) * ((d + 1) * ((e + 1) * (f + 1))))) ≤ P + 1) :
    Q.Le (invSucc P) (invSucc a * (invSucc b * (invSucc c * (invSucc d * (invSucc e * invSucc f))))) := by
  show Z.Le (1 * (Z.ofNat (a + 1) * (Z.ofNat (b + 1) * (Z.ofNat (c + 1) * (Z.ofNat (d + 1) * (Z.ofNat (e + 1) *
    Z.ofNat (f + 1)))))))
    ((1 * (1 * (1 * (1 * (1 * 1))))) * Z.ofNat (P + 1))
  exact Z.le_respects (by pring) (by pring) (Z.ofNat_le hP)

/-- **`|ξ(x + iy)| = |ξ(½ − x + iy)|`.** -/
theorem xi_refl_norm (x y : R) : R.Eqv (n1 (Xi ⟨x, y⟩)) (n1 (Xi ⟨R.ofQ (invSucc 1) + -x, y⟩)) := by
  have e : Eqv (hf + -(⟨x, y⟩ : C)) (conj ⟨R.ofQ (invSucc 1) + -x, y⟩) :=
    ⟨R.eqv_refl _, RE.eqvQ [y] (e1 := .add (.const 0) (.neg (.var 0))) (e2 := .neg (.var 0)) (by decide +kernel)⟩
  exact R.eqv_trans (n1_respects (eqv_symm (Xi_symm _))) (R.eqv_trans (n1_respects (Xi_respects e))
    (R.eqv_trans (n1_respects (eqv_symm (cj_Xi _))) (n1_conj _)))

/-- `2/(4w+5) < 1/(2w+2)`. -/
theorem two_invSucc_lt (w : Nat) : Q.Lt (invSucc (4 * w + 4) + invSucc (4 * w + 4)) (invSucc (2 * w + 1)) := by
  have e : Q.Eqv (invSucc (4 * w + 4) + invSucc (4 * w + 4)) (qn 2 * invSucc (4 * w + 4)) := by
    generalize invSucc (4 * w + 4) = i; pring
  have hl : Z.Lt (Z.ofNat (4 * w + 4)) (Z.ofNat (4 * w + 4 + 1)) :=
    show 4 * w + 4 + 0 < 4 * w + 4 + 1 + 0 from Nat.lt_succ_self _
  have h : Q.Lt (qn 2 * invSucc (4 * w + 4)) (invSucc (2 * w + 1)) := by
    show Z.Lt ((Z.ofNat 2 * 1) * Z.ofNat (2 * w + 1 + 1)) (1 * (1 * Z.ofNat (4 * w + 4 + 1)))
    exact Z.lt_of_le_of_lt (Z.le_of_eqv (show Z.Eqv ((Z.ofNat 2 * 1) * Z.ofNat (2 * w + 1 + 1)) (Z.ofNat (4 * w + 4)) by pring))
      (Z.lt_of_lt_of_le hl (Z.le_of_eqv (show Z.Eqv (Z.ofNat (4 * w + 4 + 1)) (1 * (1 * Z.ofNat (4 * w + 4 + 1))) by pring)))
  exact Q.lt_of_le_of_lt (Q.le_of_eqv e) h

end C

end TDLean.PureReal

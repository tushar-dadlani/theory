/-
  TDLean.Constructive.CxLogSieve -- the logarithmic derivative of the Euler product, in sieve form
  (path A towards `−ζ'/ζ = Σ_p log p p^{−s}/(1 − p^{−s})`).

  * **Log-weighted sieved sums** `L_χ(s) = Σ_{χ(n)} log n · n^{−s}` (`Cx.Ls`), with
    `L_{sdf 0} = −ζ'` (`Cx.Ls_zero`).
  * Since `log(pm) = log p + log m`, the block reindexing of `CxEuler` gains one term: for a prime
    `p = P+1` and `χ = sdf P`, `L_{χ'} = (1 − p^{−s}) L_χ − log p · p^{−s} Z_χ` (`Cx.Ls_sieve`).
  * **The division-free log-Euler identity** (`Cx.log_sieve`):
    `L_{sdf P} = E_P · (−ζ') − H_P · ζ`, where `E_P = Π_{p ≤ P} (1 − p^{−s})` and
    `H_P = Σ_{p ≤ P} log p · p^{−s} Π_{q ≤ P, q ≠ p} (1 − q^{−s})` (`Cx.eulerH`), i.e.
    `H_P = E_P · Σ_{p ≤ P} log p p^{−s}/(1 − p^{−s})` without dividing.
  * **With a rate** (`Cx.log_euler`): on `Re s ≥ 1 + 1/(j+1)`,
    `‖E_{M+1} · (−ζ') − H_{M+1} · ζ‖ ≤ 2(8j+8)(2j+2) (M+1)^{−1/(2j+2)}`,
    since `L_{sdf (M+1)}` only sees `n = 1` (where `log 1 = 0`) and `n > M+1`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEuler
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-- `log(n+1) ≤ n`. -/
theorem R.lnat_le_nat (n : Nat) : R.Le (R.lnat n) (R.ofQ (mq n)) :=
  R.le_of_exp_le (R.le_of_eqv_of_le (R.exp_lnat n) (R.le_of_eqv_of_le (RE.eqv []
    (e1 := .const (mq (n + 1))) (e2 := .add (.const 1) (.const (mq n))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mq, ofInt,
        show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring))
    (R.one_add_le_exp (R.ofQ_le (ofInt_nonneg n)))))

namespace Cx

/-- `ofR` respects equality (one lemma, so the kernel never unfolds reals against `ofR`). -/
theorem ofR_respects {x y : R} (h : R.Eqv x y) : Eqv (ofR x) (ofR y) := ⟨h, R.eqv_refl _⟩

/-! ## Identities -/

theorem wb_alg (A B c n : Cx) : Eqv ((A + B) * (c * n)) (c * (B * n) + (A * c) * n) :=
  ⟨RE.eqv [A.re, A.im, B.re, B.im, c.re, c.im, n.re, n.im]
    (e1 := (.add (.mul (.add (.var 0) (.var 2)) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var
      5) (.var 7))))) (.neg (.mul (.add (.var 1) (.var 3)) (.add (.mul (.var 4) (.var 7)) (.mul
      (.var 5) (.var 6)))))))
    (e2 := (.add (.add (.mul (.var 4) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var
      7))))) (.neg (.mul (.var 5) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6))))))
      (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 6)) (.neg
      (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 7))))))
    fun v => by qring,
  RE.eqv [A.re, A.im, B.re, B.im, c.re, c.im, n.re, n.im]
    (e1 := (.add (.mul (.add (.var 0) (.var 2)) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5)
      (.var 6)))) (.mul (.add (.var 1) (.var 3)) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var
      5) (.var 7)))))))
    (e2 := (.add (.add (.mul (.var 4) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6))))
      (.mul (.var 5) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7)))))) (.add (.mul
      (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.var 7)) (.mul (.add (.mul
      (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.var 6)))))
    fun v => by qring⟩

theorem wz_alg (c d : Cx) : Eqv (ofR (R.ofQ 0)) (c * ofR (R.ofQ 0) + d * ofR (R.ofQ 0)) :=
  ⟨RE.eqv [c.re, c.im, d.re, d.im]
    (e1 := (.const 0))
    (e2 := (.add (.add (.mul (.var 0) (.const 0)) (.neg (.mul (.var 1) (.const 0)))) (.add (.mul
      (.var 2) (.const 0)) (.neg (.mul (.var 3) (.const 0))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring,
  RE.eqv [c.re, c.im, d.re, d.im]
    (e1 := (.const 0))
    (e2 := (.add (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 0))) (.add (.mul (.var 2)
      (.const 0)) (.mul (.var 3) (.const 0)))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

theorem wz0_alg (c d : Cx) :
    Eqv (ofR (R.ofQ 0)) (ofR (R.ofQ 0) + (c * ofR (R.ofQ 0) + d * ofR (R.ofQ 0))) :=
  ⟨RE.eqv [c.re, c.im, d.re, d.im]
    (e1 := (.const 0))
    (e2 := (.add (.const 0) (.add (.add (.mul (.var 0) (.const 0)) (.neg (.mul (.var 1) (.const
      0)))) (.add (.mul (.var 2) (.const 0)) (.neg (.mul (.var 3) (.const 0)))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring,
  RE.eqv [c.re, c.im, d.re, d.im]
    (e1 := (.const 0))
    (e2 := (.add (.const 0) (.add (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 0)))
      (.add (.mul (.var 2) (.const 0)) (.mul (.var 3) (.const 0))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

theorem wr_alg (G c W d Z Gb w z : Cx) :
    Eqv ((G + (c * W + d * Z)) + (Gb + (c * w + d * z))) ((G + Gb) + (c * (W + w) + d * (Z + z))) :=
  ⟨RE.eqv [G.re, G.im, c.re, c.im, W.re, W.im, d.re, d.im, Z.re, Z.im, Gb.re, Gb.im, w.re, w.im,
      z.re, z.im]
    (e1 := (.add (.add (.var 0) (.add (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var
      5)))) (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9)))))) (.add (.var 10)
      (.add (.add (.mul (.var 2) (.var 12)) (.neg (.mul (.var 3) (.var 13)))) (.add (.mul (.var 6)
      (.var 14)) (.neg (.mul (.var 7) (.var 15))))))))
    (e2 := (.add (.add (.var 0) (.var 10)) (.add (.add (.mul (.var 2) (.add (.var 4) (.var 12)))
      (.neg (.mul (.var 3) (.add (.var 5) (.var 13))))) (.add (.mul (.var 6) (.add (.var 8) (.var
      14))) (.neg (.mul (.var 7) (.add (.var 9) (.var 15))))))))
    fun v => by qring,
  RE.eqv [G.re, G.im, c.re, c.im, W.re, W.im, d.re, d.im, Z.re, Z.im, Gb.re, Gb.im, w.re, w.im,
      z.re, z.im]
    (e1 := (.add (.add (.var 1) (.add (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))
      (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8))))) (.add (.var 11) (.add (.add (.mul
      (.var 2) (.var 13)) (.mul (.var 3) (.var 12))) (.add (.mul (.var 6) (.var 15)) (.mul (.var
      7) (.var 14)))))))
    (e2 := (.add (.add (.var 1) (.var 11)) (.add (.add (.mul (.var 2) (.add (.var 5) (.var 13)))
      (.mul (.var 3) (.add (.var 4) (.var 12)))) (.add (.mul (.var 6) (.add (.var 9) (.var 15)))
      (.mul (.var 7) (.add (.var 8) (.var 14)))))))
    fun v => by qring⟩

theorem lsieve_alg (Lp L c d Z SG SF SFN SZN : Cx) :
    Eqv (Lp + -((L + -(c * L)) + -(d * Z)))
      ((((-(SG + -Lp) + (SF + -L)) + -(c * (SFN + -L))) + -(d * (SZN + -Z))) +
        ((SG + (c * SFN + d * SZN)) + -SF)) :=
  ⟨RE.eqv [Lp.re, Lp.im, L.re, L.im, c.re, c.im, d.re, d.im, Z.re, Z.im, SG.re, SG.im, SF.re,
      SF.im, SFN.re, SFN.im, SZN.re, SZN.im]
    (e1 := (.add (.var 0) (.neg (.add (.add (.var 2) (.neg (.add (.mul (.var 4) (.var 2)) (.neg
      (.mul (.var 5) (.var 3)))))) (.neg (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var
      9)))))))))
    (e2 := (.add (.add (.add (.add (.neg (.add (.var 10) (.neg (.var 0)))) (.add (.var 12) (.neg
      (.var 2)))) (.neg (.add (.mul (.var 4) (.add (.var 14) (.neg (.var 2)))) (.neg (.mul (.var
      5) (.add (.var 15) (.neg (.var 3)))))))) (.neg (.add (.mul (.var 6) (.add (.var 16) (.neg
      (.var 8)))) (.neg (.mul (.var 7) (.add (.var 17) (.neg (.var 9)))))))) (.add (.add (.var 10)
      (.add (.add (.mul (.var 4) (.var 14)) (.neg (.mul (.var 5) (.var 15)))) (.add (.mul (.var 6)
      (.var 16)) (.neg (.mul (.var 7) (.var 17)))))) (.neg (.var 12)))))
    fun v => by qring,
  RE.eqv [Lp.re, Lp.im, L.re, L.im, c.re, c.im, d.re, d.im, Z.re, Z.im, SG.re, SG.im, SF.re,
      SF.im, SFN.re, SFN.im, SZN.re, SZN.im]
    (e1 := (.add (.var 1) (.neg (.add (.add (.var 3) (.neg (.add (.mul (.var 4) (.var 3)) (.mul
      (.var 5) (.var 2))))) (.neg (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8))))))))
    (e2 := (.add (.add (.add (.add (.neg (.add (.var 11) (.neg (.var 1)))) (.add (.var 13) (.neg
      (.var 3)))) (.neg (.add (.mul (.var 4) (.add (.var 15) (.neg (.var 3)))) (.mul (.var 5)
      (.add (.var 14) (.neg (.var 2))))))) (.neg (.add (.mul (.var 6) (.add (.var 17) (.neg (.var
      9)))) (.mul (.var 7) (.add (.var 16) (.neg (.var 8))))))) (.add (.add (.var 11) (.add (.add
      (.mul (.var 4) (.var 15)) (.mul (.var 5) (.var 14))) (.add (.mul (.var 6) (.var 17)) (.mul
      (.var 7) (.var 16))))) (.neg (.var 13)))))
    fun v => by qring⟩

theorem lstep_alg (E L0 H z c d : Cx) :
    Eqv (((E * L0 + -(H * z)) + -(c * (E * L0 + -(H * z)))) + -(d * (E * z)))
      ((E * (ofR (R.ofQ 1) + -c)) * L0 + -((H * (ofR (R.ofQ 1) + -c) + d * E) * z)) :=
  ⟨RE.eqv [E.re, E.im, L0.re, L0.im, H.re, H.im, z.re, z.im, c.re, c.im, d.re, d.im]
    (e1 := (.add (.add (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.neg
      (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))))) (.neg (.add (.mul (.var 8)
      (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.neg (.add (.mul
      (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))))) (.neg (.mul (.var 9) (.add (.add
      (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.neg (.add (.mul (.var 4) (.var 7))
      (.mul (.var 5) (.var 6)))))))))) (.neg (.add (.mul (.var 10) (.add (.mul (.var 0) (.var 6))
      (.neg (.mul (.var 1) (.var 7))))) (.neg (.mul (.var 11) (.add (.mul (.var 0) (.var 7)) (.mul
      (.var 1) (.var 6)))))))))
    (e2 := (.add (.add (.mul (.add (.mul (.var 0) (.add (.const 1) (.neg (.var 8)))) (.neg (.mul
      (.var 1) (.add (.const 0) (.neg (.var 9)))))) (.var 2)) (.neg (.mul (.add (.mul (.var 0)
      (.add (.const 0) (.neg (.var 9)))) (.mul (.var 1) (.add (.const 1) (.neg (.var 8))))) (.var
      3)))) (.neg (.add (.mul (.add (.add (.mul (.var 4) (.add (.const 1) (.neg (.var 8)))) (.neg
      (.mul (.var 5) (.add (.const 0) (.neg (.var 9)))))) (.add (.mul (.var 10) (.var 0)) (.neg
      (.mul (.var 11) (.var 1))))) (.var 6)) (.neg (.mul (.add (.add (.mul (.var 4) (.add (.const
      0) (.neg (.var 9)))) (.mul (.var 5) (.add (.const 1) (.neg (.var 8))))) (.add (.mul (.var
      10) (.var 1)) (.mul (.var 11) (.var 0)))) (.var 7)))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring,
  RE.eqv [E.re, E.im, L0.re, L0.im, H.re, H.im, z.re, z.im, c.re, c.im, d.re, d.im]
    (e1 := (.add (.add (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.neg (.add
      (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))))) (.neg (.add (.mul (.var 8) (.add (.add
      (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.neg (.add (.mul (.var 4) (.var 7))
      (.mul (.var 5) (.var 6)))))) (.mul (.var 9) (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul
      (.var 1) (.var 3)))) (.neg (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var
      7)))))))))) (.neg (.add (.mul (.var 10) (.add (.mul (.var 0) (.var 7)) (.mul (.var 1) (.var
      6)))) (.mul (.var 11) (.add (.mul (.var 0) (.var 6)) (.neg (.mul (.var 1) (.var 7)))))))))
    (e2 := (.add (.add (.mul (.add (.mul (.var 0) (.add (.const 1) (.neg (.var 8)))) (.neg (.mul
      (.var 1) (.add (.const 0) (.neg (.var 9)))))) (.var 3)) (.mul (.add (.mul (.var 0) (.add
      (.const 0) (.neg (.var 9)))) (.mul (.var 1) (.add (.const 1) (.neg (.var 8))))) (.var 2)))
      (.neg (.add (.mul (.add (.add (.mul (.var 4) (.add (.const 1) (.neg (.var 8)))) (.neg (.mul
      (.var 5) (.add (.const 0) (.neg (.var 9)))))) (.add (.mul (.var 10) (.var 0)) (.neg (.mul
      (.var 11) (.var 1))))) (.var 7)) (.mul (.add (.add (.mul (.var 4) (.add (.const 0) (.neg
      (.var 9)))) (.mul (.var 5) (.add (.const 1) (.neg (.var 8))))) (.add (.mul (.var 10) (.var
      1)) (.mul (.var 11) (.var 0)))) (.var 6))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

theorem ls0_alg (L0 z : Cx) : Eqv L0 (ofR (R.ofQ 1) * L0 + -(ofR (R.ofQ 0) * z)) :=
  ⟨RE.eqv [L0.re, L0.im, z.re, z.im]
    (e1 := (.var 0))
    (e2 := (.add (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.neg (.add
      (.mul (.const 0) (.var 2)) (.neg (.mul (.const 0) (.var 3)))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring,
  RE.eqv [L0.re, L0.im, z.re, z.im]
    (e1 := (.var 1))
    (e2 := (.add (.add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0))) (.neg (.add (.mul
      (.const 0) (.var 3)) (.mul (.const 0) (.var 2))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

theorem lrate_alg (L SL SQ : Cx) : Eqv L ((-(SL + -L) + (SL + -SQ)) + SQ) :=
  ⟨RE.eqv [L.re, L.im, SL.re, SL.im, SQ.re, SQ.im]
    (e1 := (.var 0))
    (e2 := (.add (.add (.neg (.add (.var 2) (.neg (.var 0)))) (.add (.var 2) (.neg (.var 4))))
      (.var 4)))
    fun v => by qring,
  RE.eqv [L.re, L.im, SL.re, SL.im, SQ.re, SQ.im]
    (e1 := (.var 1))
    (e2 := (.add (.add (.neg (.add (.var 3) (.neg (.var 1)))) (.add (.var 3) (.neg (.var 5))))
      (.var 5)))
    fun v => by qring⟩

theorem negl_alg (Lw zD SW SG : Cx) :
    Eqv (Lw + -(-zD)) ((-(SW + -Lw) + -(SG + -zD)) + (SW + SG)) :=
  ⟨RE.eqv [Lw.re, Lw.im, zD.re, zD.im, SW.re, SW.im, SG.re, SG.im]
    (e1 := (.add (.var 0) (.neg (.neg (.var 2)))))
    (e2 := (.add (.add (.neg (.add (.var 4) (.neg (.var 0)))) (.neg (.add (.var 6) (.neg (.var
      2))))) (.add (.var 4) (.var 6))))
    fun v => by qring,
  RE.eqv [Lw.re, Lw.im, zD.re, zD.im, SW.re, SW.im, SG.re, SG.im]
    (e1 := (.add (.var 1) (.neg (.neg (.var 3)))))
    (e2 := (.add (.add (.neg (.add (.var 5) (.neg (.var 1)))) (.neg (.add (.var 7) (.neg (.var
      3))))) (.add (.var 5) (.var 7))))
    fun v => by qring⟩

/-! ## Log-weighted sieved sums -/

/-- The term `[χ(m+1)] log(m+1) (m+1)^{−s}`. -/
def wl (χ : Nat → Bool) (s : Cx) (m : Nat) : Cx :=
  cond (χ (m + 1)) (ofR (R.lnat m) * npow s m) (ofR (R.ofQ 0))

theorem wl_true {χ : Nat → Bool} {m : Nat} (h : χ (m + 1) = true) (s : Cx) :
    wl χ s m = ofR (R.lnat m) * npow s m := by unfold wl; rw [h]; rfl

theorem wl_false {χ : Nat → Bool} {m : Nat} (h : χ (m + 1) = false) (s : Cx) :
    wl χ s m = ofR (R.ofQ 0) := by unfold wl; rw [h]; rfl

theorem wl_le (χ : Nat → Bool) (s : Cx) (m : Nat) : R.Le (norm (wl χ s m)) (norm (gterm s m)) := by
  cases h : χ (m + 1) with
  | true => rw [wl_true h]; exact R.le_of_eqv (R.eqv_symm (norm_neg _))
  | false => rw [wl_false h]; exact R.le_trans norm_zero_le' (norm_nonneg _)

theorem wl_bound (χ : Nat → Bool) {j : Nat} {s : Cx} (hs : ZHalf j s) :
    DBound (wl χ s) (2 * (8 * j + 8)) (2 * j + 1) :=
  fun m => R.le_trans (wl_le χ s m) (gterm_bound hs m)

/-- **`Σ_{χ(n)} log n · n^{−s}`** on `Re s ≥ 1 + 1/(j+1)`. -/
def Ls (χ : Nat → Bool) (j : Nat) (s : Cx) (hs : ZHalf j s) : Cx :=
  (dSeq (wl χ s) (2 * (8 * j + 8)) (2 * j + 1) (wl_bound χ hs)).lim

theorem Ls_spec (χ : Nat → Bool) {j : Nat} {s : Cx} (hs : ZHalf j s) (k N : Nat)
    (hN : dμ (2 * (8 * j + 8)) (2 * j + 1) k ≤ N) :
    R.Le (norm (dsum (wl χ s) N + -Ls χ j s hs)) (R.ofQ (invSucc k + invSucc k)) :=
  (dSeq (wl χ s) (2 * (8 * j + 8)) (2 * j + 1) (wl_bound χ hs)).lim_spec k N hN

theorem Ls_congr {χ χ' : Nat → Bool} (h : ∀ n, χ n = χ' n) {j : Nat} {s : Cx} (hs : ZHalf j s) :
    Eqv (Ls χ j s hs) (Ls χ' j s hs) :=
  CauchySeq.lim_eqv _ _ (dsum_respects fun m => by unfold wl; rw [h]; exact eqv_refl _)

theorem wl_gterm (s : Cx) : ∀ N,
    Eqv (dsum (wl (sdf 0) s) N + dsum (gterm s) N) (ofR (R.ofQ 0))
  | 0 => by
    change Eqv (wl (sdf 0) s 0 + gterm s 0) _; rw [wl_true (sdf_zero _)]; exact sub_self_zero _
  | N + 1 => by
    change Eqv ((dsum (wl (sdf 0) s) N + wl (sdf 0) s (N + 1)) +
      (dsum (gterm s) N + gterm s (N + 1))) _
    rw [wl_true (sdf_zero _)]
    exact eqv_trans (r4_alg _ _ _ _) (eqv_trans (add_respects (wl_gterm s N) (sub_self_zero _))
      (zero_add' _))

/-- **`L_{sdf 0} = Σ log n · n^{−s} = −ζ'(s)`.** -/
theorem Ls_zero {j : Nat} {s : Cx} (hs : ZHalf j s) : Eqv (Ls (sdf 0) j s hs) (-zetaD j s hs) := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 4) fun k => ?_)
  have e1 := Ls_spec (sdf 0) hs k _ (Nat.le_refl _)
  have e2 := zetaD_spec hs k _ (Nat.le_refl _)
  have h0 := R.le_of_eqv (norm_zero_eqv (wl_gterm s (dμ (2 * (8 * j + 8)) (2 * j + 1) k)))
  generalize dsum (wl (sdf 0) s) (dμ (2 * (8 * j + 8)) (2 * j + 1) k) = SW at e1 h0
  generalize dsum (gterm s) (dμ (2 * (8 * j + 8)) (2 * j + 1) k) = SG at e2 h0
  generalize Ls (sdf 0) j s hs = Lw at e1 ⊢
  generalize zetaD j s hs = zD at e2 ⊢
  refine R.le_of_eqv_of_le (norm_respects (negl_alg Lw zD SW SG)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add
      (R.le_of_eqv_of_le (norm_neg _) e1) (R.le_of_eqv_of_le (norm_neg _) e2))) h0)
      (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.add (.const (invSucc k + invSucc k))
    (.const (invSucc k + invSucc k))) (.const 0))
    (e2 := .add (.const 0) (.const (ofInt ((4 : Nat) : Int) * invSucc k))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt,
        invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)

/-! ## The weighted reindexing -/

/-- The weighted block: the last term `log(p(K+1)) (p(K+1))^{−s}` splits as
  `p^{−s} · log(K+1) (K+1)^{−s} + log p · p^{−s} · (K+1)^{−s}`. -/
theorem wblock {q : Nat} (χ : Nat → Bool) (hcl : ∀ n, χ ((q + 1) * n) = χ n)
    (s : Cx) (K : Nat) :
    Eqv (esum (fun t => wl χ s ((q + 1) * K + t)) (q + 1))
      (esum (fun t => wl (fun n => χ n && !decide ((q + 1) ∣ n)) s ((q + 1) * K + t)) (q + 1) +
        (npow s q * wl χ s K + (ofR (R.lnat q) * npow s q) * wz χ s K)) := by
  have hpre := esum_congr (n := q) (f := fun t => wl χ s ((q + 1) * K + t))
    (g := fun t => wl (fun n => χ n && !decide ((q + 1) ∣ n)) s ((q + 1) * K + t)) (fun t ht => by
      change Eqv (cond (χ ((q + 1) * K + t + 1)) _ _) (cond (χ ((q + 1) * K + t + 1) &&
        !decide ((q + 1) ∣ (q + 1) * K + t + 1)) _ _)
      rw [decide_eq_false (not_dvd_block q K t ht), Bool.not_false, Bool.and_true]
      exact eqv_refl _) q (Nat.le_refl q)
  have hlast : (q + 1) * K + q + 1 = (q + 1) * (K + 1) := by rw [Nat.mul_succ]; omega
  have hdv : (q + 1) ∣ (q + 1) * K + q + 1 := by rw [hlast]; exact Nat.dvd_mul_right _ _
  have hG : wl (fun n => χ n && !decide ((q + 1) ∣ n)) s ((q + 1) * K + q) = ofR (R.ofQ 0) := by
    change cond (χ ((q + 1) * K + q + 1) && !decide ((q + 1) ∣ (q + 1) * K + q + 1)) _ _ = _
    rw [decide_eq_true hdv, Bool.not_true, Bool.and_false]; rfl
  have hF : Eqv (wl χ s ((q + 1) * K + q))
      (npow s q * wl χ s K + (ofR (R.lnat q) * npow s q) * wz χ s K) := by
    unfold wl wz
    rw [hlast, hcl (K + 1)]
    cases χ (K + 1) with
    | true =>
      have e : (q + 1) * K + q = q + K + q * K := by
        rw [Nat.succ_mul]; omega
      change Eqv (ofR (R.lnat ((q + 1) * K + q)) * npow s ((q + 1) * K + q))
        (npow s q * (ofR (R.lnat K) * npow s K) + (ofR (R.lnat q) * npow s q) * npow s K)
      rw [e]
      exact eqv_trans (mul_respects (eqv_trans (ofR_respects (R.eqv_symm (R.lnat_add q K)))
        (ofR_add _ _)) (eqv_symm (npow_mul s q K))) (wb_alg _ _ _ _)
    | false => exact wz_alg _ _
  change Eqv (esum (fun t => wl χ s ((q + 1) * K + t)) q + wl χ s ((q + 1) * K + q))
    (esum (fun t => wl (fun n => χ n && !decide ((q + 1) ∣ n)) s ((q + 1) * K + t)) q +
      wl (fun n => χ n && !decide ((q + 1) ∣ n)) s ((q + 1) * K + q) +
        (npow s q * wl χ s K + (ofR (R.lnat q) * npow s q) * wz χ s K))
  rw [hG]
  exact eqv_trans (add_respects hpre hF) (add_respects (add_zero' _) (eqv_refl _))

/-- **The weighted reindexing**: `Σ_{m < pN} F_log = Σ_{m < pN} G_log + p^{−s} Σ_{n < N} F_log +
  log p · p^{−s} Σ_{n < N} F` for the sieve by `p = q+1`. -/
theorem wreindex {q : Nat} (χ : Nat → Bool)
    (hcl : ∀ n, χ ((q + 1) * n) = χ n) (s : Cx) : ∀ N,
    Eqv (esum (wl χ s) ((q + 1) * N))
      (esum (wl (fun n => χ n && !decide ((q + 1) ∣ n)) s) ((q + 1) * N) +
        (npow s q * esum (wl χ s) N + (ofR (R.lnat q) * npow s q) * esum (wz χ s) N))
  | 0 => wz0_alg _ _
  | N + 1 => by
    rw [Nat.mul_succ]
    exact eqv_trans (esum_add _ _ _) (eqv_trans (add_respects (wreindex χ hcl s N)
      (wblock χ hcl s N)) (eqv_trans (wr_alg _ _ _ _ _ _ _ _) (add_respects
        (eqv_symm (esum_add _ _ _)) (eqv_refl _))))

/-! ## The weighted sieve on the limits -/

theorem norm_lw_le {j : Nat} {s : Cx} (hs : ZHalf j s) (P : Nat) :
    R.Le (norm (ofR (R.lnat P) * npow s P)) (R.ofQ (mq (2 * P))) :=
  R.le_trans (norm_mul_le_of (R.le_of_eqv_of_le (R.eqv_trans (norm_ofR _)
    (R.abs_of_nonneg (R.lnat_nonneg P))) (R.lnat_le_nat P))) (R.le_of_le_of_eqv
      (R.mul_le_mul_ofQ (ofInt_nonneg _) (norm_npow_le_two hs P)) (RE.eqv []
        (e1 := .mul (.const (mq P)) (.const (mq 2))) (e2 := .const (mq (2 * P))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt,
            Int.natCast_mul]; first | iring | (push_cast; iring)))

theorem lsieve_bound {Lp L c d Z SG SF SFN SZN : Cx} {k P : Nat}
    (hfin : Eqv SF (SG + (c * SFN + d * SZN)))
    (e1 : R.Le (norm (SF + -L)) (R.ofQ (invSucc k + invSucc k)))
    (e2 : R.Le (norm (SG + -Lp)) (R.ofQ (invSucc k + invSucc k)))
    (e3 : R.Le (norm (SFN + -L)) (R.ofQ (invSucc k + invSucc k)))
    (e4 : R.Le (norm (SZN + -Z)) (R.ofQ (invSucc k + invSucc k)))
    (hc : R.Le (norm c) (R.ofQ (mq 2))) (hd : R.Le (norm d) (R.ofQ (mq (2 * P)))) :
    R.Le (norm (Lp + -((L + -(c * L)) + -(d * Z))))
      (R.ofQ 0 + R.ofQ (ofInt ((8 + 4 * P : Nat) : Int) * invSucc k)) := by
  have h0 : R.Le (norm ((SG + (c * SFN + d * SZN)) + -SF)) (R.ofQ 0) :=
    R.le_of_eqv (norm_zero_eqv (eqv_trans (add_respects (eqv_symm hfin) (eqv_refl _))
      (sub_self_zero _)))
  refine R.le_of_eqv_of_le (norm_respects (lsieve_alg Lp L c d Z SG SF SFN SZN)) (R.le_trans
    (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add
      (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add
        (R.le_of_eqv_of_le (norm_neg _) e2) e1))
        (R.le_of_eqv_of_le (norm_neg _) (R.le_trans (norm_mul_le_of hc) (R.mul_le_mul_ofQ
          (ofInt_nonneg _) e3)))))
      (R.le_of_eqv_of_le (norm_neg _) (R.le_trans (norm_mul_le_of hd) (R.mul_le_mul_ofQ
        (ofInt_nonneg _) e4))))) h0) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.add (.add (.add (.const (invSucc k + invSucc k))
    (.const (invSucc k + invSucc k))) (.mul (.const (mq 2)) (.const (invSucc k + invSucc k))))
    (.mul (.const (mq (2 * P))) (.const (invSucc k + invSucc k)))) (.const 0))
    (e2 := .add (.const 0) (.const (ofInt ((8 + 4 * P : Nat) : Int) * invSucc k))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt,
        invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)

/-- **The weighted sieve by a prime `p = P+1`**:
  `L_{χ'} = (1 − p^{−s}) L_χ − log p · p^{−s} Z_χ` for `χ = sdf P`, `χ' = χ ∧ ¬ p ∣ ·`. -/
theorem Ls_sieve {P j : Nat} (hp : isPrimeB (P + 1) = true) {s : Cx} (hs : ZHalf j s) :
    Eqv (Ls (fun n => sdf P n && !decide ((P + 1) ∣ n)) j s hs)
      ((Ls (sdf P) j s hs + -(npow s P * Ls (sdf P) j s hs)) +
        -((ofR (R.lnat P) * npow s P) * Zs (sdf P) j s hs)) := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 8 + 4 * P) fun k => ?_)
  obtain ⟨N, hN1, hN2⟩ : ∃ N, dμ 2 j k ≤ N ∧ dμ (2 * (8 * j + 8)) (2 * j + 1) k ≤ N :=
    ⟨_, Nat.le_add_right _ _, Nat.le_add_left _ _⟩
  have hL : (P + 1) * (N + 1) = ((P + 1) * N + P) + 1 := by rw [Nat.mul_succ]; omega
  have hre := wreindex (sdf P) (sdf_mul_prime hp) s (N + 1)
  rw [hL] at hre
  have hfin : Eqv (dsum (wl (sdf P) s) ((P + 1) * N + P))
      (dsum (wl (fun n => sdf P n && !decide ((P + 1) ∣ n)) s) ((P + 1) * N + P) +
        (npow s P * dsum (wl (sdf P) s) N + (ofR (R.lnat P) * npow s P) * dsum (wz (sdf P) s) N)) :=
    eqv_trans (dsum_esum _ _) (eqv_trans hre (add_respects (eqv_symm (dsum_esum _ _))
      (add_respects (mul_respects (eqv_refl _) (eqv_symm (dsum_esum _ _)))
        (mul_respects (eqv_refl _) (eqv_symm (dsum_esum _ _))))))
  have hNL : N ≤ (P + 1) * N + P :=
    Nat.le_trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos P)) (Nat.le_add_right _ _)
  have e1 := Ls_spec (sdf P) hs k _ (Nat.le_trans hN2 hNL)
  have e2 := Ls_spec (fun n => sdf P n && !decide ((P + 1) ∣ n)) hs k _ (Nat.le_trans hN2 hNL)
  have e3 := Ls_spec (sdf P) hs k _ hN2
  have e4 := Zs_spec (sdf P) hs k _ hN1
  have hc := norm_npow_le_two hs P
  have hd := norm_lw_le hs P
  generalize dsum (wl (sdf P) s) ((P + 1) * N + P) = SF at e1 hfin
  generalize dsum (wl (fun n => sdf P n && !decide ((P + 1) ∣ n)) s) ((P + 1) * N + P) = SG
    at e2 hfin
  generalize dsum (wl (sdf P) s) N = SFN at e3 hfin
  generalize dsum (wz (sdf P) s) N = SZN at e4 hfin
  exact lsieve_bound hfin e1 e2 e3 e4 hc hd

/-! ## The log-Euler identity -/

/-- `H_P = Σ_{p ≤ P} log p · p^{−s} Π_{q ≤ P, q ≠ p} (1 − q^{−s})`, built prime by prime:
  `H_{p} = H_{p−1} (1 − p^{−s}) + log p · p^{−s} E_{p−1}`. -/
def eulerH (s : Cx) : Nat → Cx
  | 0 => ofR (R.ofQ 0)
  | P + 1 => cond (isPrimeB (P + 1))
      (eulerH s P * (ofR (R.ofQ 1) + -npow s P) + (ofR (R.lnat P) * npow s P) * eulerP s P)
      (eulerH s P)

/-- **The log-Euler identity in sieve form**: `L_{sdf P} = E_P · L_{sdf 0} − H_P · ζ`. -/
theorem log_sieve {j : Nat} {s : Cx} (hs : ZHalf j s) : ∀ P,
    Eqv (Ls (sdf P) j s hs) (eulerP s P * Ls (sdf 0) j s hs + -(eulerH s P * zeta j s hs))
  | 0 => ls0_alg _ _
  | P + 1 => by
    change Eqv _ (cond (isPrimeB (P + 1)) (eulerP s P * (ofR (R.ofQ 1) + -npow s P)) (eulerP s P) *
      Ls (sdf 0) j s hs + -(cond (isPrimeB (P + 1))
        (eulerH s P * (ofR (R.ofQ 1) + -npow s P) + (ofR (R.lnat P) * npow s P) * eulerP s P)
        (eulerH s P) * zeta j s hs))
    cases h : isPrimeB (P + 1) with
    | false => exact eqv_trans (Ls_congr (fun n => sdf_succ_comp h n) hs) (log_sieve hs P)
    | true =>
      exact eqv_trans (Ls_congr (fun n => sdf_succ_prime h n) hs) (eqv_trans (Ls_sieve h hs)
        (eqv_trans (add_respects (add_respects (log_sieve hs P) (neg_respects (mul_respects
          (eqv_refl _) (log_sieve hs P)))) (neg_respects (mul_respects (eqv_refl _)
            (eqv_symm (euler_sieve hs P))))) (lstep_alg _ _ _ _ _ _)))

theorem wl_small0 (s : Cx) (M : Nat) : Eqv (wl (sdf (M + 1)) s 0) (ofR (R.ofQ 0)) := by
  rw [wl_true (sdf_one _)]
  exact eqv_trans (mul_respects (ofR_respects R.lnat_zero) (eqv_refl _)) (zero_mul_eqv _)

theorem wl_small1 (s : Cx) {M m : Nat} (hm : m + 1 ≤ M) :
    Eqv (wl (sdf (M + 1)) s (m + 1)) (ofR (R.ofQ 0)) := by
  rw [wl_false (sdf_small (by omega) (by omega))]; exact eqv_refl _

theorem wl_small (s : Cx) (M : Nat) : ∀ m, m ≤ M →
    Eqv (dsum (wl (sdf (M + 1)) s) m) (ofR (R.ofQ 0))
  | 0, _ => wl_small0 s M
  | m + 1, hm => eqv_trans (add_respects (wl_small s M m (by omega)) (wl_small1 s hm)) (zero_add' _)

/-- `‖L_{sdf (M+1)}‖ ≤ 2(8j+8)(2j+2) (M+1)^{−1/(2j+2)}`: only `n = 1` and `n > M+1` remain. -/
theorem Ls_rate {j : Nat} {s : Cx} (hs : ZHalf j s) (M : Nat) :
    R.Le (norm (Ls (sdf (M + 1)) j s hs))
      (R.ofQ (mq (2 * (8 * j + 8) * (2 * j + 1 + 1))) *
        R.rpowNeg (R.ofQ (invSucc (2 * j + 1))) M) := by
  refine R.le_of_le_add_small (c := 2) fun k => ?_
  have e := Ls_spec (sdf (M + 1)) hs k (M + dμ (2 * (8 * j + 8)) (2 * j + 1) k)
    (Nat.le_add_left _ _)
  have d := dclose (wl_bound (sdf (M + 1)) hs) (Nat.le_add_right M
    (dμ (2 * (8 * j + 8)) (2 * j + 1) k))
  have hQ : R.Le (norm (dsum (wl (sdf (M + 1)) s) M)) (R.ofQ 0) :=
    R.le_of_eqv (norm_zero_eqv (wl_small s M M (Nat.le_refl _)))
  generalize dsum (wl (sdf (M + 1)) s) (M + dμ (2 * (8 * j + 8)) (2 * j + 1) k) = SL at e d
  generalize dsum (wl (sdf (M + 1)) s) M = SQ at d hQ
  generalize Ls (sdf (M + 1)) j s hs = L at e ⊢
  generalize R.ofQ (mq (2 * (8 * j + 8) * (2 * j + 1 + 1))) *
    R.rpowNeg (R.ofQ (invSucc (2 * j + 1))) M = Y at d ⊢
  refine R.le_of_eqv_of_le (norm_respects (lrate_alg L SL SQ)) (R.le_trans (norm_add_le _ _)
    (R.le_trans (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_of_eqv_of_le
      (norm_neg _) e) d)) hQ) (R.le_of_eqv ?_)))
  exact RE.eqv [Y] (e1 := .add (.add (.const (invSucc k + invSucc k)) (.var 0)) (.const 0))
    (e2 := .add (.var 0) (.const (ofInt ((2 : Nat) : Int) * invSucc k))) fun v => by
      simp only [RE.ev]; generalize v 0 = y
      unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, ofInt, invSucc,
        Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
      first | iring | (push_cast; iring)

/-- **The log-Euler identity with a rate**: on `Re s ≥ 1 + 1/(j+1)`,
  `‖E_{M+1} · (−ζ') − H_{M+1} · ζ‖ ≤ 2(8j+8)(2j+2) (M+1)^{−1/(2j+2)}`. -/
theorem log_euler {j : Nat} {s : Cx} (hs : ZHalf j s) (M : Nat) :
    R.Le (norm (eulerP s (M + 1) * -zetaD j s hs + -(eulerH s (M + 1) * zeta j s hs)))
      (R.ofQ (mq (2 * (8 * j + 8) * (2 * j + 1 + 1))) *
        R.rpowNeg (R.ofQ (invSucc (2 * j + 1))) M) := by
  have h1 : Eqv (eulerP s (M + 1) * -zetaD j s hs) (eulerP s (M + 1) * Ls (sdf 0) j s hs) :=
    mul_respects (eqv_refl _) (eqv_symm (Ls_zero hs))
  have h2 := log_sieve hs (M + 1)
  have h3 := Ls_rate hs M
  generalize Ls (sdf (M + 1)) j s hs = L at h2 h3
  generalize eulerP s (M + 1) * Ls (sdf 0) j s hs = EL at h1 h2
  generalize eulerP s (M + 1) * -zetaD j s hs = EZ at h1 ⊢
  generalize eulerH s (M + 1) * zeta j s hs = Hz at h2 ⊢
  exact R.le_of_eqv_of_le (norm_respects (eqv_trans (add_respects h1 (eqv_refl _))
    (eqv_symm h2))) h3

end Cx

end TDLean.Constructive

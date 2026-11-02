/-
  TDLean.Constructive.CxNearFar -- **W659: a monic polynomial against its near roots, exactly, in log form** (practical
  Turing constants, part 8: the Jensen route, step 2).

  The split of the model of `(s − 1)ζ` into near and far roots is already in the library: `Cx.poly_low` (near factor
  bounded below on a circle, far factor by the maximum principle and Borel–Carathéodory, `Cx.borel_low`) and
  `Cx.poly_pt` (near roots classified by the rational test `Cx.nearB` and counted by Jensen, `Cx.jensen_circ_count`).
  `Cx.poly_pt` states its lower bound only at points `δ`-away from every near root, which is what a pointwise bound
  needs; the integral of `log |ζ|` along a side needs the near product itself, to be integrated factor by factor
  (`Cx.int_lnAbs_ge`, W658). Here:
  * **`Cx.poly_pt_exact`**: the near roots number at most `B`, and every admissible `x` has
    **`(ρ²)^B |p(x)|² ≥ |Π_{near}(x − a)|² · m₀ · ½(e^{−C}/4)²`**;
  * `Cx.sumLog`, **`Cx.exp_sumLog`**: `exp Σ_{a ∈ L} log |x − a|² = |Π_L (x − a)|²` when every factor is `≥ 1/(c+1)`
    (no positivity of the product needed as data);
  * **`Cx.log_ge_of_exp`**: `e^S e^{k} ≤ e^{k'} P ⇒ S + k − k' ≤ log P`;
  * **`Cx.near_log_ge`**: hence `Σ_{near} log |x − a|² + k − k' ≤ log |p(x)|²` for any `e^k ≤ m₀ ½ (e^{−C}/4)²` and
    `(ρ²)^B ≤ e^{k'}`, the form in which the next wave integrates along a side.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPolyPt
import TDLean.Constructive.CxZeta341
import TDLean.Constructive.CxNTLog

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **A monic polynomial against its near roots, exactly**: the near roots number at most `B`, and every admissible
  `x` has `(ρ²)^B|p(x)|² ≥ |Π_{near}(x − a)|² · m₀ · ½(e^{−C}/4)²` -- no separation from the near roots assumed. -/
theorem poly_pt_exact {p : List Cx} {n m K nθ mq_ k N B : Nat} (hlen : p.length = n + 1)
    (hlead : Eqv (pcoef p n) (ofR (R.ofQ 1))) (hM : n + 1 ≤ 2 ^ m)
    {τ R1 ρn Rs q θ c m0 : Q} (hR1 : 0 < R1.num) (hρn : 0 < ρn.num) (hρR : R.Le (R.ofQ ρn) (R.ofQ R1))
    (hg : 0 < ((R1 + -ρn) * (R1 + -ρn)).num) (hg1 : R.Le (R.ofQ ((R1 + -ρn) * (R1 + -ρn))) (R.ofQ 1))
    (hρ1 : R.Le (R.ofQ 1) (R.ofQ ρn * R.ofQ ρn))
    (hτ : R.Le (R.ofQ τ + R.ofQ (invSucc N)) (R.ofQ ρn * R.ofQ ρn)) (hτc : R.Le (R.ofQ c) (R.ofQ τ + -R.ofQ (invSucc N)))
    (hRs0 : Q.Le 0 Rs) (hRsR : R.Le (R.ofQ Rs * R.ofQ Rs) (R.ofQ R1 * R.ofQ R1))
    (hc : 0 < c.num) (hq : 0 < q.num) (hck : R.Le (R.ofQ (invSucc k)) (R.ofQ c)) (hm0p : 0 < m0.num)
    {Mb : R} (hMb0 : R.Le (R.ofQ 0) Mb) (hMb : ∀ j, j < 2 ^ m → R.Le (normSq (peval p (ofR (R.ofQ R1) * pow (ωm m) j))) Mb)
    (hm0 : R.Le (R.ofQ m0) (normSq (peval p (ofR (R.ofQ 0)))))
    (hB : R.Lt (R.pw (R.ofQ ρn * R.ofQ ρn) (B + 1) * (R.pw (R.ofQ R1 * R.ofQ R1) (B + 1) * Mb))
      (R.pw (R.ofQ R1 * R.ofQ R1 * (R.ofQ R1 * R.ofQ R1)) (B + 1) * R.ofQ m0))
    (hq0 : Q.Le 0 q) (hqm : R.Le (R.ofQ q + R.ofQ (invSucc mq_)) (R.ofQ 1))
    (hε : R.Le (R.pw (R.ofQ 1 + R.ofQ (lεQ mq_ q K)) n + -R.ofQ 1) (R.ofQ (invSucc 1)))
    (hK : 2 * K < 2 ^ m) (hθ0 : Q.Le 0 θ) (hθ : R.Le (R.ofQ θ + R.ofQ (invSucc nθ)) (R.ofQ 1))
    (hus : R.Le (R.ofQ (mq 2) * (R.ofQ Rs * R.ofQ Rs)) (R.ofQ q * R.ofQ q * R.ofQ c))
    {lam0 : R} (hl0 : R.Le (R.ofQ 0) lam0)
    (hlam : R.Le (R.ofQ (mq 2) * (R.pw (R.ofQ ρn * R.ofQ ρn) B * (R.ofQ (mq (2 ^ m)) * R.ofQ (mq (2 ^ m)) * Mb)))
      (R.ofQ (qpw ((R1 + -ρn) * (R1 + -ρn)) B * m0) * (R.exp lam0 * R.exp lam0)))
 :
    ((pfactor n p hlen hlead).1.filter (nearB N τ)).length ≤ B ∧
    ∀ x : Cx, R.Le (norm x) (R.ofQ θ * R.ofQ Rs) → R.Le (R.ofQ (mq 2) * normSq x) (R.ofQ q * R.ofQ q * R.ofQ c) →
      R.Le (normSq (prodLin ((pfactor n p hlen hlead).1.filter (nearB N τ)) x) *
          (R.ofQ m0 * (R.ofQ (invSucc 1) *
          ((R.ofQ (invSucc 3) * R.exp (-((R.ofQ (mq 4) * (lam0 + R.ofQ 2)) * R.ofQ (mq (nθ + 1))))) *
           (R.ofQ (invSucc 3) * R.exp (-((R.ofQ (mq 4) * (lam0 + R.ofQ 2)) * R.ofQ (mq (nθ + 1)))))))))
        (R.pw (R.ofQ ρn * R.ofQ ρn) B * normSq (peval p x)) := by
  have hz := (pfactor n p hlen hlead).2.1
  have hp : ∀ x, Eqv (peval p x) (prodLin ((pfactor n p hlen hlead).1.filter (nearB N τ)) x *
      prodLin ((pfactor n p hlen hlead).1.filter (fun a => !nearB N τ a)) x) := fun x =>
    eqv_trans ((pfactor n p hlen hlead).2.2 x) (prodLin_filter _ x _)
  have hnear : ∀ a, a ∈ (pfactor n p hlen hlead).1.filter (nearB N τ) → R.Le (normSq a) (R.ofQ ρn * R.ofQ ρn) :=
    fun a ha => near_bd hτ (mem_of_mem_filter ha).2
  have hfar : ∀ a, a ∈ (pfactor n p hlen hlead).1.filter (fun a => !nearB N τ a) → R.Le (R.ofQ c) (normSq a) :=
    fun a ha => far_bd hτc (mem_of_mem_filter ha).2
  have hcount := jensen_circ_count hlen hlead hM hMb0 hMb (R.mul_self_nonneg _) hm0 hB List.filter_sublist hnear
  have hL'len : ((pfactor n p hlen hlead).1.filter (fun a => !nearB N τ a)).length ≤ n := by
    have := filter_len_le (fun a => !nearB N τ a) (pfactor n p hlen hlead).1; omega
  refine ⟨hcount, fun x hx hxs => ?_⟩
  generalize hLd : (pfactor n p hlen hlead).1.filter (nearB N τ) = L at *
  generalize hL'd : (pfactor n p hlen hlead).1.filter (fun a => !nearB N τ a) = L' at *
  obtain ⟨d, hd⟩ : ∃ d, B = L.length + d := ⟨B - L.length, by omega⟩
  have hρ0 : R.Le (R.ofQ 0) (R.ofQ ρn * R.ofQ ρn) := R.mul_self_nonneg _
  have hgq0 : R.Le (R.ofQ 0) (R.ofQ ((R1 + -ρn) * (R1 + -ρn))) := R.ofQ_le (qle_of_pos hg)
  -- the `|L|`-version of `hlam`
  have hlamL : R.Le (R.ofQ (mq 2) * (R.pw (R.ofQ ρn * R.ofQ ρn) L.length * (R.ofQ (mq (2 ^ m)) * R.ofQ (mq (2 ^ m)) * Mb)))
      (R.ofQ (qpw ((R1 + -ρn) * (R1 + -ρn)) L.length * m0) * (R.exp lam0 * R.exp lam0)) := by
    refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.mul_le_mul_nonneg
      (R.le_trans (R.pw_mono_exp hρ1 L.length d) (R.le_of_eqv (by rw [hd]; exact R.eqv_refl _)))
      (R.mul_nonneg (R.mul_self_nonneg _) hMb0))) (R.le_trans hlam (R.mul_le_mul_nonneg ?_
        (R.mul_nonneg (R.exp_nonneg _) (R.exp_nonneg _))))
    refine R.le_of_eqv_of_le (R.eqv_symm (ofQ_mulE _ _)) (R.le_of_le_of_eqv (R.mul_le_mul_nonneg ?_
      (R.ofQ_le (qle_of_pos hm0p))) (ofQ_mulE _ _))
    refine R.le_of_eqv_of_le (R.eqv_symm (pw_ofQc _ _)) (R.le_of_le_of_eqv ?_ (pw_ofQc _ _))
    rw [hd]; exact R.pw_anti hgq0 hg1 L.length d
  have hε' : R.Le (R.pw (R.ofQ 1 + R.ofQ (lεQ mq_ q K)) L'.length + -R.ofQ 1) (R.ofQ (invSucc 1)) := by
    have hε0 : R.Le (R.ofQ 1) (R.ofQ 1 + R.ofQ (lεQ mq_ q K)) :=
      R.le_of_eqv_of_le (RE.eqv [] (e1 := .const 1) (e2 := .add (.const 1) (.const 0)) fun v => by first | qr2 | qrh2 | qringc)
        (R.add_le_add (R.le_refl _) (R.ofQ_le (Q.add_nonneg (Q.mul_nonneg (ofInt_nonneg _) (qpw_nonneg' hq0 _))
          (Q.mul_nonneg (ofInt_nonneg _) (qpw_nonneg' hq0 _)))))
    obtain ⟨e, he⟩ : ∃ e, n = L'.length + e := ⟨n - L'.length, by omega⟩
    refine R.le_trans (R.add_le_add (R.pw_mono_exp hε0 L'.length e) (R.le_refl _)) ?_
    rw [← he]; exact hε
  have pl := poly_low (m := m) (K := K) (nθ := nθ) (mq_ := mq_) (k := k) (by omega) hp hR1 hρn hρR hg hRs0 hRsR hc hq hck
    hm0p hnear hfar hMb0 hMb hm0 hq0 hqm hε' hK hθ0 hθ hus hl0 hlamL hx hxs (R.le_refl (normSq (prodLin L x)))
  rw [hd]
  exact R.le_trans pl (R.mul_le_mul_nonneg (R.pw_mono_exp hρ1 L.length d) (normSq_nn _))


/-! ## Logarithms of the near product -/

/-- `Σ_{a ∈ L} log |x − a|²` (clamped at `1/(c+1)`). -/
def sumLog (c : Nat) : List Cx → Cx → R
  | [], _ => R.ofQ 0
  | a :: L, x => R.logC c (normSq (x + -a)) + sumLog c L x

theorem exp_logC {c : Nat} {y : R} (h : R.Le (R.ofQ (invSucc c)) y) : R.Eqv (R.exp (R.logC c y)) y :=
  R.eqv_trans (R.exp_log _ _) (R.clamp_eqv h)

/-- **`exp Σ log |x − a|² = |Π (x − a)|²`** when every factor is `≥ 1/(c+1)`. -/
theorem exp_sumLog (c : Nat) (x : Cx) : ∀ (L : List Cx), (∀ a, a ∈ L → R.Le (R.ofQ (invSucc c)) (normSq (x + -a))) →
    R.Eqv (R.exp (sumLog c L x)) (normSq (prodLin L x))
  | [], _ => R.eqv_trans R.exp_zero (R.eqv_symm normSq_one)
  | a :: L, h => R.eqv_trans (R.exp_add _ _) (R.eqv_trans (R.mul_respects (exp_logC (h a (List.mem_cons_self ..)))
      (exp_sumLog c x L fun b hb => h b (List.mem_cons_of_mem a hb))) (R.eqv_symm (normSq_mul _ _)))

/-- **`e^S e^k ≤ e^{k'} P ⇒ S + k − k' ≤ log P`.** -/
theorem log_ge_of_exp {S k k' P : R} (hP : R.PosBound P) (h : R.Le (R.exp S * R.exp k) (R.exp k' * P)) :
    R.Le (S + k + -k') (R.log P hP) := by
  have e1 : R.Eqv (R.exp (S + k + -k')) ((R.exp S * R.exp k) * R.exp (-k')) :=
    R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.exp_add _ _) (R.eqv_refl _))
  have e2a : R.Eqv ((R.exp k' * P) * R.exp (-k')) ((R.exp k' * R.exp (-k')) * P) :=
    RE.eqv [R.exp k', P, R.exp (-k')] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2))
      (e2 := .mul (.mul (.var 0) (.var 2)) (.var 1)) fun v => by qringc
  have e2b : R.Eqv ((R.exp k' * R.exp (-k')) * P) P :=
    R.eqv_trans (R.mul_respects (R.exp_mul_exp_neg k') (R.eqv_refl P))
      (RE.eqv [P] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qringc)
  have h2 : R.Le ((R.exp S * R.exp k) * R.exp (-k')) ((R.exp k' * P) * R.exp (-k')) :=
    R.mul_le_mul_nonneg h (R.exp_nonneg _)
  have hE : R.Le (R.exp (S + k + -k')) P :=
    R.le_of_eqv_of_le e1 (R.le_trans h2 (R.le_of_eqv (R.eqv_trans e2a e2b)))
  have hm : R.Le (R.log (R.exp (S + k + -k')) (R.expPosBound _)) (R.log P hP) := R.log_mono hP (R.expPosBound _) hE
  exact R.le_of_eqv_of_le (R.eqv_symm (R.log_exp (S + k + -k'))) hm

/-- **The near/far bound in log form**: from `|Π_{near}(x − a)|² · K ≤ ρ_B · |p(x)|²` (`Cx.poly_pt_exact`), with every
  near factor `≥ 1/(c+1)`, `e^k ≤ K` and `ρ_B ≤ e^{k'}`: **`Σ_{near} log |x − a|² + k − k' ≤ log |p(x)|²`**. -/
theorem near_log_ge {c : Nat} {L : List Cx} {x : Cx} {K ρB P : R} {k k' : R}
    (hf : ∀ a, a ∈ L → R.Le (R.ofQ (invSucc c)) (normSq (x + -a))) (hk : R.Le (R.exp k) K) (hk' : R.Le ρB (R.exp k'))
    (hP0 : R.Le (R.ofQ 0) P) (hP : R.PosBound P) (h : R.Le (normSq (prodLin L x) * K) (ρB * P)) :
    R.Le (sumLog c L x + k + -k') (R.log P hP) := by
  have hS := exp_sumLog c x L hf
  refine log_ge_of_exp hP (R.le_trans ?_ (R.le_trans h (R.mul_le_mul_nonneg hk' hP0)))
  exact R.le_of_eqv_of_le (R.mul_respects hS (R.eqv_refl _)) (R.mul_le_mul_left' (normSq_nn _) hk)

end Cx

end TDLean.Constructive

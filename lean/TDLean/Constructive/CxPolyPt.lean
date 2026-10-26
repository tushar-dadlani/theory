/-
  TDLean.Constructive.CxPolyPt -- **W437: a monic polynomial bounded below off its near roots, pointwise**.

  `Cx.poly_line` without the choice of a line: with the near roots (rational test `Cx.nearB`) counted by Jensen
  (`≤ B`), **every** admissible `x` that is `δ` away from all of them has
  `(ρ²)^B |p(x)|² ≥ (δ²)^B m₀ · ½(e^{−C}/4)²` (`Cx.poly_pt`).  This is the lower bound the Hurwitz construction
  needs at the edges of its boxes, which avoid the near roots by construction.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPolyLine

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **A monic polynomial off its near roots**: the near roots number at most `B`, and every admissible `x`
  `δ`-away from them has `(ρ²)^B|p(x)|² ≥ (δ²)^B m₀ · ½(e^{−C}/4)²`. -/
theorem poly_pt {p : List Cx} {n m K nθ mq_ k N B : Nat} (hlen : p.length = n + 1)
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
    {δ : R} (hδ0 : R.Le (R.ofQ 0) δ) (hδ1 : R.Le (δ * δ) (R.ofQ 1)) :
    ((pfactor n p hlen hlead).1.filter (nearB N τ)).length ≤ B ∧
    ∀ x : Cx, R.Le (norm x) (R.ofQ θ * R.ofQ Rs) → R.Le (R.ofQ (mq 2) * normSq x) (R.ofQ q * R.ofQ q * R.ofQ c) →
      (∀ a, a ∈ (pfactor n p hlen hlead).1.filter (nearB N τ) → R.Le (δ * δ) (normSq (x + -a))) →
      R.Le (R.pw (δ * δ) B *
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
  refine ⟨hcount, fun x hx hxs hδ => ?_⟩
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
    hm0p hnear hfar hMb0 hMb hm0 hq0 hqm hε' hK hθ0 hθ hus hl0 hlamL hx hxs (prodLin_circ_low (R.mul_self_nonneg _) L hδ)
  have hK0 : R.Le (R.ofQ 0) (R.ofQ m0 * (R.ofQ (invSucc 1) *
      ((R.ofQ (invSucc 3) * R.exp (-((R.ofQ (mq 4) * (lam0 + R.ofQ 2)) * R.ofQ (mq (nθ + 1))))) *
       (R.ofQ (invSucc 3) * R.exp (-((R.ofQ (mq 4) * (lam0 + R.ofQ 2)) * R.ofQ (mq (nθ + 1)))))))) :=
    R.mul_nonneg (R.ofQ_le (qle_of_pos hm0p)) (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1))
      (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 3)) (R.exp_nonneg _))
        (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 3)) (R.exp_nonneg _))))
  rw [hd]
  exact R.le_trans (R.mul_le_mul_nonneg (R.pw_anti (R.mul_self_nonneg _) hδ1 L.length d) hK0)
    (R.le_trans pl (R.mul_le_mul_nonneg (R.pw_mono_exp hρ1 L.length d) (normSq_nn _)))

end Cx

end TDLean.Constructive

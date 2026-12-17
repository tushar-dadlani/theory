/-
  TDLean.Constructive.CxZetaAvg -- **the line lower bound with the averaged height choice**.

  `Cx.poly_lineA` and `Cx.zeta_belowA` are `Cx.poly_line` and `Cx.zeta_below` with the pigeonhole replaced by
  `Cx.height_avg`: the chosen line has `|Π_{near}(x − a)|² ≥ (1/(32E₁))^{2B}`, a constant to the power `B`
  instead of `(1/(4B))^{2B}`, so the budget closes with `|ζ| ≥ T^{−A}` and the classical `O(log T)` error term.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxAvgReal
import TDLean.Constructive.CxZetaBelow
import TDLean.Constructive.CxZetaLowMu
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `|Π_L (x − a)|² ≥ (Π_L |Im a − y|)²` when `Im x = y`. -/
theorem prodLin_im_low {x : Cx} {y : Q} (hx : R.Eqv x.im (R.ofQ y)) : ∀ L : List Cx,
    R.Le (rprod (fun a => R.abs (a.im + -R.ofQ y)) L * rprod (fun a => R.abs (a.im + -R.ofQ y)) L) (normSq (prodLin L x))
  | [] => R.le_of_eqv (R.eqv_symm (R.eqv_trans (jc_nsofR _) (R.eqv_refl _)))
  | a :: L => by
    have ih := prodLin_im_low hx L
    have h1 : R.Le (R.abs (a.im + -R.ofQ y) * R.abs (a.im + -R.ofQ y)) (normSq (x + -a)) := by
      refine R.le_trans (R.le_of_eqv ?_) (im_sq_le _)
      have e : R.Eqv (a.im + -R.ofQ y) (a.im + -x.im) := R.add_respects (R.eqv_refl _) (R.neg_respects (R.eqv_symm hx))
      refine R.eqv_trans (abs_sq_eqv _) (R.eqv_trans (R.mul_respects e e) ?_)
      exact RE.eqv [a.im, x.im] (e1 := .mul (.add (.var 0) (.neg (.var 1))) (.add (.var 0) (.neg (.var 1))))
        (e2 := .mul (.add (.var 1) (.neg (.var 0))) (.add (.var 1) (.neg (.var 0)))) fun v => by qringc
    refine R.le_trans (R.le_of_eqv ?_) (R.le_trans (rmul_le2 h1 ih (normSq_nn _) (R.mul_self_nonneg _))
      (R.le_of_eqv (R.eqv_symm (normSq_mul _ _))))
    exact RE.eqv [R.abs (a.im + -R.ofQ y), rprod (fun a => R.abs (a.im + -R.ofQ y)) L]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
      (e2 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) fun v => by qringc

/-- **A monic polynomial along a well-chosen line**: some height `y = y₀ + i/(S+1)`, `i ≤ B`, has
  `(ρ²)^B|p(x)|² ≥ (δ²)^B m₀ · ½(e^{−C}/4)²` for all admissible `x` with `Im x = y`. -/
theorem poly_lineA {p : List Cx} {n m K nθ mq_ k N B Kc S Nc : Nat} (hlen : p.length = n + 1)
    (hlead : Eqv (pcoef p n) (ofR (R.ofQ 1))) (hM : n + 1 ≤ 2 ^ m)
    {τ R1 ρn Rs q θ c m0 y0 : Q} (hR1 : 0 < R1.num) (hρn : 0 < ρn.num) (hρR : R.Le (R.ofQ ρn) (R.ofQ R1))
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
    (hKc : Kc = 4 * (eN1 + 1) * 2 ^ (B + 4 * (eN1 + 1) + 10)) (hSc : S + 1 = 2 * Kc) (hNc : Nc = 4 * (S + 1)) :
    ∃ i, i ≤ Kc ∧ ∀ x : Cx, R.Eqv x.im (R.ofQ (yC y0 S i)) → R.Le (norm x) (R.ofQ θ * R.ofQ Rs) →
      R.Le (R.ofQ (mq 2) * normSq x) (R.ofQ q * R.ofQ q * R.ofQ c) →
      R.Le ((R.pw (R.ofQ (invSucc (32 * (eN1 + 1) - 1))) B * R.pw (R.ofQ (invSucc (32 * (eN1 + 1) - 1))) B) *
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
  obtain ⟨i, hi, hpig⟩ := height_avg B y0 _ hcount hKc hSc hNc
  refine ⟨i, hi, fun x hxim hx hxs => ?_⟩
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
  have hc0 : R.Le (R.ofQ 0) (R.ofQ (invSucc (32 * (eN1 + 1) - 1))) := R.ofQ_le (invSucc_nonneg _)
  have hLx : R.Le (R.pw (R.ofQ (invSucc (32 * (eN1 + 1) - 1))) L.length * R.pw (R.ofQ (invSucc (32 * (eN1 + 1) - 1))) L.length)
      (normSq (prodLin L x)) :=
    R.le_trans (rmul_le2 hpig hpig (rprod_nonneg (fun _ => R.abs_nonneg _) L) (R.pw_nonneg hc0 _))
      (prodLin_im_low hxim L)
  have hε' : R.Le (R.pw (R.ofQ 1 + R.ofQ (lεQ mq_ q K)) L'.length + -R.ofQ 1) (R.ofQ (invSucc 1)) := by
    have hε0 : R.Le (R.ofQ 1) (R.ofQ 1 + R.ofQ (lεQ mq_ q K)) :=
      R.le_of_eqv_of_le (RE.eqv [] (e1 := .const 1) (e2 := .add (.const 1) (.const 0)) fun v => by first | qr2 | qrh2 | qringc)
        (R.add_le_add (R.le_refl _) (R.ofQ_le (Q.add_nonneg (Q.mul_nonneg (ofInt_nonneg _) (qpw_nonneg' hq0 _))
          (Q.mul_nonneg (ofInt_nonneg _) (qpw_nonneg' hq0 _)))))
    obtain ⟨e, he⟩ : ∃ e, n = L'.length + e := ⟨n - L'.length, by omega⟩
    refine R.le_trans (R.add_le_add (R.pw_mono_exp hε0 L'.length e) (R.le_refl _)) ?_
    rw [← he]; exact hε
  have pl := poly_low (m := m) (K := K) (nθ := nθ) (mq_ := mq_) (k := k) (by omega) hp hR1 hρn hρR hg hRs0 hRsR hc hq hck
    hm0p hnear hfar hMb0 hMb hm0 hq0 hqm hε' hK hθ0 hθ hus hl0 hlamL hx hxs hLx
  have hK0 : R.Le (R.ofQ 0) (R.ofQ m0 * (R.ofQ (invSucc 1) *
      ((R.ofQ (invSucc 3) * R.exp (-((R.ofQ (mq 4) * (lam0 + R.ofQ 2)) * R.ofQ (mq (nθ + 1))))) *
       (R.ofQ (invSucc 3) * R.exp (-((R.ofQ (mq 4) * (lam0 + R.ofQ 2)) * R.ofQ (mq (nθ + 1)))))))) :=
    R.mul_nonneg (R.ofQ_le (qle_of_pos hm0p)) (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1))
      (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 3)) (R.exp_nonneg _))
        (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 3)) (R.exp_nonneg _))))
  rw [hd]
  have hc1 : R.Le (R.ofQ (invSucc (32 * (eN1 + 1) - 1))) (R.ofQ 1) := R.ofQ_le (invSucc_le_one _)
  have hpa := R.pw_anti hc0 hc1 L.length d
  exact R.le_trans (R.mul_le_mul_nonneg (rmul_le2 hpa hpa (R.pw_nonneg hc0 _) (R.pw_nonneg hc0 _)) hK0)
    (R.le_trans pl (R.mul_le_mul_nonneg (R.pw_mono_exp hρ1 L.length d) (normSq_nn _)))


/-- **`ζ` bounded below along a well-chosen line**, under a numeric budget. -/
theorem zeta_belowA {σ T0 : Q} {Rr N0 D Kη S j i k' : Nat} {R1 e : Q}
    (hσ8 : R.Le (R.ofQ 1 + R.ofQ (invSucc 7)) (R.ofQ σ)) (hT1 : R.Le (R.ofQ 1) (R.ofQ T0))
    (hc0 : R.Le (R.ofQ 0) (ctr σ T0).re) (hc1 : R.Le (R.ofQ 0) (ctr σ T0 + -ofR (R.ofQ 1)).re)
    (hc2 : R.Le (R.ofQ 0) (ctr σ T0 + ofR (R.ofQ 1)).re)
    (hR10 : Q.Le 0 R1) (he : 0 < e.num)
    (hR1u : R.Le (R.ofQ (mq 2) * R.ofQ R1) (R.ofQ (mq Rr)))
    (hSbox : R.Le (R.abs (R.ofQ σ) + R.abs (R.ofQ T0) + R.ofQ (mq 2) * R.ofQ R1) (R.ofQ (mq S)))
    (hTbox : R.Le (R.ofQ 1 + R.ofQ (mq 2) * R.ofQ R1) (R.ofQ T0))
    (hσbox : R.Le (R.ofQ 1 + R.ofQ (invSucc j) + R.ofQ (invSucc i)) (R.ofQ σ + -(R.ofQ (mq 2) * R.ofQ R1) + R.ofQ (mq 4)))
    (hN0 : S ≤ N0) (hErr : R.Le (zErr Rr N0 D S j i k' Kη (gpoly (ctr σ T0) N0 D).length) (R.ofQ e))
    (hge : R.Le (R.ofQ e) (R.ofQ (invSucc (2 * zK 7 + 1))))
    {m K nθ mq_ k N B Kc Sh Nc : Nat} (hM : (gpoly (ctr σ T0) N0 D).length + 1 ≤ 2 ^ m)
    {τ ρn Rs q θ cf m0 y0 : Q} (hR1 : 0 < R1.num) (hρn : 0 < ρn.num) (hρR : R.Le (R.ofQ ρn) (R.ofQ R1))
    (hg : 0 < ((R1 + -ρn) * (R1 + -ρn)).num) (hg1 : R.Le (R.ofQ ((R1 + -ρn) * (R1 + -ρn))) (R.ofQ 1))
    (hρ1 : R.Le (R.ofQ 1) (R.ofQ ρn * R.ofQ ρn))
    (hτ : R.Le (R.ofQ τ + R.ofQ (invSucc N)) (R.ofQ ρn * R.ofQ ρn)) (hτc : R.Le (R.ofQ cf) (R.ofQ τ + -R.ofQ (invSucc N)))
    (hRs0 : Q.Le 0 Rs) (hRsR : R.Le (R.ofQ Rs * R.ofQ Rs) (R.ofQ R1 * R.ofQ R1))
    (hcf : 0 < cf.num) (hq : 0 < q.num) (hck : R.Le (R.ofQ (invSucc k)) (R.ofQ cf)) (hm0p : 0 < m0.num)
    (hm0r : R.Le (R.ofQ m0) (R.ofQ (invSucc 1) * ((R.ofQ (mq (Kη + 1)) * (R.ofQ (invSucc (2 * zK 7 + 1)) + -R.ofQ e)) *
      (R.ofQ (mq (Kη + 1)) * (R.ofQ (invSucc (2 * zK 7 + 1)) + -R.ofQ e)))))
    (hB : R.Lt (R.pw (R.ofQ ρn * R.ofQ ρn) (B + 1) * (R.pw (R.ofQ R1 * R.ofQ R1) (B + 1) * zMb Kη S j e))
      (R.pw (R.ofQ R1 * R.ofQ R1 * (R.ofQ R1 * R.ofQ R1)) (B + 1) * R.ofQ m0))
    (hq0 : Q.Le 0 q) (hqm : R.Le (R.ofQ q + R.ofQ (invSucc mq_)) (R.ofQ 1))
    (hε : R.Le (R.pw (R.ofQ 1 + R.ofQ (lεQ mq_ q K)) (gpoly (ctr σ T0) N0 D).length + -R.ofQ 1) (R.ofQ (invSucc 1)))
    (hK : 2 * K < 2 ^ m) (hθ0 : Q.Le 0 θ) (hθ : R.Le (R.ofQ θ + R.ofQ (invSucc nθ)) (R.ofQ 1))
    (hus : R.Le (R.ofQ (mq 2) * (R.ofQ Rs * R.ofQ Rs)) (R.ofQ q * R.ofQ q * R.ofQ cf))
    {lam0 : R} (hl0 : R.Le (R.ofQ 0) lam0)
    (hlam : R.Le (R.ofQ (mq 2) * (R.pw (R.ofQ ρn * R.ofQ ρn) B * (R.ofQ (mq (2 ^ m)) * R.ofQ (mq (2 ^ m)) * zMb Kη S j e)))
      (R.ofQ (qpw ((R1 + -ρn) * (R1 + -ρn)) B * m0) * (R.exp lam0 * R.exp lam0)))
    (hKc : Kc = 4 * (eN1 + 1) * 2 ^ (B + 4 * (eN1 + 1) + 10)) (hSc : Sh + 1 = 2 * Kc) (hNc : Nc = 4 * (Sh + 1))
    (hθRs : R.Le (R.ofQ θ * R.ofQ Rs) (R.ofQ (mq 2) * R.ofQ R1))
    (hdom : R.Le (R.ofQ (mq 2 * e) * R.ofQ (mq 2 * e) * R.ofQ (qpw (ρn * ρn) B))
      (R.ofQ (invSucc Kη) * R.ofQ (invSucc Kη) * ((R.pw (R.ofQ (invSucc (32 * (eN1 + 1) - 1))) B * R.pw (R.ofQ (invSucc (32 * (eN1 + 1) - 1))) B) * (R.ofQ m0 * zκ lam0 nθ)))) :
    ∃ iy, iy ≤ Kc ∧ ∀ x : Cx, R.Eqv x.im (R.ofQ (yC y0 Sh iy)) → R.Le (norm x) (R.ofQ θ * R.ofQ Rs) →
      R.Le (R.ofQ (mq 2) * normSq x) (R.ofQ q * R.ofQ q * R.ofQ cf) →
      ∀ (hS' : R.Le (norm (ctr σ T0 + x)) (R.ofQ (mq S)))
        (hk' : R.Le (R.ofQ (invSucc 0)) (norm (ctr σ T0 + x + -ofR (R.ofQ 1))))
        (hσx : R.Le (R.ofQ 1 + R.ofQ (invSucc j)) ((ctr σ T0 + x).re + R.ofQ (mq 4))),
        R.Le (R.ofQ e) (R.ofQ (mq (S + 1)) * norm (zetaE N0 (ctr σ T0 + x) ⟨0, hk'⟩
          (emtail_dbound hS' hk' (by omega) hσx))) := by
  have hR1r : R.Le (R.ofQ 0) (R.ofQ R1) := R.ofQ_le hR10
  -- the box conditions at any `u` with `‖u‖ ≤ 2R₁`
  have bS : ∀ u : Cx, R.Le (norm u) (R.ofQ (mq 2) * R.ofQ R1) → R.Le (norm (ctr σ T0 + u)) (R.ofQ (mq S)) :=
    fun u hu => R.le_trans (box_norm hu) hSbox
  have bk : ∀ u : Cx, R.Le (norm u) (R.ofQ (mq 2) * R.ofQ R1) →
      R.Le (R.ofQ (invSucc 0)) (norm (ctr σ T0 + u + -ofR (R.ofQ 1))) := fun u hu => box_im hu hTbox
  have bσ : ∀ u : Cx, R.Le (norm u) (R.ofQ (mq 2) * R.ofQ R1) →
      R.Le (R.ofQ 1 + R.ofQ (invSucc j) + R.ofQ (invSucc i)) ((ctr σ T0 + u).re + R.ofQ (mq 4)) :=
    fun u hu => R.le_trans hσbox (R.add_le_add (box_re hu) (R.le_refl _))
  have bσ' : ∀ u : Cx, R.Le (norm u) (R.ofQ (mq 2) * R.ofQ R1) →
      R.Le (R.ofQ 1 + R.ofQ (invSucc j)) ((ctr σ T0 + u).re + R.ofQ (mq 4)) := fun u hu =>
    R.le_trans (R.le_of_eqv_of_le (RE.eqv [R.ofQ 1 + R.ofQ (invSucc j)] (e1 := .var 0) (e2 := .add (.var 0) (.const 0))
      fun v => by qringc) (R.add_le_add (R.le_refl _) (R.ofQ_le (invSucc_nonneg i)))) (bσ u hu)
  have tay : ∀ u : Cx, ∀ hu : R.Le (norm u) (R.ofQ (mq 2) * R.ofQ R1),
      R.Le (norm ((ctr σ T0 + u + -ofR (R.ofQ 1)) * zetaE N0 (ctr σ T0 + u) ⟨0, bk u hu⟩
        (emtail_dbound (bS u hu) (bk u hu) (by omega) (bσ' u hu)) +
        -(ofR (R.ofQ (invSucc Kη)) * peval (mon Kη (gpoly (ctr σ T0) N0 D)) u))) (R.ofQ e) := fun u hu =>
    R.le_trans (zeta_taylor hc0 hc1 hc2 (R.le_trans hu hR1u) (bS u hu) (bk u hu) (by omega) (bσ u hu) k') hErr
  -- the samples
  have hMb : ∀ jj, jj < 2 ^ m → R.Le (normSq (peval (mon Kη (gpoly (ctr σ T0) N0 D)) (ofR (R.ofQ R1) * pow (ωm m) jj)))
      (zMb Kη S j e) := fun jj _ => by
    have hu := norm_ωpt_le m hR1r jj
    have e := zetaE_indep (N0 := S) (N0' := N0) hN0 ⟨0, bk _ hu⟩
      (emtail_dbound (bS _ hu) (bk _ hu) (by omega) (bσ' _ hu)) (emtail_dbound (bS _ hu) (bk _ hu) (by omega) (bσ' _ hu))
    have hz := R.le_of_eqv_of_le (norm_respects (eqv_symm e)) (zetaE_bd (N0 := S) (bS _ hu) (bk _ hu) (bσ' _ hu) (Nat.le_refl S))
    have hG : R.Le (norm ((ctr σ T0 + ofR (R.ofQ R1) * pow (ωm m) jj + -ofR (R.ofQ 1)) *
        zetaE N0 (ctr σ T0 + ofR (R.ofQ R1) * pow (ωm m) jj) ⟨0, bk _ hu⟩ (emtail_dbound (bS _ hu) (bk _ hu) (by omega) (bσ' _ hu))))
        (R.ofQ (mq ((S + 1) * zEB S 0 j S))) :=
      R.le_trans (norm_mul_le _ _) (R.le_of_le_of_eqv (rmul_le2 (norm_sm1_le (bS _ hu)) hz (R.ofQ_le (ofInt_nonneg _))
        (norm_nonneg _)) (lq_mul_eqv _ _))
    exact eta_up (R.le_trans (le_add_sub (tay _ hu)) (R.add_le_add hG (R.le_refl _)))
  -- the centre
  have hu0 : R.Le (norm (ofR (R.ofQ 0))) (R.ofQ (mq 2) * R.ofQ R1) :=
    R.le_of_eqv_of_le (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.le_refl _)))
      (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hR1r)
  have hm0 : R.Le (R.ofQ m0) (normSq (peval (mon Kη (gpoly (ctr σ T0) N0 D)) (ofR (R.ofQ 0)))) := by
    have hc := zetaE_centre_low (N0 := N0) hσ8 hT1 (bS _ hu0) (bk _ hu0) (by omega) (bσ' _ hu0)
    have h1 := R.le_trans (R.add_le_add hc (R.le_refl _)) (sub_le_norm (R.le_of_eqv_of_le (nsub_comm _ _) (tay _ hu0)))
    exact R.le_trans hm0r (eta_low (R.sub_nonneg hge) h1)
  have hlen := mon_length Kη (gpoly (ctr σ T0) N0 D)
  obtain ⟨iy, hiy, hline⟩ := poly_lineA (S := Sh) (y0 := y0) hlen (mon_lead Kη _) hM hR1 hρn hρR hg hg1 hρ1 hτ hτc
    hRs0 hRsR hcf hq hck hm0p (R.mul_self_nonneg _) hMb hm0 hB hq0 hqm hε hK hθ0 hθ hus hl0 hlam hKc hSc hNc
  refine ⟨iy, hiy, fun x hxim hx hxs hS' hk' hσx => ?_⟩
  have hx2 : R.Le (norm x) (R.ofQ (mq 2) * R.ofQ R1) := R.le_trans hx hθRs
  have hl := hline x hxim hx hxs
  have hρq : R.Eqv (R.pw (R.ofQ ρn * R.ofQ ρn) B) (R.ofQ (qpw (ρn * ρn) B)) :=
    R.eqv_trans (R.pw_respects (ofQ_mulE _ _) B) (pw_ofQc _ _)
  have hη0 : R.Le (R.ofQ 0) (R.ofQ (invSucc Kη) * R.ofQ (invSucc Kη)) := R.mul_self_nonneg _
  have h2e : R.Le (R.ofQ (qpw (ρn * ρn) B) * (R.ofQ (mq 2 * e) * R.ofQ (mq 2 * e)))
      (R.ofQ (qpw (ρn * ρn) B) * normSq (ofR (R.ofQ (invSucc Kη)) * peval (mon Kη (gpoly (ctr σ T0) N0 D)) x)) := by
    refine R.le_trans (R.le_of_eqv (R.mul_comm _ _)) (R.le_trans hdom (R.le_trans (R.mul_le_mul_left' hη0 hl) (R.le_of_eqv ?_)))
    refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects hρq (R.eqv_refl _))) (R.eqv_trans ?_
      (R.mul_respects (R.eqv_refl _) (R.eqv_symm (ns_eta _ _))))
    exact RE.eqv [R.ofQ (invSucc Kη) * R.ofQ (invSucc Kη), normSq (peval (mon Kη (gpoly (ctr σ T0) N0 D)) x)]
      (e1 := .mul (.var 0) (.mul (.const (qpw (ρn * ρn) B)) (.var 1)))
      (e2 := .mul (.const (qpw (ρn * ρn) B)) (.mul (.var 0) (.var 1))) fun v => by qringc
  have hpos : 0 < (mq 2 * e).num := qmul_pos (by show (0 : Int) < 2; decide) he
  have h2 := R.ge_of_sq_ge_q hpos (norm_nonneg _) (R.le_trans (cancel_qmul (qpw_posN (qmul_pos hρn hρn) B) h2e)
    (normSq_le_norm_sq _))
  have hG := R.le_trans (R.add_le_add h2 (R.le_refl _)) (sub_le_norm (tay x hx2))
  refine R.le_trans (R.le_of_eqv_of_le (RE.eqv [] (e1 := .const e) (e2 := .add (.const (mq 2 * e)) (.neg (.const e)))
    fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt]; push_cast; iring) hG) (R.le_trans (norm_mul_le _ _) (R.mul_le_mul_nonneg (norm_sm1_le (bS x hx2)) (norm_nonneg _)))

end Cx

end TDLean.Constructive

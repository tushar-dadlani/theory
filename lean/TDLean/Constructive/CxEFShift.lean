/-
  TDLean.Constructive.CxEFShift -- **EF5d-i: the box formula for a centred model, and the model's derivative**.

  * **Centred models** (`Cx.box_logd_c`): the polynomial models of `(s − 1)ζ` live in `u = s − c`. With
    `G ≈ κ p(x − c)`, `G′ ≈ κ p′(x − c)` on `∂r`, the roots of the box formula are `c + aᵢ` for the roots `aᵢ` of `p`
    (`Σ 1/(x − c − aᵢ) = Σ 1/((x − c) − aᵢ)`, `Cx.wsum_shift`).
  * **The derivative of the model** (`Cx.deriv_err_pt`): if `‖G − κp(· − c)‖ ≤ 1/(A+1)` on the disc of radius
    `3/(m+1)` around a rational reading of `x`, then `‖G′(x) − κp′(x − c)‖ ≤ 8(m+1)/(A+1)`, by Cauchy's estimate
    (`Cx.model_deriv_err` with `r = 1/(4m+4)`, `α = 1/3`, `β = 2(m+1)`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEFEta
import TDLean.Constructive.CxZFPointFree
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem shalg_ef (X C A : Cx) : Eqv (X + -(C + A)) (X + -C + -A) :=
  ⟨RE.eqv [(X).re, (X).im, (C).re, (C).im, (A).re, (A).im]
      (e1 := (.add (.var 0) (.neg (.add (.var 2) (.var 4)))))
      (e2 := (.add (.add (.var 0) (.neg (.var 2))) (.neg (.var 4))))
      fun v => by qr2,
   RE.eqv [(X).re, (X).im, (C).re, (C).im, (A).re, (A).im]
      (e1 := (.add (.var 1) (.neg (.add (.var 3) (.var 5)))))
      (e2 := (.add (.add (.var 1) (.neg (.var 3))) (.neg (.var 5))))
      fun v => by qr2⟩


theorem wsum_shift (c : Cx) (m : Nat) (x : Cx) : ∀ roots : List Cx,
    Eqv (wsumL (roots.map (fun a => c + a)) m x) (wsumL roots m (x + -c))
  | [] => eqv_refl _
  | a :: as => add_respects (kern_respects 0 0 m (shalg_ef x c a)) (wsum_shift c m x as)

section
variable {r0 : Rct} {F F' : Cx → Cx} (H : HoloR r0 F F') {M : Nat} (hM1 : 1 ≤ M) (r : Rct)
  (sub : ∀ z, r.In z → r0.In z) (hM : r.Bd M)

set_option maxHeartbeats 2000000 in
include H hM1 sub in
/-- **The box formula for a centred model** `G ≈ κ p(x − c)`: the residues sit at the readings of `c + aᵢ`. -/
theorem box_logd_c {G G' : Cx → Cx} (HG : HoloR r G G') (c : Cx) {mG n m0 C deg : Nat} {p : List Cx}
    (hlen : p.length = deg + 1) (hlead : Eqv (pcoef p deg) (ofR (R.ofQ 1))) {κ : Cx}
    (hzC : ∀ a ∈ (pfactor deg p hlen hlead).1, R.Le (norm (c + a)) (R.ofQ (mq C)))
    (hfar : OnBd r (fun x => ∀ a ∈ (pfactor deg p hlen hlead).1, R.Le (R.ofQ (invSucc m0)) (norm (x + -(c + a)))))
    {ε ε' q e : Q} {kg : Nat}
    (hmod : OnBd r (fun x => R.Le (norm (G x + -Hp c κ p x)) (R.ofQ ε) ∧
      R.Le (norm (G' x + -Hp' c κ p x)) (R.ofQ ε') ∧ R.Le (R.ofQ (invSucc kg)) (norm (G x)) ∧
      R.Le (norm (wsumL (pfactor deg p hlen hlead).1 (4 * m0 + 3 + 1) (x + -c))) (R.ofQ q)))
    (hmG : Q.Le (invSucc 0) (mq (mG * mG) * (invSucc kg * invSucc kg * invSucc 1)))
    (he0 : Q.Le 0 e) (he : 0 < (invSucc kg * e).num)
    (hcond : Q.Le (mq 4 * ((ε' + q * ε) * (ε' + q * ε))) ((invSucc kg * e) * (invSucc kg * e)))
    (hn : 8 * m0 + 7 ≤ n) {ω : Nat → Nat} (hH : UCS r.In (fun z => F z * wF G G' mG z) ω) :
    R.Le (norm (rint (fun z => F z * wF G G' mG z) r hH hM +
        -(c2pi * fSum F ((((pfactor deg p hlen hlead).1.map (fun a => c + a)).map (rqa n)).filter
          (inB r (4 * m0 + 3))))))
      (R.ofQ 4 * ((R.ofQ (mq H.B) * (R.ofQ e + R.ofQ (mq ((pfactor deg p hlen hlead).1.map (fun a => c + a)).length *
        (mq (kL (4 * m0 + 3 + 1) (M + (C + 1))) * (invSucc n + invSucc n))))) *
          (R.ofQ (Q.abs (r.x2 - r.x1)) + R.ofQ (Q.abs (r.y2 - r.y1))))) := by
  have hzC' : ∀ z ∈ (pfactor deg p hlen hlead).1.map (fun a => c + a), R.Le (norm z) (R.ofQ (mq C)) := fun z hz => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
    exact hzC a ha
  have hsep : ∀ z ∈ (pfactor deg p hlen hlead).1.map (fun a => c + a),
      InM r (4 * m0 + 3) (rqa n z) ∨ OutM r (4 * m0 + 3) (rqa n z) := fun z hz => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hz
    exact sep_class (fun t => ⟨(hfar t).1 a ha, (hfar t).2.1 a ha, (hfar t).2.2.1 a ha, (hfar t).2.2.2 a ha⟩)
      (sep_q m0 n hn)
  have hLb : ∀ z, r.In z → R.Le (norm (wF G G' mG z)) (R.ofQ (mq (HG.B' * (2 * HG.B * (mG * mG))))) :=
    fun z hz => bd_mul (HG.bF' z hz) (kern_bd_box (pbox_of_norm (HG.bF z hz)))
  have pt : ∀ x, (R.Le (norm (G x + -Hp c κ p x)) (R.ofQ ε) ∧
      R.Le (norm (G' x + -Hp' c κ p x)) (R.ofQ ε') ∧ R.Le (R.ofQ (invSucc kg)) (norm (G x)) ∧
      R.Le (norm (wsumL (pfactor deg p hlen hlead).1 (4 * m0 + 3 + 1) (x + -c))) (R.ofQ q)) →
      (∀ a ∈ (pfactor deg p hlen hlead).1, R.Le (R.ofQ (invSucc m0)) (norm (x + -(c + a)))) →
      R.Le (norm (wF G G' mG x + -wsumL ((pfactor deg p hlen hlead).1.map (fun a => c + a)) (4 * m0 + 3 + 1) x))
        (R.ofQ e) := by
    intro x hx hf
    have a : Apart0 (G x) := ⟨kg, hx.2.2.1⟩
    have hk : Eqv (kern 0 0 mG (G x)) (inv (G x) a) :=
      eqv_trans (kern_eq_inv (dsq_of_far (invSucc_nonneg kg) hx.2.2.1 hmG) ⟨kg, R.le_trans hx.2.2.1
        (R.le_of_eqv (norm_respects (eqv_symm (wsub0 _))))⟩) (inv_resp (wsub0 _) _ a)
    have hd : ∀ a ∈ (pfactor deg p hlen hlead).1,
        R.Le (R.ofQ (invSucc 0)) (R.ofQ (mq ((4 * m0 + 3 + 1) * (4 * m0 + 3 + 1))) * dsq 0 0 (x + -c + -a)) :=
      fun a ha => dsq_of_far (invSucc_nonneg m0) (R.le_of_le_of_eqv (hf a ha) (norm_respects (shalg_ef x c a)))
        (hm_q m0)
    have hQP : Eqv (wsumL (pfactor deg p hlen hlead).1 (4 * m0 + 3 + 1) (x + -c) * (κ * peval p (x + -c)))
        (κ * peval (pder p) (x + -c)) :=
      eqv_trans (wkp_alg _ _ _) (mul_respects (eqv_refl κ) (eqv_trans (mul_respects
        ((pfactor deg p hlen hlead).2.2 (x + -c)) (eqv_refl _)) (eqv_symm (pfactor_logder _ (x + -c) deg p hlen hlead hd))))
    have hg : 0 < (invSucc kg).num := by show (0 : Int) < 1; decide
    exact R.le_of_eqv_of_le (norm_respects (add_respects (mul_respects (eqv_refl _) hk)
        (neg_respects (wsum_shift c _ x _))))
      (logd_norm a hx.1 hx.2.1 hQP hx.2.2.2 hx.2.2.1 hg he hcond)
  exact box_formula H hM1 r sub hM (E := 4 * m0 + 3) (n := n) (C := C) _ hzC' hsep (HG.ucs mG).2 hLb
    (R.ofQ_le he0) (OnBd.map2 hmod hfar pt) hH

end

/-! ### The derivative of the model at a point -/

theorem mderr_q1 (m : Nat) : Q.Le ((1 + invSucc 2) * (mq (m + 1) * invSucc (4 * m + 3)) + -invSucc 2) 0 := by
  unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den,
    show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl]
  have h0 : (0 : Int) ≤ (m : Int) * m := Int.mul_nonneg (by omega) (by omega)
  push_cast; revert h0; iring_nf; intro h0; omega

theorem mderr_q2 (m : Nat) :
    Q.Le ((1 + invSucc 2) * mq (m + 1) + (mq (2 * (m + 1)) * (mq (m + 1) * invSucc (4 * m + 3)) + -mq (2 * (m + 1)))) 0 := by
  unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den,
    show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl]
  have h0 : (0 : Int) ≤ (m : Int) * m := Int.mul_nonneg (by omega) (by omega)
  have h1 : (0 : Int) ≤ (m : Int) * m * m := Int.mul_nonneg h0 (by omega)
  push_cast; revert h0 h1; iring_nf; intro h0 h1; omega

theorem mderr_q3 (m : Nat) : Q.Le (invSucc (32 * m + 31) + invSucc (32 * m + 31) + invSucc (16 * m + 15))
    (invSucc (4 * m + 3)) :=
  Q.le_trans (d8_q m) (invSucc_anti (by omega))

theorem mderr_qK (A : Nat) : Q.Le (mq (A + 1) * invSucc A) (mq 1) := by
  unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; omega

/-- **The model's derivative at a point**: `‖G′(x) − κp′(x − c)‖ ≤ 8(m+1)/(A+1)` from `‖G − κp(· − c)‖ ≤ 1/(A+1)`
  on the disc of radius `3/(m+1)` around the reading of `x`. -/
theorem deriv_err_pt {G G' : Cx → Cx} {m : Nat} {x : Cx} {ωG : Nat → Nat} {BG BG' : Nat}
    (hG : HasDerivOnD (DB (ctr (rqa (32 * m + 31) x).1 (rqa (32 * m + 31) x).2) m) (fun z _ => G z) (fun z _ => G' z) ωG)
    (hGe : ∀ {a b : Cx}, Eqv a b → Eqv (G a) (G b)) (hG'e : ∀ {a b : Cx}, Eqv a b → Eqv (G' a) (G' b))
    (hBG : ∀ z, DB (ctr (rqa (32 * m + 31) x).1 (rqa (32 * m + 31) x).2) m z → R.Le (norm (G z)) (R.ofQ (mq BG)))
    (hBG' : ∀ z, DB (ctr (rqa (32 * m + 31) x).1 (rqa (32 * m + 31) x).2) m z → R.Le (norm (G' z)) (R.ofQ (mq BG')))
    (c : Cx) {Rc : Nat}
    (hR : ∀ z, DB (ctr (rqa (32 * m + 31) x).1 (rqa (32 * m + 31) x).2) m z → R.Le (norm (z + -c)) (R.ofQ (mq Rc)))
    {κ : Cx} {Cκ : Nat} (hκ : R.Le (norm κ) (R.ofQ (mq Cκ))) (p : List Cx) {A : Nat}
    (herr : ∀ w, DS (ctr (rqa (32 * m + 31) x).1 (rqa (32 * m + 31) x).2) m w →
      R.Le (norm (G w + -Hp c κ p w)) (R.ofQ (invSucc A))) :
    R.Le (norm (G' x + -Hp' c κ p x)) (R.ofQ (mq (2 * (1 * 2)) * mq (2 * (m + 1)) * invSucc A)) := by
  have hHd := (Hp_der c hR hκ p).2
  have hBH : ∀ z, DB (ctr (rqa (32 * m + 31) x).1 (rqa (32 * m + 31) x).2) m z →
      R.Le (norm (Hp c κ p z)) (R.ofQ (mq (Cκ * pcBd p Rc))) :=
    fun z hz => bd_mul hκ (polyc_bd c hR p z hz)
  have hBH' : ∀ z, DB (ctr (rqa (32 * m + 31) x).1 (rqa (32 * m + 31) x).2) m z →
      R.Le (norm (Hp' c κ p z)) (R.ofQ (mq (Cκ * pcBd (pder p) Rc))) :=
    fun z hz => bd_mul hκ (polyc_bd c hR (pder p) z hz)
  have hs := norm_qa (32 * m + 31) x
  have md := model_deriv_err hG hHd hGe hG'e
    (fun h => mul_respects (eqv_refl _) (peval_respects_arg _ (add_respects h (eqv_refl _))))
    (fun h => mul_respects (eqv_refl _) (peval_respects_arg _ (add_respects h (eqv_refl _))))
    hBG hBG' hBH hBH' herr (mderr_qK A) (r := invSucc (4 * m + 3)) (α := invSucc 2) (β := mq (2 * (m + 1)))
    (Q.le_refl _) (invSucc_nonneg _) (invSucc_nonneg _) (ofInt_nonneg _) (mderr_q1 m) (mderr_q2 m)
    hs (j := 16 * m + 15) (mderr_q3 m)
  have t := R.mul_le_mul_ofQ (invSucc_nonneg A) md
  refine R.le_trans (R.le_of_eqv (RE.eqv [norm (G' x + -Hp' c κ p x)] (e1 := .var 0)
    (e2 := .mul (.const (invSucc A)) (.mul (.const (mq (A + 1))) (.var 0))) fun v => by qrpr)) (R.le_trans t
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (invSucc A)) (.mul (.const (mq (2 * (1 * 2)))) (.const (mq (2 * (m + 1))))))
        (e2 := .const (mq (2 * (1 * 2)) * mq (2 * (m + 1)) * invSucc A)) fun v => by qrpr)))

end Cx

end TDLean.Constructive

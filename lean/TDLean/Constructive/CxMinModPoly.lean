/-
  TDLean.Constructive.CxMinModPoly -- **the minimum modulus of a polynomial with no roots inside a rectangle** (W603,
  Turing's bound TB1c, unconditional half, part 1).

  * A root `w` of a monic model that is far from `∂r` and not inside `r` (the output of `Cx.poly_wind_lb`) has
    **`|z − w|² ≥ 1/(k+1)` for every `z ∈ r`** (`Cx.out_low`): the rational approximant that `Cx.wpt` uses to decide
    inside/outside lies outside `r` with a strictly positive rational gap (`Cx.pos_gap`, `Cx.rgap_lo`, `Cx.rgap_hi`), the
    inside case contradicts `¬ r.In w` and the edge case contradicts `BdFar` (`Cx.wpt_edge`). Uniformly over a list of
    roots: `Cx.out_low_list`.
  * `|Π(z − aᵢ)|² ≥ 1/(k_n+1)` from `|z − aᵢ|² ≥ 1/(k+1)` (`Cx.prodLin_low`, `k_n = Cx.kpw k n`), hence a lower bound for
    `κ p` on all of `r` (`Cx.pscale_low`).
  * **The minimum modulus** (`Cx.poly_minmod`): if `|P| ≥ 1/(k+1)` on `r` and `|P| ≥ 1/(c'+1)` on `∂r`, then at every
    rational point with margin `1/(E₀+1)` from the sides, **`|P| ≥ 1/(A+1)`, `A = 2(c'+1) · 2(E₀+1) · 4M`** -- independent
    of `k`: `1/P` is holomorphic on `r` (`Cx.invD`, made total by `kern`), and the Cauchy estimate `Cx.cauchy_est_holo`
    bounds it inside by its boundary values.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxCauchyEst
import TDLean.Constructive.CxPolyLow
import TDLean.Constructive.CxRootSep
import TDLean.Constructive.CxWindVal
import TDLean.Constructive.CxRouchePoly
import TDLean.Constructive.CxPsiHolo

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## A positive rational gap -/

/-- `c < a` gives `1/(den+1) ≤ a − c`. -/
theorem pos_gap {c a : Q} (h : Q.Lt c a) : Q.Le (invSucc (a + -c).den) (a + -c) := by
  unfold Q.Lt at h
  unfold Q.Le
  simp only [add_num, add_den, neg_num, neg_den, invSucc, Int.natCast_mul] at h ⊢
  have hD : 1 ≤ a.num * (c.den : Int) + -c.num * (a.den : Int) := by
    have : -c.num * (a.den : Int) = -(c.num * a.den) := by rw [Int.neg_mul]
    omega
  generalize a.num * (c.den : Int) + -c.num * (a.den : Int) = D at hD ⊢
  have hX : (0 : Int) ≤ (a.den : Int) * c.den := Int.mul_nonneg (by omega) (by omega)
  push_cast
  generalize (a.den : Int) * c.den = X at hX ⊢
  have := Int.mul_le_mul_of_nonneg_right hD (show (0 : Int) ≤ X + 1 by omega)
  omega

/-- `y ≤ q + ε`, `ε ≤ ρ`, `a ≤ x` give `a − (q + ρ) ≤ x − y`. -/
theorem rgap_lo {x y : R} {a q ρ ε : Q} (hε : Q.Le ε ρ) (hy : R.Le y (R.ofQ q + R.ofQ ε)) (hx : R.Le (R.ofQ a) x) :
    R.Le (R.ofQ (a + -(q + ρ))) (x + -y) :=
  R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (a + -(q + ρ))) (e2 := .add (.const a) (.neg (.add (.const q) (.const ρ))))
      fun _ => Q.eqv_refl _)
    (R.add_le_add hx (R.neg_le_neg (R.le_trans hy (R.add_le_add (R.le_refl _) (R.ofQ_le hε)))))

/-- `q − ε ≤ y`, `ε ≤ ρ`, `x ≤ b` give `(q − ρ) − b ≤ y − x`. -/
theorem rgap_hi {x y : R} {b q ρ ε : Q} (hε : Q.Le ε ρ) (hy : R.Le (R.ofQ q + -R.ofQ ε) y) (hx : R.Le x (R.ofQ b)) :
    R.Le (R.ofQ ((q + -ρ) + -b)) (y + -x) :=
  R.le_of_eqv_of_le (RE.eqv [] (e1 := .const ((q + -ρ) + -b)) (e2 := .add (.add (.const q) (.neg (.const ρ))) (.neg (.const b)))
      fun _ => Q.eqv_refl _)
    (R.add_le_add (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.ofQ_le hε))) hy) (R.neg_le_neg hx))

/-! ## From a coordinate gap to `|z − w|²` -/

theorem nsq_of_re {u : Cx} {e : Q} (he : Q.Le 0 e) (h : R.Le (R.ofQ e) (R.abs u.re)) :
    R.Le (R.ofQ (e * e)) (normSq u) :=
  R.le_trans (sq_ge he h) (R.le_of_eqv_of_le (RE.eqv [u.re * u.re] (e1 := .var 0) (e2 := .add (.var 0) (.const 0))
    fun v => by qr2) (R.add_le_add (R.le_refl _) (R.mul_self_nonneg _)))

theorem nsq_of_im {u : Cx} {e : Q} (he : Q.Le 0 e) (h : R.Le (R.ofQ e) (R.abs u.im)) :
    R.Le (R.ofQ (e * e)) (normSq u) :=
  R.le_trans (sq_ge he h) (R.le_of_eqv_of_le (RE.eqv [u.im * u.im] (e1 := .var 0) (e2 := .add (.const 0) (.var 0))
    fun v => by qr2) (R.add_le_add (R.mul_self_nonneg _) (R.le_refl _)))

theorem abs_of_ge {x : R} {e : Q} (h : R.Le (R.ofQ e) x) : R.Le (R.ofQ e) (R.abs x) := R.le_trans h (R.le_abs_self' _)

theorem abs_of_ge_neg {x y : R} {e : Q} (h : R.Le (R.ofQ e) (y + -x)) : R.Le (R.ofQ e) (R.abs (x + -y)) :=
  R.le_trans h (R.le_trans (R.le_of_eqv (RE.eqv [x, y] (e1 := .add (.var 1) (.neg (.var 0)))
    (e2 := .neg (.add (.var 0) (.neg (.var 1)))) fun v => by qr2))
    (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _))))

/-- Index form: `1/(n+1) ≤ d` and `d ≤ |u.re|` give `|u|² ≥ 1/(n² + 2n + 1)`. -/
theorem nsq_idx_re {u : Cx} {n : Nat} {d : Q} (hn : Q.Le (invSucc n) d) (h : R.Le (R.ofQ d) (R.abs u.re)) :
    R.Le (R.ofQ (invSucc (n * n + n + n))) (normSq u) :=
  R.le_of_eqv_of_le (R.ofQ_eqv (Q.eqv_symm (Q.eqv_symm (invSucc_mul n n))))
    (nsq_of_re (invSucc_nonneg n) (R.le_trans (R.ofQ_le hn) h))

theorem nsq_idx_im {u : Cx} {n : Nat} {d : Q} (hn : Q.Le (invSucc n) d) (h : R.Le (R.ofQ d) (R.abs u.im)) :
    R.Le (R.ofQ (invSucc (n * n + n + n))) (normSq u) :=
  R.le_of_eqv_of_le (R.ofQ_eqv (Q.eqv_symm (Q.eqv_symm (invSucc_mul n n))))
    (nsq_of_im (invSucc_nonneg n) (R.le_trans (R.ofQ_le hn) h))

/-! ## Roots outside the rectangle are at positive distance -/

/-- **A root far from `∂r` and not inside `r` is at positive distance from `r`.** -/
theorem out_low {r : Rct} {E : Nat} {w : Cx} (hfar : BdFar r E w) (hout : ¬ r.In w) :
    ∃ k, ∀ z, r.In z → R.Le (R.ofQ (invSucc k)) (normSq (z + -w)) := by
  match (inferInstance : Decidable (WIn r (w.re.seq (wNN E 0 0)) (w.im.seq (wNN E 0 0)) (invSucc (wE E)))) with
  | isTrue hI =>
    exact absurd ⟨in_of hI.1.1 hI.1.2 (w_ερ E 0 0) (R.lower_seq _ _) (R.upper_seq _ _),
      in_of hI.2.1 hI.2.2 (w_ερ E 0 0) (R.lower_seq _ _) (R.upper_seq _ _)⟩ hout
  | isFalse hI =>
    match (inferInstance : Decidable (WOut r (w.re.seq (wNN E 0 0)) (w.im.seq (wNN E 0 0)) (invSucc (wE E)))) with
    | isTrue hO =>
      rcases hO with h | h | h | h
      · exact ⟨_, fun z hz => nsq_idx_re (pos_gap h)
          (abs_of_ge (rgap_lo (w_ερ E 0 0) (R.upper_seq w.re _) hz.1.1))⟩
      · exact ⟨_, fun z hz => nsq_idx_re (pos_gap h)
          (abs_of_ge_neg (rgap_hi (w_ερ E 0 0) (R.lower_seq w.re _) hz.1.2))⟩
      · exact ⟨_, fun z hz => nsq_idx_im (pos_gap h)
          (abs_of_ge (rgap_lo (w_ερ E 0 0) (R.upper_seq w.im _) hz.2.1))⟩
      · exact ⟨_, fun z hz => nsq_idx_im (pos_gap h)
          (abs_of_ge_neg (rgap_hi (w_ερ E 0 0) (R.lower_seq w.im _) hz.2.2))⟩
    | isFalse hO => exact (wpt_edge (B := 0) (M := 0) hfar hI hO).elim

/-- One index for a list of roots. -/
theorem out_low_list {r : Rct} : ∀ (L : List Cx),
    (∀ a, a ∈ L → ∃ k, ∀ z, r.In z → R.Le (R.ofQ (invSucc k)) (normSq (z + -a))) →
    ∃ K, ∀ a, a ∈ L → ∀ z, r.In z → R.Le (R.ofQ (invSucc K)) (normSq (z + -a))
  | [], _ => ⟨0, fun a ha => absurd ha List.not_mem_nil⟩
  | a :: L, h => by
    obtain ⟨k, hk⟩ := h a List.mem_cons_self
    obtain ⟨K, hK⟩ := out_low_list L (fun b hb => h b (List.mem_cons_of_mem _ hb))
    refine ⟨k + K, fun b hb z hz => ?_⟩
    rcases List.mem_cons.mp hb with e | e
    · subst e; exact R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_right k K))) (hk z hz)
    · exact R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_left K k))) (hK b e z hz)

/-! ## Products of linear factors -/

/-- The index of `(1/(k+1))ⁿ`. -/
def kpw (k : Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => kpw k n * k + kpw k n + k

/-- **`|Π(z − aᵢ)|² ≥ 1/(kₙ+1)`.** -/
theorem prodLin_low {k : Nat} {z : Cx} : ∀ L : List Cx,
    (∀ a, a ∈ L → R.Le (R.ofQ (invSucc k)) (normSq (z + -a))) →
    R.Le (R.ofQ (invSucc (kpw k L.length))) (normSq (prodLin L z))
  | [], _ => R.le_of_le_of_eqv (R.le_refl _) (R.eqv_symm (R.eqv_trans (jc_nsofR _) (RE.eqv []
      (e1 := .mul (.const 1) (.const 1)) (e2 := .const (invSucc 0)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; decide)))
  | a :: L, h => by
    have ih := prodLin_low L (fun b hb => h b (List.mem_cons_of_mem _ hb))
    have hm := rmul_le2 ih (h a List.mem_cons_self) (normSq_nn _) (R.ofQ_le (invSucc_nonneg k))
    show R.Le (R.ofQ (invSucc (kpw k L.length * k + kpw k L.length + k))) (normSq ((z + -a) * prodLin L z))
    refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.ofQ_eqv (invSucc_mul _ _)) (ofQ_mul2 _ _))) ?_
    exact R.le_of_le_of_eqv hm (R.eqv_trans (R.mul_comm _ _) (R.eqv_symm (normSq_mul _ _)))

/-- `|z|² ≥ 1/(k+1)` gives `|z| ≥ 1/(k+1)` (the ℓ¹ norm). -/
theorem norm_low_of_nsq {a : Cx} {k : Nat} (hk : R.Le (R.ofQ (invSucc k)) (normSq a)) :
    R.Le (R.ofQ (invSucc k)) (norm a) :=
  (apart_of_normSq hk).bound

/-- **A lower bound for `κ p` on `r`** from lower bounds for `|κ|²` and for the distances to the roots. -/
theorem pscale_low {r : Rct} {κ : Cx} {kk : Nat} (hκ : R.Le (R.ofQ (invSucc kk)) (normSq κ)) {p zs : List Cx}
    (hfac : ∀ x, Eqv (peval p x) (prodLin zs x)) {K : Nat}
    (hroots : ∀ a, a ∈ zs → ∀ z, r.In z → R.Le (R.ofQ (invSucc K)) (normSq (z + -a))) :
    ∃ k, ∀ z, r.In z → R.Le (R.ofQ (invSucc k)) (norm (peval (pscale κ p) z)) := by
  refine ⟨kk * kpw K zs.length + kk + kpw K zs.length, fun z hz => norm_low_of_nsq ?_⟩
  have hp := prodLin_low (z := z) zs (fun a ha => hroots a ha z hz)
  have hm := rmul_le2 hκ hp (normSq_nn _) (R.ofQ_le (invSucc_nonneg _))
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.ofQ_eqv (invSucc_mul _ _)) (ofQ_mul2 _ _))) ?_
  refine R.le_of_le_of_eqv hm ?_
  exact R.eqv_symm (R.eqv_trans (normSq_respects (eqv_trans (peval_pscale κ p z) (mul_respects (eqv_refl _) (hfac z))))
    (normSq_mul _ _))

/-! ## The minimum modulus -/

/-- `1 ≤ n · A` gives `n ≥ 1/(A+1)`. -/
theorem R.inv_low_of {n : R} {A : Nat} (h : R.Le (R.ofQ 1) (n * R.ofQ (mq A))) : R.Le (R.ofQ (invSucc A)) n :=
  R.le_of_le_imp fun hn => by
    have h2 := R.le_trans h (R.le_trans (R.mul_le_mul_nonneg hn (R.ofQ_le (ofInt_nonneg A)))
      (R.le_of_eqv (R.eqv_symm (ofQ_mul2 _ _))))
    have hq := R.ofQ_le_reflect h2
    exfalso
    unfold Q.Le at hq
    simp only [mul_num, mul_den, invSucc, mq, ofInt, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl] at hq
    push_cast at hq
    omega

/-- The constant of the minimum modulus. -/
abbrev mmA (c' E0 M : Nat) : Nat := 2 * (c' + 1) * (2 * (E0 + 1)) * (4 * M)

/-- The width plus the height is at most `4M`. -/
theorem sz_le4 {r : Rct} {M : Nat} (hM : r.Bd M) : Q.Le (Q.abs (r.x2 - r.x1) + Q.abs (r.y2 - r.y1)) (mq (4 * M)) := by
  refine Q.le_trans (Q.add_le_add (Q.le_trans (TDLean.Constructive.abs_sub_le_add _ _) (Q.add_le_add hM.x2 hM.x1))
    (Q.le_trans (TDLean.Constructive.abs_sub_le_add _ _) (Q.add_le_add hM.y2 hM.y1))) ?_
  unfold Q.Le; simp only [add_num, add_den, mq, ofInt]; push_cast; omega

/-- **The minimum modulus of a polynomial bounded below on the rectangle.** -/
theorem poly_minmod {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {P : List Cx} {k c' : Nat} (hck : c' ≤ k)
    (hlo : ∀ z, r.In z → R.Le (R.ofQ (invSucc k)) (norm (peval P z))) (hbd : BdLowF r (peval P) c')
    {px py : Q} {E0 : Nat} (hpx : Q.Le (Q.abs px) (mq M)) (hpy : Q.Le (Q.abs py) (mq M))
    (hx1 : Q.Lt r.x1 (px + -invSucc E0)) (hx2 : Q.Lt (px + invSucc E0) r.x2)
    (hy1 : Q.Lt r.y1 (py + -invSucc E0)) (hy2 : Q.Lt (py + invSucc E0) r.y2) :
    R.Le (R.ofQ (invSucc (mmA c' E0 M))) (norm (peval P (ctr px py))) := by
  have hPH := polyHolo P hM
  have hI := invD (D := r.In) (K := k) hPH.der (fun z hz => hPH.bF' z hz) hlo
  have hD := hasDerivOnD_congr hI (fun z hz => eqv_symm (kern0_inv (E' := 2 * (2 * k + 1) + 1) (Nat.le_refl _) (hlo z hz)))
  have hHo : HoloOn r.In (fun z _ => kern 0 0 (2 * (2 * k + 1) + 1 + 1) (peval P z)) :=
    ⟨_, _, 2 * (k + 1), hPH.B' * (2 * (k + 1) * (2 * (k + 1))), hD,
      fun z hz => R.le_of_eqv_of_le (norm_respects (kern0_inv (E' := 2 * (2 * k + 1) + 1) (Nat.le_refl _) (hlo z hz)))
        (norm_inv_le _ _),
      fun z hz => bd_neg (bd_mul (hPH.bF' z hz) (bd_mul (norm_inv_le _ ⟨k, hlo z hz⟩) (norm_inv_le _ ⟨k, hlo z hz⟩)))⟩
  have hFe : ∀ {a b : Cx}, Eqv a b → Eqv (kern 0 0 (2 * (2 * k + 1) + 1 + 1) (peval P a))
      (kern 0 0 (2 * (2 * k + 1) + 1 + 1) (peval P b)) := fun e => kern_respects 0 0 _ (peval_respects_arg P e)
  have hE : 2 * (2 * c' + 1) + 1 ≤ 2 * (2 * k + 1) + 1 := by omega
  have side : ∀ u, R.Le (R.ofQ (invSucc c')) (norm (peval P u)) →
      R.Le (norm (kern 0 0 (2 * (2 * k + 1) + 1 + 1) (peval P u))) (R.ofQ (mq (2 * (c' + 1)))) := fun u hu =>
    R.le_of_eqv_of_le (norm_respects (kern0_inv hE hu)) (norm_inv_le _ _)
  have hC : R.Le (R.ofQ 0) (R.ofQ (mq (2 * (c' + 1)))) := R.ofQ_le (ofInt_nonneg _)
  have hce := cauchy_est_holo hFe hM hM1 hHo hpx hpy hx1 hx2 hy1 hy2 hC
    (fun t => ⟨side _ (hbd t).1, side _ (hbd t).2.1, side _ (hbd t).2.2.1, side _ (hbd t).2.2.2⟩)
  -- `‖1/P(q)‖ ≤ A`
  have hsz : R.Le (R.ofQ (Q.abs (r.x2 - r.x1)) + R.ofQ (Q.abs (r.y2 - r.y1))) (R.ofQ (mq (4 * M))) :=
    R.le_trans (R.le_of_eqv R.ofQ_add) (R.ofQ_le (sz_le4 hM))
  have hK : R.Le (norm (kern 0 0 (2 * (2 * k + 1) + 1 + 1) (peval P (ctr px py)))) (R.ofQ (mq (mmA c' E0 M))) :=
    R.le_trans hce (R.le_trans (R.mul_le_mul_left' (R.mul_nonneg hC (R.ofQ_le (ofInt_nonneg _))) hsz)
      (R.le_of_eqv (R.eqv_trans (R.mul_respects (mq_mul _ _) (R.eqv_refl _)) (mq_mul _ _))))
  -- the centre lies in `r`
  have hq : r.In (ctr px py) :=
    ⟨⟨R.ofQ_le (Q.le_trans (Q.le_of_lt hx1) (Q.sub_le_nn (invSucc_nonneg _))),
      R.ofQ_le (Q.le_trans (Q.le_add_of_nonneg_right (invSucc_nonneg _)) (Q.le_of_lt hx2))⟩,
     ⟨R.ofQ_le (Q.le_trans (Q.le_of_lt hy1) (Q.sub_le_nn (invSucc_nonneg _))),
      R.ofQ_le (Q.le_trans (Q.le_add_of_nonneg_right (invSucc_nonneg _)) (Q.le_of_lt hy2))⟩⟩
  have hone : Eqv (peval P (ctr px py) * kern 0 0 (2 * (2 * k + 1) + 1 + 1) (peval P (ctr px py))) (ofR (R.ofQ 1)) :=
    eqv_trans (mul_respects (eqv_refl _) (kern0_inv (E' := 2 * (2 * k + 1) + 1) (Nat.le_refl _) (hlo _ hq))) (mul_inv _ _)
  refine R.inv_low_of ?_
  refine R.le_trans (R.le_of_eqv (R.eqv_symm (R.eqv_trans (norm_respects hone) norm_ofR_one))) ?_
  exact R.le_trans (norm_mul_le _ _) (R.mul_le_mul_left' (norm_nonneg _) hK)

end Cx

end TDLean.Constructive

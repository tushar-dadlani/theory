/-
  TDLean.Constructive.CxRouchePoly -- **Rouché's theorem counting roots**: for monic polynomials `f`,
  `g` with `|f − g| + 1/(c+1) ≤ |g|` on the boundary of a rectangle, `f` and `g` have the same number of
  roots inside (`Cx.rouche_count`).

  * `pder p` is the derivative of `p`: `|p(z+h) − p(z) − p'(z)h| ≤ D_p |h|²` on a ball (`Cx.peval_D`),
    by the Horner recursion `D(a + xP) = h(P(z+h) − P(z)) + z D(P)`;
  * polynomials as `HoloR` on a rectangle (`Cx.polyHolo`);
  * **`∮_{∂r} p'/p = 2πi · #{roots inside}`** (`Cx.poly_count`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRouche

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem pdD (a z h P1 P0 Q0 : Cx) : Eqv ((a + (z + h) * P1) + -(a + z * P0) + -((P0 + z * Q0) * h)) (h * (P1 + -P0) + z * ((P1 + -P0) + -(Q0 * h))) :=
  ⟨RE.eqv [a.re, a.im, z.re, z.im, h.re, h.im, P1.re, P1.im, P0.re, P0.im, Q0.re, Q0.im]
    (e1 := (.add (.add (.add (.var 0) (.add (.mul (.add (.var 2) (.var 4)) (.var 6)) (.neg (.mul (.add (.var 3) (.var 5)) (.var 7))))) (.neg (.add (.var 0) (.add (.mul (.var 2) (.var 8)) (.neg (.mul (.var 3) (.var 9))))))) (.neg (.add (.mul (.add (.var 8) (.add (.mul (.var 2) (.var 10)) (.neg (.mul (.var 3) (.var 11))))) (.var 4)) (.neg (.mul (.add (.var 9) (.add (.mul (.var 2) (.var 11)) (.mul (.var 3) (.var 10)))) (.var 5)))))))
    (e2 := (.add (.add (.mul (.var 4) (.add (.var 6) (.neg (.var 8)))) (.neg (.mul (.var 5) (.add (.var 7) (.neg (.var 9)))))) (.add (.mul (.var 2) (.add (.add (.var 6) (.neg (.var 8))) (.neg (.add (.mul (.var 10) (.var 4)) (.neg (.mul (.var 11) (.var 5))))))) (.neg (.mul (.var 3) (.add (.add (.var 7) (.neg (.var 9))) (.neg (.add (.mul (.var 10) (.var 5)) (.mul (.var 11) (.var 4)))))))))) fun v => by qringc,
  RE.eqv [a.re, a.im, z.re, z.im, h.re, h.im, P1.re, P1.im, P0.re, P0.im, Q0.re, Q0.im]
    (e1 := (.add (.add (.add (.var 1) (.add (.mul (.add (.var 2) (.var 4)) (.var 7)) (.mul (.add (.var 3) (.var 5)) (.var 6)))) (.neg (.add (.var 1) (.add (.mul (.var 2) (.var 9)) (.mul (.var 3) (.var 8)))))) (.neg (.add (.mul (.add (.var 8) (.add (.mul (.var 2) (.var 10)) (.neg (.mul (.var 3) (.var 11))))) (.var 5)) (.mul (.add (.var 9) (.add (.mul (.var 2) (.var 11)) (.mul (.var 3) (.var 10)))) (.var 4))))))
    (e2 := (.add (.add (.mul (.var 4) (.add (.var 7) (.neg (.var 9)))) (.mul (.var 5) (.add (.var 6) (.neg (.var 8))))) (.add (.mul (.var 2) (.add (.add (.var 7) (.neg (.var 9))) (.neg (.add (.mul (.var 10) (.var 5)) (.mul (.var 11) (.var 4)))))) (.mul (.var 3) (.add (.add (.var 6) (.neg (.var 8))) (.neg (.add (.mul (.var 10) (.var 4)) (.neg (.mul (.var 11) (.var 5)))))))))) fun v => by qringc⟩

theorem pdD0 (h : Cx) : Eqv (ofR (R.ofQ 0) + -ofR (R.ofQ 0) + -(ofR (R.ofQ 0) * h)) (ofR (R.ofQ 0)) :=
  ⟨RE.eqv [h.re, h.im]
    (e1 := (.add (.add (.const 0) (.neg (.const 0))) (.neg (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 0) (.var 1)))))))
    (e2 := (.const 0)) fun v => by qringc,
  RE.eqv [h.re, h.im]
    (e1 := (.add (.add (.const 0) (.neg (.const 0))) (.neg (.add (.mul (.const 0) (.var 1)) (.mul (.const 0) (.var 0))))))
    (e2 := (.const 0)) fun v => by qringc⟩

theorem zh_sub (z h : Cx) : Eqv ((z + h) + -z) h :=
  ⟨RE.eqv [z.re, z.im, h.re, h.im]
    (e1 := (.add (.add (.var 0) (.var 2)) (.neg (.var 0))))
    (e2 := (.var 2)) fun v => by qringc,
  RE.eqv [z.re, z.im, h.re, h.im]
    (e1 := (.add (.add (.var 1) (.var 3)) (.neg (.var 1))))
    (e2 := (.var 3)) fun v => by qringc⟩

/-! ## The derivative of a polynomial -/

/-- The constant `D_p` of the derivative remainder on the ball of radius `ρ`. -/
def Dc : List Cx → R → R
  | [], _ => R.ofQ 0
  | _ :: P, ρ => Lp P ρ + ρ * Dc P ρ

theorem Dc_nonneg {ρ : R} (hρ : R.Le (R.ofQ 0) ρ) : ∀ p, R.Le (R.ofQ 0) (Dc p ρ)
  | [] => R.le_refl _
  | _ :: P => R.add_nn (Lp_nonneg hρ P) (R.mul_nonneg hρ (Dc_nonneg hρ P))

/-- **`p' = pder p`**: `|p(z+h) − p(z) − p'(z)h| ≤ D_p |h|²` for `z, z + h` in the ball. -/
theorem peval_D {ρ : R} (hρ : R.Le (R.ofQ 0) ρ) : ∀ (p : List Cx) (z h : Cx), R.Le (norm z) ρ → R.Le (norm (z + h)) ρ →
    R.Le (norm (peval p (z + h) + -peval p z + -(peval (pder p) z * h))) (Dc p ρ * (norm h * norm h))
  | [], _, h, _, _ => R.le_trans (R.le_of_eqv (norm_zero_eqv (pdD0 h)))
      (R.le_of_eqv (RE.eqv [norm h] (e1 := .const 0) (e2 := .mul (.const 0) (.mul (.var 0) (.var 0))) fun v => by qringc))
  | a :: P, z, h, hz, hzh => by
    have ih := peval_D hρ P z h hz hzh
    have hl := peval_lip hρ P (z + h) z hzh hz
    have e1 : Eqv (peval (a :: P) (z + h) + -peval (a :: P) z + -(peval (pder (a :: P)) z * h))
        (h * (peval P (z + h) + -peval P z) + z * ((peval P (z + h) + -peval P z) + -(peval (pder P) z * h))) :=
      eqv_trans (add_respects (eqv_refl _) (neg_respects (mul_respects (peval_pder_cons a P z) (eqv_refl _))))
        (pdD _ _ _ _ _ _)
    have k1 : R.Le (norm (h * (peval P (z + h) + -peval P z))) (norm h * (Lp P ρ * norm h)) :=
      R.le_trans (norm_mul_le _ _) (R.mul_le_mul_left' (norm_nonneg _)
        (R.le_trans hl (R.le_of_eqv (R.mul_respects (R.eqv_refl _) (norm_respects (zh_sub z h))))))
    have k2 : R.Le (norm (z * ((peval P (z + h) + -peval P z) + -(peval (pder P) z * h)))) (ρ * (Dc P ρ * (norm h * norm h))) :=
      R.le_trans (norm_mul_le _ _) (rmul_le2 hz ih hρ (norm_nonneg _))
    refine R.le_trans (R.le_of_eqv (norm_respects e1)) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add k1 k2)
      (R.le_of_eqv ?_)))
    show R.Eqv _ ((Lp P ρ + ρ * Dc P ρ) * (norm h * norm h))
    exact RE.eqv [norm h, Lp P ρ, ρ, Dc P ρ] (e1 := .add (.mul (.var 0) (.mul (.var 1) (.var 0)))
        (.mul (.var 2) (.mul (.var 3) (.mul (.var 0) (.var 0)))))
      (e2 := .mul (.add (.var 1) (.mul (.var 2) (.var 3))) (.mul (.var 0) (.var 0))) fun v => by qringc

/-- A Lipschitz bound gives uniform continuity. -/
theorem ucs_of_lip {D : Cx → Prop} {F : Cx → Cx} {L : Nat}
    (h : ∀ z w, D z → D w → R.Le (norm (F z + -F w)) (R.ofQ (mq L) * norm (z + -w))) : UCS D F (fun k => L * (k + 1)) :=
  fun k z w hz hw hzw => R.le_trans (h z w hz hw) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) hzw)
    (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq L)) (.const (invSucc (L * (k + 1)))))
      (e2 := .const (ofInt ((L : Nat) : Int) * invSucc (L * (k + 1)))) fun _ => Q.eqv_refl _))
      (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _)))))

theorem in_ballR {r : Rct} {M : Nat} (hM : r.Bd M) {z : Cx} (hz : r.In z) : R.Le (norm z) (R.ofQ (mq (2 * M))) :=
  norm_le_parts (in_abs hM hz).1 (in_abs hM hz).2

theorem le_bound_mq (x : R) : R.Le x (R.ofQ (mq (R.bound x))) := R.le_trans (R.le_abs_self' _) (R.abs_le_bound _)

/-- **A polynomial on a rectangle** as `HoloR`. -/
def polyHolo (p : List Cx) {r : Rct} {M : Nat} (hM : r.Bd M) : HoloR r (peval p) (peval (pder p)) :=
  have hρ : R.Le (R.ofQ 0) (R.ofQ (mq (2 * M))) := R.ofQ_le (ofInt_nonneg _)
  ⟨fun k => R.bound (Dc p (R.ofQ (mq (2 * M)))) * (k + 1), _, _,
    R.bound (pS p * R.pw (R.ofQ (mq (2 * M)) + R.ofQ 1) p.length),
    R.bound (pS (pder p) * R.pw (R.ofQ (mq (2 * M)) + R.ofQ 1) (pder p).length),
    fun k z h hz hzh hh => by
      have hD := peval_D hρ p z h (in_ballR hM hz) (in_ballR hM hzh)
      have hn := norm_nonneg h
      refine R.le_trans hD (R.le_trans (R.mul_le_mul_nonneg (le_bound_mq _) (R.mul_nonneg hn hn)) ?_)
      refine R.le_trans (R.le_of_eqv (RE.eqv [norm h] (e1 := .mul (.const (mq (R.bound (Dc p (R.ofQ (mq (2 * M)))))))
        (.mul (.var 0) (.var 0))) (e2 := .mul (.mul (.const (mq (R.bound (Dc p (R.ofQ (mq (2 * M))))))) (.var 0)) (.var 0))
          fun v => by qringc)) (R.mul_le_mul_nonneg (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) hh) ?_) hn)
      exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq (R.bound (Dc p (R.ofQ (mq (2 * M)))))))
        (.const (invSucc (R.bound (Dc p (R.ofQ (mq (2 * M)))) * (k + 1)))))
        (e2 := .const (ofInt ((R.bound (Dc p (R.ofQ (mq (2 * M)))) : Nat) : Int) *
          invSucc (R.bound (Dc p (R.ofQ (mq (2 * M)))) * (k + 1)))) fun _ => Q.eqv_refl _))
        (R.ofQ_le (ofInt_mul_invSucc_le (Nat.le_succ _))),
    ucs_of_lip (L := R.bound (Lp p (R.ofQ (mq (2 * M))))) fun z w hz hw =>
      R.le_trans (peval_lip hρ p z w (in_ballR hM hz) (in_ballR hM hw)) (R.mul_le_mul_nonneg (le_bound_mq _) (norm_nonneg _)),
    ucs_of_lip (L := R.bound (Lp (pder p) (R.ofQ (mq (2 * M))))) fun z w hz hw =>
      R.le_trans (peval_lip hρ (pder p) z w (in_ballR hM hz) (in_ballR hM hw)) (R.mul_le_mul_nonneg (le_bound_mq _) (norm_nonneg _)),
    fun z hz => R.le_trans (peval_bound hρ p z (in_ballR hM hz)) (le_bound_mq _),
    fun z hz => R.le_trans (peval_bound hρ (pder p) z (in_ballR hM hz)) (le_bound_mq _),
    fun e => peval_respects_arg p e, fun e => peval_respects_arg (pder p) e⟩

/-! ## Counting -/

/-- **`∮_{∂r} p'/p = 2πi · #{roots inside}`** for a monic `p` with `|p| ≥ 1/(c+1)` on `∂r`. -/
theorem poly_count {r : Rct} {M m c E' : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {p : List Cx} (hlen : p.length = m + 2)
    (hlead : Eqv (pcoef p (m + 1)) (ofR (R.ofQ 1))) (hlow : BdLow r p c) (hE : 2 * (2 * c + 1) + 1 ≤ E') :
    Eqv (windI (polyHolo p hM) (E' + 1) hM)
      (c2pi * ofR (R.ofQ (mq (poly_wind_lb hM hM1 hlen hlead hlow).1.1.length))) := by
  have hs := (poly_wind_lb hM hM1 hlen hlead hlow).2
  have key : ∀ x (hx : R.Le (R.ofQ (invSucc c)) (norm (peval p x))),
      (∀ z, z ∈ (pfactor (m + 1) p hlen hlead).1 → Far 0 0 (sepE p m M c) (x + -z)) →
      Eqv (wF (peval p) (peval (pder p)) (E' + 1) x) (wsumL (pfactor (m + 1) p hlen hlead).1 (wE (sepE p m M c) + 1) x) :=
    fun x hx hf => eqv_trans (mul_respects (eqv_refl _) (kern0_inv hE hx)) (hs.2.2.2.2 x hf ⟨c, hx⟩)
  refine eqv_trans (rint_congr_bd ((polyHolo p hM).ucs (E' + 1)).2 _ hM hM ?_ ?_) hs.1
  · intro y t hy
    rcases hy with rfl | rfl
    · exact key _ (hlow t).1 fun z hz => (lb_far hM hlen hlead hlow z hz t).1
    · exact key _ (hlow t).2.1 fun z hz => (lb_far hM hlen hlead hlow z hz t).2.1
  · intro x t hx
    rcases hx with rfl | rfl
    · exact key _ (hlow t).2.2.1 fun z hz => (lb_far hM hlen hlead hlow z hz t).2.2.1
    · exact key _ (hlow t).2.2.2 fun z hz => (lb_far hM hlen hlead hlow z hz t).2.2.2

theorem le_add_left' {X : R} (hX : R.Le (R.ofQ 0) X) (d : R) : R.Le d (X + d) :=
  R.le_trans (R.le_of_eqv (RE.eqv [d] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun v => by qr2))
    (R.add_le_add hX (R.le_refl _))

theorem norm_one_mq1 : R.Le (norm (ofR (R.ofQ 1))) (R.ofQ (mq 1)) := one_le_mq1

/-- The lower bounds for `g` and `f` from the Rouché hypothesis. -/
theorem rou_lowG {r : Rct} {f g : List Cx} {c : Nat} (hR : BdRou r (peval f) (peval g) c) : BdLow r g c :=
  fun t => ⟨R.le_trans (le_add_left' (norm_nonneg _) _) (hR t).1, R.le_trans (le_add_left' (norm_nonneg _) _) (hR t).2.1,
    R.le_trans (le_add_left' (norm_nonneg _) _) (hR t).2.2.1, R.le_trans (le_add_left' (norm_nonneg _) _) (hR t).2.2.2⟩

theorem rou_lowF {r : Rct} {f g : List Cx} {c : Nat} (hR : BdRou r (peval f) (peval g) c) : BdLow r f c :=
  fun t => ⟨R.le_trans (low_hom norm_one_mq1 (hR t).1) (R.le_of_eqv (norm_respects (rh1one _ _))),
    R.le_trans (low_hom norm_one_mq1 (hR t).2.1) (R.le_of_eqv (norm_respects (rh1one _ _))),
    R.le_trans (low_hom norm_one_mq1 (hR t).2.2.1) (R.le_of_eqv (norm_respects (rh1one _ _))),
    R.le_trans (low_hom norm_one_mq1 (hR t).2.2.2) (R.le_of_eqv (norm_respects (rh1one _ _)))⟩

/-- **Rouché's theorem, counting roots**: for monic `f`, `g` with `|f − g| + 1/(c+1) ≤ |g|` on `∂r`,
  `f` and `g` have the same number of roots inside `r`. -/
theorem rouche_count {r : Rct} {M c mf mg : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {f g : List Cx}
    (hf : f.length = mf + 2) (hfl : Eqv (pcoef f (mf + 1)) (ofR (R.ofQ 1)))
    (hg : g.length = mg + 2) (hgl : Eqv (pcoef g (mg + 1)) (ofR (R.ofQ 1)))
    (hR : BdRou r (peval f) (peval g) c) :
    (poly_wind_lb hM hM1 hf hfl (rou_lowF hR)).1.1.length = (poly_wind_lb hM hM1 hg hgl (rou_lowG hR)).1.1.length := by
  have hE : 2 * (2 * c + 1) + 1 ≤ 2 * (2 * c + 1) + 1 := Nat.le_refl _
  have eF := poly_count hM hM1 hf hfl (rou_lowF hR) hE
  have eG := poly_count hM hM1 hg hgl (rou_lowG hR) hE
  have eR := rouche (polyHolo f hM) (polyHolo g hM) hE hM hM1 hR
  have h0 : R.Le (norm (c2pi * ofR (R.ofQ (ofInt ((poly_wind_lb hM hM1 hf hfl (rou_lowF hR)).1.1.length : Int))) +
      -(c2pi * ofR (R.ofQ (ofInt ((poly_wind_lb hM hM1 hg hgl (rou_lowG hR)).1.1.length : Int)))))) (R.ofQ 1) :=
    R.le_trans (R.le_of_eqv (norm_zero_eqv (eqv_trans (add_respects (eqv_symm (eqv_trans (eqv_symm eR) eF)) (eqv_refl _))
      (eqv_trans (add_respects (eqv_refl _) (neg_respects (eqv_symm eG))) (sub_self_zero _)))))
      (R.ofQ_le (by unfold Q.Le; decide))
  exact Int.ofNat.inj (int_close h0)

end Cx

end TDLean.Constructive

/-
  TDLean.Constructive.CxJensen -- **Jensen's inequality** for polynomials, in counting form, by the
  maximum principle on rectangles.

  For a monic `p` with roots `z₁, …, zₙ` (`Cx.pfactor`), any sublist `L` of roots within `ρ` of a rational
  centre `c`, and a rectangle around `c` whose boundary is at distance `≥ R` from `c`:
  `((R − ρ)²/2)^|L| · |p(c)|² ≤ (ρ²)^|L| · 2κ M P` (`Cx.jensen`), where `|p|² ≤ M` on `∂r`, `P` is the
  perimeter and `κ` bounds `1/|z − c|` on `∂r`. Write `p = Π_L (x − w) · q`; then `|p(c)|² ≤ (ρ²)^|L| |q(c)|²`,
  `|q|² ≤ M/A^|L|` on `∂r`, and the Cauchy integral formula bounds `q(c)²` by its boundary values.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRouchePoly
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem jl1 (x z P Q : Cx) : Eqv ((x + -z) * (P * Q)) (P * ((x + -z) * Q)) :=
  ⟨RE.eqv [x.re, x.im, z.re, z.im, P.re, P.im, Q.re, Q.im]
    (e1 := (.add (.mul (.add (.var 0) (.neg (.var 2))) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.neg (.mul (.add (.var 1) (.neg (.var 3))) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))))))
    (e2 := (.add (.mul (.var 4) (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 6)) (.neg (.mul (.add (.var 1) (.neg (.var 3))) (.var 7))))) (.neg (.mul (.var 5) (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 7)) (.mul (.add (.var 1) (.neg (.var 3))) (.var 6))))))) fun v => by qringc,
  RE.eqv [x.re, x.im, z.re, z.im, P.re, P.im, Q.re, Q.im]
    (e1 := (.add (.mul (.add (.var 0) (.neg (.var 2))) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.mul (.add (.var 1) (.neg (.var 3))) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))))))
    (e2 := (.add (.mul (.var 4) (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 7)) (.mul (.add (.var 1) (.neg (.var 3))) (.var 6)))) (.mul (.var 5) (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 6)) (.neg (.mul (.add (.var 1) (.neg (.var 3))) (.var 7))))))) fun v => by qringc⟩

theorem jl2 (x z P Q : Cx) : Eqv ((x + -z) * (P * Q)) (((x + -z) * P) * Q) :=
  ⟨RE.eqv [x.re, x.im, z.re, z.im, P.re, P.im, Q.re, Q.im]
    (e1 := (.add (.mul (.add (.var 0) (.neg (.var 2))) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.neg (.mul (.add (.var 1) (.neg (.var 3))) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))))))
    (e2 := (.add (.mul (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 4)) (.neg (.mul (.add (.var 1) (.neg (.var 3))) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 5)) (.mul (.add (.var 1) (.neg (.var 3))) (.var 4))) (.var 7))))) fun v => by qringc,
  RE.eqv [x.re, x.im, z.re, z.im, P.re, P.im, Q.re, Q.im]
    (e1 := (.add (.mul (.add (.var 0) (.neg (.var 2))) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.mul (.add (.var 1) (.neg (.var 3))) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))))))
    (e2 := (.add (.mul (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 4)) (.neg (.mul (.add (.var 1) (.neg (.var 3))) (.var 5)))) (.var 7)) (.mul (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 5)) (.mul (.add (.var 1) (.neg (.var 3))) (.var 4))) (.var 6)))) fun v => by qringc⟩

theorem jl3 (z x : Cx) : Eqv (-z + x) (x + -z) :=
  ⟨RE.eqv [z.re, z.im, x.re, x.im]
    (e1 := (.add (.neg (.var 0)) (.var 2)))
    (e2 := (.add (.var 2) (.neg (.var 0)))) fun v => by qringc,
  RE.eqv [z.re, z.im, x.re, x.im]
    (e1 := (.add (.neg (.var 1)) (.var 3)))
    (e2 := (.add (.var 3) (.neg (.var 1)))) fun v => by qringc⟩

/-! ## Products over root lists -/

theorem prodLin_append : ∀ (L L' : List Cx) (x : Cx), Eqv (prodLin (L ++ L') x) (prodLin L x * prodLin L' x)
  | [], L', x => eqv_symm (one_mul_eqv' _)
  | z :: L, L', x => eqv_trans (mul_respects (eqv_refl _) (prodLin_append L L' x)) (jl2 x z _ _)

/-- A sublist of the roots splits the product. -/
theorem sublist_split {L zs : List Cx} (h : L.Sublist zs) :
    ∃ L' : List Cx, ∀ x, Eqv (prodLin zs x) (prodLin L x * prodLin L' x) := by
  induction h with
  | slnil => exact ⟨[], fun x => eqv_symm (mul_one_eqv _)⟩
  | cons a _ ih =>
    obtain ⟨L', h⟩ := ih
    exact ⟨a :: L', fun x => eqv_trans (mul_respects (eqv_refl _) (h x)) (jl1 x a _ _)⟩
  | cons₂ a _ ih =>
    obtain ⟨L', h⟩ := ih
    exact ⟨L', fun x => eqv_trans (mul_respects (eqv_refl _) (h x)) (jl2 x a _ _)⟩

/-- The coefficients of `Π (x − zⱼ)`. -/
def plin : List Cx → List Cx
  | [] => [ofR (R.ofQ 1)]
  | z :: zs => pmulLin (-z) (plin zs)

theorem peval_plin : ∀ (zs : List Cx) (x : Cx), Eqv (peval (plin zs) x) (prodLin zs x)
  | [], x => fc3 _ x
  | z :: zs, x => eqv_trans (peval_pmulLin _ _ x) (mul_respects (jl3 z x) (peval_plin zs x))

theorem ns_prod_low {x : Cx} {a : R} (ha : R.Le (R.ofQ 0) a) :
    ∀ L : List Cx, (∀ w, w ∈ L → R.Le a (normSq (x + -w))) → R.Le (R.pw a L.length) (normSq (prodLin L x))
  | [], _ => R.le_of_eqv (R.eqv_symm normSq_one)
  | w :: L, h => R.le_trans (rmul_le2 (ns_prod_low ha L fun w' hw' => h w' (List.Mem.tail _ hw')) (h w (List.Mem.head _))
      (normSq_nonneg _) ha) (R.le_of_eqv (R.eqv_trans (R.mul_comm _ _) (R.eqv_symm (normSq_mul _ _))))

theorem ns_prod_up {x : Cx} {b : R} (hb : R.Le (R.ofQ 0) b) :
    ∀ L : List Cx, (∀ w, w ∈ L → R.Le (normSq (x + -w)) b) → R.Le (normSq (prodLin L x)) (R.pw b L.length)
  | [], _ => R.le_of_eqv normSq_one
  | w :: L, h => R.le_trans (R.le_of_eqv (R.eqv_trans (normSq_mul _ _) (R.mul_comm _ _)))
      (rmul_le2 (ns_prod_up hb L fun w' hw' => h w' (List.Mem.tail _ hw')) (h w (List.Mem.head _)) (R.pw_nonneg hb _)
        (normSq_nonneg _))

/-! ## Norm facts -/

theorem norm_ofR_mulE (a : R) (u : Cx) : R.Eqv (norm (ofR a * u)) (R.abs a * norm u) :=
  RE.eqv [a, u.re, u.im]
    (e1 := .add (.abs (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.var 2)))))
      (.abs (.add (.mul (.var 0) (.var 2)) (.mul (.const 0) (.var 1)))))
    (e2 := .mul (.abs (.var 0)) (.add (.abs (.var 1)) (.abs (.var 2)))) fun v => by
      simp only [RE.ev]
      have e1 : Q.Eqv (v 0 * v 1 + -(0 * v 2)) (v 0 * v 1) := by
        unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, Int.natCast_mul,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring
      have e2 : Q.Eqv (v 0 * v 2 + 0 * v 1) (v 0 * v 2) := by
        unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring
      refine Q.eqv_trans (Q.add_respects (Q.eqv_trans (Q.abs_respects e1) (Q.abs_mul _ _))
        (Q.eqv_trans (Q.abs_respects e2) (Q.abs_mul _ _))) ?_
      unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul]; iring

theorem four_le_2pi : R.Le (R.ofQ 4) (R.ofQ 2 * R.pi) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 4) (e2 := .mul (.const 2) (.const 2)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; decide))
    (R.mul_le_mul_left' (R.ofQ_le (by unfold Q.Le; decide)) R.two_le_pi)

/-- `‖2πi u‖ ≥ 4‖u‖`. -/
theorem norm_c2pi (u : Cx) : R.Le (R.ofQ 4 * norm u) (norm (c2pi * u)) := by
  have e : R.Eqv (norm (c2pi * u)) (R.abs (R.ofQ 2 * R.pi) * R.abs u.im + R.abs (R.ofQ 2 * R.pi) * R.abs u.re) :=
    RE.eqv [R.pi, u.re, u.im]
      (e1 := .add (.abs (.add (.mul (.const 0) (.var 1)) (.neg (.mul (.mul (.const 2) (.var 0)) (.var 2)))))
        (.abs (.add (.mul (.const 0) (.var 2)) (.mul (.mul (.const 2) (.var 0)) (.var 1)))))
      (e2 := .add (.mul (.abs (.mul (.const 2) (.var 0))) (.abs (.var 2))) (.mul (.abs (.mul (.const 2) (.var 0))) (.abs (.var 1))))
      fun v => by
        simp only [RE.ev]
        have e1 : Q.Eqv (0 * v 1 + -(2 * v 0 * v 2)) (-(2 * v 0 * v 2)) := by
          unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, Int.natCast_mul,
            show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring
        have e2 : Q.Eqv (0 * v 2 + 2 * v 0 * v 1) (2 * v 0 * v 1) := by
          unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul,
            show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring
        exact Q.add_respects (Q.eqv_trans (Q.abs_respects e1) (Q.eqv_trans (Q.abs_neg _) (Q.abs_mul _ _)))
          (Q.eqv_trans (Q.abs_respects e2) (Q.abs_mul _ _))
  have h4 : R.Le (R.ofQ 4) (R.abs (R.ofQ 2 * R.pi)) := R.le_trans four_le_2pi (R.le_abs_self' _)
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.abs u.re, R.abs u.im] (e1 := .mul (.const 4) (.add (.var 0) (.var 1)))
    (e2 := .add (.mul (.const 4) (.var 1)) (.mul (.const 4) (.var 0))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul,
        show (4 : Q).num = 4 from rfl, show (4 : Q).den = 1 from rfl]; iring)) (R.le_trans (R.add_le_add
      (R.mul_le_mul_nonneg h4 (R.abs_nonneg _)) (R.mul_le_mul_nonneg h4 (R.abs_nonneg _))) (R.le_of_eqv (R.eqv_symm e)))

/-- **`|u|² ≤ ‖u²‖`.** -/
theorem normSq_le_norm_sqr (u : Cx) : R.Le (normSq u) (norm (u * u)) := by
  have hX := R.mul_self_nonneg u.re
  have hY := R.mul_self_nonneg u.im
  have eW : R.Eqv (R.abs (u.re * u.im + u.im * u.re)) (R.ofQ 2 * (R.abs u.re * R.abs u.im)) :=
    RE.eqv [u.re, u.im] (e1 := .abs (.add (.mul (.var 0) (.var 1)) (.mul (.var 1) (.var 0))))
      (e2 := .mul (.const 2) (.mul (.abs (.var 0)) (.abs (.var 1)))) fun v => by
        simp only [RE.ev]
        have e1 : Q.Eqv (v 0 * v 1 + v 1 * v 0) (2 * (v 0 * v 1)) := by
          unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul,
            show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; iring
        exact Q.eqv_trans (Q.abs_respects e1) (Q.eqv_trans (Q.abs_mul _ _) (Q.mul_respects (Q.eqv_refl _) (Q.abs_mul _ _)))
  have hW0 : R.Le (R.ofQ 0) (R.ofQ 2 * (R.abs u.re * R.abs u.im)) :=
    R.mul_nonneg (R.ofQ_le (by unfold Q.Le; decide)) (R.mul_nonneg (R.abs_nonneg _) (R.abs_nonneg _))
  -- `D = X + Y − |X − Y|`
  have hD0 : R.Le (R.ofQ 0) ((u.re * u.re + u.im * u.im) + -R.abs (u.re * u.re + -(u.im * u.im))) := by
    refine R.sub_nonneg (R.abs_le_of_both ?_ ?_)
    · exact R.add_le_add (R.le_refl _) (R.le_trans (R.neg_le_neg hY) (R.le_trans (R.le_of_eqv (RE.eqv []
        (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qr2)) hY))
    · exact R.le_trans (R.le_of_eqv (RE.eqv [u.re * u.re, u.im * u.im] (e1 := .neg (.add (.var 0) (.neg (.var 1))))
        (e2 := .add (.neg (.var 0)) (.var 1)) fun v => by qringc)) (R.add_le_add (R.le_trans (R.neg_le_neg hX)
          (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by qr2)) hX)) (R.le_refl _))
  have hDX : R.Le ((u.re * u.re + u.im * u.im) + -R.abs (u.re * u.re + -(u.im * u.im))) (R.ofQ 2 * (u.re * u.re)) :=
    R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.neg_le_abs _))) (R.le_of_eqv (RE.eqv [u.re * u.re, u.im * u.im]
      (e1 := .add (.add (.var 0) (.var 1)) (.neg (.neg (.add (.var 0) (.neg (.var 1)))))) (e2 := .mul (.const 2) (.var 0))
      fun v => by qr26))
  have hDY : R.Le ((u.re * u.re + u.im * u.im) + -R.abs (u.re * u.re + -(u.im * u.im))) (R.ofQ 2 * (u.im * u.im)) :=
    R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.le_abs_self' _))) (R.le_of_eqv (RE.eqv [u.re * u.re, u.im * u.im]
      (e1 := .add (.add (.var 0) (.var 1)) (.neg (.add (.var 0) (.neg (.var 1))))) (e2 := .mul (.const 2) (.var 1))
      fun v => by qr26))
  have ea : R.Eqv (R.abs u.re * R.abs u.re) (u.re * u.re) :=
    R.eqv_trans (R.eqv_symm (R.abs_mul_eqv _ _)) (R.abs_of_nonneg hX)
  have eb : R.Eqv (R.abs u.im * R.abs u.im) (u.im * u.im) :=
    R.eqv_trans (R.eqv_symm (R.abs_mul_eqv _ _)) (R.abs_of_nonneg hY)
  have hsq : R.Le (((u.re * u.re + u.im * u.im) + -R.abs (u.re * u.re + -(u.im * u.im))) *
      ((u.re * u.re + u.im * u.im) + -R.abs (u.re * u.re + -(u.im * u.im))))
      ((R.ofQ 2 * (R.abs u.re * R.abs u.im)) * (R.ofQ 2 * (R.abs u.re * R.abs u.im))) := by
    refine R.le_trans (rmul_le2 hDX hDY (R.mul_nonneg (R.ofQ_le (by unfold Q.Le; decide)) hX) hD0) (R.le_of_eqv ?_)
    refine R.eqv_trans (R.mul_respects (R.mul_respects (R.eqv_refl _) (R.eqv_symm ea))
      (R.mul_respects (R.eqv_refl _) (R.eqv_symm eb))) ?_
    exact RE.eqv [R.abs u.re, R.abs u.im] (e1 := .mul (.mul (.const 2) (.mul (.var 0) (.var 0))) (.mul (.const 2) (.mul (.var 1) (.var 1))))
      (e2 := .mul (.mul (.const 2) (.mul (.var 0) (.var 1))) (.mul (.const 2) (.mul (.var 0) (.var 1)))) fun v => by qr26
  have hDW : R.Le ((u.re * u.re + u.im * u.im) + -R.abs (u.re * u.re + -(u.im * u.im))) (R.ofQ 2 * (R.abs u.re * R.abs u.im)) := by
    refine R.le_of_le_add_small (c := 1) fun n => ?_
    have hε : R.Le (R.ofQ (invSucc n)) (R.ofQ 2 * (R.abs u.re * R.abs u.im) + R.ofQ (invSucc n)) :=
      R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc n)) (e2 := .add (.const 0) (.const (invSucc n))) fun v => by qringc))
        (R.add_le_add hW0 (R.le_refl _))
    have hWe : R.Le (R.ofQ 2 * (R.abs u.re * R.abs u.im)) (R.ofQ 2 * (R.abs u.re * R.abs u.im) + R.ofQ (invSucc n)) :=
      R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ 2 * (R.abs u.re * R.abs u.im)] (e1 := .var 0) (e2 := .add (.var 0) (.const 0))
        fun v => by qr2)) (R.add_le_add (R.le_refl _) (R.ofQ_le (invSucc_nonneg n)))
    have k := R.le_of_pw_le hD0 (R.posBound_of_ge n hε) 1 (R.le_trans (R.le_of_eqv (RE.eqv
      [(u.re * u.re + u.im * u.im) + -R.abs (u.re * u.re + -(u.im * u.im))] (e1 := .mul (.mul (.const 1) (.var 0)) (.var 0))
        (e2 := .mul (.var 0) (.var 0)) fun v => by qringc)) (R.le_trans hsq (R.le_trans
          (rmul_le2 hWe hWe (R.le_trans hW0 hWe) hW0) (R.le_of_eqv (RE.eqv
            [R.ofQ 2 * (R.abs u.re * R.abs u.im) + R.ofQ (invSucc n)] (e1 := .mul (.var 0) (.var 0))
              (e2 := .mul (.mul (.const 1) (.var 0)) (.var 0)) fun v => by qringc)))))
    exact R.le_trans k (R.add_le_add (R.le_refl _) (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc n))
      (e2 := .const (ofInt ((1 : Nat) : Int) * invSucc n)) fun v => by qringc)))
  change R.Le (u.re * u.re + u.im * u.im) (R.abs (u.re * u.re + -(u.im * u.im)) + R.abs (u.re * u.im + u.im * u.re))
  refine R.le_trans (R.le_of_eqv (RE.eqv [u.re * u.re + u.im * u.im, R.abs (u.re * u.re + -(u.im * u.im))]
    (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by qringc))
    (R.le_trans (R.add_le_add hDW (R.le_refl _)) (R.le_trans (R.le_of_eqv (RE.eqv
      [R.ofQ 2 * (R.abs u.re * R.abs u.im), R.abs (u.re * u.re + -(u.im * u.im))]
      (e1 := .add (.var 0) (.var 1)) (e2 := .add (.var 1) (.var 0)) fun v => by qringc)) (R.add_le_add (R.le_refl _)
        (R.le_of_eqv (R.eqv_symm eW)))))

/-! ## The Cauchy estimate from boundary values -/

/-- `|∮_{∂r} F| ≤ 4 C (|x₂ − x₁| + |y₂ − y₁|)` from a bound `C` on the four sides only. -/
theorem rint_bound_bd {F : Cx → Cx} {r : Rct} {ω : Nat → Nat} (hF : UCS r.In F ω) {M : Nat} (hM : r.Bd M)
    {C : R} (hC : R.Le (R.ofQ 0) C)
    (hb : ∀ t, R.Le (norm (F (hp r.y1 r.x1 r.x2 t))) C ∧ R.Le (norm (F (hp r.y2 r.x1 r.x2 t))) C ∧
      R.Le (norm (F (vp r.x1 r.y1 r.y2 t))) C ∧ R.Le (norm (F (vp r.x2 r.y1 r.y2 t))) C) :
    R.Le (norm (rint F r hF hM))
      (R.ofQ 4 * (C * (R.ofQ (Q.abs (r.x2 - r.x1)) + R.ofQ (Q.abs (r.y2 - r.y1))))) := by
  have b1 := intI_bound_R (hp_uci hF (Q.le_refl _) (Q.le_of_lt r.hy) M) hM.x1 hM.x2 hC fun t _ => (hb t).1
  have b2 := intI_bound_R (vp_uci hF (Q.le_of_lt r.hx) (Q.le_refl _) M) hM.y1 hM.y2 hC fun t _ =>
    R.le_trans (norm_mul_cI _) (hb t).2.2.2
  have b3 := intI_bound_R (hp_uci hF (Q.le_of_lt r.hy) (Q.le_refl _) M) hM.x1 hM.x2 hC fun t _ => (hb t).2.1
  have b4 := intI_bound_R (vp_uci hF (Q.le_refl _) (Q.le_of_lt r.hx) M) hM.y1 hM.y2 hC fun t _ =>
    R.le_trans (norm_mul_cI _) (hb t).2.2.1
  refine R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (norm_add_le _ _)
    (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add b1 b2))
      (R.le_of_eqv_of_le (norm_neg _) b3))) (R.le_of_eqv_of_le (norm_neg _) b4)) (R.le_of_eqv ?_))
  exact RE.eqv [C, R.ofQ (Q.abs (r.x2 - r.x1)), R.ofQ (Q.abs (r.y2 - r.y1))]
    (e1 := .add (.add (.add (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1)))
      (.add (.mul (.var 0) (.var 2)) (.mul (.var 0) (.var 2)))) (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))))
      (.add (.mul (.var 0) (.var 2)) (.mul (.var 0) (.var 2))))
    (e2 := .mul (.const 4) (.mul (.var 0) (.add (.var 1) (.var 2)))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul,
        show (4 : Q).num = 4 from rfl, show (4 : Q).den = 1 from rfl]; iring

/-- The four sides are far from an interior rational centre. -/
theorem side_far {r : Rct} {px py : Q} {E0 : Nat} (hx1 : Q.Lt r.x1 (px + -invSucc E0)) (hx2 : Q.Lt (px + invSucc E0) r.x2)
    (hy1 : Q.Lt r.y1 (py + -invSucc E0)) (hy2 : Q.Lt (py + invSucc E0) r.y2) (t : R) :
    Far px py E0 (hp r.y1 r.x1 r.x2 t) ∧ Far px py E0 (hp r.y2 r.x1 r.x2 t) ∧
      Far px py E0 (vp r.x1 r.y1 r.y2 t) ∧ Far px py E0 (vp r.x2 r.y1 r.y2 t) :=
  ⟨Or.inr (far_hi (Q.le_of_lt hy1) (R.le_refl _)), Or.inr (far_lo (Q.le_of_lt hy2) (R.le_refl _)),
   Or.inl (far_hi (Q.le_of_lt hx1) (R.le_refl _)), Or.inl (far_lo (Q.le_of_lt hx2) (R.le_refl _))⟩

theorem kern_far_bd {px py : Q} {E0 : Nat} {z : Cx} (h : Far px py E0 z) :
    R.Le (norm (kern px py (E0 + 1) z)) (R.ofQ (mq (2 * (E0 + 1)))) :=
  R.le_of_eqv_of_le (norm_respects (kern_eq_inv (far_dsq (Nat.le_refl _) h) ⟨E0, far_norm h⟩))
    (norm_inv_le _ ⟨E0, far_norm h⟩)

theorem cancel4 {a b : R} (h : R.Le (R.ofQ 4 * a) (R.ofQ 4 * b)) : R.Le a b :=
  R.le_trans (R.le_of_eqv (RE.eqv [a] (e1 := .var 0) (e2 := .mul (.const (invSucc 3)) (.mul (.const 4) (.var 0)))
    fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, invSucc, Int.natCast_mul,
      show (4 : Q).num = 4 from rfl, show (4 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)))
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 3)) h) (R.le_of_eqv (RE.eqv [b]
      (e1 := .mul (.const (invSucc 3)) (.mul (.const 4) (.var 0))) (e2 := .var 0)
      fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, invSucc, Int.natCast_mul,
        show (4 : Q).num = 4 from rfl, show (4 : Q).den = 1 from rfl]; first | iring | (push_cast; iring))))

/-- **The Cauchy estimate**: `|T(c)| ≤ C κ (|x₂ − x₁| + |y₂ − y₁|)` for a polynomial `T` with `|T| ≤ C` on `∂r`. -/
theorem cauchy_est {r : Rct} {px py : Q} {E0 Bb M : Nat} (T : List Cx) (hM : r.Bd M) (hM1 : 1 ≤ M)
    (hpx : Q.Le (Q.abs px) (mq M)) (hpy : Q.Le (Q.abs py) (mq M)) (hbox : ∀ z, r.In z → PBox px py Bb z)
    (hx1 : Q.Lt r.x1 (px + -invSucc E0)) (hx2 : Q.Lt (px + invSucc E0) r.x2)
    (hy1 : Q.Lt r.y1 (py + -invSucc E0)) (hy2 : Q.Lt (py + invSucc E0) r.y2) {C : R} (hC : R.Le (R.ofQ 0) C)
    (hb : ∀ t, R.Le (norm (peval T (hp r.y1 r.x1 r.x2 t))) C ∧ R.Le (norm (peval T (hp r.y2 r.x1 r.x2 t))) C ∧
      R.Le (norm (peval T (vp r.x1 r.y1 r.y2 t))) C ∧ R.Le (norm (peval T (vp r.x2 r.y1 r.y2 t))) C) :
    R.Le (norm (peval T (ctr px py)))
      (C * R.ofQ (mq (2 * (E0 + 1))) * (R.ofQ (Q.abs (r.x2 - r.x1)) + R.ofQ (Q.abs (r.y2 - r.y1)))) := by
  have H := polyHolo T hM
  have hK : UCS r.In (kern px py (E0 + 1)) (fun k => kL (E0 + 1) Bb * (k + 1)) :=
    fun k z w hz hw h => kern_ucs px py (E0 + 1) Bb k z w (hbox z hz) (hbox w hw) h
  have hH := ucs_mul H.uF hK H.bF (fun z hz => kern_bd_box (m := E0 + 1) (hbox z hz))
  have e := rect_cif (F := peval T) H.eF H.uF H.der H.bF H.bF' hM1 hpx hpy r (fun _ h => h) hM hbox hx1 hx2 hy1 hy2 hH
  have hκ := R.ofQ_le (ofInt_nonneg (2 * (E0 + 1)))
  have hbd := rint_bound_bd hH hM (R.mul_nonneg hC hκ) fun t =>
    have f := side_far hx1 hx2 hy1 hy2 t
    ⟨R.le_trans (norm_mul_le _ _) (rmul_le2 (hb t).1 (kern_far_bd f.1) hC (norm_nonneg _)),
     R.le_trans (norm_mul_le _ _) (rmul_le2 (hb t).2.1 (kern_far_bd f.2.1) hC (norm_nonneg _)),
     R.le_trans (norm_mul_le _ _) (rmul_le2 (hb t).2.2.1 (kern_far_bd f.2.2.1) hC (norm_nonneg _)),
     R.le_trans (norm_mul_le _ _) (rmul_le2 (hb t).2.2.2 (kern_far_bd f.2.2.2) hC (norm_nonneg _))⟩
  refine cancel4 (R.le_trans (norm_c2pi _) (R.le_trans (R.le_of_eqv (norm_respects (eqv_symm e)))
    (R.le_trans hbd (R.le_of_eqv ?_))))
  exact RE.eqv [C, R.ofQ (mq (2 * (E0 + 1))), R.ofQ (Q.abs (r.x2 - r.x1)), R.ofQ (Q.abs (r.y2 - r.y1))]
    (e1 := .mul (.const 4) (.mul (.mul (.var 0) (.var 1)) (.add (.var 2) (.var 3))))
    (e2 := .mul (.const 4) (.mul (.mul (.var 0) (.var 1)) (.add (.var 2) (.var 3)))) fun v => Q.eqv_refl _

/-! ## Jensen's inequality -/

/-- The four boundary families of `r` satisfy `P`. -/
abbrev OnBd (r : Rct) (P : Cx → Prop) : Prop :=
  ∀ t : R, P (hp r.y1 r.x1 r.x2 t) ∧ P (hp r.y2 r.x1 r.x2 t) ∧ P (vp r.x1 r.y1 r.y2 t) ∧ P (vp r.x2 r.y1 r.y2 t)

theorem OnBd.map {r : Rct} {P Q : Cx → Prop} (h : OnBd r P) (f : ∀ z, P z → Q z) : OnBd r Q :=
  fun t => ⟨f _ (h t).1, f _ (h t).2.1, f _ (h t).2.2.1, f _ (h t).2.2.2⟩

/-- `‖z − w‖ ≥ R − ρ` from `‖z − c‖ ≥ R`, `‖w − c‖ ≤ ρ`. -/
theorem dist_sep {z w c : Cx} {Rr ρ : Q} (hz : R.Le (R.ofQ Rr) (norm (z + -c))) (hw : R.Le (norm (w + -c)) (R.ofQ ρ)) :
    R.Le (R.ofQ (Rr + -ρ)) (norm (z + -w)) :=
  R.le_trans (R.le_of_eqv (ofQ_sub _ _)) (R.le_trans (R.add_le_add hz (R.neg_le_neg hw)) (R.le_trans
    (R.add_le_add (R.le_trans (R.le_of_eqv (norm_respects (sub_split_eqv z w c))) (norm_add_le _ _)) (R.le_refl _))
    (R.le_of_eqv (RE.eqv [norm (z + -w), norm (w + -c)] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 1)))
      (e2 := .var 0) fun v => by qringc))))

/-- The lower bound `A = (R − ρ)²/2 ≤ |z − w|²`. -/
theorem ns_sep {u : Cx} {d : Q} (hd0 : Q.Le 0 d) (h : R.Le (R.ofQ d) (norm u)) :
    R.Le (R.ofQ (d * d * invSucc 1)) (normSq u) := by
  have h2 := rmul_le2 h h (R.le_trans (R.ofQ_le hd0) h) (R.ofQ_le hd0)
  have h3 := R.le_trans h2 (norm_sq_le_two u)
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (d * d * invSucc 1))
    (e2 := .mul (.const (invSucc 1)) (.mul (.const d) (.const d))) fun v => by qringc))
    (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) h3) (R.le_of_eqv ?_))
  exact RE.eqv [normSq u] (e1 := .mul (.const (invSucc 1)) (.mul (.const (mq 2)) (.var 0))) (e2 := .var 0)
    fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, invSucc, mq, ofInt, Int.natCast_mul]; first | iring | (push_cast; iring)

/-- **Jensen's inequality** for a monic polynomial: with `A = (R − ρ)²/2`, any sublist `L` of the roots
  within `ρ` of the centre has `A^|L| |p(c)|² ≤ (ρ²)^|L| · 2M κ (|x₂ − x₁| + |y₂ − y₁|)`. -/
theorem jensen {r : Rct} {px py : Q} {E0 M n : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M)
    (hpx : Q.Le (Q.abs px) (mq M)) (hpy : Q.Le (Q.abs py) (mq M)) (hbox : ∀ z, r.In z → PBox px py (2 * M) z)
    (hx1 : Q.Lt r.x1 (px + -invSucc E0)) (hx2 : Q.Lt (px + invSucc E0) r.x2)
    (hy1 : Q.Lt r.y1 (py + -invSucc E0)) (hy2 : Q.Lt (py + invSucc E0) r.y2)
    {p : List Cx} (hlen : p.length = n + 1) (hlead : Eqv (pcoef p n) (ofR (R.ofQ 1)))
    {Rr ρ : Q} (hρ0 : Q.Le 0 ρ) (hρR : Q.Le ρ Rr) (hR : OnBd r fun z => R.Le (R.ofQ Rr) (norm (z + -ctr px py)))
    {Mb : R} (hMb : OnBd r fun z => R.Le (normSq (peval p z)) Mb)
    {L : List Cx} (hL : L.Sublist (pfactor n p hlen hlead).1) (hLρ : ∀ w, w ∈ L → R.Le (norm (w + -ctr px py)) (R.ofQ ρ)) :
    R.Le (R.pw (R.ofQ ((Rr + -ρ) * (Rr + -ρ) * invSucc 1)) L.length * normSq (peval p (ctr px py)))
      (R.pw (R.ofQ (ρ * ρ)) L.length * ((R.ofQ 2 * Mb) * R.ofQ (mq (2 * (E0 + 1))) *
        (R.ofQ (Q.abs (r.x2 - r.x1)) + R.ofQ (Q.abs (r.y2 - r.y1))))) := by
  obtain ⟨L', hsp⟩ := sublist_split hL
  have hp : ∀ x, Eqv (peval p x) (prodLin L x * prodLin L' x) := fun x =>
    eqv_trans ((pfactor n p hlen hlead).2.2 x) (hsp x)
  have hd0 : Q.Le 0 (Rr + -ρ) := Q.sub_nonneg' hρR
  have hA0 : R.Le (R.ofQ 0) (R.ofQ ((Rr + -ρ) * (Rr + -ρ) * invSucc 1)) :=
    R.ofQ_le (Q.mul_nonneg (Q.mul_nonneg hd0 hd0) (invSucc_nonneg 1))
  have hAk := R.pw_nonneg hA0 L.length
  have hB0 : R.Le (R.ofQ 0) (R.ofQ (ρ * ρ)) := R.ofQ_le (Q.mul_nonneg hρ0 hρ0)
  -- the polynomial `T = A^k q²`
  have hT : ∀ x, Eqv (peval (pscale (ofR (R.pw (R.ofQ ((Rr + -ρ) * (Rr + -ρ) * invSucc 1)) L.length)) (plin (L' ++ L'))) x)
      (ofR (R.pw (R.ofQ ((Rr + -ρ) * (Rr + -ρ) * invSucc 1)) L.length) * (prodLin L' x * prodLin L' x)) := fun x =>
    eqv_trans (peval_pscale _ _ x) (mul_respects (eqv_refl _) (eqv_trans (peval_plin _ x) (prodLin_append _ _ x)))
  have hnT : ∀ x, R.Eqv (norm (peval (pscale (ofR (R.pw (R.ofQ ((Rr + -ρ) * (Rr + -ρ) * invSucc 1)) L.length)) (plin (L' ++ L'))) x))
      (R.pw (R.ofQ ((Rr + -ρ) * (Rr + -ρ) * invSucc 1)) L.length * norm (prodLin L' x * prodLin L' x)) := fun x =>
    R.eqv_trans (norm_respects (hT x)) (R.eqv_trans (norm_ofR_mulE _ _) (R.mul_respects (R.abs_of_nonneg hAk) (R.eqv_refl _)))
  -- on the boundary
  have hbd : OnBd r fun z => R.Le (norm (peval (pscale (ofR (R.pw (R.ofQ ((Rr + -ρ) * (Rr + -ρ) * invSucc 1)) L.length))
      (plin (L' ++ L'))) z)) (R.ofQ 2 * Mb) := by
    refine OnBd.map (P := fun z => R.Le (R.ofQ Rr) (norm (z + -ctr px py)) ∧ R.Le (normSq (peval p z)) Mb) (fun t => ⟨⟨(hR t).1, (hMb t).1⟩, ⟨(hR t).2.1, (hMb t).2.1⟩, ⟨(hR t).2.2.1, (hMb t).2.2.1⟩,
      ⟨(hR t).2.2.2, (hMb t).2.2.2⟩⟩) fun z hz => ?_
    have hlow := ns_prod_low hA0 L fun w hw => ns_sep hd0 (dist_sep hz.1 (hLρ w hw))
    have hq : R.Le (R.pw (R.ofQ ((Rr + -ρ) * (Rr + -ρ) * invSucc 1)) L.length * normSq (prodLin L' z)) Mb :=
      R.le_trans (R.mul_le_mul_nonneg hlow (normSq_nonneg _)) (R.le_trans (R.le_of_eqv (R.eqv_symm (R.eqv_trans
        (normSq_respects (hp z)) (normSq_mul _ _)))) hz.2)
    refine R.le_trans (R.le_of_eqv (hnT z)) (R.le_trans (R.mul_le_mul_left' hAk (R.le_trans (norm_mul_le _ _)
      (norm_sq_le_two _))) (R.le_trans (R.le_of_eqv ?_) (R.mul_le_mul_left' (R.ofQ_le (by unfold Q.Le; decide)) hq)))
    exact RE.eqv [R.pw (R.ofQ ((Rr + -ρ) * (Rr + -ρ) * invSucc 1)) L.length, normSq (prodLin L' z)]
      (e1 := .mul (.var 0) (.mul (.const (mq 2)) (.var 1))) (e2 := .mul (.const 2) (.mul (.var 0) (.var 1)))
      fun v => by qr26
  have hc := cauchy_est (E0 := E0) _ hM hM1 hpx hpy hbox hx1 hx2 hy1 hy2
    (R.mul_nonneg (R.ofQ_le (by unfold Q.Le; decide)) (R.le_trans (normSq_nonneg _) (hMb (R.ofQ 0)).1)) hbd
  -- at the centre
  have hw2 : ∀ w, w ∈ L → R.Le (normSq (ctr px py + -w)) (R.ofQ (ρ * ρ)) := fun w hw =>
    have k := rmul_le2 (hLρ w hw) (hLρ w hw) (R.ofQ_le hρ0) (norm_nonneg _)
    R.le_trans (normSq_le_norm_sq _) (R.le_trans (R.le_of_eqv (R.mul_respects (norm_sub_comm _ _) (norm_sub_comm _ _)))
      (R.le_trans k (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const ρ) (.const ρ)) (e2 := .const (ρ * ρ))
        fun _ => Q.eqv_refl _))))
  have hup := ns_prod_up hB0 L hw2
  have hpc : R.Le (normSq (peval p (ctr px py))) (R.pw (R.ofQ (ρ * ρ)) L.length * normSq (prodLin L' (ctr px py))) :=
    R.le_trans (R.le_of_eqv (R.eqv_trans (normSq_respects (hp _)) (normSq_mul _ _)))
      (R.mul_le_mul_nonneg hup (normSq_nonneg _))
  have hqc := normSq_le_norm_sqr (prodLin L' (ctr px py))
  refine R.le_trans (R.mul_le_mul_left' hAk hpc) (R.le_trans (R.le_of_eqv (RE.eqv
    [R.pw (R.ofQ ((Rr + -ρ) * (Rr + -ρ) * invSucc 1)) L.length, R.pw (R.ofQ (ρ * ρ)) L.length, normSq (prodLin L' (ctr px py))]
    (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2))) fun v => by qringc))
    (R.mul_le_mul_left' (R.pw_nonneg hB0 _) (R.le_trans (R.mul_le_mul_left' hAk hqc) (R.le_trans
      (R.le_of_eqv (R.eqv_symm (hnT _))) hc))))

end Cx

end TDLean.Constructive

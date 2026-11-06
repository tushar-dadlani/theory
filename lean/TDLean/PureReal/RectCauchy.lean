/-
  TDLean.PureReal.RectCauchy -- **H7: Cauchy's theorem for rectangles, with no axioms at all** (the port of
  `TDLean.Constructive.CxRectCauchy`: Bishop's proof by quadrisection; no continuity of `F'` needed).

  Let `F` be uniformly continuous on a rectangle `r₀` and have a derivative there with one modulus `ω`
  (`C.HasDerivOnD`). For a sub-rectangle `r` of size `s = Δx + Δy`:
  * if `s ≤ 1/(ω k + 1)`: around the centre `c`, `F = F(c) + F'(c)(z − c) + E` with `n1 E ≤ s/(k+1)`; the affine
    part integrates to `0` (`C.rint_aff`), so `n1 (∮ F) ≤ 4 s²/(k+1)` (`C.base_bound`);
  * cutting into four quarters (`C.glueV`, `C.glueH`) keeps `4 s²/(k+1)`, since `4 (s/2)² = s²` (`C.quad_bound`);
  * as `k` is arbitrary, **`∮_{∂r} F = 0`** (`C.rect_cauchy`).

  Guards: `TDLean/Audit/PureRealWave45.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.RectInt

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

/-! ### Midpoints -/

/-- `(a + b)/2`. -/
def Q.mid (a b : Q) : Q := (a + b) * invSucc 1

theorem Q.mid_double (a b : Q) : Q.Eqv (Q.mid a b + Q.mid a b) (a + b) := by
  unfold Q.mid; generalize a = x; generalize b = y; pring

theorem Q.mid_gt {a b : Q} (h : Q.Lt a b) : Q.Lt a (Q.mid a b) :=
  Q.lt_of_double_lt (Q.lt_of_lt_of_le (Q.add_lt_add_of_lt_of_le h (Q.le_refl a)) (Q.le_of_eqv
    (Q.eqv_trans' (show Q.Eqv (b + a) (a + b) by generalize a = x; generalize b = y; pring) (Q.eqv_symm' (Q.mid_double a b)))))

theorem Q.mid_lt {a b : Q} (h : Q.Lt a b) : Q.Lt (Q.mid a b) b :=
  Q.lt_of_double_lt (Q.lt_of_le_of_lt (Q.le_of_eqv (Q.mid_double a b)) (Q.add_lt_add_of_lt_of_le h (Q.le_refl b)))

theorem R.le_abs_self' (x : R) : R.Le x (R.abs x) := fun n =>
  Q.le_trans (Q.le_abs_self _) (Q.le_add_of_nonneg_right (Q.two_inv_nonneg n))

theorem Q.abs_le_between {a b q : Q} {M : Nat} (ha : Q.Le (Q.abs a) (qn M)) (hb : Q.Le (Q.abs b) (qn M))
    (h1 : Q.Le a q) (h2 : Q.Le q b) : Q.Le (Q.abs q) (qn M) := by
  have u : Q.Le q (0 + qn M) := Q.le_trans h2 (Q.le_trans (Q.le_abs_self b) (Q.le_trans hb
    (Q.le_of_eqv (show Q.Eqv (qn M) (0 + qn M) by generalize qn M = m; pring))))
  have na : Q.Le (-a) (qn M) := Q.le_trans (Q.le_abs_self _) (Q.le_trans (Q.le_of_eqv (Q.abs_neg a)) ha)
  have l : Q.Le 0 (q + qn M) := Q.le_trans (Q.le_of_eqv_of_le (Q.add_neg_self a) (Q.add_le_add (Q.le_refl a) na))
    (Q.add_le_add h1 (Q.le_refl _))
  exact Q.le_of_eqv_of_le (Q.abs_respects (show Q.Eqv (q - 0) q by generalize q = x; pring))
    (Q.abs_sub_le_of u (Q.le_trans l (Q.le_refl _)))

namespace C

/-- **A derivative on a set** `D`, with one modulus: `n1 (F(z+h) − F z − G z · h) ≤ n1 h/(k+1)`. -/
def HasDerivOnD (D : C → Prop) (F G : (z : C) → D z → C) (ω : Nat → Nat) : Prop :=
  ∀ (k : Nat) (z h : C) (hz : D z) (hzh : D (z + h)), R.Le (n1 h) (R.ofQ (invSucc (ω k))) →
    R.Le (n1 (F (z + h) hzh + -F z hz + -(G z hz * h))) (R.ofQ (invSucc k) * n1 h)

/-- The size `Δx + Δy` of a rectangle. -/
def Rct.sz (r : Rct) : Q := (r.x2 + -r.x1) + (r.y2 + -r.y1)

/-- The centre of a rectangle. -/
def Rct.ctr (r : Rct) : C := ⟨R.ofQ (Q.mid r.x1 r.x2), R.ofQ (Q.mid r.y1 r.y2)⟩

theorem Rct.In_respects {r : Rct} {a b : C} (h : Eqv a b) (ha : r.In a) : r.In b :=
  ⟨⟨R.le_trans ha.1.1 (R.le_of_eqv h.1), R.le_trans (R.le_of_eqv (R.eqv_symm h.1)) ha.1.2⟩,
    ⟨R.le_trans ha.2.1 (R.le_of_eqv h.2), R.le_trans (R.le_of_eqv (R.eqv_symm h.2)) ha.2.2⟩⟩

theorem Rct.ctr_in (r : Rct) : r.In r.ctr :=
  ⟨⟨R.ofQ_le (Q.le_of_lt (Q.mid_gt r.hx)), R.ofQ_le (Q.le_of_lt (Q.mid_lt r.hx))⟩,
    ⟨R.ofQ_le (Q.le_of_lt (Q.mid_gt r.hy)), R.ofQ_le (Q.le_of_lt (Q.mid_lt r.hy))⟩⟩

theorem abs_sub_mid {x m : R} {a b : Q} (hx1 : R.Le (R.ofQ a) x) (hx2 : R.Le x (R.ofQ b))
    (hm1 : R.Le (R.ofQ a) m) (hm2 : R.Le m (R.ofQ b)) : R.Le (R.abs (x + -m)) (R.ofQ (b + -a)) :=
  R.abs_le_of_two (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-(b + -a))) (e2 := .add (.const a) (.neg (.const b)))
      fun _ => show Q.Eqv (-(b + -a)) (a + -b) by generalize a = u; generalize b = w; pring))
    (R.add_le_add hx1 (R.neg_le_neg hm2)))
    (R.le_trans (R.add_le_add hx2 (R.neg_le_neg hm1)) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const b) (.neg (.const a)))
      (e2 := .const (b + -a)) fun _ => Q.eqv_refl' _)))

/-- Points of a rectangle are within its size of the centre. -/
theorem n1_sub_ctr_le {r : Rct} {z : C} (hz : r.In z) : R.Le (n1 (z + -r.ctr)) (R.ofQ r.sz) := by
  show R.Le (R.abs (z.re + -R.ofQ (Q.mid r.x1 r.x2)) + R.abs (z.im + -R.ofQ (Q.mid r.y1 r.y2))) _
  have c := r.ctr_in
  exact R.le_trans (R.add_le_add (abs_sub_mid hz.1.1 hz.1.2 c.1.1 c.1.2) (abs_sub_mid hz.2.1 hz.2.2 c.2.1 c.2.2))
    (R.le_of_eqv R.ofQ_add)

def czL : CE := .add (.var 0) (.add (.var 1) (.neg (.var 0)))
theorem cz_alg (c z : C) : Eqv (c + (z + -c)) z := by
  have h : Eqv (czL.toC [c, z]) ((CE.var 1).toC [c, z]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact h

def splL : CE := .add (.var 0) (.neg (.add (.var 1) (.var 2)))
def splR : CE := .add (.add (.var 0) (.neg (.var 1))) (.neg (.var 2))
theorem spl_alg (A B D : C) : Eqv (A + -(B + D)) (A + -B + -D) := by
  have h : Eqv (splL.toC [A, B, D]) (splR.toC [A, B, D]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact h

def backR : CE := .add (.var 1) (.add (.var 0) (.neg (.var 1)))
theorem back_alg (a b : C) : Eqv a (b + (a + -b)) := by
  have h : Eqv ((CE.var 0).toC [a, b]) (backR.toC [a, b]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact h

def zaddL : CE := .add (.ofQ 0) (.var 0)
theorem zero_add' (A : C) : Eqv (ofR (R.ofQ 0) + A) A := by
  have h : Eqv (zaddL.toC [A]) ((CE.var 0).toC [A]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact h

def neg0L : CE := .add (.var 0) (.neg (.ofQ 0))
theorem neg0_alg (A : C) : Eqv (A + -ofR (R.ofQ 0)) A := by
  have h : Eqv (neg0L.toC [A]) ((CE.var 0).toC [A]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact h

theorem ucs_add {D : C → Prop} {F G : C → C} {ω1 ω2 : Nat → Nat} (hF : UCS D F ω1)
    (hG : UCS D G ω2) : UCS D (fun z => F z + G z) (fun k => ω1 (2 * k + 1) + ω2 (2 * k + 1)) :=
  fun k z w hz hw hzw => R.le_of_eqv_of_le (n1_respects (add2_alg _ _ _ _))
    (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add
      (hF _ z w hz hw (R.le_trans hzw (R.ofQ_le (Q.invSucc_anti (Nat.le_add_right _ _)))))
      (hG _ z w hz hw (R.le_trans hzw (R.ofQ_le (Q.invSucc_anti (Nat.le_add_left _ _))))))
      (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (Q.invSucc_double k))))))

theorem ucs_neg {D : C → Prop} {F : C → C} {ω : Nat → Nat} (hF : UCS D F ω) : UCS D (fun z => -F z) ω :=
  fun k z w hz hw hzw => R.le_of_eqv_of_le (R.eqv_trans (n1_respects (neg2_alg _ _)) (n1_neg _)) (hF k z w hz hw hzw)

theorem ucs_aff (D : C → Prop) (α β c0 : C) : UCS D (aff α β c0) (fun k => cxM β * (k + 1)) :=
  fun _ _ _ _ _ h => R.le_trans (aff_sub _ _ _ _ _) (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) h)
    (R.le_trans (R.le_of_eqv (R.ofQ_mulE _ _)) (R.ofQ_le (Q.ofNat_mul_invSucc_le (Nat.le_succ _)))))

theorem sz_nonneg (r : Rct) : Q.Le 0 r.sz :=
  Q.le_of_eqv_of_le (show Q.Eqv (0 + 0) 0 by decide)
    (Q.add_le_add (Q.sub_nonneg' (Q.le_of_lt r.hx)) (Q.sub_nonneg' (Q.le_of_lt r.hy)))

theorem abs_side_le {a b : Q} (h : Q.Le a b) : Q.Le (Q.abs (b - a)) (b + -a) :=
  Q.le_of_eqv (Q.abs_of_nonneg (Q.sub_nonneg' h))

section
variable {F : C → C} (hFe : ∀ {a b : C}, Eqv a b → Eqv (F a) (F b)) {r0 : Rct} {ω : Nat → Nat}
  (hF : UCS r0.In F ω) {G : (z : C) → r0.In z → C} {ωd : Nat → Nat}
  (hD : HasDerivOnD r0.In (fun z _ => F z) G ωd) {M : Nat} (hM1 : 1 ≤ M)

include hFe hD hM1 in
/-- **The small-rectangle estimate**: `n1 (∮ F) ≤ 4 s²/(k+1)` for `s ≤ 1/(ω k + 1)`. -/
theorem base_bound {k : Nat} (r : Rct) (sub : ∀ z, r.In z → r0.In z) (hM : r.Bd M)
    (hs : Q.Le r.sz (invSucc (ωd k))) :
    R.Le (n1 (rint F r (hF.mono sub) hM)) (R.ofQ (qn 4 * (invSucc k * r.sz) * r.sz)) := by
  have hc0 := sub _ r.ctr_in
  have hE : ∀ z, r.In z → R.Le (n1 (F z + -aff (F r.ctr) (G r.ctr hc0) r.ctr z)) (R.ofQ (invSucc k * r.sz)) :=
    fun z hz => by
      have hn := n1_sub_ctr_le hz
      have d := hD k r.ctr (z + -r.ctr) hc0 (Rct.In_respects (eqv_symm (cz_alg _ _)) (sub z hz))
        (R.le_trans hn (R.ofQ_le hs))
      exact R.le_of_eqv_of_le (n1_respects (eqv_trans (add_respects (hFe (eqv_symm (cz_alg _ _)))
        (eqv_refl _)) (spl_alg _ _ _))) (R.le_trans d (R.le_trans (R.mul_le_mul_left
          (R.ofQ_le (Q.invSucc_nonneg _)) hn) (R.le_of_eqv (R.ofQ_mulE _ _))))
  have hA := ucs_aff r.In (F r.ctr) (G r.ctr hc0) r.ctr
  have hEu := ucs_add (hF.mono sub) (ucs_neg hA)
  have hAE := ucs_add hA hEu
  have e1 := rint_congr (hF.mono sub) hAE hM hM fun z _ => back_alg (F z) (aff (F r.ctr) (G r.ctr hc0) r.ctr z)
  have e2 := rint_add hA hEu hAE hM
  have e3 := rint_aff (F r.ctr) (G r.ctr hc0) r.ctr hA hM hM1
  have b := rint_bound hEu hM (Q.mul_nonneg (Q.invSucc_nonneg k) (sz_nonneg r)) hE
  refine R.le_of_eqv_of_le (n1_respects (eqv_trans e1 (eqv_trans e2 (eqv_trans
    (add_respects e3 (eqv_refl _)) (zero_add' _))))) (R.le_trans b (R.ofQ_le ?_))
  exact Q.mul_le_mul (Q.mul_nonneg (Q.ofNat_nonneg 4) (Q.mul_nonneg (Q.invSucc_nonneg k) (sz_nonneg r)))
    (Q.le_refl _) (Q.add_nonneg (Q.abs_nonneg _) (Q.abs_nonneg _))
    (Q.add_le_add (abs_side_le (Q.le_of_lt r.hx)) (abs_side_le (Q.le_of_lt r.hy)))

end

theorem half_lo (a b : Q) : Q.Eqv (Q.mid a b + -a) ((b + -a) * invSucc 1) := by
  unfold Q.mid; generalize a = x; generalize b = y; pring

theorem half_hi (a b : Q) : Q.Eqv (b + -Q.mid a b) ((b + -a) * invSucc 1) := by
  unfold Q.mid; generalize a = x; generalize b = y; pring

theorem half_sum {u v X Y : Q} (hu : Q.Eqv u (X * invSucc 1)) (hv : Q.Eqv v (Y * invSucc 1)) :
    Q.Eqv (u + v) ((X + Y) * invSucc 1) :=
  Q.eqv_trans' (Q.add_respects hu hv) (by generalize X = x; generalize Y = y; pring)

theorem sz_half_step {s : Q} {n K : Nat} (hs : Q.Le s (qn (2 ^ (n + 1)) * invSucc K))
    (h0 : Q.Le 0 s) {s' : Q} (h' : Q.Eqv s' (s * invSucc 1)) : Q.Le s' (qn (2 ^ n) * invSucc K) := by
  have hs' : Q.Le s (qn (2 ^ n * 2) * invSucc K) := hs
  refine Q.le_of_eqv_of_le (Q.eqv_symm' h') (Q.le_of_le_of_eqv (Q.mul_le_mul h0 hs' (Q.invSucc_nonneg 1) (Q.le_refl _)) ?_)
  generalize 2 ^ n = p; generalize invSucc K = i; pring

theorem piece_bd {X : R} {k : Nat} {s s' : Q} (h' : Q.Eqv s' (s * invSucc 1))
    (b : R.Le X (R.ofQ (qn 4 * (invSucc k * s') * s'))) :
    R.Le X (R.ofQ (qn 4 * (invSucc k * (s * invSucc 1)) * (s * invSucc 1))) :=
  R.le_of_le_of_eqv b (R.ofQ_eqv (Q.mul_respects (Q.mul_respects (Q.eqv_refl' _) (Q.mul_respects (Q.eqv_refl' _) h')) h'))

section
variable {F : C → C} (hFe : ∀ {a b : C}, Eqv a b → Eqv (F a) (F b)) {r0 : Rct} {ω : Nat → Nat}
  (hF : UCS r0.In F ω) {G : (z : C) → r0.In z → C} {ωd : Nat → Nat}
  (hD : HasDerivOnD r0.In (fun z _ => F z) G ωd) {M : Nat} (hM1 : 1 ≤ M)

include hFe hD hM1 in
/-- **Quadrisection**: `n1 (∮ F) ≤ 4 s²/(k+1)` for `s ≤ 2ⁿ/(ω k + 1)`. -/
theorem quad_bound {k : Nat} (n : Nat) : ∀ (r : Rct) (sub : ∀ z, r.In z → r0.In z) (hM : r.Bd M),
    Q.Le r.sz (qn (2 ^ n) * invSucc (ωd k)) →
    R.Le (n1 (rint F r (hF.mono sub) hM)) (R.ofQ (qn 4 * (invSucc k * r.sz) * r.sz)) := by
  induction n with
  | zero =>
    intro r sub hM hs
    exact base_bound hFe hF hD hM1 r sub hM (Q.le_of_le_of_eqv hs (show Q.Eqv (qn 1 * invSucc (ωd k)) (invSucc (ωd k)) by generalize invSucc (ωd k) = i; pring))
  | succ n ih =>
    intro r sub hM hs
    have hx1 := Q.mid_gt r.hx
    have hx2 := Q.mid_lt r.hx
    have hy1 := Q.mid_gt r.hy
    have hy2 := Q.mid_lt r.hy
    have hmx : Q.Le (Q.abs (Q.mid r.x1 r.x2)) (qn M) :=
      Q.abs_le_between hM.x1 hM.x2 (Q.le_of_lt hx1) (Q.le_of_lt hx2)
    have hmy : Q.Le (Q.abs (Q.mid r.y1 r.y2)) (qn M) :=
      Q.abs_le_between hM.y1 hM.y2 (Q.le_of_lt hy1) (Q.le_of_lt hy2)
    have hF' : UCS r.In F ω := hF.mono sub
    have g1 := glueV hFe hF' hM hx1 hx2 hmx
    have g2 := glueH hFe (hF'.mono fun _ hz => left_in (h := hx1) (Q.le_of_lt hx2) hz)
      ⟨hM.x1, hmx, hM.y1, hM.y2⟩ (r := r.left _ hx1) hy1 hy2 hmy
    have g3 := glueH hFe (hF'.mono fun _ hz => right_in (h := hx2) (Q.le_of_lt hx1) hz)
      ⟨hmx, hM.x2, hM.y1, hM.y2⟩ (r := r.right _ hx2) hy1 hy2 hmy
    have h0 := sz_nonneg r
    have e1 : Q.Eqv ((r.left _ hx1).down _ hy1).sz (r.sz * invSucc 1) :=
      half_sum (half_lo r.x1 r.x2) (half_lo r.y1 r.y2)
    have e2 : Q.Eqv ((r.left _ hx1).up _ hy2).sz (r.sz * invSucc 1) :=
      half_sum (half_lo r.x1 r.x2) (half_hi r.y1 r.y2)
    have e3 : Q.Eqv ((r.right _ hx2).down _ hy1).sz (r.sz * invSucc 1) :=
      half_sum (half_hi r.x1 r.x2) (half_lo r.y1 r.y2)
    have e4 : Q.Eqv ((r.right _ hx2).up _ hy2).sz (r.sz * invSucc 1) :=
      half_sum (half_hi r.x1 r.x2) (half_hi r.y1 r.y2)
    have b1 := piece_bd e1 (ih ((r.left _ hx1).down _ hy1)
      (fun z hz => sub z (left_in (h := hx1) (Q.le_of_lt hx2)
        (down_in (r := r.left _ hx1) (h := hy1) (Q.le_of_lt hy2) hz)))
      ⟨hM.x1, hmx, hM.y1, hmy⟩ (sz_half_step hs h0 e1))
    have b2 := piece_bd e2 (ih ((r.left _ hx1).up _ hy2)
      (fun z hz => sub z (left_in (h := hx1) (Q.le_of_lt hx2)
        (up_in (r := r.left _ hx1) (h := hy2) (Q.le_of_lt hy1) hz)))
      ⟨hM.x1, hmx, hmy, hM.y2⟩ (sz_half_step hs h0 e2))
    have b3 := piece_bd e3 (ih ((r.right _ hx2).down _ hy1)
      (fun z hz => sub z (right_in (h := hx2) (Q.le_of_lt hx1)
        (down_in (r := r.right _ hx2) (h := hy1) (Q.le_of_lt hy2) hz)))
      ⟨hmx, hM.x2, hM.y1, hmy⟩ (sz_half_step hs h0 e3))
    have b4 := piece_bd e4 (ih ((r.right _ hx2).up _ hy2)
      (fun z hz => sub z (right_in (h := hx2) (Q.le_of_lt hx1)
        (up_in (r := r.right _ hx2) (h := hy2) (Q.le_of_lt hy1) hz)))
      ⟨hmx, hM.x2, hmy, hM.y2⟩ (sz_half_step hs h0 e4))
    refine R.le_of_eqv_of_le (n1_respects (eqv_symm (eqv_trans (add_respects g2 g3) g1)))
      (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (n1_add_le _ _)
        (R.add_le_add b1 b2)) (R.le_trans (n1_add_le _ _) (R.add_le_add b3 b4))) ?_))
    generalize r.sz = S
    refine R.le_of_eqv (R.eqv_trans (R.add_respects R.ofQ_add R.ofQ_add) (R.eqv_trans R.ofQ_add (R.ofQ_eqv ?_)))
    generalize invSucc k = i; generalize S = x; pring

end

theorem sz_le (r : Rct) {M : Nat} (hM : r.Bd M) : Q.Le r.sz (qn (4 * M)) := by
  have hn : ∀ q : Q, Q.Le (Q.abs q) (qn M) → Q.Le (-q) (qn M) := fun q h =>
    Q.le_trans (Q.le_abs_self _) (Q.le_trans (Q.le_of_eqv (Q.abs_neg q)) h)
  have hp : ∀ q : Q, Q.Le (Q.abs q) (qn M) → Q.Le q (qn M) := fun q h => Q.le_trans (Q.le_abs_self _) h
  refine Q.le_trans (Q.add_le_add (Q.add_le_add (hp _ hM.x2) (hn _ hM.x1)) (Q.add_le_add (hp _ hM.y2) (hn _ hM.y1)))
    (Q.le_of_eqv ?_)
  pring

theorem nat_le_two_pow : ∀ n : Nat, n ≤ 2 ^ n
  | 0 => Nat.zero_le _
  | n + 1 => Nat.le_trans (Nat.add_le_add (nat_le_two_pow n) (nat_one_le_pow2 n))
      (Nat.le_of_eq (show 2 ^ n + 2 ^ n = 2 ^ n * 2 by generalize 2 ^ n = p; nring))

theorem pow_big (M K : Nat) : Q.Le (qn (4 * M)) (qn (2 ^ (4 * M * (K + 1))) * invSucc K) := by
  have h := nat_le_two_pow (4 * M * (K + 1))
  refine Q.le_trans (Q.le_of_eqv (show Q.Eqv (qn (4 * M)) (qn (4 * M * (K + 1)) * invSucc K) by pring))
    (Q.mul_le_mul (Q.ofNat_nonneg _) (Q.ofZ_le (Z.ofNat_le h)) (Q.invSucc_nonneg K) (Q.le_refl _))

section
variable {F : C → C} (hFe : ∀ {a b : C}, Eqv a b → Eqv (F a) (F b)) {r0 : Rct} {ω : Nat → Nat}
  (hF : UCS r0.In F ω) {G : (z : C) → r0.In z → C} {ωd : Nat → Nat}
  (hD : HasDerivOnD r0.In (fun z _ => F z) G ωd) {M : Nat} (hM1 : 1 ≤ M)

include hFe hD hM1 in
/-- **Cauchy's theorem for rectangles**: `∮_{∂r} F = 0` for every rectangle `r` inside `r₀`. -/
theorem rect_cauchy (r : Rct) (sub : ∀ z, r.In z → r0.In z) (hM : r.Bd M) :
    Eqv (rint F r (hF.mono sub) hM) (ofR (R.ofQ 0)) := by
  have bnd : ∀ k, R.Le (n1 (rint F r (hF.mono sub) hM + -ofR (R.ofQ 0))) (R.ofQ (qn (4 * (4 * M) * (4 * M)) * invSucc k)) := by
    intro k
    have hs := Q.le_trans (sz_le r hM) (pow_big M (ωd k))
    have b := quad_bound hFe hF hD hM1 (4 * M * (ωd k + 1)) r sub hM hs
    have hB := sz_le r hM
    have h0 := sz_nonneg r
    have hq : Q.Le (qn 4 * (invSucc k * r.sz) * r.sz) (qn 4 * (invSucc k * qn (4 * M)) * qn (4 * M)) :=
      Q.mul_le_mul (Q.mul_nonneg (Q.ofNat_nonneg 4) (Q.mul_nonneg (Q.invSucc_nonneg k) h0))
        (Q.mul_le_mul (Q.ofNat_nonneg 4) (Q.le_refl _) (Q.mul_nonneg (Q.invSucc_nonneg k) h0)
          (Q.mul_le_mul (Q.invSucc_nonneg k) (Q.le_refl _) h0 hB)) h0 hB
    refine R.le_of_eqv_of_le (n1_respects (neg0_alg _)) (R.le_trans b (R.le_trans (R.ofQ_le hq) (R.ofQ_le
      (Q.le_of_eqv ?_))))
    generalize invSucc k = i; pring
  generalize rint F r (hF.mono sub) hM = A at bnd ⊢
  generalize 4 * (4 * M) * (4 * M) = K at bnd
  exact ⟨R.eqv_of_small K fun k => R.le_trans (re_le_n1 (A + -ofR (R.ofQ 0))) (bnd k),
    R.eqv_of_small K fun k => R.le_trans (im_le_n1 (A + -ofR (R.ofQ 0))) (bnd k)⟩

end

end C

end TDLean.PureReal

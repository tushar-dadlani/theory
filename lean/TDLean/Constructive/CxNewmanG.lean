/-
  TDLean.Constructive.CxNewmanG -- **Newman's function is holomorphic** on a neighbourhood of
  the closed half-plane, in both forms.

  With `s = z + 1` and `Q(s) = −(η + (s−1)η')/(1 + (s−1)η)` (which is `−ζ'/ζ − 1/(s−1)`, one
  formula on both sides of `s = 1`), Newman's `g(z)` is
  * **`ψ`-form** `Cx.gPsi`: `(Q(s) − 1)/s = −ζ'(s)/(sζ(s)) − 1/(s−1)` (`Cx.gPsi_eq`, with `Λ`);
  * **`θ`-form** `Cx.gTheta`: `(Q(s) − R(s) − 1)/s = Φ(s)/s − 1/(s−1)` (`Cx.gTheta_eq`).
  Both are defined on the rectangle `|σ − 1| ≤ δ(T)`, `|t| ≤ T` of `Cx.nden_apart`, and are
  **holomorphic on every disk `‖s − z₀‖ ≤ 1/(8m+8)` whose box lies in the rectangle**
  (`Cx.gPsi_holo`, `Cx.gTheta_holo`), in the sense of `Cx.HoloOn` (bounded, with a bounded
  derivative and an explicit modulus).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxNewmanApart
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem agree_alg (P s u v : Cx) :
    Eqv ((P + v) * u + -v)
      ((P + -ofR (R.ofQ 1)) * u + (-u * ((s + -ofR (R.ofQ 1)) * v + -ofR (R.ofQ 1)) +
        v * (s * u + -ofR (R.ofQ 1)))) :=
  ⟨RE.eqv [P.re, P.im, s.re, s.im, u.re, u.im, v.re, v.im]
    (e1 := (.add (.add (.mul (.add (.var 0) (.var 6)) (.var 4)) (.neg (.mul (.add (.var 1) (.var
      7)) (.var 5)))) (.neg (.var 6))))
    (e2 := (.add (.add (.mul (.add (.var 0) (.neg (.const 1))) (.var 4)) (.neg (.mul (.add (.var
      1) (.neg (.const 0))) (.var 5)))) (.add (.add (.mul (.neg (.var 4)) (.add (.add (.mul (.add
      (.var 2) (.neg (.const 1))) (.var 6)) (.neg (.mul (.add (.var 3) (.neg (.const 0))) (.var
      7)))) (.neg (.const 1)))) (.neg (.mul (.neg (.var 5)) (.add (.add (.mul (.add (.var 2) (.neg
      (.const 1))) (.var 7)) (.mul (.add (.var 3) (.neg (.const 0))) (.var 6))) (.neg (.const
      0)))))) (.add (.mul (.var 6) (.add (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var
      5)))) (.neg (.const 1)))) (.neg (.mul (.var 7) (.add (.add (.mul (.var 2) (.var 5)) (.mul
      (.var 3) (.var 4))) (.neg (.const 0)))))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring,
  RE.eqv [P.re, P.im, s.re, s.im, u.re, u.im, v.re, v.im]
    (e1 := (.add (.add (.mul (.add (.var 0) (.var 6)) (.var 5)) (.mul (.add (.var 1) (.var 7))
      (.var 4))) (.neg (.var 7))))
    (e2 := (.add (.add (.mul (.add (.var 0) (.neg (.const 1))) (.var 5)) (.mul (.add (.var 1)
      (.neg (.const 0))) (.var 4))) (.add (.add (.mul (.neg (.var 4)) (.add (.add (.mul (.add
      (.var 2) (.neg (.const 1))) (.var 7)) (.mul (.add (.var 3) (.neg (.const 0))) (.var 6)))
      (.neg (.const 0)))) (.mul (.neg (.var 5)) (.add (.add (.mul (.add (.var 2) (.neg (.const
      1))) (.var 6)) (.neg (.mul (.add (.var 3) (.neg (.const 0))) (.var 7)))) (.neg (.const
      1))))) (.add (.mul (.var 6) (.add (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))
      (.neg (.const 0)))) (.mul (.var 7) (.add (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3)
      (.var 5)))) (.neg (.const 1))))))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring⟩

theorem qr_alg (A B v : Cx) : Eqv (A + v) (A + -B + v + B) :=
  ⟨RE.eqv [A.re, A.im, B.re, B.im, v.re, v.im]
    (e1 := (.add (.var 0) (.var 4)))
    (e2 := (.add (.add (.add (.var 0) (.neg (.var 2))) (.var 4)) (.var 2)))
    fun v => by qring,
  RE.eqv [A.re, A.im, B.re, B.im, v.re, v.im]
    (e1 := (.add (.var 1) (.var 5)))
    (e2 := (.add (.add (.add (.var 1) (.neg (.var 3))) (.var 5)) (.var 3)))
    fun v => by qring⟩

theorem nrect_half {T : Nat} {s : Cx} (hs : NRect T s) : R.Le (R.ofQ (invSucc 1)) (norm s) :=
  R.le_trans (near_lower_re (nrect_x7 hs)) (R.le_trans (R.le_abs_self' _) (abs_re_le s))

/-- `η'` on the rectangle. -/
abbrev nEtaD (T : Nat) (s : Cx) (hs : NRect T s) : Cx :=
  etaD 1 (lineS T) s (nrect_edom hs).1 (nrect_edom hs).2

/-- **`Q(s) = −ζ'(s)/ζ(s) − 1/(s−1)`** on the rectangle, as `−(η + (s−1)η')/(1 + (s−1)η)`. -/
def nQ (T : Nat) (s : Cx) (hs : NRect T s) : Cx :=
  -((nEta T s hs + (s + -ofR (R.ofQ 1)) * nEtaD T s hs) *
    inv (nDen T s hs) ⟨nK T, nden_apart T s hs⟩)

/-- **Newman's function, `ψ`-form**: `g(s−1) = (Q(s) − 1)/s`. -/
def gPsi (T : Nat) (s : Cx) (hs : NRect T s) : Cx :=
  (nQ T s hs + -ofR (R.ofQ 1)) * inv s ⟨1, nrect_half hs⟩

/-- **Newman's function, `θ`-form**: `g(s−1) = (Q(s) − R(s) − 1)/s`. -/
def gTheta (T : Nat) (s : Cx) (hs : NRect T s) : Cx :=
  (nQ T s hs + -Rh 3 s (nrect_rhalf hs) + -ofR (R.ofQ 1)) * inv s ⟨1, nrect_half hs⟩

/-! ## Agreement on `Re s > 1` -/

/-- **`θ`-form: `g(s−1) = Φ(s)/s − 1/(s−1)`** on `Re s > 1`. -/
theorem gTheta_eq {T j0 : Nat} {s : Cx} (hs : NRect T s) (h0 : ZHalf j0 s) :
    Eqv (gTheta T s hs)
      (Phi j0 s h0 * inv s ⟨1, nrect_half hs⟩ + -pinv j0 s (pdom_of_zhalf h0)) := by
  have hP := PsiOne_eq h0 (nrect_edom hs) (nrect_rhalf hs) ⟨nK T, nden_apart T s hs⟩
  have hu := mul_inv s ⟨1, nrect_half hs⟩
  have hv := mul_inv (s + -ofR (R.ofQ 1)) ⟨j0, pdom_of_zhalf h0⟩
  change Eqv ((PsiOne s (nrect_edom hs) (nrect_rhalf hs) ⟨nK T, nden_apart T s hs⟩ +
    -ofR (R.ofQ 1)) * inv s ⟨1, nrect_half hs⟩) _
  exact eqv_symm (eqv_trans (add_respects (mul_respects (eqv_symm hP) (eqv_refl _))
    (eqv_refl _)) (eqv_trans (agree_alg _ s _ _) (drop_zero (zero_of_inv hv _)
      (zero_of_inv hu _) _)))

/-- **`ψ`-form: `g(s−1) = −ζ'(s)/(sζ(s)) − 1/(s−1)`** on `Re s > 1` (`−ζ'/ζ = Λ`). -/
theorem gPsi_eq {T j0 : Nat} {s : Cx} (hs : NRect T s) (h0 : ZHalf j0 s) :
    Eqv (gPsi T s hs)
      (Lam j0 s h0 * inv s ⟨1, nrect_half hs⟩ + -pinv j0 s (pdom_of_zhalf h0)) := by
  have hP := PsiOne_eq h0 (nrect_edom hs) (nrect_rhalf hs) ⟨nK T, nden_apart T s hs⟩
  have hu := mul_inv s ⟨1, nrect_half hs⟩
  have hv := mul_inv (s + -ofR (R.ofQ 1)) ⟨j0, pdom_of_zhalf h0⟩
  have hL : Eqv (nQ T s hs + pinv j0 s (pdom_of_zhalf h0)) (Lam j0 s h0) :=
    eqv_trans (qr_alg _ (Rh 3 s (nrect_rhalf hs)) _) (eqv_trans (add_respects hP (eqv_refl _))
      (eqv_trans (add_respects (eqv_refl _) (eqv_trans (Rh_eqv _ _) (Rh_eq_Rs h0)))
        (Phi_R_eq_L h0)))
  exact eqv_symm (eqv_trans (add_respects (mul_respects (eqv_symm hL) (eqv_refl _))
    (eqv_refl _)) (eqv_trans (agree_alg _ s _ _) (drop_zero (zero_of_inv hv _)
      (zero_of_inv hu _) _)))

/-! ## Holomorphy on disks in the rectangle -/

section
variable {T : Nat} {x0 y0 w : Q} (hw : Q.Le 0 w) (hbox : ∀ s, Box x0 y0 w s → NRect T s)
  {m : Nat} (hDB : Q.Le (mq 4 * rho m) w)

include hbox in
theorem nbox_edom : ∀ s, Box x0 y0 w s → EDom 1 (lineS T) s := fun s h => nrect_edom (hbox s h)

include hbox hDB in
theorem nd8 {s : Cx} (hs : D8 (ctr x0 y0) m s) : NRect T s := hbox s (DB_box hDB (D8_DB hs))

include hbox hDB in
theorem holo_sub1 : HoloOn (D8 (ctr x0 y0) m) (fun s _ => s + -ofR (R.ofQ 1)) :=
  holo_add (holo_id (B := lineS T) (fun _ hs => (nrect_edom (nd8 hbox hDB hs)).2))
    (holo_const _ (bd_neg one_le_mq1))

include hDB in
theorem holo_eT : HoloOn (D8 (ctr x0 y0) m) (fun s _ => eT hw (nbox_edom hbox) s) :=
  by
    have h1 := hasDerivOnD_mono (D' := D8 (ctr x0 y0) m) (fun z hz => D8_DB hz)
      (eT_hasDeriv hw (nbox_edom hbox) hDB)
    exact HoloOn.of h1 (fun s _ => eT_bd hw (nbox_edom hbox) s)
      (fun s _ => eTD_bd hw (nbox_edom hbox) s)

include hDB in
theorem holo_eTD : HoloOn (D8 (ctr x0 y0) m) (fun s _ => eTD hw (nbox_edom hbox) s) :=
  HoloOn.of (etaD_holo hw (nbox_edom hbox) hDB) (fun s _ => eTD_bd hw (nbox_edom hbox) s)
    (fun s hs => eSdd_bd hw (nbox_edom hbox) hDB s hs)

include hDB in
theorem eT_eq_nEta {s : Cx} (hs : D8 (ctr x0 y0) m s) :
    Eqv (eT hw (nbox_edom hbox) s) (nEta T s (nd8 hbox hDB hs)) :=
  eta_eqv _ _ _ _ (clampSq_eqv (DB_box hDB (D8_DB hs)))

include hDB in
theorem eTD_eq_nEtaD {s : Cx} (hs : D8 (ctr x0 y0) m s) :
    Eqv (eTD hw (nbox_edom hbox) s) (nEtaD T s (nd8 hbox hDB hs)) :=
  etaD_eqv _ _ _ _ (clampSq_eqv (DB_box hDB (D8_DB hs)))

include hDB in
theorem qden_apart (s : Cx) (hs : D8 (ctr x0 y0) m s) :
    R.Le (R.ofQ (invSucc (nK T)))
      (norm (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * eT hw (nbox_edom hbox) s)) :=
  R.le_of_le_of_eqv (nden_apart T s (nd8 hbox hDB hs)) (norm_respects (add_respects (eqv_refl _)
    (mul_respects (eqv_refl _) (eqv_symm (eT_eq_nEta hw hbox hDB hs)))))

include hDB in
theorem holo_Qc : HoloOn (D8 (ctr x0 y0) m) (fun s hs =>
    -((eT hw (nbox_edom hbox) s + (s + -ofR (R.ofQ 1)) * eTD hw (nbox_edom hbox) s) *
      inv (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * eT hw (nbox_edom hbox) s)
        ⟨nK T, qden_apart hw hbox hDB s hs⟩)) :=
  holo_neg (holo_mul (holo_add (holo_eT hw hbox hDB) (holo_mul (holo_sub1 hbox hDB)
    (holo_eTD hw hbox hDB))) (holo_inv (holo_add (holo_const _ one_le_mq1)
      (holo_mul (holo_sub1 hbox hDB) (holo_eT hw hbox hDB))) (qden_apart hw hbox hDB)))

include hDB in
theorem Qc_eq (s : Cx) (hs : D8 (ctr x0 y0) m s) :
    Eqv (-((eT hw (nbox_edom hbox) s + (s + -ofR (R.ofQ 1)) * eTD hw (nbox_edom hbox) s) *
      inv (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * eT hw (nbox_edom hbox) s)
        ⟨nK T, qden_apart hw hbox hDB s hs⟩)) (nQ T s (nd8 hbox hDB hs)) :=
  neg_respects (mul_respects (add_respects (eT_eq_nEta hw hbox hDB hs) (mul_respects (eqv_refl _)
    (eTD_eq_nEtaD hw hbox hDB hs))) (inv_resp (add_respects (eqv_refl _) (mul_respects
      (eqv_refl _) (eT_eq_nEta hw hbox hDB hs))) _ _))

include hw hDB in
theorem holo_nQ : HoloOn (D8 (ctr x0 y0) m) (fun s hs => nQ T s (nd8 hbox hDB hs)) :=
  holo_congr (holo_Qc hw hbox hDB) (Qc_eq hw hbox hDB)

include hbox hDB in
theorem holo_Rh : HoloOn (D8 (ctr x0 y0) m) (fun s hs => Rh 3 s (nrect_rhalf (nd8 hbox hDB hs))) :=
  holo_mono (fun _ hs => nrect_rhalf (nd8 hbox hDB hs)) (HoloOn.of (Rh_hasDeriv 3)
    (fun _ hs => dlim_norm_le (rTh_bound hs)) (fun _ hs => dlim_norm_le (rThD_bound hs)))

include hbox hDB in
theorem holo_invs :
    HoloOn (D8 (ctr x0 y0) m) (fun s hs => inv s ⟨1, nrect_half (nd8 hbox hDB hs)⟩) :=
  holo_inv (holo_id (B := lineS T) (fun _ hs => (nrect_edom (nd8 hbox hDB hs)).2))
    (fun _ hs => nrect_half (nd8 hbox hDB hs))

include hw hDB in
/-- **Newman's function (`ψ`-form) is holomorphic** on every disk whose box lies in the
  rectangle. -/
theorem gPsi_holo : HoloOn (D8 (ctr x0 y0) m) (fun s hs => gPsi T s (nd8 hbox hDB hs)) :=
  holo_mul (holo_add (holo_nQ hw hbox hDB) (holo_const _ (bd_neg one_le_mq1)))
    (holo_invs hbox hDB)

include hw hDB in
/-- **Newman's function (`θ`-form) is holomorphic** on every disk whose box lies in the
  rectangle. -/
theorem gTheta_holo : HoloOn (D8 (ctr x0 y0) m) (fun s hs => gTheta T s (nd8 hbox hDB hs)) :=
  holo_mul (holo_add (holo_add (holo_nQ hw hbox hDB) (holo_neg (holo_Rh hbox hDB)))
    (holo_const _ (bd_neg one_le_mq1))) (holo_invs hbox hDB)

end

/-! ## Every point of the rectangle has such a disk -/

/-- `|x − x_N| ≤ 1/(N+1)`: the `N`-th rational of a real approximates it. -/
theorem _root_.TDLean.Constructive.R.abs_sub_seq (x : R) (N : Nat) :
    R.Le (R.abs (x + -R.ofQ (x.seq N))) (R.ofQ (invSucc N)) := fun n => by
  change Q.Le (Q.abs (x.seq (2 * n + 1) + -x.seq N)) (invSucc N + (invSucc n + invSucc n))
  exact Q.le_trans (x.reg (2 * n + 1) N) (Q.le_trans (Q.add_le_add (invSucc_anti
    (show n ≤ 2 * n + 1 by omega)) (Q.le_refl _)) (Q.le_of_le_of_eqv
      (Q.le_add_of_nonneg_right (invSucc_nonneg n)) (by
        unfold Q.Eqv; simp only [add_num, add_den, Int.natCast_mul]; iring)))

theorem tri3 (a x : R) (q c : Q) :
    R.Le (R.abs (a + -R.ofQ c))
      (R.abs (a + -R.ofQ q) + R.abs (x + -R.ofQ q) + R.abs (x + -R.ofQ c)) :=
  R.le_of_eqv_of_le (R.abs_respects (RE.eqv [a, x]
    (e1 := .add (.var 0) (.neg (.const c)))
    (e2 := .add (.add (.add (.var 0) (.neg (.const q))) (.neg (.add (.var 1) (.neg (.const q)))))
      (.add (.var 1) (.neg (.const c)))) fun v => by qring))
    (R.le_trans (R.abs_add_le _ _) (R.add_le_add (R.le_trans (R.abs_add_le _ _)
      (R.add_le_add (R.le_refl _) (R.le_of_eqv (R.abs_neg_eqv _)))) (R.le_refl _)))

theorem tri3' (a x : R) (q : Q) :
    R.Le (R.abs a) (R.abs (a + -R.ofQ q) + R.abs (x + -R.ofQ q) + R.abs x) :=
  R.le_of_eqv_of_le (R.abs_respects (RE.eqv [a, x] (e1 := .var 0)
    (e2 := .add (.add (.add (.var 0) (.neg (.const q))) (.neg (.add (.var 1) (.neg (.const q)))))
      (.var 1)) fun v => by qring))
    (R.le_trans (R.abs_add_le _ _) (R.add_le_add (R.le_trans (R.abs_add_le _ _)
      (R.add_le_add (R.le_refl _) (R.le_of_eqv (R.abs_neg_eqv _)))) (R.le_refl _)))

theorem nδ_le_one (T : Nat) : Q.Le (nδ T) 1 := Q.le_trans (nδ_le_B T) (invSucc_le_one _)

/-- The disk size bound: `4ρ + ρ/32 + δ/2 ≤ δ` from `10ρ ≤ δ`. -/
theorem cover_re {m : Nat} {d : Q} (hm : Q.Le (mq 10 * rho m) d) :
    R.Le (R.ofQ (mq 4 * rho m) + R.ofQ (invSucc (32 * m + 31)) + R.ofQ (invSucc 1 * d))
      (R.ofQ d) :=
  R.le_trans (R.add_le_add (R.add_le_add (R.le_refl _) (R.ofQ_le (invSucc_anti
    (show m ≤ 32 * m + 31 by omega)))) (R.le_refl _)) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .add (.add (.const (mq 4 * rho m)) (.const (invSucc m))) (.const (invSucc 1 * d)))
      (e2 := .add (.mul (.const (invSucc 1)) (.const (mq 10 * rho m))) (.const (invSucc 1 * d)))
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv rho; simp only [add_num, add_den, mul_num, mul_den, mq,
          ofInt, invSucc, Int.natCast_mul]; first | iring | (push_cast; iring)))
    (R.le_trans (R.add_le_add (R.mul_le_mul_ofQ (invSucc_nonneg 1) (R.ofQ_le hm)) (R.le_refl _))
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.mul (.const (invSucc 1)) (.const d))
        (.const (invSucc 1 * d))) (e2 := .const d) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den,
            invSucc, Int.natCast_mul]; first | iring | (push_cast; iring)))))

theorem cover_im {m T : Nat} {d : Q} (hm : Q.Le (mq 10 * rho m) d) (hd : Q.Le d 1) :
    R.Le (R.ofQ (mq 4 * rho m) + R.ofQ (invSucc (32 * m + 31)) + R.ofQ (mq T))
      (R.ofQ (mq (T + 1))) := by
  have h := R.le_trans (cover_re hm) (R.ofQ_le hd)
  have h1 : R.Le (R.ofQ (mq 4 * rho m) + R.ofQ (invSucc (32 * m + 31))) (R.ofQ 1) :=
    R.le_trans (R.le_of_eqv_of_le (RE.eqv []
      (e1 := .add (.const (mq 4 * rho m)) (.const (invSucc (32 * m + 31))))
      (e2 := .add (.add (.const (mq 4 * rho m)) (.const (invSucc (32 * m + 31)))) (.const 0))
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl, Int.natCast_mul]; iring)
      (R.add_le_add (R.le_refl _) (R.ofQ_le (Q.mul_nonneg (invSucc_nonneg 1)
        (Q.le_trans (Q.mul_nonneg (ofInt_nonneg 10) (invSucc_nonneg m)) hm))))) h
  exact R.le_trans (R.add_le_add h1 (R.le_refl _)) (R.le_of_eqv (RE.eqv []
    (e1 := .add (.const 1) (.const (mq T))) (e2 := .const (mq (T + 1))) fun v => by qr2))

/-- **The cover**: for `10ρ(m) ≤ δ(T+1)`, every `s` with `|σ − 1| ≤ δ(T+1)/2`, `|t| ≤ T` is
  within `1/(16m+16)` (half the radius) of a rational centre whose box of half-width `4ρ(m)`
  lies in the rectangle of height `T+1`. -/
theorem newman_cover {T m : Nat} (hm : Q.Le (mq 10 * rho m) (nδ (T + 1))) {s : Cx}
    (hs1 : R.Le (R.abs (s.re + -R.ofQ 1)) (R.ofQ (invSucc 1 * nδ (T + 1))))
    (hs2 : R.Le (R.abs s.im) (R.ofQ (mq T))) :
    (∀ s', Box (s.re.seq (32 * m + 31)) (s.im.seq (32 * m + 31)) (mq 4 * rho m) s' →
      NRect (T + 1) s') ∧
    R.Le (norm (s + -ctr (s.re.seq (32 * m + 31)) (s.im.seq (32 * m + 31))))
      (R.ofQ (invSucc (16 * m + 15))) := by
  have ea := R.abs_sub_seq s.re (32 * m + 31)
  have eb := R.abs_sub_seq s.im (32 * m + 31)
  refine ⟨fun s' hb => ⟨R.le_trans (tri3 s'.re s.re _ 1) (R.le_trans (R.add_le_add
    (R.add_le_add hb.1 ea) hs1) (cover_re hm)), R.le_trans (tri3' s'.im s.im _)
      (R.le_trans (R.add_le_add (R.add_le_add hb.2 eb) hs2) (cover_im hm (nδ_le_one _)))⟩, ?_⟩
  change R.Le (R.abs (s.re + -R.ofQ (s.re.seq (32 * m + 31))) +
    R.abs (s.im + -R.ofQ (s.im.seq (32 * m + 31)))) _
  exact R.le_trans (R.add_le_add ea eb) (R.le_of_eqv (RE.eqv []
    (e1 := .add (.const (invSucc (32 * m + 31))) (.const (invSucc (32 * m + 31))))
    (e2 := .const (invSucc (16 * m + 15))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, invSucc, Int.natCast_mul]
      first | iring | (push_cast; iring)))

theorem nδ_num (T : Nat) : 1 ≤ (nδ T).num := by
  unfold nδ nearRho lineC
  simp only [mul_num, invSucc, mq, ofInt]
  have := lineL_pos nm T
  omega

/-- The disk index `m(T) = 10 · den δ(T+1)`. -/
def nmT (T : Nat) : Nat := 10 * (nδ (T + 1)).den

theorem nmT_spec (T : Nat) : Q.Le (mq 10 * rho (nmT T)) (nδ (T + 1)) := by
  have h1 := nδ_num (T + 1)
  unfold nmT rho
  generalize nδ (T + 1) = d at h1 ⊢
  have h := Int.mul_le_mul_of_nonneg_right h1 (Int.natCast_nonneg d.den)
  unfold Q.Le; simp only [mul_num, mul_den, mq, ofInt, invSucc]; push_cast
  iring_nf at h ⊢
  omega

theorem w4_nonneg (m : Nat) : Q.Le 0 (mq 4 * rho m) :=
  Q.mul_nonneg (ofInt_nonneg 4) (invSucc_nonneg m)

/-- **Newman's function (`θ`-form) is holomorphic near every point** of
  `|σ − 1| ≤ δ(T+1)/2`, `|t| ≤ T`: on a disk of radius `1/(8m+8)`, `m = m(T)`, around a rational
  centre within half the radius. -/
theorem gTheta_near (T : Nat) {s : Cx}
    (hs1 : R.Le (R.abs (s.re + -R.ofQ 1)) (R.ofQ (invSucc 1 * nδ (T + 1))))
    (hs2 : R.Le (R.abs s.im) (R.ofQ (mq T))) :
    ∃ (x0 y0 : Q) (hbox : ∀ s', Box x0 y0 (mq 4 * rho (nmT T)) s' → NRect (T + 1) s'),
      R.Le (norm (s + -ctr x0 y0)) (R.ofQ (invSucc (16 * nmT T + 15))) ∧
      HoloOn (D8 (ctr x0 y0) (nmT T))
        (fun s' hs' => gTheta (T + 1) s' (nd8 hbox (Q.le_refl _) hs')) :=
  ⟨_, _, (newman_cover (nmT_spec T) hs1 hs2).1, (newman_cover (nmT_spec T) hs1 hs2).2,
    gTheta_holo (w4_nonneg _) (newman_cover (nmT_spec T) hs1 hs2).1 (Q.le_refl _)⟩

/-- **Newman's function (`ψ`-form) is holomorphic near every point** of the rectangle. -/
theorem gPsi_near (T : Nat) {s : Cx}
    (hs1 : R.Le (R.abs (s.re + -R.ofQ 1)) (R.ofQ (invSucc 1 * nδ (T + 1))))
    (hs2 : R.Le (R.abs s.im) (R.ofQ (mq T))) :
    ∃ (x0 y0 : Q) (hbox : ∀ s', Box x0 y0 (mq 4 * rho (nmT T)) s' → NRect (T + 1) s'),
      R.Le (norm (s + -ctr x0 y0)) (R.ofQ (invSucc (16 * nmT T + 15))) ∧
      HoloOn (D8 (ctr x0 y0) (nmT T))
        (fun s' hs' => gPsi (T + 1) s' (nd8 hbox (Q.le_refl _) hs')) :=
  ⟨_, _, (newman_cover (nmT_spec T) hs1 hs2).1, (newman_cover (nmT_spec T) hs1 hs2).2,
    gPsi_holo (w4_nonneg _) (newman_cover (nmT_spec T) hs1 hs2).1 (Q.le_refl _)⟩

end Cx

end TDLean.Constructive

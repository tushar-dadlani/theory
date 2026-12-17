/-
  TDLean.Constructive.CxZetaSide -- **`ζ` bounded below along the horizontal sides of the contour**.

  * `Cx.zetaC_norm_conj`: `|ζ_C(s̄)| = |ζ_C(s)|` (through `ζ_E`, `Cx.norm_zetaE_conj`).
  * `Cx.zC_line`: for every Nat `T ≥ 5` there is a height `T + y_C`, `|y_C| ≤ 1/4`, with
    `|ζ_C(s)| ≥ 1/((T+7)·c(T+8)^e)` for `1/2 ≤ Re s ≤ 17/10` on that line (from `Cx.zeta_lowP`).
  * `Cx.zC_line_conj`: the same on the conjugate line `Im s = −(T + y_C)`.
  * `Cx.zC_right`: `|ζ_C(s)| ≥ 1/(z_K + 1)` for `Re s ≥ 9/8`, any height (Euler product, `Cx.zeta_lower`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxGamLow
import TDLean.Constructive.CxZetaLowMu

namespace TDLean.Constructive

open Q

namespace Cx

/-- **`|ζ_C(s̄)| = |ζ_C(s)|`.** -/
theorem zetaC_norm_conj {j S jj : Nat} {s : Cx} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S)))
    (a : Apart s (ofR (R.ofQ 1))) (hs' : ZStrip j (conj s)) (hS' : R.Le (norm (conj s)) (R.ofQ (mq S)))
    (a' : Apart (conj s) (ofR (R.ofQ 1))) (hσ : R.Le (R.ofQ 1 + R.ofQ (invSucc jj)) (s.re + R.ofQ (mq 4))) :
    R.Eqv (norm (zetaC j S (conj s) hs' hS' a')) (norm (zetaC j S s hs hS a)) := by
  have hD := emtail_dbound (N0 := S) hS a.bound (Nat.le_refl _) hσ
  have hD' := emtail_dbound (N0 := S) hS' a'.bound (Nat.le_refl _) hσ
  exact R.eqv_trans (norm_respects (zetaE_eqv_zetaC hs' hS' a' hD')) (R.eqv_trans (norm_zetaE_conj S s a a' hD hD')
    (norm_respects (eqv_symm (zetaE_eqv_zetaC hs hS a hD))))

/-- `1/P ≤ M·x` ⇒ `1/(MP) ≤ x`. -/
theorem inv_div {M P : Nat} (hM : 1 ≤ M) (hP : 1 ≤ P) {x : R} (h : R.Le (R.ofQ (invSucc (P - 1))) (R.ofQ (mq M) * x)) :
    R.Le (R.ofQ (invSucc (M * P - 1))) x := by
  have hMP : 1 ≤ M * P := Nat.mul_pos hM hP
  have h1 := R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg (M - 1))) h
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h1 (R.le_of_eqv ?_))
  · refine RE.eqv [] (e1 := .const (invSucc (M * P - 1))) (e2 := .mul (.const (invSucc (M - 1))) (.const (invSucc (P - 1)))) fun v => ?_
    simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, invSucc]; push_cast
    rw [Int.natCast_sub hMP, Int.natCast_sub hM, Int.natCast_sub hP]; push_cast; iring
  · refine RE.eqv [x] (e1 := .mul (.const (invSucc (M - 1))) (.mul (.const (mq M)) (.var 0))) (e2 := .var 0) fun v => ?_
    simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, invSucc, mq, ofInt]; push_cast
    rw [Int.natCast_sub hM]; push_cast; iring

theorem qneg_flip {a c : Q} (h : Q.Le (-c) a) : Q.Le (-a) c := by
  unfold Q.Le at *; simp only [neg_num, neg_den] at *; rw [Int.neg_mul] at h ⊢; omega

/-- `a ≤ u ≤ b`, `−c ≤ a`, `b ≤ c` ⇒ `|u| ≤ c`. -/
theorem abs_btw {u : R} {a b c : Q} (h1 : R.Le (R.ofQ a) u) (h2 : R.Le u (R.ofQ b)) (ha : Q.Le (-c) a) (hb : Q.Le b c) :
    R.Le (R.abs u) (R.ofQ c) :=
  R.abs_le_of_both (R.le_trans h2 (R.ofQ_le hb)) (R.le_trans (R.neg_le_neg h1) (R.le_trans (R.le_of_eqv
    (RE.eqv [] (e1 := .neg (.const a)) (e2 := .const (-a)) fun _ => Q.eqv_refl _))
    (R.ofQ_le (qneg_flip ha))))

theorem yC_ge {K iy : Nat} : Q.Le (-invSucc 3) (yC y0c (2 * K - 1) iy) := by
  unfold yC y0c Q.Le; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den, mq, ofInt, invSucc]; push_cast
  have : (0 : Int) ≤ (iy : Int) * 4 := by omega
  generalize ((2 * K - 1 : Nat) : Int) = c
  omega

theorem yC_le {K iy : Nat} (hK : 1 ≤ K) (h : iy ≤ K) : Q.Le (yC y0c (2 * K - 1) iy) (invSucc 3) := by
  unfold yC y0c Q.Le; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den, mq, ofInt, invSucc]; push_cast
  rw [Int.natCast_sub (by omega : 1 ≤ 2 * K)]; push_cast; omega

def s17 : Q := ⟨17, 10, by decide⟩

theorem ofQ_sub' (a b : Q) : R.Eqv (R.ofQ (a + -b)) (R.ofQ a + -R.ofQ b) :=
  RE.eqv [] (e1 := .const (a + -b)) (e2 := .add (.const a) (.neg (.const b))) fun _ => Q.eqv_refl _

/-- **`ζ` bounded below on the well-chosen line**, for `1/2 ≤ Re s ≤ 17/10`. -/
theorem zC_line {T : Nat} (hT : 5 ≤ T) : ∃ iy, iy ≤ zKc T ∧ ∀ s : Cx,
    R.Eqv s.im (R.ofQ (mq T + yC y0c (2 * zKc T - 1) iy)) → R.Le (R.ofQ (invSucc 1)) s.re → R.Le s.re (R.ofQ s17) →
    ∀ {j S : Nat} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S))) (a : Apart s (ofR (R.ofQ 1))),
      R.Le (R.ofQ (invSucc ((T + 6 + 1) * ((bpA_polyB (zK 7)).c * (T + 8) ^ (bpA_polyB (zK 7)).e) - 1)))
        (norm (zetaC j S s hs hS a)) := by
  obtain ⟨iy, hiy, h⟩ := zeta_lowP T hT
  refine ⟨iy, hiy, fun s him hre1 hre2 j S hs hS a => ?_⟩
  have hK1 : 1 ≤ zKc T := zKc_pos T
  have e_s : Eqv (ctr σc (mq T) + (s + -ctr σc (mq T))) s :=
    ⟨RE.eqv [s.re] (e1 := .add (.const σc) (.add (.var 0) (.neg (.const σc)))) (e2 := .var 0) fun v => by qringc,
      RE.eqv [s.im] (e1 := .add (.const (mq T)) (.add (.var 0) (.neg (.const (mq T))))) (e2 := .var 0) fun v => by qringc⟩
  generalize hx : s + -ctr σc (mq T) = x at e_s
  have hxre : x.re = s.re + -R.ofQ σc := by rw [← hx]; rfl
  have hxim' : x.im = s.im + -R.ofQ (mq T) := by rw [← hx]; rfl
  -- the real part
  have hxr1 : R.Le (R.ofQ (invSucc 1 + -σc)) x.re := by
    rw [hxre]; exact R.le_trans (R.le_of_eqv (ofQ_sub' _ _)) (R.add_le_add hre1 (R.le_refl _))
  have hxr2 : R.Le x.re (R.ofQ (s17 + -σc)) := by
    rw [hxre]; exact R.le_trans (R.add_le_add hre2 (R.le_refl _)) (R.le_of_eqv (R.eqv_symm (ofQ_sub' _ _)))
  have habsr : R.Le (R.abs x.re) (R.ofQ ⟨5, 8, by decide⟩) :=
    abs_btw hxr1 hxr2 (by unfold σc Q.Le; decide) (by unfold s17 σc Q.Le; decide)
  -- the imaginary part
  have hxim : R.Eqv x.im (R.ofQ (yC y0c (2 * zKc T - 1) iy)) := by
    rw [hxim']
    refine R.eqv_trans (R.add_respects him (R.eqv_refl _)) (RE.eqv [] (e1 := .add (.const (mq T + yC y0c (2 * zKc T - 1) iy))
      (.neg (.const (mq T)))) (e2 := .const (yC y0c (2 * zKc T - 1) iy)) fun v => ?_)
    simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring
  have habsi : R.Le (R.abs x.im) (R.ofQ (invSucc 3)) :=
    abs_btw (R.le_of_eqv (R.eqv_symm hxim)) (R.le_of_eqv hxim) yC_ge (yC_le hK1 hiy)
  have hn : R.Le (norm x) (R.ofQ (⟨5, 8, by decide⟩ + invSucc 3)) :=
    R.le_trans (R.add_le_add habsr habsi) (R.le_of_eqv (R.eqv_symm (ofQ_add' _ _)))
  have hn0 : R.Le (R.ofQ 0) (R.ofQ (⟨5, 8, by decide⟩ + invSucc 3)) := R.ofQ_le (by unfold Q.Le invSucc; decide)
  have hnorm : R.Le (norm x) (R.ofQ q910 * R.ofQ 1) :=
    R.le_trans hn (cle (a := ⟨5, 8, by decide⟩ + invSucc 3) (b := q910 * 1) (fun _ => rfl) (fun _ => rfl) (by unfold q910 Q.Le invSucc; decide))
  have hnsq : R.Le (R.ofQ (mq 2) * normSq x) (R.ofQ q910 * R.ofQ q910 * R.ofQ cfc) :=
    R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_trans (normSq_le_norm_sq x)
      (rmul_le2 hn hn hn0 (R.add_nn (R.abs_nonneg _) (R.abs_nonneg _)))))
      (cle (a := mq 2 * ((⟨5, 8, by decide⟩ + invSucc 3) * (⟨5, 8, by decide⟩ + invSucc 3))) (b := q910 * q910 * cfc)
        (fun _ => rfl) (fun _ => rfl) (by unfold q910 cfc Q.Le invSucc mq ofInt; decide))
  -- the box conditions for `ctr + x`
  have hS' : R.Le (norm (ctr σc (mq T) + x)) (R.ofQ (mq (T + 6))) := by
    refine R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.add_le_add (R.abs_ofQ_le (c := σc)
      (by unfold σc Q.abs Q.Le; decide)) (abs_ofQ_mq T)) hn) ?_)
    refine cle (a := σc + mq T + (⟨5, 8, by decide⟩ + invSucc 3)) (b := mq (T + 6)) (fun _ => rfl) (fun _ => rfl) ?_
    unfold σc Q.Le; simp only [add_num, add_den, mq, ofInt, invSucc]; omega
  have him_lo : R.Le (-R.ofQ (invSucc 3)) x.im := R.le_trans (R.neg_le_neg habsi) (R.neg_abs_le_self' _)
  have hk' : R.Le (R.ofQ (invSucc 0)) (norm (ctr σc (mq T) + x + -ofR (R.ofQ 1))) := by
    refine R.le_trans ?_ (R.le_trans (R.le_abs_self' _) (abs_im_le _))
    show R.Le (R.ofQ (invSucc 0)) (R.ofQ (mq T) + x.im + -R.ofQ 0)
    refine R.le_trans (cle (a := invSucc 0) (b := mq T + -invSucc 3 + -0) (fun _ => rfl) (fun _ => rfl) ?_)
      (R.add_le_add (R.add_le_add (R.le_refl _) him_lo) (R.le_refl _))
    unfold Q.Le; simp only [add_num, add_den, neg_num, neg_den, mq, ofInt, invSucc, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl]; push_cast; omega
  have hre_lo : R.Le (R.ofQ (σc + (invSucc 1 + -σc))) (ctr σc (mq T) + x).re :=
    R.le_trans (R.le_of_eqv (ofQ_add' _ _)) (R.add_le_add (R.le_refl _) hxr1)
  have hσx : R.Le (R.ofQ 1 + R.ofQ (invSucc 15)) ((ctr σc (mq T) + x).re + R.ofQ (mq 4)) :=
    R.le_trans (cle (a := 1 + invSucc 15) (b := σc + (invSucc 1 + -σc) + mq 4) (fun _ => rfl) (fun _ => rfl)
      (by unfold σc Q.Le invSucc mq ofInt; decide)) (R.add_le_add hre_lo (R.le_refl _))
  have hs1 : ZStrip 1 (ctr σc (mq T) + x) :=
    R.le_trans (R.ofQ_le (by unfold σc Q.Le invSucc; decide)) hre_lo
  have hL := h x hxim hnorm hnsq hS' hk' hσx
  have hP : 1 ≤ (bpA_polyB (zK 7)).c * (T + 8) ^ (bpA_polyB (zK 7)).e := Nat.le_trans (bpA_pos _ _) (zA_le T)
  have hz := inv_div (M := T + 6 + 1) (by omega) hP hL
  refine R.le_of_le_of_eqv hz (norm_respects (eqv_symm ?_))
  exact eqv_trans (zetaC_eqv2 (eqv_symm e_s) hs hS a hs1 hS' ⟨0, hk'⟩) (zetaE_eqv_zetaC hs1 hS' ⟨0, hk'⟩ _)

/-- **The same on the conjugate line** `Im s = −(T + y_C)`. -/
theorem zC_line_conj {T : Nat} (hT : 5 ≤ T) : ∃ iy, iy ≤ zKc T ∧ ∀ s : Cx,
    R.Eqv s.im (-R.ofQ (mq T + yC y0c (2 * zKc T - 1) iy)) → R.Le (R.ofQ (invSucc 1)) s.re → R.Le s.re (R.ofQ s17) →
    ∀ {j S : Nat} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S))) (a : Apart s (ofR (R.ofQ 1))),
      R.Le (R.ofQ (invSucc ((T + 6 + 1) * ((bpA_polyB (zK 7)).c * (T + 8) ^ (bpA_polyB (zK 7)).e) - 1)))
        (norm (zetaC j S s hs hS a)) := by
  obtain ⟨iy, hiy, h⟩ := zC_line hT
  refine ⟨iy, hiy, fun s him hre1 hre2 j S hs hS a => ?_⟩
  have hS' : R.Le (norm (conj s)) (R.ofQ (mq S)) := R.le_of_eqv_of_le (cj_norm s) hS
  have a' : Apart (conj s) (ofR (R.ofQ 1)) :=
    ⟨a.k, R.le_of_le_of_eqv a.bound (R.eqv_symm (R.eqv_trans (norm_respects (eqv_symm (cj_sub1 s))) (cj_norm _)))⟩
  have hσ : R.Le (R.ofQ 1 + R.ofQ (invSucc 15)) (s.re + R.ofQ (mq 4)) :=
    R.le_trans (cle (a := 1 + invSucc 15) (b := invSucc 1 + mq 4) (fun _ => rfl) (fun _ => rfl)
      (by unfold Q.Le invSucc mq ofInt; decide)) (R.add_le_add hre1 (R.le_refl _))
  have hc := h (conj s) (R.eqv_trans (R.neg_respects him) (RE.eqv [] (e1 := .neg (.neg (.const (mq T + yC y0c (2 * zKc T - 1) iy))))
    (e2 := .const (mq T + yC y0c (2 * zKc T - 1) iy)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [neg_num, neg_den]; rw [Int.neg_neg])) hre1 hre2 (j := j) (S := S) hs hS' a'
  exact R.le_of_le_of_eqv hc (zetaC_norm_conj hs hS a hs hS' a' hσ)

/-- **`|ζ| ≥ 1/(z_K + 1)` on `Re s ≥ 9/8`**, any height. -/
theorem zC_right {s : Cx} (h : R.Le (R.ofQ 1 + R.ofQ (invSucc 7)) s.re) {j S : Nat} (hs : ZStrip j s)
    (hS : R.Le (norm s) (R.ofQ (mq S))) (a : Apart s (ofR (R.ofQ 1))) :
    R.Le (R.ofQ (invSucc (zK 7))) (norm (zetaC j S s hs hS a)) :=
  R.le_of_le_of_eqv (zeta_lower h) (norm_respects (zeta_eqv_zetaC h hs hS a))

end Cx

end TDLean.Constructive

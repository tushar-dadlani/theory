/-
  TDLean.Constructive.CxPSZFH -- **W432: a power saving gives a zero-free half-plane**.

  Under `|ψ(n+1) − (n+1)| ≤ C(n+1)^θ` (`PNTPowerSaving θ`, `θ ≥ 0`): on `Re s ≥ θ + 1/(m+1)`, `‖s‖ ≤ S+2`,
  `G′ = −(η + E)G` (`Cx.psi_G_identity`), so `|G′| ≤ B|G|` with `B` explicit; along the horizontal path from
  `s + 2` (where `|G| ≥ 1/12`) to `s`, the discrete Grönwall inequality (`Cx.gronwall`) gives
  `|G(s)| ≥ e^{−4B}/12 − 2/(k+1)`. **`Cx.ps_zfhp`**: `PNTPowerSaving θ ⇒ ZeroFreeHalfPlaneU θ`, uniform on boxes.
  With W404: for rationals `1/2 ≤ θ < 1`, a zero-free half-plane and a power saving are equivalent up to `ε`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPsiODE
import TDLean.Constructive.CxGronwall
import TDLean.Constructive.CxBudgetRest
import TDLean.Constructive.CxZFHPS
import TDLean.Constructive.CxRHMertensHalf
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem neg_of_add_zero {A Y : Cx} (h : Eqv (A + Y) (ofR (R.ofQ 0))) : Eqv A (-Y) :=
  eqv_trans (show Eqv A ((A + Y) + -Y) from ⟨RE.eqv [A.re, Y.re] (e1 := .var 0)
      (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 1))) fun v => by qr2,
    RE.eqv [A.im, Y.im] (e1 := .var 0) (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 1))) fun v => by qr2⟩)
    (eqv_trans (add_respects h (eqv_refl _)) (zero_add' _))

theorem dpz_alg (η e w : Cx) : Eqv (ofR (R.ofQ 0) + (ofR (R.ofQ 1) * η + w * e)) (η + w * e) :=
  eqv_trans (zero_add' _) (add_respects (eqv_trans (mul_comm _ _) (mul_one _)) (eqv_refl _))

/-- The path step: `2 − i/(r+1)`. -/
abbrev qP (r i : Nat) : Q := 2 + -(mq i * invSucc r)

theorem qP_succ (r i : Nat) : Q.Eqv (qP r i + -invSucc r) (qP r (i + 1)) := by
  unfold qP Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
    show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; push_cast; iring

theorem qP_end (r : Nat) : Q.Eqv (qP r (2 * (r + 1))) 0 := by
  unfold qP Q.Eqv mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
    show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl]; push_cast; iring

theorem qP_bounds (r i : Nat) (hi : i ≤ 2 * (r + 1)) : Q.Le 0 (qP r i) ∧ Q.Le (qP r i) 2 := by
  constructor
  · unfold qP Q.Le mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
      show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl]; push_cast; omega
  · exact Q.sub_le_nn (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))

/-- The last inequality: `e^{−4B}/12 − 2/(48E+1) ≥ 1/(24E+1)` for `E = E₁^{4B}`. -/
theorem q_final (X : Nat) (hX : 1 ≤ X) :
    Q.Le (invSucc (24 * X)) (invSucc 11 * invSucc (X - 1) + -(mq 2 * invSucc (48 * X))) := by
  obtain ⟨Y, rfl⟩ : ∃ Y, X = Y + 1 := ⟨X - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; push_cast
  have a1 : (0 : Int) ≤ (Y : Int) := Int.natCast_nonneg Y
  have a2 := Int.mul_nonneg a1 a1
  have a3 := Int.mul_nonneg a2 a1
  iring_nf; iring_nf at a2 a3; omega

theorem path_mem {θ : Q} {m S : Nat} {s : Cx} (hre : R.Le (R.ofQ θ + R.ofQ (invSucc m)) s.re)
    (hS : R.Le (norm s) (R.ofQ (mq S))) {q : Q} (hq0 : Q.Le 0 q) (hq2 : Q.Le q 2) :
    R.Le (R.ofQ θ + R.ofQ (invSucc m)) (s + ofR (R.ofQ q)).re ∧ R.Le (norm (s + ofR (R.ofQ q))) (R.ofQ (mq (S + 2))) := by
  refine ⟨R.le_trans hre (R.le_trans (R.le_of_eqv (RE.eqv [s.re] (e1 := .var 0) (e2 := .add (.var 0) (.const 0))
    fun v => by qr2)) (R.add_le_add (R.le_refl _) (R.ofQ_le hq0))), ?_⟩
  have hq : R.Le (norm (ofR (R.ofQ q))) (R.ofQ 2) :=
    R.le_of_eqv_of_le (norm_ofR _) (R.le_of_eqv_of_le (R.abs_of_nonneg (R.ofQ_le hq0)) (R.ofQ_le hq2))
  exact R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add hS hq) (R.le_of_eqv (RE.eqv []
    (e1 := .add (.const (mq S)) (.const 2)) (e2 := .const (mq (S + 2))) fun _ => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl]; push_cast; iring)))

theorem start_bd {s : Cx} (h0 : R.Le (R.ofQ 0) s.re) {q : Q} (hq : Q.Eqv q 2) {j S : Nat}
    (hs : ZStrip j (s + ofR (R.ofQ q))) (hS : R.Le (norm (s + ofR (R.ofQ q))) (R.ofQ (mq S))) :
    R.Le (R.ofQ (invSucc 11)) (norm (zeta1 j S (s + ofR (R.ofQ q)) hs hS)) := by
  have hre : R.Eqv (s + ofR (R.ofQ q)).re (s.re + R.ofQ 2) := R.add_respects (R.eqv_refl _) (R.ofQ_eqv hq)
  have hz : ZHalf 0 (s + ofR (R.ofQ q)) := by
    refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm hre))
    exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.const (invSucc 0))) (e2 := .add (.const 0) (.const 2))
      fun _ => by simp only [RE.ev]; unfold Q.Eqv invSucc; decide)) (R.add_le_add h0 (R.le_refl _))
  have hk : R.Le (R.ofQ 1) (norm (s + ofR (R.ofQ q) + -ofR (R.ofQ 1))) := by
    refine R.le_trans ?_ (R.le_trans (R.le_abs_self' _) (abs_re_le _))
    show R.Le _ ((s + ofR (R.ofQ q)).re + -R.ofQ 1)
    refine R.le_trans ?_ (R.add_le_add (R.le_of_eqv (R.eqv_symm hre)) (R.le_refl _))
    exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .add (.add (.const 0) (.const 2)) (.neg (.const 1)))
      fun _ => by simp only [RE.ev]; unfold Q.Eqv; decide)) (R.add_le_add (R.add_le_add h0 (R.le_refl _)) (R.le_refl _))
  exact R.le_trans (R.ofQ_le q_twelve) (right_case hz hk hs hS)

/-- **A power saving gives a uniformly zero-free half-plane.** -/
theorem ps_zfhp {θ : Q} (h0θ : Q.Le 0 θ) (hP : PNTPowerSaving (R.ofQ θ)) : ZeroFreeHalfPlaneU (R.ofQ θ) := fun m S => by
  obtain ⟨C, hC⟩ := hP
  have h0 : R.Le (R.ofQ 0) (R.ofQ θ) := R.ofQ_le h0θ
  have hPb : CBnd cψ (R.ofQ θ) C := fun n => R.le_of_eqv_of_le (norm_ofR _) (hC n)
  have mdz : ∀ z, (R.Le (R.ofQ θ + R.ofQ (invSucc m)) z.re ∧ R.Le (norm z) (R.ofQ (mq (S + 2)))) →
      MDom (R.ofQ θ) (4 * m + 3) (4 * m + 3) (S + 2 + 3) z := fun z hz => mD_of hz.1 hz.2
  have hDe : ∀ {a b : Cx}, Eqv a b → (R.Le (R.ofQ θ + R.ofQ (invSucc m)) a.re ∧ R.Le (norm a) (R.ofQ (mq (S + 2)))) →
      (R.Le (R.ofQ θ + R.ofQ (invSucc m)) b.re ∧ R.Le (norm b) (R.ofQ (mq (S + 2)))) := fun h ha =>
    ⟨R.le_trans ha.1 (R.le_of_eqv h.1), R.le_of_eqv_of_le (norm_respects (eqv_symm h)) ha.2⟩
  obtain ⟨ω, hdE⟩ := zeta1_hasDerivE (4 * m + 3) (S + 2 + 3)
  have hd := hasDerivOnD_mono (D' := fun z => R.Le (R.ofQ θ + R.ofQ (invSucc m)) z.re ∧ R.Le (norm z) (R.ofQ (mq (S + 2))))
    (fun z hz => md_edom h0 (mdz z hz)) hdE
  -- `|G′| ≤ B|G|`
  have hB : ∀ z hz, R.Le (norm (ofR (R.ofQ 0) + (ofR (R.ofQ 1) * eta (4 * m + 3) (S + 2 + 3) z (md_edom h0 (mdz z hz)).1
      (md_edom h0 (mdz z hz)).2 + (z + -ofR (R.ofQ 1)) * etaD (4 * m + 3) (S + 2 + 3) z (md_edom h0 (mdz z hz)).1
        (md_edom h0 (mdz z hz)).2)))
      (R.ofQ (mq (etaB (4 * m + 3) (S + 2 + 3) + (C * dKm (S + 2 + 3) * (4 * m + 3 + 2) + 2))) *
        norm (zeta1 (4 * m + 3) (S + 2 + 3) z (md_edom h0 (mdz z hz)).1 (md_edom h0 (mdz z hz)).2)) := fun z hz => by
    have idt := psi_G_identity hPb h0 (L := m) (S := S + 2) hz.1 hz.2 (mdz z hz)
    have e := neg_of_add_zero idt
    refine R.le_trans (R.le_of_eqv (norm_respects (eqv_trans (dpz_alg _ _ _) e))) (R.le_trans (R.le_of_eqv (norm_neg _))
      (R.le_trans (norm_mul_le _ _) (R.mul_le_mul_nonneg (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add
        (eta_norm_le _ _) (dLim_bd _)) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq (etaB (4 * m + 3) (S + 2 + 3))))
          (.const (mq (C * dKm (S + 2 + 3) * (4 * m + 3 + 2) + 2))))
          (e2 := .const (mq (etaB (4 * m + 3) (S + 2 + 3) + (C * dKm (S + 2 + 3) * (4 * m + 3 + 2) + 2)))) fun _ => by
            simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den]; push_cast; iring))))
        (norm_nonneg _))))
  generalize etaB (4 * m + 3) (S + 2 + 3) + (C * dKm (S + 2 + 3) * (4 * m + 3 + 2) + 2) = B at hB
  refine ⟨24 * E1 ^ (4 * B), fun j S' s hs hS' hS hre => ?_⟩
  have hs0 : R.Le (R.ofQ 0) s.re :=
    R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun _ => by qr2))
      (R.add_le_add h0 (R.ofQ_le (invSucc_nonneg m)))) hre
  -- the path from `s + 2` to `s`
  have hp : ∀ i, i ≤ 2 * (ω (48 * E1 ^ (4 * B)) + 2 * B + 1) →
      (R.Le (R.ofQ θ + R.ofQ (invSucc m)) (s + ofR (R.ofQ (qP (ω (48 * E1 ^ (4 * B)) + 2 * B) i))).re ∧
        R.Le (norm (s + ofR (R.ofQ (qP (ω (48 * E1 ^ (4 * B)) + 2 * B) i)))) (R.ofQ (mq (S + 2)))) := fun i hi =>
    path_mem hre hS (qP_bounds _ i hi).1 (qP_bounds _ i hi).2
  have hst : ∀ i, i < 2 * (ω (48 * E1 ^ (4 * B)) + 2 * B + 1) →
      Eqv (s + ofR (R.ofQ (qP (ω (48 * E1 ^ (4 * B)) + 2 * B) i)) + ofR (R.ofQ (-invSucc (ω (48 * E1 ^ (4 * B)) + 2 * B))))
        (s + ofR (R.ofQ (qP (ω (48 * E1 ^ (4 * B)) + 2 * B) (i + 1)))) := fun i _ =>
    ⟨R.eqv_trans (RE.eqv [s.re] (e1 := .add (.add (.var 0) (.const (qP (ω (48 * E1 ^ (4 * B)) + 2 * B) i)))
        (.const (-invSucc (ω (48 * E1 ^ (4 * B)) + 2 * B))))
        (e2 := .add (.var 0) (.const (qP (ω (48 * E1 ^ (4 * B)) + 2 * B) i + -invSucc (ω (48 * E1 ^ (4 * B)) + 2 * B))))
        fun v => by qr2) (R.add_respects (R.eqv_refl _) (R.ofQ_eqv (qP_succ _ i))),
     RE.eqv [s.im] (e1 := .add (.add (.var 0) (.const 0)) (.const 0)) (e2 := .add (.var 0) (.const 0)) fun v => by qr2⟩
  have hrk : ω (48 * E1 ^ (4 * B)) ≤ ω (48 * E1 ^ (4 * B)) + 2 * B := Nat.le_add_right _ _
  have hrB : 2 * B ≤ ω (48 * E1 ^ (4 * B)) + 2 * B + 1 := by omega
  generalize hr : ω (48 * E1 ^ (4 * B)) + 2 * B = r at hp hst hrk hrB
  have hnh : R.Le (norm (ofR (R.ofQ (-invSucc r)))) (R.ofQ (invSucc r)) :=
    R.le_of_eqv_of_le (norm_ofR _) (R.abs_le_of_both (R.ofQ_le (Q.le_trans (Q.neg_le_neg' (invSucc_nonneg r))
      (Q.le_trans (by decide : Q.Le (-0) 0) (invSucc_nonneg r)))) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (-invSucc r)))
        (e2 := .const (invSucc r)) fun _ => by qr2)))
  have hh : R.Le (norm (ofR (R.ofQ (-invSucc r)))) (R.ofQ (invSucc (ω (48 * E1 ^ (4 * B))))) :=
    R.le_trans hnh (R.ofQ_le (invSucc_anti hrk))
  have hB0 : R.Le (R.ofQ 0) (R.ofQ (mq B)) := R.ofQ_le (ofInt_nonneg _)
  have hhB : R.Le (norm (ofR (R.ofQ (-invSucc r))) * R.ofQ (mq B)) (R.ofQ (invSucc 1)) := by
    refine R.le_trans (R.mul_le_mul_nonneg hnh hB0) (R.le_trans (R.le_of_eqv (ofQ_mulE _ _)) (R.ofQ_le ?_))
    unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; omega
  have hq0 : Q.Eqv (qP r 0) 2 := by
    unfold qP Q.Eqv mq ofInt; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
      show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; push_cast; iring
  have ha := start_bd hs0 hq0 (md_edom h0 (mdz _ (hp 0 (Nat.zero_le _)))).1 (md_edom h0 (mdz _ (hp 0 (Nat.zero_le _)))).2
  have gr := gronwall (D := fun z => R.Le (R.ofQ θ + R.ofQ (invSucc m)) z.re ∧ R.Le (norm z) (R.ofQ (mq (S + 2))))
    hDe hd (fun a b _ _ h => zeta1_resp _ _ _ _ h) hB0 hB (fun i => s + ofR (R.ofQ (qP r i))) hp
    (ofR (R.ofQ (-invSucc r))) hst (48 * E1 ^ (4 * B)) hh hhB (R.ofQ_le (invSucc_nonneg 11)) ha
    (2 * (r + 1)) (Nat.le_refl _)
  -- the numbers
  have hNh : R.Le (R.ofQ (mq (2 * (r + 1))) * norm (ofR (R.ofQ (-invSucc r)))) (R.ofQ 2) :=
    R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hnh) (R.le_of_eqv (R.eqv_trans (ofQ_mulE _ _)
      (R.ofQ_eqv (by unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl]; push_cast; iring))))
  have hn0 := norm_nonneg (ofR (R.ofQ (-invSucc r)))
  generalize norm (ofR (R.ofQ (-invSucc r))) = u at hnh hh hhB gr hNh hn0
  have hX : R.Le (R.ofQ (invSucc 11) * R.ofQ (invSucc (E1 ^ (4 * B) - 1)))
      (R.ofQ (invSucc 11) * R.exp (-(R.ofQ 2 * (R.ofQ (mq (2 * (r + 1))) * (u * R.ofQ (mq B)))))) := by
    refine R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 11)) (R.le_trans (exp_neg_ge _) (R.exp_mono (R.neg_le_neg ?_)))
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (mq (2 * (r + 1))), u, R.ofQ (mq B)]
      (e1 := .mul (.const 2) (.mul (.var 0) (.mul (.var 1) (.var 2))))
      (e2 := .mul (.mul (.const 2) (.var 2)) (.mul (.var 0) (.var 1))) fun v => by qr2)) ?_
    refine R.le_trans (R.mul_le_mul_left' (R.mul_nonneg (R.ofQ_le (by decide)) hB0) hNh) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .mul (.mul (.const 2) (.const (mq B))) (.const 2)) (e2 := .const (mq (4 * B))) fun _ => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, show (2 : Q).num = 2 from rfl,
        show (2 : Q).den = 1 from rfl]; push_cast; iring
  have hY : R.Le (-(R.ofQ (mq 2) * R.ofQ (invSucc (48 * E1 ^ (4 * B)))))
      (-(R.ofQ (mq (2 * (r + 1))) * (u * R.ofQ (invSucc (48 * E1 ^ (4 * B)))))) := by
    refine R.neg_le_neg (R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (mq (2 * (r + 1))), u, R.ofQ (invSucc (48 * E1 ^ (4 * B)))]
      (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) fun v => by qr2))
      (R.mul_le_mul_nonneg (R.le_trans hNh (R.le_of_eqv (RE.eqv [] (e1 := .const 2) (e2 := .const (mq 2)) fun _ => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; decide))) (R.ofQ_le (invSucc_nonneg _))))
  have hE1 : 1 ≤ E1 ^ (4 * B) := Nat.one_le_pow _ _ (Nat.le_add_left 1 eN1)
  have hfin := R.le_trans (R.le_trans (R.ofQ_le (q_final _ hE1)) (R.le_of_eqv (RE.eqv []
    (e1 := .const (invSucc 11 * invSucc (E1 ^ (4 * B) - 1) + -(mq 2 * invSucc (48 * E1 ^ (4 * B)))))
    (e2 := .add (.mul (.const (invSucc 11)) (.const (invSucc (E1 ^ (4 * B) - 1))))
      (.neg (.mul (.const (mq 2)) (.const (invSucc (48 * E1 ^ (4 * B))))))) fun _ => Q.eqv_refl _)))
    (R.le_trans (R.add_le_add hX hY) gr)
  refine R.le_trans hfin (R.le_of_eqv (norm_respects (zeta1_resp _ _ _ _ ?_)))
  exact ⟨R.eqv_trans (R.add_respects (R.eqv_refl _) (R.ofQ_eqv (qP_end r)))
      (RE.eqv [s.re] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun v => by qr2),
    RE.eqv [s.im] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun v => by qr2⟩

/-- **RH ⇔ `ψ(x) = x + O(x^{1/2+ε})` for every `ε`** (uniform form of RH). -/
theorem rh_iff_ps : RiemannHypothesisU ↔ ∀ m : Nat, PNTPowerSaving (R.ofQ (invSucc 1 + invSucc m)) := by
  constructor
  · intro h m
    have hz := rhU_zfhpU h
    have hθ : Q.Lt (invSucc 1) (invSucc 1 + invSucc (m + 2)) := by
      unfold Q.Lt invSucc; simp only [add_num, add_den]; push_cast; iring_nf; omega
    have hθ1 : Q.Lt (invSucc 1 + invSucc (m + 2)) 1 := by
      unfold Q.Lt invSucc; simp only [add_num, add_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; push_cast; iring_nf; omega
    exact pns_mono (zfh_power_saving hz (Q.le_refl _) hθ hθ1) (Q.add_le_add (Q.le_refl _) (invSucc_anti (by omega)))
  · intro h
    refine zfhp_rhU fun m S => ?_
    obtain ⟨k, hk⟩ := ps_zfhp (θ := invSucc 1 + invSucc (2 * m + 1))
      (Q.add_nonneg (invSucc_nonneg _) (invSucc_nonneg _)) (h (2 * m + 1)) (2 * m + 1) S
    refine ⟨k, fun j S' s hs hS' hS hre => hk j S' s hs hS' hS (R.le_trans ?_ hre)⟩
    exact R.le_of_eqv (R.eqv_trans (R.add_respects (R.eqv_symm (ofQ_add' _ _)) (R.eqv_refl _))
      (R.eqv_trans (R.eqv_symm (ofQ_add' _ _)) (R.eqv_trans (R.ofQ_eqv (q_half_split m)) (ofQ_add' _ _))))

end Cx

end TDLean.Constructive

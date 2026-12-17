/-
  TDLean.Constructive.CxEllWp -- **C3-5: `℘ = ϖ_θ²·X` with `κ = 0`**, choice-free.

  With `ζ_H = Cx.zH` (the split Weierstrass zeta series), `℘ := −ζ_H′` where `ζ_H′ = Cx.hsA`
  (`CxSplitH3.zH_hasDeriv`), `X = θ₃(πz)²/θ₁(πz)²` (`Cx.ellXN`/`Cx.ellXD`) and `ϖ_θ = π·θ₁′(0)/θ₃(0)`:
  * **`Cx.ewp_hsA_rate`**: `ζ_H′` does not depend on the rate `k` of `LA k z`;
  * **`Cx.ewp_dlink`** (the link, differentiated): off the lattice,
      `πθ₁′(πz)·(ζ_H(z) − πz) + θ₁(πz)·(ζ_H′(z) − π) = π²θ₁″(πz)`;
    both sides of the multiplied link `θ₁(πz)(ζ_H − πz) = πθ₁′(πz)` (`Cx.lnkD_zero`) are differentiated on
    `LAB (2k+1) (‖z‖+1)` (product rule, `zHm_der`), and derivatives of functions that agree on a set
    containing `z + 1/(M+1)` for all large `M` agree (`Cx.ewp_unique`);
  * **`Cx.ewp_Z1`** (`Z₁′ = ζ_H′/π² − 1/π`, multiplied): `θ₁(πz)²(ζ_H′ − π) = π²(θ₁θ₁″ − θ₁′²)(πz)`;
  * **`Cx.ell_wp`** (with the Wronskian `Cx.ell_A5` and `κ = 0`, `Cx.ell_kappa`):
      `θ₃(0)²·(−ζ_H′(z))·θ₁(πz)² = (π·θ₁′(0))²·θ₃(πz)²`,
    i.e. `℘ = ϖ_θ²·X`, the constant `κ` in `℘ = ϖ_θ²X + κ` being `0`;
  * **`Cx.ell_wp_val`**: the value form `−ζ_H′(z) = (π·θ₁′(0)·θ₃(0)⁻¹)²·X(z)` given an inverse of `θ₁(πz)²`
    (`θ₃(0)` is apart from `0` by `Cx.dth3_re`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEllLink
import TDLean.Constructive.CxEllWr
import TDLean.Constructive.CxEllSpecial
import TDLean.Constructive.CxEllX2
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace Cx

/-! ## `ζ_H′` does not depend on the rate -/

/-- **`ζ_H′ = hsA` does not depend on the rate or the proof.** -/
theorem ewp_hsA_rate {k k' : Nat} (z : Cx) (hz : LA k z) (hz' : LA k' z) : Eqv (hsA k z hz) (hsA k' z hz') := by
  unfold hsA gsAs
  refine add_respects (LS2_congr _ _ fun a b => ?_) (eqv_refl _)
  have e := sh_inv_resp (eqv_refl (z + lgm a b)) ⟨k, hz a b⟩ ⟨k', hz' a b⟩
  exact mul_respects (eqv_refl _) (add_respects (neg_respects (mul_respects (eqv_refl _) e))
    (neg_respects (mul_respects e e)))

/-! ## Uniqueness of derivatives on a set -/

/-- **Derivatives of functions that agree on `D` agree** at a point `p` with `p + 1/(M+1) ∈ D` for large `M`. -/
theorem ewp_unique {D : Cx → Prop} {F1 F2 G1 G2 : (z : Cx) → D z → Cx} {ω1 ω2 : Nat → Nat}
    (d1 : HasDerivOnD D F1 G1 ω1) (d2 : HasDerivOnD D F2 G2 ω2) (hF : ∀ x hx, Eqv (F1 x hx) (F2 x hx))
    {p : Cx} (hp : D p) {M0 : Nat} (hpM : ∀ M, M0 ≤ M → D (p + ofR (R.ofQ (invSucc M)))) :
    Eqv (G1 p hp) (G2 p hp) := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 2) fun k => ?_)
  have hph := hpM (ω1 k + ω2 k + M0) (Nat.le_add_left _ _)
  have hn : ∀ m, m ≤ ω1 k + ω2 k + M0 → R.Le (norm (ofR (R.ofQ (invSucc (ω1 k + ω2 k + M0))))) (R.ofQ (invSucc m)) :=
    fun m hm => R.le_of_eqv_of_le (norm_ofR _) (R.le_of_eqv_of_le (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg _)))
      (R.ofQ_le (invSucc_anti hm)))
  have r := deriv_unique_core (d1 k p _ hp hph (hn _ (by omega)))
    (d2 k p _ hp hph (hn _ (by omega))) (hF _ _) (hF _ _)
  exact R.le_trans r (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc k + invSucc k))
    (e2 := .add (.const 0) (.const (ofInt ((2 : Nat) : Int) * invSucc k))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring))

theorem ewp_near (z : Cx) {M T : Nat} (h : T ≤ M) :
    R.Le (norm (z + -(z + ofR (R.ofQ (invSucc M))))) (R.ofQ (invSucc T)) :=
  R.le_of_eqv_of_le (norm_respects (CE.eqv [z, ofR (R.ofQ (invSucc M))] (e1 := .add (.var 0) (.neg (.add (.var 0) (.var 1))))
    (e2 := .neg (.var 1)) (fun v => by cering) (fun v => by cering)))
    (R.le_of_eqv_of_le (norm_neg _) (R.le_of_eqv_of_le (norm_ofR _) (R.le_of_eqv_of_le
      (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg _))) (R.ofQ_le (invSucc_anti h)))))

/-! ## The derivative of the multiplied link -/

/-- `θ₁″(πz)`. -/
abbrev lnkTdd (z : Cx) : Cx := ellTh1dd (ofR R.pi * z)

theorem ewp_link_alg {A L : Cx} (h : Eqv (A + -L) (ofR (R.ofQ 0))) : Eqv A L :=
  eqv_trans (CE.eqv [A, L] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1))
    (fun v => by cering) (fun v => by cering)) (eqv_trans (add_respects h (eqv_refl _)) (zero_add' _))

/-- **The link, multiplied**: `θ₁(πz)(ζ_H(z) − πz) = πθ₁′(πz)` off the lattice. -/
theorem ewp_link (k : Nat) (z : Cx) (hz : LA k z) :
    Eqv (lnkT z * (zH k z hz + -(ofR R.pi * z))) (ofR R.pi * lnkTd z) :=
  ewp_link_alg (lnkD_zero k z hz)

/-- `θ₁(πz)` has the derivative `πθ₁′(πz)` on every set of bounded points. -/
theorem ewp_dT (k B : Nat) :
    HasDerivOnD (LAB k B) (fun x _ => lnkT x) (fun x _ => ofR R.pi * lnkTd x) (lnkTEnt.ω B) :=
  hd_congrD (hd_mono (D1 := LAB k B) (fun _ h => lnk_lab_ball h) (lnkTEnt.der B)) (fun _ _ => eqv_refl _)
    fun x _ => eqv_trans (mul_comm _ _) (mul_respects (eqv_refl _) (ellTh1d_congr (lnk_sc0 x)))

/-- `θ₁′(πz)` has the derivative `πθ₁″(πz)`. -/
theorem ewp_dTd (k B : Nat) :
    HasDerivOnD (LAB k B) (fun x _ => lnkTd x) (fun x _ => ofR R.pi * lnkTdd x) (lnkTdEnt.ω B) :=
  hd_congrD (hd_mono (D1 := LAB k B) (fun _ h => lnk_lab_ball h) (lnkTdEnt.der B)) (fun _ _ => eqv_refl _)
    fun x _ => eqv_trans (mul_comm _ _) (mul_respects (eqv_refl _) (ellTh1dd_congr (lnk_sc0 x)))

/-- **The link, differentiated**: `πθ₁′(πz)(ζ_H − πz) + θ₁(πz)(ζ_H′ − π) = π²θ₁″(πz)` off the lattice. -/
theorem ewp_dlink (k : Nat) (z : Cx) (hz : LA k z) :
    Eqv (ofR R.pi * lnkTd z * (zH k z hz + -(ofR R.pi * z)) + lnkT z * (hsA k z hz + -ofR R.pi))
      (ofR R.pi * (ofR R.pi * lnkTdd z)) := by
  have bT : ∀ x (hx : LAB (2 * k + 1) (cxM z + 1) x), R.Le (norm (lnkT x)) (R.ofQ (mq (lnkTEnt.B (cxM z + 1)))) :=
    fun x hx => lnkTEnt.bF _ x hx.2
  have bT' : ∀ x (hx : LAB (2 * k + 1) (cxM z + 1) x),
      R.Le (norm (ofR R.pi * lnkTd x)) (R.ofQ (mq (4 * lnkTdEnt.B (cxM z + 1)))) :=
    fun x hx => bd_mul sh3_pi_le (lnkTdEnt.bF _ x hx.2)
  have bZ : ∀ x (hx : LAB (2 * k + 1) (cxM z + 1) x), R.Le (norm (zH (2 * k + 1) x hx.1 + -(ofR R.pi * x)))
      (R.ofQ (mq (lnkZB (2 * k + 1) (cxM z + 1) + 4 * (cxM z + 1)))) :=
    fun x hx => bd_add (zH_bdB _ hx.2 hx.1) (bd_neg (bd_mul sh3_pi_le hx.2))
  have bZ' : ∀ x (hx : LAB (2 * k + 1) (cxM z + 1) x), R.Le (norm (hsA (2 * k + 1) x hx.1 + -ofR R.pi))
      (R.ofQ (mq (lnkAB (2 * k + 1) (cxM z + 1) + 4))) :=
    fun x hx => bd_add (hsA_bdB _ hx.2 hx.1) (bd_neg sh3_pi_le)
  obtain ⟨ωZ, dZ⟩ := zHm_der (2 * k + 1) (cxM z + 1)
  have d1 := mulD (ewp_dT (2 * k + 1) (cxM z + 1)) dZ bT bT' bZ bZ'
  have d2 := ell_hdC (ewp_dTd (2 * k + 1) (cxM z + 1)) (ofR R.pi) sh3_pi_le
  have hzD : LAB (2 * k + 1) (cxM z + 1) z :=
    ⟨la_mono hz (by omega), R.le_trans (norm_le_cxM z) (R.ofQ_le (lnk_mqle _))⟩
  have hpM : ∀ M, 2 * k + 1 ≤ M → LAB (2 * k + 1) (cxM z + 1) (z + ofR (R.ofQ (invSucc M))) := fun M hM =>
    ⟨la_near hz (ewp_near z hM), lnk_norm_near (norm_le_cxM z) (ewp_near z (Nat.le_refl M))⟩
  have U := ewp_unique d1 d2 (fun x hx => ewp_link (2 * k + 1) x hx.1) hzD hpM
  refine eqv_trans (add_respects (mul_respects (eqv_refl _) (add_respects (zH_congr (eqv_refl z) hz hzD.1)
    (eqv_refl _))) (mul_respects (eqv_refl _) (add_respects (ewp_hsA_rate z hz hzD.1) (eqv_refl _)))) ?_
  exact U

/-! ## `Z₁′` and the Wronskian -/

/-- Three hypotheses, one linear combination. -/
theorem ewp_lc2 {X Y L1 R1 L2 R2 c1 c2 : Cx} (h1 : Eqv L1 R1) (h2 : Eqv L2 R2)
    (e : Eqv X (Y + (c1 * (L1 + -R1) + c2 * (L2 + -R2)))) : Eqv X Y := by
  refine eqv_trans e (eqv_trans (add_respects (eqv_refl _) (add_respects
    (mul_respects (eqv_refl _) (add_respects h1 (eqv_refl _))) (mul_respects (eqv_refl _) (add_respects h2 (eqv_refl _))))) ?_)
  exact CE.eqv [Y, c1, c2, R1, R2] (e1 := .add (.var 0) (.add (.mul (.var 1) (.add (.var 3) (.neg (.var 3))))
      (.mul (.var 2) (.add (.var 4) (.neg (.var 4)))))) (e2 := .var 0) (fun v => by cering) (fun v => by cering)

theorem ewp_lc3 {X Y L1 R1 L2 R2 L3 R3 c1 c2 c3 : Cx} (h1 : Eqv L1 R1) (h2 : Eqv L2 R2) (h3 : Eqv L3 R3)
    (e : Eqv X (Y + (c1 * (L1 + -R1) + c2 * (L2 + -R2) + c3 * (L3 + -R3)))) : Eqv X Y := by
  refine eqv_trans e (eqv_trans (add_respects (eqv_refl _) (add_respects (add_respects
    (mul_respects (eqv_refl _) (add_respects h1 (eqv_refl _))) (mul_respects (eqv_refl _) (add_respects h2 (eqv_refl _))))
    (mul_respects (eqv_refl _) (add_respects h3 (eqv_refl _))))) ?_)
  exact CE.eqv [Y, c1, c2, c3, R1, R2, R3] (e1 := .add (.var 0) (.add (.add (.mul (.var 1) (.add (.var 4) (.neg (.var 4))))
      (.mul (.var 2) (.add (.var 5) (.neg (.var 5))))) (.mul (.var 3) (.add (.var 6) (.neg (.var 6))))))
    (e2 := .var 0) (fun v => by cering) (fun v => by cering)

/-- `T²(A − P) = P²(T·T″ − T′²)` from the link `TZ = PT′` and its derivative `PT′Z + T(A − P) = P²T″`. -/
theorem ewp_Z1_alg {P T Td Tdd Zm A : Cx} (h1 : Eqv (T * Zm) (P * Td))
    (h2 : Eqv (P * Td * Zm + T * (A + -P)) (P * (P * Tdd))) :
    Eqv (T * T * (A + -P)) (P * P * (T * Tdd + -(Td * Td))) :=
  ewp_lc2 h1 h2 (c1 := -(P * Td)) (c2 := T) (CE.eqv [P, T, Td, Tdd, Zm, A]
    (e1 := .mul (.mul (.var 1) (.var 1)) (.add (.var 5) (.neg (.var 0))))
    (e2 := .add (.mul (.mul (.var 0) (.var 0)) (.add (.mul (.var 1) (.var 3)) (.neg (.mul (.var 2) (.var 2)))))
      (.add (.mul (.neg (.mul (.var 0) (.var 2))) (.add (.mul (.var 1) (.var 4)) (.neg (.mul (.var 0) (.var 2)))))
        (.mul (.var 1) (.add (.add (.mul (.mul (.var 0) (.var 2)) (.var 4)) (.mul (.var 1) (.add (.var 5) (.neg (.var 0)))))
          (.neg (.mul (.var 0) (.mul (.var 0) (.var 3))))))))
    (fun v => by cering) (fun v => by cering))

/-- **`Z₁′` in terms of `ζ_H′`** (multiplied): `θ₁(πz)²(ζ_H′(z) − π) = π²(θ₁θ₁″ − θ₁′²)(πz)`. -/
theorem ewp_Z1 (k : Nat) (z : Cx) (hz : LA k z) :
    Eqv (lnkT z * lnkT z * (hsA k z hz + -ofR R.pi))
      (ofR R.pi * ofR R.pi * (lnkT z * lnkTdd z + -(lnkTd z * lnkTd z))) :=
  ewp_Z1_alg (ewp_link k z hz) (ewp_dlink k z hz)

/-- The final algebra: from `T²(A − P) = P²(TT″ − T′²)`, the Wronskian and `κ = 0`. -/
theorem ewp_wp_alg {P T Td Tdd A S S2 U t1 : Cx}
    (ha : Eqv (T * T * (A + -P)) (P * P * (T * Tdd + -(Td * Td))))
    (h3 : Eqv (S * S * (T * Tdd + -(Td * Td))) (T * T * (S * S2) + -(U * U * (t1 * t1))))
    (h4 : Eqv (P * S2) (-S)) :
    Eqv (S * S * (-A) * (T * T)) (P * t1 * (P * t1) * (U * U)) :=
  ewp_lc3 ha h3 h4 (c1 := -(S * S)) (c2 := -(P * P)) (c3 := -(P * S * (T * T))) (CE.eqv [P, T, Td, Tdd, A, S, S2, U, t1]
    (e1 := .mul (.mul (.mul (.var 5) (.var 5)) (.neg (.var 4))) (.mul (.var 1) (.var 1)))
    (e2 := .add (.mul (.mul (.mul (.var 0) (.var 8)) (.mul (.var 0) (.var 8))) (.mul (.var 7) (.var 7)))
      (.add (.add
        (.mul (.neg (.mul (.var 5) (.var 5))) (.add (.mul (.mul (.var 1) (.var 1)) (.add (.var 4) (.neg (.var 0))))
          (.neg (.mul (.mul (.var 0) (.var 0)) (.add (.mul (.var 1) (.var 3)) (.neg (.mul (.var 2) (.var 2))))))))
        (.mul (.neg (.mul (.var 0) (.var 0))) (.add (.mul (.mul (.var 5) (.var 5)) (.add (.mul (.var 1) (.var 3))
          (.neg (.mul (.var 2) (.var 2)))))
          (.neg (.add (.mul (.mul (.var 1) (.var 1)) (.mul (.var 5) (.var 6)))
            (.neg (.mul (.mul (.var 7) (.var 7)) (.mul (.var 8) (.var 8)))))))))
        (.mul (.neg (.mul (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 1))))
          (.add (.mul (.var 0) (.var 6)) (.neg (.neg (.var 5)))))))
    (fun v => by cering) (fun v => by cering))

/-! ## `℘ = ϖ_θ²·X` -/

/-- **`℘ = ϖ_θ²·X` with `κ = 0` (route C, C3-5)**, multiplied out: off the lattice `ℤ[i]`,
`θ₃(0)²·(−ζ_H′(z))·θ₁(πz)² = (π·θ₁′(0))²·θ₃(πz)²`. -/
theorem ell_wp (k : Nat) (z : Cx) (hz : LA k z) :
    Eqv (ellTh3 (ofR (R.ofQ 0)) * ellTh3 (ofR (R.ofQ 0)) * (-hsA k z hz) * ellXD z)
      (ofR R.pi * ellTh1d (ofR (R.ofQ 0)) * (ofR R.pi * ellTh1d (ofR (R.ofQ 0))) * ellXN z) :=
  ewp_wp_alg (ewp_Z1 k z hz) (ell_A5 (ofR R.pi * z)) ell_kappa

theorem ewp_val_alg {S A P t1 U T V W : Cx} (hW : Eqv (S * W) (ofR (R.ofQ 1))) (hV : Eqv (T * V) (ofR (R.ofQ 1)))
    (h : Eqv (S * (-A) * T) (P * t1 * (P * t1) * U)) :
    Eqv (-A) (P * t1 * (P * t1) * W * (U * V)) := by
  have e1 : Eqv (-A) ((S * W) * (-A) * (T * V)) :=
    eqv_trans (CE.eqv [A] (e1 := .neg (.var 0)) (e2 := .mul (.mul (.const 1) (.neg (.var 0))) (.const 1))
      (fun v => by cering) (fun v => by cering))
      (eqv_symm (mul_respects (mul_respects hW (eqv_refl _)) hV))
  refine eqv_trans e1 (eqv_trans (CE.eqv [S, W, A, T, V] (e1 := .mul (.mul (.mul (.var 0) (.var 1))
      (.neg (.var 2))) (.mul (.var 3) (.var 4)))
    (e2 := .mul (.mul (.var 1) (.var 4)) (.mul (.mul (.var 0) (.neg (.var 2))) (.var 3)))
    (fun v => by cering) (fun v => by cering)) (eqv_trans (mul_respects (eqv_refl _) h) ?_))
  exact CE.eqv [W, V, P, t1, U] (e1 := .mul (.mul (.var 0) (.var 1))
      (.mul (.mul (.mul (.var 2) (.var 3)) (.mul (.var 2) (.var 3))) (.var 4)))
    (e2 := .mul (.mul (.mul (.mul (.var 2) (.var 3)) (.mul (.var 2) (.var 3))) (.var 0))
      (.mul (.var 4) (.var 1))) (fun v => by cering) (fun v => by cering)

/-- **`℘ = ϖ_θ²·X`, value form**: given an inverse `W` of `θ₃(0)` and an inverse `V` of `θ₁(πz)²`,
`−ζ_H′(z) = (π·θ₁′(0)·W)²·(θ₃(πz)²·V)`. -/
theorem ell_wp_val (k : Nat) (z : Cx) (hz : LA k z) {W V : Cx}
    (hW : Eqv (ellTh3 (ofR (R.ofQ 0)) * W) (ofR (R.ofQ 1))) (hV : Eqv (ellXD z * V) (ofR (R.ofQ 1))) :
    Eqv (-hsA k z hz) (ofR R.pi * ellTh1d (ofR (R.ofQ 0)) * W * (ofR R.pi * ellTh1d (ofR (R.ofQ 0)) * W) * (ellXN z * V)) := by
  have hW2 : Eqv (ellTh3 (ofR (R.ofQ 0)) * ellTh3 (ofR (R.ofQ 0)) * (W * W)) (ofR (R.ofQ 1)) :=
    eqv_trans (CE.eqv [ellTh3 (ofR (R.ofQ 0)), W] (e1 := .mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))
      (e2 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) (fun v => by cering) (fun v => by cering))
      (eqv_trans (mul_respects hW hW) (mul_one_eqv _))
  have e := ewp_val_alg hW2 hV (ell_wp k z hz)
  refine eqv_trans e ?_
  exact CE.eqv [ofR R.pi * ellTh1d (ofR (R.ofQ 0)), W, ellXN z, V]
    (e1 := .mul (.mul (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.var 2) (.var 3)))
    (e2 := .mul (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) (.mul (.var 2) (.var 3)))
    (fun v => by cering) (fun v => by cering)

end Cx

end TDLean.Constructive

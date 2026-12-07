import TDLean.Millennium.BSDQRecip

/-!
# Quartic twists: `a_p(y² = x³ − Dx) = 2 Re(conj((D/π)₄) π)` for every `D`, choice-free

For every integer `D` and every prime `p`, with `W_D : y² = x³ − Dx` (`WD D`):

* `ap_WD_phi`: `a_p = −φ(−D)` (Jacobsthal sum `φ(c) = Σ_x (x(x² + c)/p)`);
* **`ap_WD_cong`**: `a_p(W_D) ≡ a_p(W₃₂) D^m (mod p)` for `p = 4m + 1` (`φ(c) ≡ −C(2m, m) c^m`);
* **`ap_WD_pin`**: for `p ∤ D`, `a_p(W_D) ∈ {±2a, ±2b}` (Jacobsthal), so a congruence mod `p` with
  one of these values is an equality;
* **`ap_WD`**: at every prime `p ≡ 1 (mod 4)`, `p ∤ D`, `p = a² + b²` with `π = a + bi` primary,
  and `I` with `p ∣ I² + 1`, `p ∣ a + bI`:
  **`a_p(W_D) = 2 Re(conj((D/π)₄) · π)`**, `(D/π)₄ = chiG17 p I D` the quartic residue symbol mod
  `π`. The congruence `2 Re(conj((D/π)₄) π) ≡ 2a D^m (mod p)` is the reduction `i ↦ I`.
* `ap_WD_three`: `a_p = 0` at `p ≡ 3 (mod 4)`; `ap_WD_bad`: `a_p = 0` at odd `p ∣ D`;
  `ap_WD_two`: `a₂ = 0`.

The fixed-17 chain (`BSD17CoeffPhi.ap_W17_cong`, `ap_W17_pin`, `BSD17CoeffMain.ap_W17`) with `17`
replaced by an arbitrary `D`; quartic reciprocity is not needed for this statement.
-/

namespace TDLean.Millennium.BSD.QT

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF

set_option linter.unusedSectionVars false

/-- **The quartic twist `y² = x³ − Dx`.** -/
def WD (D : ℤ) : WeierstrassCurve ℤ := ⟨0, 0, 0, -D, 0⟩

theorem WD_disc (D : ℤ) : (WD D).Δ = 64 * D ^ 3 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, WD]
  ring

theorem cntY_WD (D : ℤ) (p : ℕ) (x : ℤ) : cntY (WD D) p x = sqc p (x ^ 3 - D * x) :=
  sumN_congr p fun Y _ => by
    congr 2; simp only [eqnZ, WD]; ring

theorem ap_WD_phi (D : ℤ) (p : ℕ) : apZ (WD D) p = -phi p (-D) := by
  have hc : (cntW (WD D) p : ℤ) = sumZ (fun x => (sqc p ((x : ℤ) ^ 3 - D * x) : ℤ)) p := by
    rw [sumZ_cast (fun x => sqc p ((x : ℤ) ^ 3 - D * x))]
    exact congrArg _ (sumN_congr p fun x _ => cntY_WD D p x)
  have e : sumZ (fun x => (sqc p ((x : ℤ) ^ 3 - D * x) : ℤ)) p
      = sumZ (fun _ => (1 : ℤ)) p + phi p (-D) := by
    unfold phi
    rw [← sumZ_add]
    refine sumZ_congr p fun x _ => ?_
    unfold leg
    rw [show (x : ℤ) * ((x : ℤ) ^ 2 + -D) = (x : ℤ) ^ 3 - D * x by ring]
    ring
  unfold apZ
  rw [hc, e, sumZ_const, Int.mul_one]
  ring

/-- **`a_p(W_D) ≡ a_p(W₃₂) · D^m (mod p)`** for `p = 4m + 1` prime. -/
theorem ap_WD_cong (D : ℤ) {p m : ℕ} (hp : IsPrime p) (hm : p = 4 * m + 1) :
    (p : ℤ) ∣ apZ (WD D) p - apZ W32 p * D ^ m := by
  obtain ⟨u, hu⟩ := phi_cong17 hp hm (-D)
  obtain ⟨v, hv⟩ := phi_cong17 hp hm (-1)
  have e : (-D : ℤ) ^ m = (-1) ^ m * D ^ m := by
    rw [show (-D : ℤ) = -1 * D by ring, mul_pow]
  rw [ap_WD_phi, ap_eq_phi hp]
  exact ⟨-u + D ^ m * v, by
    linear_combination -hu + D ^ m * hv + (((2 * m).choose m : ℕ) : ℤ) * e⟩

/-- **`a_p = 0` for `y² = x³ − Dx` at every prime `p ≡ 3 (mod 4)`.** -/
theorem ap_WD_three (D : ℤ) {p : ℕ} (hp : IsPrime p) (h3 : p % 4 = 3) : apZ (WD D) p = 0 := by
  have hp0 : 0 < p := by have := hp.1; omega
  have hS : cntW (WD D) p = sumN (fun x => sqc p ((x : ℤ) ^ 3 - D * x)) p :=
    sumN_congr p fun x _ => cntY_WD D p x
  have hper : ∀ z : ℤ, sqc p (z ^ 3 - D * z) = sqc p ((z % p) ^ 3 - D * (z % p)) := fun z =>
    sqc_congr p (cg_sub (cg_pow (cg_emod p z) 3) (cg_mul (cg_refl p D) (cg_emod p z)))
  have hrefl : sumN (fun x => sqc p (-((x : ℤ) ^ 3 - D * x))) p
      = sumN (fun x => sqc p ((x : ℤ) ^ 3 - D * x)) p := by
    rw [← reindex p hp0 (fun z => sqc p (z ^ 3 - D * z)) hper (-1) (-1) 0 (neg_inv hp)]
    exact sumN_congr p fun x _ => by congr 1; ring
  have h2 : sumN (fun x => sqc p ((x : ℤ) ^ 3 - D * x) + sqc p (-((x : ℤ) ^ 3 - D * x))) p
      = p * 2 := by
    rw [sumN_congr p (h := fun _ => 2) fun x _ => sqc_pm hp h3 _]
    exact sumN_const 2 p
  rw [sumN_add, hrefl] at h2
  have hc : cntW (WD D) p = p := by rw [hS]; omega
  unfold apZ
  rw [hc, Int.sub_self]

/-- `a_p = 0` at an odd prime `p ∣ D`. -/
theorem ap_WD_bad (D : ℤ) {p : ℕ} (hp : IsPrime p) (h2 : p ≠ 2) (hD : (p : ℤ) ∣ D) :
    apZ (WD D) p = 0 := by
  have h3 : 3 ≤ p := by have := hp.1; omega
  rw [ap_WD_phi, phi_congr p (c' := 0) (by obtain ⟨r, hr⟩ := hD; exact ⟨-r, by rw [hr]; ring⟩),
    phi_zero hp h3]; rfl

theorem phi_two_zero : phi 2 0 = 0 := by decide
theorem phi_two_one : phi 2 (-1) = 0 := by decide

/-- `a₂ = 0`. -/
theorem ap_WD_two (D : ℤ) : apZ (WD D) 2 = 0 := by
  rw [ap_WD_phi]
  rcases Int.emod_two_eq_zero_or_one D with h | h
  · rw [phi_congr 2 (c' := 0) ⟨-(D / 2), by omega⟩, phi_two_zero]; rfl
  · rw [phi_congr 2 (c' := -1) ⟨-(D / 2), by omega⟩, phi_two_one]; rfl

/-- **Pinning down `a_p(W_D)`**: for `p ≡ 1 (mod 4)` prime, `p ∤ D`, primary `p = a² + b²`,
`a_p(W_D) ∈ {±2a, ±2b}`; so a congruence mod `p` with one of these values is an equality. -/
theorem ap_WD_pin (D : ℤ) {p : ℕ} (hp : IsPrime p) (h1 : p % 4 = 1) (hD : ¬ (p : ℤ) ∣ D)
    (a b T : ℤ) (hab : (p : ℤ) = a ^ 2 + b ^ 2) (hb : b % 2 = 0) (h4 : (a + b) % 4 = 1)
    (hT : T = 2 * a ∨ T = -(2 * a) ∨ T = 2 * b ∨ T = -(2 * b))
    (hd : (p : ℤ) ∣ apZ (WD D) p - T) : apZ (WD D) p = T := by
  have h3 := p3 hp h1
  have hp2 := hp.1
  have hp0 : (0 : ℤ) < p := by omega
  -- the residue `n ≡ −D` in `(0, p)`
  set n : ℕ := ((-D) % (p : ℤ)).toNat with hn
  have hnz : (n : ℤ) = (-D) % p := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hnd : ¬ (p : ℤ) ∣ (-D : ℤ) := fun h => hD (Int.dvd_neg.mp h)
  have hcong : (p : ℤ) ∣ (n : ℤ) - (-D) := by
    rw [hnz]; exact ⟨-((-D) / p), by have := Int.emod_add_mul_ediv (-D) p; linear_combination this⟩
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · exfalso; rw [h] at hcong; exact hnd (by obtain ⟨r, hr⟩ := hcong; exact ⟨-r, by linear_combination -hr⟩)
    · exact h
  have hnp : n < p := by have := Int.emod_lt_of_pos (-D) hp0; omega
  -- `a_p(W32) = 2a`
  have hg := gauss_formula hp h1 a b hab hb h4
  rw [ap_eq_phi hp] at hg
  have hA : apZ (WD D) p = 2 * a ∨ apZ (WD D) p = -(2 * a) ∨ apZ (WD D) p = 2 * b ∨
      apZ (WD D) p = -(2 * b) := by
    rw [ap_WD_phi]
    rcases leg_unit hp h3 (-D) hnd with hl | hl
    · have e := phi_sq_res hp h1 (-D) hnd hl
      have e' : (-phi p (-D)) * (-phi p (-D)) = (2 * a) * (2 * a) := by
        linear_combination e - (phi p (-1) - 2 * a) * hg
      rcases sq_eq17 e' with h | h
      · left; exact h
      · right; left; exact h
    · have hln : leg p (n : ℤ) = -1 := by rw [leg_congr p hcong, hl]
      have e := phi_sq_non hp h3 _ hn0 hnp hln (-D) hnd hl
      have j := jacobsthal17 hp h1 _ hn0 hnp hln
      have e' : (-phi p (-D)) * (-phi p (-D)) = (2 * b) * (2 * b) := by
        linear_combination e + j + 4 * hab + (phi p (-1) - 2 * a) * hg
      rcases sq_eq17 e' with h | h
      · right; right; left; exact h
      · right; right; right; exact h
  have hpa : ¬ (p : ℤ) ∣ a := not_dvd_two_sq hp h3 hab
  have hpb : ¬ (p : ℤ) ∣ b := not_dvd_two_sq hp h3 (by rw [hab]; ring)
  have hp2' : ¬ (p : ℤ) ∣ 2 := not_dvd_small h3 (by decide) (by decide)
  have nd2 : ∀ X : ℤ, ¬ (p : ℤ) ∣ X → ¬ (p : ℤ) ∣ 2 * X := fun X hX h =>
    (zdvd_mul hp _ _ h).elim hp2' hX
  have hsq : ∀ s t : ℤ, (s + t) * (s + t) ≤ 2 * (s ^ 2 + t ^ 2) := by
    intro s t
    have : 0 ≤ (s - t) * (s - t) := by
      rcases Int.le_total 0 (s - t) with h | h
      · exact Int.mul_nonneg h h
      · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
    have e : 2 * (s ^ 2 + t ^ 2) = (s + t) * (s + t) + (s - t) * (s - t) := by ring
    omega
  have hpp : 2 * (p : ℤ) < (p : ℤ) * p := by
    have := Int.mul_le_mul_of_nonneg_right (show (3 : ℤ) ≤ p by omega) (Int.natCast_nonneg p)
    omega
  have hpP : ¬ (p : ℤ) ∣ a + b := ndvd_small17 (by omega)
    (by have := hsq a b; rw [← hab] at this; omega)
  have hpM : ¬ (p : ℤ) ∣ a - b := ndvd_small17 (by omega)
    (by have := hsq a (-b); rw [show (-b) ^ 2 = b ^ 2 by ring, ← hab] at this
        rw [show a - b = a + -b by ring]; omega)
  have nA := nd2 _ (nd2 _ hpa)
  have nB := nd2 _ (nd2 _ hpb)
  have nP := nd2 _ hpP
  have nM := nd2 _ hpM
  rcases hA with hA | hA | hA | hA <;> rcases hT with hT | hT | hT | hT <;> subst hT <;>
    rw [hA] at hd ⊢ <;>
    first
    | exact (nA (dvd_neg_or17 (by first | (left; ring1) | (right; ring1)) hd)).elim
    | exact (nB (dvd_neg_or17 (by first | (left; ring1) | (right; ring1)) hd)).elim
    | exact (nP (dvd_neg_or17 (by first | (left; ring1) | (right; ring1)) hd)).elim
    | exact (nM (dvd_neg_or17 (by first | (left; ring1) | (right; ring1)) hd)).elim

/-- `Re(u π) ∈ {±a, ±b}` for a unit `u`. -/
theorem re_unit_mul : ∀ c, c < 4 → ∀ a b : ℤ,
    (iU17 c * ⟨a, b⟩).re = a ∨ (iU17 c * ⟨a, b⟩).re = -a ∨ (iU17 c * ⟨a, b⟩).re = b ∨
      (iU17 c * ⟨a, b⟩).re = -b := by
  intro c hc a b
  match c, hc with
  | 0, _ => left; show ((1 : GaussianInt) * ⟨a, b⟩).re = a; rw [one_mul]
  | 1, _ => right; right; right; show ((⟨0, 1⟩ : GaussianInt) * ⟨a, b⟩).re = -b
            rw [Zsqrtd.re_mul]; ring
  | 2, _ => right; left; show ((-1 : GaussianInt) * ⟨a, b⟩).re = -a
            rw [neg_one_mul, Zsqrtd.re_neg]
  | 3, _ => right; right; left; show ((⟨0, -1⟩ : GaussianInt) * ⟨a, b⟩).re = b
            rw [Zsqrtd.re_mul]; ring

/-- **The `a_p` formula for every quartic twist**: at a prime `p ≡ 1 (mod 4)`, `p ∤ D`,
`p = a² + b²`, `π = a + bi` primary, `p ∣ I² + 1`, `p ∣ a + bI`:
`a_p(y² = x³ − Dx) = 2 Re(conj((D/π)₄) π)`. -/
theorem ap_WD (D : ℤ) {p : ℕ} (hp : IsPrime p) (h1 : p % 4 = 1) (hD : ¬ (p : ℤ) ∣ D)
    {a b : ℤ} (hab : (p : ℤ) = a ^ 2 + b ^ 2) (hb : b % 2 = 0) (h4 : (a + b) % 4 = 1)
    {I : ℤ} (hI : (p : ℤ) ∣ I ^ 2 + 1) (hπ : (p : ℤ) ∣ a + b * I) :
    apZ (WD D) p = 2 * (cj17 (chiG17 p I D) * ⟨a, b⟩).re := by
  have hm : p = 4 * (p / 4) + 1 := by omega
  obtain ⟨c1, hc1⟩ := ap_WD_cong D hp hm
  rw [gauss_formula hp h1 a b hab hb h4] at hc1
  -- `2 Re(ū π) ≡ 2a D^m`
  have hk := chiK17_spec hp h1 hI hD
  set u := chiG17 p I D with hu
  have hz2 : 2 * (cj17 u * ⟨a, b⟩).re = rho17 I (cj17 u * ⟨a, b⟩) + rho17 I (u * ⟨a, -b⟩) := by
    unfold rho17 cj17; simp only [Zsqrtd.re_mul, Zsqrtd.im_mul]; ring
  obtain ⟨f1, e1⟩ := rho17_mul hI (cj17 u) ⟨a, b⟩
  obtain ⟨f2, e2⟩ := rho17_mul hI u ⟨a, -b⟩
  obtain ⟨f3, e3⟩ := chiG17_rho hp h1 hI D
  obtain ⟨f4, e4⟩ := hπ
  have r1 : rho17 I (⟨a, b⟩ : GaussianInt) = a + b * I := rfl
  have r2 : rho17 I (⟨a, -b⟩ : GaussianInt) = a + -b * I := rfl
  rw [r1] at e1
  rw [r2] at e2
  rw [← hu] at e3
  have hcong : (p : ℤ) ∣ apZ (WD D) p - 2 * (cj17 u * ⟨a, b⟩).re :=
    ⟨c1 - (f1 + rho17 I (cj17 u) * f4 + f2 - rho17 I u * f4 + 2 * a * f3), by
      linear_combination hc1 - (hz2 + e1 + rho17 I (cj17 u) * e4 + e2 - rho17 I u * e4
        + 2 * a * e3)⟩
  refine ap_WD_pin D hp h1 hD a b _ hab hb h4 ?_ hcong
  have hcu : cj17 u = iU17 ((4 - chiK17 p I D) % 4) := by
    rw [hu]; unfold chiG17
    have key : ∀ c, c < 4 → cj17 (iU17 c) = iU17 ((4 - c) % 4) := by decide +kernel
    exact key _ hk.1
  rw [hcu]
  rcases re_unit_mul _ (Nat.mod_lt _ (by decide)) a b with e | e | e | e <;> rw [e]
  · left; ring
  · right; left; ring
  · right; right; left; ring
  · right; right; right; ring

/-- info: 'TDLean.Millennium.BSD.QT.ap_WD' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ap_WD

/-- info: 'TDLean.Millennium.BSD.QT.ap_WD_three' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ap_WD_three

/-- info: 'TDLean.Millennium.BSD.QT.ap_WD_bad' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ap_WD_bad

/-- info: 'TDLean.Millennium.BSD.QT.ap_WD_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ap_WD_two

end TDLean.Millennium.BSD.QT

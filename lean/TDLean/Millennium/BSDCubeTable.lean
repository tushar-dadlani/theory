import TDLean.Millennium.BSDCubeChar

/-!
# Cube sums `x³ + y³ = p`, functional equation II: the linear table `TC`, choice-free

For a prime `p ≡ 2 (mod 3)`, `p ≠ 2`, with `χ_p = chiI p` (`BSDCubeChar`):

* `lamC p β = conj χ_p(uβ) u` (`u = uW (kP β)`, `uβ` primary; `0` if `3 ∣ Nβ`) is `0` or a unit,
  `lamC = etaC · conj χ_p` (`lamC_eq`, `etaC p β = conj χ_p(u) u` depends on `β mod 3`), and
  `[lamC β = c] = tabG (c χ_p) β` for a unit `c` (`tabG_chiC`);
* **`TC p r s = [r ≡ s (2)] Re lamC p ((r + s)/2 + sω)`** on `(ℤ/144p)²`, `|TC| ≤ 1` (`TC_bd`),
  `TC = TG(χ_p) + TG((1+ω)χ_p) − TG(−χ_p) − TG((−1−ω)χ_p)` (`TC_eq`, from `Re u = [u = 1] +
  [u = 1 + ω] − [u = −1] − [u = −1 − ω]` on units);
* **`cUK_TC`**: `cUK 0 2 (144p) TC (4m) = 3 · thetaG χ_p m` (four copies of `cUK_TG`; the
  coefficients add up to `6 Σ Re ψ`, and `Σ Im ψ = 0` by `sIm_zero`); `cUK_TC_off`: zero off `4ℕ`.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.SX.CS

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF
open ZW

set_option linter.unusedSectionVars false

/-! ## 1. The unit `λ` -/

/-- `λ(β) = conj χ_p(uβ) · u`, `u = uW (kP β)`. -/
def lamC (p : ℕ) (z : ZW) : ZW := cjW (chiI p (uW (kP z) * z)) * uW (kP z)

/-- `η(β) = conj χ_p(u) · u`, `u = uW (kP β)` (depends on `β mod 3`). -/
def etaC (p : ℕ) (z : ZW) : ZW := cjW (chiI p (uW (kP z))) * uW (kP z)

theorem lamC_eq {p : ℕ} (hp : IsPrime p) (hp3 : p % 3 = 2) (z : ZW) :
    lamC p z = etaC p z * cjW (chiI p z) := by
  unfold lamC etaC; rw [chiI_mul hp hp3, cjW_mul]; ring

theorem lamC_isU (p : ℕ) (z : ZW) : IsUW (lamC p z) :=
  isU_mul (isU_cj ⟨chiKI p _, rfl⟩) ⟨kP z, rfl⟩

theorem kP_lt7 (z : ZW) : kP z < 7 :=
  Nat.lt_succ_of_le (kTab_le _ (r3_lt _) _ (r3_lt _))

theorem lamC_congr {p : ℕ} (hp : IsPrime p) (hp3 : p % 3 = 2) {z z' : ZW}
    (h : WDvd (3 * p) (z - z')) : lamC p z = lamC p z' := by
  obtain ⟨⟨c1, hc1⟩, ⟨c2, hc2⟩⟩ := wdvd_iff.mp h
  rw [re_sub] at hc1
  rw [im_sub] at hc2
  have hk : kP z = kP z' := kP_congr (by
      have : z.re = z'.re + 3 * (p * c1) := by rw [← Int.sub_add_cancel z.re z'.re, hc1]; ring
      rw [this]; omega) (by
      have : z.im = z'.im + 3 * (p * c2) := by rw [← Int.sub_add_cancel z.im z'.im, hc2]; ring
      rw [this]; omega)
  unfold lamC
  rw [hk, chiI_congr hp hp3 (z := uW (kP z') * z) (z' := uW (kP z') * z') (by
    rw [← mul_sub]
    exact wdvd_mul_left _ ⟨⟨3 * c1, 3 * c2⟩, ZW.ext (by rw [re_sub, hc1, re_mul, re_intCast, im_intCast]; ring)
      (by rw [im_sub, hc2, im_mul, re_intCast, im_intCast]; ring)⟩)]

/-! ## 2. The table -/

/-- `χ = c χ_p`. -/
def chiC (c : ℕ) (p : ℕ) (w : ZW) : ZW := uW c * chiI p w

theorem chiC_ok {p : ℕ} (hp : IsPrime p) (hp3 : p % 3 = 2) (c : ℕ) : ChiOK (chiC c p) (p : ℤ) :=
  ⟨fun _ => isU_mul ⟨c, rfl⟩ ⟨_, rfl⟩, fun {z z'} h => by
    unfold chiC
    rw [chiI_congr hp hp3 (by obtain ⟨w, hw⟩ := h; exact ⟨72 * w, by rw [hw]; push_cast; ring⟩)]⟩

theorem uW_seven (k : ℕ) (h : k < 7) (P : ℕ → Prop) (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) : P k := by
  match k, h with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | 4, _ => exact h4
  | 5, _ => exact h5
  | 6, _ => exact h6

theorem tabG_chiC (p c : ℕ) (z : ZW) :
    tabG (chiC c p) z = if cjW (uW c) * lamC p z = 1 then 1 else 0 := by
  have e : cjW (chiC c p (uW (kP z) * z)) * uW (kP z) = cjW (uW c) * lamC p z := by
    unfold chiC lamC; rw [cjW_mul]; ring
  unfold tabG
  rw [e]
  by_cases hk : kP z < 6
  · by_cases hc : cjW (uW c) * lamC p z = 1
    · rw [if_pos ⟨hk, hc⟩, if_pos hc]
    · rw [if_neg (fun h => hc h.2), if_neg hc]
  · have h6 : kP z = 6 := by have := kP_lt7 z; omega
    have h0 : lamC p z = 0 := by unfold lamC; rw [h6]; exact mul_zero _
    rw [if_neg (fun h => hk h.1), h0, mul_zero, if_neg (by decide)]

theorem re_tab : ∀ k, k < 7 → (uW k).re =
    (if cjW (uW 0) * uW k = 1 then 1 else 0) + (if cjW (uW 1) * uW k = 1 then 1 else 0) -
      (if cjW (uW 3) * uW k = 1 then 1 else 0) - (if cjW (uW 4) * uW k = 1 then 1 else 0) := by
  decide +kernel

theorem re_bd : ∀ k, k < 7 → (uW k).re.natAbs ≤ 1 := by decide +kernel

/-- **The linear table** `TC p r s = [r ≡ s (2)] Re λ((r + s)/2 + sω)`. -/
def TC (p : ℕ) (r s : ℕ) : ℤ :=
  if (r + s) % 2 = 0 then (lamC p ⟨((r : ℤ) + s) / 2, s⟩).re else 0

theorem TC_bd (p r s : ℕ) : (TC p r s).natAbs ≤ 1 := by
  unfold TC
  split
  · obtain ⟨k, hk⟩ := lamC_isU p ⟨((r : ℤ) + s) / 2, s⟩
    rw [hk]
    rcases Nat.lt_or_ge k 7 with h | h
    · exact re_bd k h
    · rw [uW_big k (by omega)]; decide
  · decide

theorem TC_eq (p r s : ℕ) :
    TC p r s = TG (chiC 0 p) r s + TG (chiC 1 p) r s - TG (chiC 3 p) r s - TG (chiC 4 p) r s := by
  unfold TC TG
  split
  · rw [tabG_chiC, tabG_chiC, tabG_chiC, tabG_chiC]
    obtain ⟨k, hk⟩ := lamC_isU p ⟨((r : ℤ) + s) / 2, s⟩
    rw [hk]
    rcases Nat.lt_or_ge k 7 with h | h
    · exact re_tab k h
    · rw [uW_big k (by omega)]; decide
  · rfl

/-! ## 3. The lattice coefficients -/

theorem tcBox_sub (n : ℕ) (F G : ℤ → ℤ → ℤ) :
    tcBox n (fun x y => F x y - G x y) = tcBox n F - tcBox n G := by
  rw [show (fun x y => F x y - G x y) = fun x y => F x y + (-1) * G x y from
    funext fun x => funext fun y => by ring, tcBox_add, tcBox_mul]; ring

theorem cUK_lin4 (K L N : ℕ) (U1 U2 U3 U4 : ℕ → ℕ → ℤ) (n : ℕ) :
    SXT.cUK K L N (fun r s => U1 r s + U2 r s - U3 r s - U4 r s) n =
      SXT.cUK K L N U1 n + SXT.cUK K L N U2 n - SXT.cUK K L N U3 n - SXT.cUK K L N U4 n := by
  rw [cUK_box, cUK_box, cUK_box, cUK_box, cUK_box, ← tcBox_add, ← tcBox_sub, ← tcBox_sub]
  exact tcBox_congr fun a b _ _ => by split <;> ring

theorem cUK_TC_split (p n : ℕ) :
    SXT.cUK 0 2 (NS (p : ℤ)) (TC p) n = SXT.cUK 0 2 (NS (p : ℤ)) (TG (chiC 0 p)) n +
      SXT.cUK 0 2 (NS (p : ℤ)) (TG (chiC 1 p)) n - SXT.cUK 0 2 (NS (p : ℤ)) (TG (chiC 3 p)) n -
      SXT.cUK 0 2 (NS (p : ℤ)) (TG (chiC 4 p)) n := by
  rw [← cUK_lin4]
  rw [show TC p = fun r s => TG (chiC 0 p) r s + TG (chiC 1 p) r s - TG (chiC 3 p) r s -
    TG (chiC 4 p) r s from funext fun r => funext fun s => TC_eq p r s]

theorem trW_mul (a w : ZW) : trW (a * w) = (2 * a.re - a.im) * w.re + (-a.re - a.im) * w.im := by
  unfold trW; rw [re_mul, im_mul]; ring

/-- `Σ Re ψ`. -/
abbrev sReC (p m : ℕ) : ℤ := tcBox m (tsW m fun x y => (psiG (chiI p) ⟨x, y⟩).re)
/-- `Σ Im ψ`. -/
abbrev sImC (p m : ℕ) : ℤ := tcBox m (tsW m fun x y => (psiG (chiI p) ⟨x, y⟩).im)

theorem thetaG_chiC (p c m : ℕ) :
    thetaG (chiC c p) m = (2 * (cjW (uW c)).re - (cjW (uW c)).im) * sReC p m +
      (-(cjW (uW c)).re - (cjW (uW c)).im) * sImC p m := by
  unfold thetaG
  rw [← tsW_mul, ← tsW_mul, ← tsW_add]
  exact tsW_congr fun x y _ _ _ => by
    rw [show psiG (chiC c p) ⟨x, y⟩ = cjW (uW c) * psiG (chiI p) ⟨x, y⟩ by
      unfold psiG chiC; rw [cjW_mul]; ring, trW_mul]

section Cube

variable {p : ℕ} (hp : IsPrime p) (hp3 : p % 3 = 2) (h2 : p ≠ 2)
include hp hp3

theorem p_ne0 : (p : ℤ) ≠ 0 := by have := hp.1; omega

/-- **`Σ_{a² + 3b² = 4m} TC(a, b) a = 3 Σ_{α primary, Nα = m} Tr ψ(α)`**. -/
theorem cUK_TC (m : ℕ) : SXT.cUK 0 2 (NS (p : ℤ)) (TC p) (4 * m) = 3 * thetaG (chiI p) m := by
  rw [cUK_TC_split, cUK_TG (chiC_ok hp hp3 0) (p_ne0 hp hp3), cUK_TG (chiC_ok hp hp3 1) (p_ne0 hp hp3),
    cUK_TG (chiC_ok hp hp3 3) (p_ne0 hp hp3), cUK_TG (chiC_ok hp hp3 4) (p_ne0 hp hp3),
    thetaG_chiC, thetaG_chiC, thetaG_chiC, thetaG_chiC]
  have hI : sImC p m = 0 := sIm_zero hp hp3 m
  have hT : thetaG (chiI p) m = 2 * sReC p m - sImC p m := by
    unfold thetaG
    rw [show (2 * sReC p m - sImC p m) = 2 * sReC p m + (-1) * sImC p m by ring, ← tsW_mul, ← tsW_mul,
      ← tsW_add]
    exact tsW_congr fun x y _ _ _ => by unfold trW; ring
  rw [hT, hI]
  simp only [show cjW (uW 0) = ⟨1, 0⟩ from rfl, show cjW (uW 1) = ⟨0, -1⟩ from rfl,
    show cjW (uW 3) = ⟨-1, 0⟩ from rfl, show cjW (uW 4) = ⟨0, 1⟩ from rfl]
  ring

theorem cUK_TC_off (n : ℕ) (hn : n % 4 ≠ 0) : SXT.cUK 0 2 (NS (p : ℤ)) (TC p) n = 0 := by
  rw [cUK_TC_split, cUK_TG_off (chiC_ok hp hp3 0) (p_ne0 hp hp3) n hn,
    cUK_TG_off (chiC_ok hp hp3 1) (p_ne0 hp hp3) n hn, cUK_TG_off (chiC_ok hp hp3 3) (p_ne0 hp hp3) n hn,
    cUK_TG_off (chiC_ok hp hp3 4) (p_ne0 hp hp3) n hn]
  rfl

end Cube

end TDLean.Millennium.BSD.SX.CS

/-- info: 'TDLean.Millennium.BSD.SX.CS.lamC_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.CS.lamC_congr

/-- info: 'TDLean.Millennium.BSD.SX.CS.cUK_TC' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.CS.cUK_TC

/-- info: 'TDLean.Millennium.BSD.SX.CS.cUK_TC_off' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.CS.cUK_TC_off

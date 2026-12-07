import TDLean.Millennium.BSDQGauss

/-!
# Quartic twists: the quartic Jacobi sum is `±π` for primary `π`, choice-free

For a prime `p ≡ 1 (mod 4)`, `p = a² + b²` with `b` even, `π = a + bi`, and `I` with
`p ∣ I² + 1`, `p ∣ a + bI`, the Jacobi sum `J = Σ_u χ(u)χ(1 − u)` of the quartic character
satisfies `J = i^c π` (`BSD17CoeffRecip.J17_unit`). Here we pin the unit up to sign:

* **`J_pm`**: `J = π` or `J = −π`.

Proof: `Im J` is even. With `c_u = χ(u)χ(1 − u) ∈ {0, ±1, ±i}`, `Im c_u ≡ (Im c_u)²` and
`2 (Im c_u)² = Re(c_u⁴) − Re(c_u²)`; `Σ c_u⁴ = p − 2` and `Σ c_u² = J((·/p), (·/p)) = −1`
(`jL17`), so `Σ (Im c_u)² = (p − 1)/2` is even. Since `a` is odd, `J = ±iπ` is excluded.
-/

namespace TDLean.Millennium.BSD.QT

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF
open TDLean.Millennium.BSD.CF.GR17

set_option linter.unusedSectionVars false

theorem gs17_even (f : ℕ → ℤ) : ∀ n, (∀ i, i < n → (2 : ℤ) ∣ f i) → (2 : ℤ) ∣ gs17 f n
  | 0, _ => ⟨0, rfl⟩
  | n + 1, h => by
    obtain ⟨a, ha⟩ := gs17_even f n (fun i hi => h i (by omega))
    obtain ⟨b, hb⟩ := h n (by omega)
    exact ⟨a + b, by show gs17 f n + f n = _; rw [ha, hb]; ring⟩

/-- Per-term facts for `c = i^a i^b`. -/
theorem cu_facts : ∀ a, a < 5 → ∀ b, b < 5 →
    ((iU17 a * iU17 b).im - (iU17 a * iU17 b).im ^ 2) % 2 = 0 ∧
    2 * (iU17 a * iU17 b).im ^ 2 = ((iU17 a * iU17 b) ^ 4).re - ((iU17 a * iU17 b) ^ 2).re := by
  decide +kernel

section Jac

variable {p : ℕ} [NeZero p] {I : ℤ} (hp : IsPrime p) (h1 : p % 4 = 1) (hI : (p : ℤ) ∣ I ^ 2 + 1)
include hp h1 hI

theorem zleg_sq_ite (t : ZMod p) : zleg17 p t * zleg17 p t = if t = 0 then 0 else 1 := by
  by_cases ht : t = 0
  · rw [if_pos ht, ht, zleg17_zero hp h1 hI, mul_zero]
  · rw [if_neg ht, zleg17_unit hp h1 hI ht]

/-- `Σ_u χ(u)⁴ χ(1 − u)⁴ = p − 2`. -/
theorem sum_c4 : zs17 (fun u : ZMod p => (zchi17 p I u * zchi17 p I (1 - u)) ^ 4) = (p : GaussianInt) - 2 := by
  have h10 := one_ne_zero17 hp h1 hI
  have e : ∀ u : ZMod p, (zchi17 p I u * zchi17 p I (1 - u)) ^ 4 =
      1 + ((if u = 0 then (-1 : GaussianInt) else 0) + (if u = 1 then (-1 : GaussianInt) else 0)) := by
    intro u
    rw [show (zchi17 p I u * zchi17 p I (1 - u)) ^ 4 = (zchi17 p I u ^ 2 * zchi17 p I u ^ 2) *
      (zchi17 p I (1 - u) ^ 2 * zchi17 p I (1 - u) ^ 2) by ring, zchi17_sq hp h1 hI,
      zchi17_sq hp h1 hI, zleg_sq_ite hp h1 hI, zleg_sq_ite hp h1 hI]
    by_cases hu0 : u = 0
    · rw [if_pos hu0, if_pos hu0, if_neg (fun h => h10 (by rw [hu0, sub_zero] at h; exact h))]
      rw [if_neg (fun h => h10 (by rw [hu0] at h; exact h.symm))]; ring
    by_cases hu1 : u = 1
    · rw [if_neg hu0, if_pos (by rw [hu1, sub_self]), if_neg hu0, if_pos hu1]; ring
    · rw [if_neg hu0, if_neg (fun h => hu1 (by
        have : (1 : ZMod p) = u := by rw [← sub_eq_zero]; exact h
        exact this.symm)), if_neg hu0, if_neg hu1]; ring
  rw [zs17_congr e, zs17_add, zs17_const, zs17_add, zs17_single (fun _ => (-1 : GaussianInt)) 0,
    zs17_single (fun _ => (-1 : GaussianInt)) 1]
  ring

/-- `Σ_u χ(u)² χ(1 − u)² = −1`. -/
theorem sum_c2 : zs17 (fun u : ZMod p => (zchi17 p I u * zchi17 p I (1 - u)) ^ 2) = -1 := by
  rw [← jL17 hp h1 hI]
  exact zs17_congr fun u => by rw [mul_pow, zchi17_sq hp h1 hI, zchi17_sq hp h1 hI]

/-- **`Im J` is even.** -/
theorem J_im_even : (2 : ℤ) ∣ (jJ17 p I).im := by
  set c : ZMod p → GaussianInt := fun u => zchi17 p I u * zchi17 p I (1 - u) with hc
  have hcu : ∀ u, (c u).im - (c u).im ^ 2 = 2 * (((c u).im - (c u).im ^ 2) / 2) ∧
      2 * (c u).im ^ 2 = ((c u) ^ 4).re - ((c u) ^ 2).re := fun u => by
    have h := cu_facts (chiK17 p I ((u : ZMod p).val : ℤ)) (chiK17_lt' _)
      (chiK17 p I (((1 - u : ZMod p)).val : ℤ)) (chiK17_lt' _)
    change ((c u).im - (c u).im ^ 2) % 2 = 0 ∧
      2 * (c u).im ^ 2 = ((c u) ^ 4).re - ((c u) ^ 2).re at h
    exact ⟨by omega, h.2⟩
  have hJ : (jJ17 p I).im = zs17 (fun u => (c u).im) := by
    unfold jJ17
    exact zs17_map Zsqrtd.im rfl (fun x y => Zsqrtd.im_add x y) _
  have h4 : zs17 (fun u => ((c u) ^ 4).re) = (p : ℤ) - 2 := by
    rw [← zs17_map Zsqrtd.re rfl (fun x y => Zsqrtd.re_add x y), sum_c4 hp h1 hI]
    simp only [Zsqrtd.re_sub, Zsqrtd.re_natCast, Zsqrtd.re_ofNat]
    rfl
  have h2 : zs17 (fun u => ((c u) ^ 2).re) = -1 := by
    rw [← zs17_map Zsqrtd.re rfl (fun x y => Zsqrtd.re_add x y), sum_c2 hp h1 hI]; rfl
  have hsq : 2 * zs17 (fun u => (c u).im ^ 2) = (p : ℤ) - 1 := by
    rw [← zs17_mul_left, zs17_congr fun u => (hcu u).2, show (fun u => ((c u) ^ 4).re -
      ((c u) ^ 2).re) = (fun u => ((c u) ^ 4).re + -((c u) ^ 2).re) from funext fun u => by ring,
      zs17_add, zs17_neg, h4, h2]; ring
  have hev : (2 : ℤ) ∣ zs17 (fun u => (c u).im - (c u).im ^ 2) :=
    gs17_even _ p fun i _ => ⟨_, (hcu (i : ZMod p)).1⟩
  have hsplit : zs17 (fun u => (c u).im) = zs17 (fun u => (c u).im - (c u).im ^ 2) +
      zs17 (fun u => (c u).im ^ 2) := by
    rw [← zs17_add]; exact zs17_congr fun u => by ring
  rw [hJ, hsplit]
  obtain ⟨a, ha⟩ := hev
  refine ⟨a + p / 4, ?_⟩
  have hp4 : (p : ℤ) = 4 * ((p / 4 : ℕ) : ℤ) + 1 := by omega
  rw [ha]
  have : zs17 (fun u => (c u).im ^ 2) = 2 * ((p / 4 : ℕ) : ℤ) := by omega
  rw [this]; push_cast; ring

/-- **`J = ±π`** for `π = a + bi` with `b` even and `p ∣ a + bI`. -/
theorem J_pm {a b : ℤ} (hab : (p : ℤ) = a ^ 2 + b ^ 2) (hb : b % 2 = 0) (hπ : (p : ℤ) ∣ a + b * I) :
    jJ17 p I = ⟨a, b⟩ ∨ jJ17 p I = -⟨a, b⟩ := by
  obtain ⟨c, hc, hJ⟩ := J17_unit hp h1 hI hab hπ
  have hev := J_im_even hp h1 hI
  rw [hJ] at hev ⊢
  have ha : a % 2 = 1 := by
    have : (p : ℤ) % 2 = 1 := by omega
    rcases Int.emod_two_eq_zero_or_one a with h | h
    · exfalso
      obtain ⟨r, hr⟩ : (2 : ℤ) ∣ a := Int.dvd_of_emod_eq_zero h
      obtain ⟨s, hs⟩ : (2 : ℤ) ∣ b := Int.dvd_of_emod_eq_zero hb
      have e : (p : ℤ) = 2 * (2 * r ^ 2 + 2 * s ^ 2) := by rw [hab, hr, hs]; ring
      generalize 2 * r ^ 2 + 2 * s ^ 2 = K at e
      omega
    · exact h
  match c, hc with
  | 0, _ => left; show (1 : GaussianInt) * _ = _; rw [one_mul]
  | 2, _ => right; show (-1 : GaussianInt) * _ = _; rw [neg_one_mul]
  | 1, _ =>
    exfalso
    have e : (iU17 1 * ⟨a, b⟩).im = a := by
      show ((⟨0, 1⟩ : GaussianInt) * ⟨a, b⟩).im = a
      rw [Zsqrtd.im_mul]; ring
    rw [e] at hev; omega
  | 3, _ =>
    exfalso
    have e : (iU17 3 * ⟨a, b⟩).im = -a := by
      show ((⟨0, -1⟩ : GaussianInt) * ⟨a, b⟩).im = -a
      rw [Zsqrtd.im_mul]; ring
    rw [e] at hev; omega

end Jac

/-- info: 'TDLean.Millennium.BSD.QT.J_pm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms J_pm

end TDLean.Millennium.BSD.QT

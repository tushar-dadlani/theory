import TDLean.Audit.BridgeBSDCubeR1Split
import Mathlib.FieldTheory.Finite.Basic

/-!
# `x³ + y³ = p`, `p ≡ 1 (mod 3)`: the image of `κ` lies in `⟨ξ⟩`, `ξ = ω^{a0} π π̄²` (classical)

For a prime `p ≡ 1 (mod 3)`, `p = ππ̄` with `π = a + bω`, and `r` the root of `ω` modulo `π`
(`SplitData`): the cubic character `χ(u) = u^((p−1)/3)` of `F_p`, `ζ = χ(r) ≠ 1` (`p ≢ 1 mod 9`),
and the single numerical condition `ζ^{a0} χ(a − b − br) = 1` pin the unit part of the class.

* `phi t`: `ℤ[ω] → F_p`, `ω ↦ t` (`t = r` kills `π`, `t = −1 − r` kills `π̄`);
* `loc_one`, `loc_pi`, `loc_pib`: the local relation between `j`, `g` and `a0` in the factorisation
  `x + yω = (1 − ω)^g ωʲ ρ δ³` of `BridgeBSDCubeR1Split.beta_split` (the characters of the two
  residues of `x + yω`, of `x + y` and of `3`);
* `finish`: `κ = ξᵇ θ ω^E γ³` with `θ = q (1 − ω)^g (1 − ω²)` rational up to `1 − ω²` and
  `E + 4 + 2g ≡ 0 (mod 3)` gives `ClsX ξ p Y b` (`θ` is a unit times a cube, as in `img_inert`);
* **`img_split`**: every affine point `(X, Y)` of `Ecs p` has `Y + 12p√−3 ∈ ξᵏ K^×³`.

Checked numerically by `scripts/explore/cubesum/split_img.py`. Classical tier.
-/

namespace TDLean.Audit.BridgeBSDCubeR1Split

open WeierstrassCurve WeierstrassCurve.Affine TDLean.Audit.BSDSMinimal
open TDLean.Audit.BridgeBSDCubeRank (Ecs)
open TDLean.Audit.BridgeBSDCubeR1Alg
open TDLean.Millennium.BSD.CS
open TDLean.Millennium.BSD.SX TDLean.Millennium.BSD.SX.ZW
open TDLean.Factor.EuclidLoop (IsPrime)

/-! ## The data of a split prime -/

/-- `p = ππ̄`, `π = a + bω`, `r ≡ ω (mod π)`, `ζ = χ(r) ≠ 1`, and the local condition fixing `a0`. -/
structure SplitData (p : ℕ) where
  a : ℤ
  b : ℤ
  r : ℤ
  a0 : ℕ
  hN : a ^ 2 - a * b + b ^ 2 = p
  hr : (p : ℤ) ∣ r ^ 2 + r + 1
  hab : (p : ℤ) ∣ a + b * r
  hζ : ((r : ZMod p)) ^ ((p - 1) / 3) ≠ 1
  hloc : (((r : ZMod p)) ^ ((p - 1) / 3)) ^ a0 * (((a - b - b * r : ℤ) : ZMod p)) ^ ((p - 1) / 3) = 1

/-- `ξ = ω^{a0} π π̄²`. -/
def xiS {p : ℕ} (D : SplitData p) : KQ :=
  omK ^ D.a0 * iota ⟨D.a, D.b⟩ * iota ⟨D.a - D.b, -D.b⟩ ^ 2

/-! ## Residues and the cubic character -/

section Loc

variable {p : ℕ} [Fact p.Prime]

/-- `a + bω ↦ a + bt`. -/
def phi (t : ZMod p) (z : ZW) : ZMod p := (z.re : ZMod p) + (z.im : ZMod p) * t

theorem phi_mk (t : ZMod p) (x y : ℤ) : phi t ⟨x, y⟩ = (x : ZMod p) + (y : ZMod p) * t := rfl

theorem phi_mul {t : ZMod p} (ht : t ^ 2 + t + 1 = 0) (z w : ZW) :
    phi t (z * w) = phi t z * phi t w := by
  simp only [phi, re_mul, im_mul]; push_cast
  linear_combination (-((z.im : ZMod p) * (w.im : ZMod p))) * ht

theorem phi_one (t : ZMod p) : phi t 1 = 1 := by simp [phi, re_one, im_one]

theorem phi_om (t : ZMod p) : phi t omW = t := by simp [phi, omW]

theorem phi_sub (t : ZMod p) (z w : ZW) : phi t (z - w) = phi t z - phi t w := by
  simp only [phi, re_sub, im_sub]; push_cast; ring

theorem phi_pow {t : ZMod p} (ht : t ^ 2 + t + 1 = 0) (z : ZW) (n : ℕ) :
    phi t (z ^ n) = phi t z ^ n := by
  induction n with
  | zero => rw [pow_zero, pow_zero, phi_one]
  | succ n ih => rw [pow_succ, phi_mul ht, ih, pow_succ]

/-- The cubic character `χ(u) = u^((p−1)/3)`. -/
def chi (u : ZMod p) : ZMod p := u ^ ((p - 1) / 3)

theorem chi_mul (u v : ZMod p) : chi (u * v) = chi u * chi v := mul_pow u v _

theorem chi_pow (u : ZMod p) (n : ℕ) : chi (u ^ n) = chi u ^ n := by
  simp only [chi, ← pow_mul, mul_comm]

theorem chi_cube (hp3 : p % 3 = 1) {u : ZMod p} (hu : u ≠ 0) : chi u ^ 3 = 1 := by
  rw [chi, ← pow_mul, show (p - 1) / 3 * 3 = p - 1 by omega]
  exact ZMod.pow_card_sub_one_eq_one hu

theorem chi_ne (u : ZMod p) (hu : u ≠ 0) : chi u ≠ 0 := pow_ne_zero _ hu

theorem chi_neg_one (hp3 : p % 3 = 1) (hp2 : p % 2 = 1) : chi (-1 : ZMod p) = 1 := by
  rw [chi]; exact Even.neg_one_pow ⟨(p - 1) / 6, by omega⟩

theorem chi_cube_one (hp3 : p % 3 = 1) {d : ZMod p} (hd : d ≠ 0) : chi (d ^ 3) = 1 := by
  rw [chi_pow, chi_cube hp3 hd]

theorem zeta_mod {ζ : ZMod p} (h3 : ζ ^ 3 = 1) (n : ℕ) : ζ ^ n = ζ ^ (n % 3) := by
  conv_lhs => rw [← Nat.div_add_mod n 3, pow_add, pow_mul, h3, one_pow, one_mul]

theorem zeta_exp {ζ : ZMod p} (h3 : ζ ^ 3 = 1) (h1 : ζ ≠ 1) {A B : ℕ} (h : ζ ^ A = ζ ^ B) :
    A % 3 = B % 3 := by
  rw [zeta_mod h3 A, zeta_mod h3 B] at h
  have h0 : ζ ≠ 0 := by rintro rfl; norm_num at h3
  have n2 : ζ ^ 2 ≠ 1 := fun e => h1 (by linear_combination h3 - ζ * e)
  have n12 : ζ ≠ ζ ^ 2 := fun e => h1 (by linear_combination (-ζ ^ 2) * e + (1 - ζ) * h3)
  rcases (show A % 3 = 0 ∨ A % 3 = 1 ∨ A % 3 = 2 by omega) with ha | ha | ha <;>
  rcases (show B % 3 = 0 ∨ B % 3 = 1 ∨ B % 3 = 2 by omega) with hb | hb | hb <;>
  rw [ha, hb] at h ⊢ <;> simp only [pow_zero, pow_one] at h <;>
  first | rfl | (exfalso; first | exact h1 h.symm | exact h1 h | exact n2 h.symm | exact n2 h | exact n12 h | exact n12 h.symm)

/-- A cube root of unity is a power of `ζ`. -/
theorem ind {ζ x : ZMod p} (h3 : ζ ^ 3 = 1) (h1 : ζ ≠ 1) (hx : x ^ 3 = 1) : ∃ e : ℕ, x = ζ ^ e := by
  have hq : ζ ^ 2 + ζ + 1 = 0 := by
    have : (ζ - 1) * (ζ ^ 2 + ζ + 1) = 0 := by linear_combination h3
    exact (mul_eq_zero.mp this).resolve_left (sub_ne_zero.mpr h1)
  have : (x - 1) * ((x - ζ) * (x - ζ ^ 2)) = 0 := by
    linear_combination hx + (x - x ^ 2) * hq + (x - 1) * h3
  rcases mul_eq_zero.mp this with h | h
  · exact ⟨0, by rw [pow_zero]; linear_combination h⟩
  rcases mul_eq_zero.mp h with h | h
  · exact ⟨1, by rw [pow_one]; linear_combination h⟩
  · exact ⟨2, by linear_combination h⟩

/-- **The local relation, `ρ = 1`** (`p ∣ x + y`). -/
theorem loc_one (hp3 : p % 3 = 1) (hp2 : p % 2 = 1) {t s : ZMod p} (ht : t ^ 2 + t + 1 = 0)
    (hs : s = t ^ 2) (ht1 : 1 - t ≠ 0) (hζ : chi t ≠ 1) {X Y d1 d2 : ZMod p} {g j : ℕ} (hg : g < 2)
    (hxy : X + Y = 0) (hY : Y ≠ 0) (e1 : X + Y * t = (1 - t) ^ g * (t ^ j * d1 ^ 3))
    (e2 : X + Y * s = (1 - s) ^ g * (s ^ j * d2 ^ 3)) : (j + 4 + 2 * g) % 3 = 0 := by
  subst hs
  have t3 : t ^ 3 = 1 := by linear_combination (t - 1) * ht
  have t0 : t ≠ 0 := by rintro rfl; norm_num at t3
  have hζ3 : chi t ^ 3 = 1 := chi_cube hp3 t0
  have hm1 := chi_neg_one hp3 hp2
  have l1 : X + Y * t = (-1) * ((1 - t) * Y) := by linear_combination hxy
  have l2 : X + Y * t ^ 2 = (1 - t) * Y * t ^ 2 := by linear_combination hxy + Y * t3
  have l3 : 1 - t ^ 2 = (-1) * ((1 - t) * t ^ 2) := by linear_combination (-1 : ZMod p) * t3
  have n1 : X + Y * t ≠ 0 := by
    rw [l1]; exact mul_ne_zero (neg_ne_zero.2 one_ne_zero) (mul_ne_zero ht1 hY)
  have n2 : X + Y * t ^ 2 ≠ 0 := by rw [l2]; exact mul_ne_zero (mul_ne_zero ht1 hY) (pow_ne_zero _ t0)
  have d1n : d1 ≠ 0 := by rintro rfl; apply n1; rw [e1]; ring
  have d2n : d2 ≠ 0 := by rintro rfl; apply n2; rw [e2]; ring
  have c1 : chi (1 - t) * chi Y = chi (1 - t) ^ g * chi t ^ j := by
    have h := congrArg chi e1
    rw [l1] at h
    simp only [chi_mul, chi_pow, hm1, chi_cube hp3 d1n] at h
    linear_combination h
  have c2 : chi (1 - t) * chi Y * chi t ^ 2 = (chi (1 - t) * chi t ^ 2) ^ g * (chi t ^ 2) ^ j := by
    have h := congrArg chi e2
    rw [l2, l3] at h
    simp only [chi_mul, chi_pow, hm1, chi_cube hp3 d2n] at h
    linear_combination h
  obtain ⟨e1', he1⟩ := ind hζ3 hζ (chi_cube hp3 ht1)
  obtain ⟨eY, heY⟩ := ind hζ3 hζ (chi_cube hp3 hY)
  rw [he1, heY] at c1 c2
  have H1 := zeta_exp hζ3 hζ (show chi t ^ (e1' + eY) = chi t ^ (e1' * g + j) by
    rcases (show g = 0 ∨ g = 1 by omega) with rfl | rfl <;> (rw [show chi t ^ (e1' + eY) = chi t ^ e1' * chi t ^ eY by ring, c1]; ring))
  have H2 := zeta_exp hζ3 hζ (show chi t ^ (e1' + eY + 2) = chi t ^ ((e1' + 2) * g + 2 * j) by
    rcases (show g = 0 ∨ g = 1 by omega) with rfl | rfl <;> (rw [show chi t ^ (e1' + eY + 2) = chi t ^ e1' * chi t ^ eY * chi t ^ 2 by ring, c2]; ring))
  rcases (show g = 0 ∨ g = 1 by omega) with rfl | rfl <;> omega

/-- **The local relation, `ρ = π`** (`p ∣ x + ry`; the residue modulo `π̄`). -/
theorem loc_pi (hp3 : p % 3 = 1) (hp2 : p % 2 = 1) {t s : ZMod p} (ht : t ^ 2 + t + 1 = 0)
    (hs : s = t ^ 2) (ht1 : 1 - t ≠ 0) (hζ : chi t ≠ 1) {X Y C w d : ZMod p} {g j a0 : ℕ}
    (hg : g < 2) (hX : X + t * Y = 0) (hXY : X + Y ≠ 0) (hC : 3 ^ g * (X + Y) = C ^ 3)
    (hw : chi t ^ a0 * chi w = 1) (e : X + Y * s = (1 - s) ^ g * (s ^ j * (w * d ^ 3))) :
    (j + a0 + 4 + 2 * g) % 3 = 0 := by
  subst hs
  have t3 : t ^ 3 = 1 := by linear_combination (t - 1) * ht
  have t0 : t ≠ 0 := by rintro rfl; norm_num at t3
  have hζ3 : chi t ^ 3 = 1 := chi_cube hp3 t0
  have hm1 := chi_neg_one hp3 hp2
  have l : X + Y * t ^ 2 = (-1) * (t * (X + Y)) := by linear_combination (1 + t) * hX
  have l3 : 1 - t ^ 2 = (-1) * ((1 - t) * t ^ 2) := by linear_combination (-1 : ZMod p) * t3
  have h3 : (3 : ZMod p) = (1 - t) * (1 - t ^ 2) := by linear_combination ht - t3
  have hs1 : 1 - t ^ 2 ≠ 0 := by
    rw [l3]; exact mul_ne_zero (neg_ne_zero.2 one_ne_zero) (mul_ne_zero ht1 (pow_ne_zero _ t0))
  have h30 : (3 : ZMod p) ≠ 0 := by rw [h3]; exact mul_ne_zero ht1 hs1
  have n1 : X + Y * t ^ 2 ≠ 0 := by
    rw [l]; exact mul_ne_zero (neg_ne_zero.2 one_ne_zero) (mul_ne_zero t0 hXY)
  have dn : d ≠ 0 := by rintro rfl; apply n1; rw [e]; ring
  have wn : w ≠ 0 := by rintro rfl; apply n1; rw [e]; ring
  have Cn : C ≠ 0 := by
    rintro rfl; apply mul_ne_zero (pow_ne_zero g h30) hXY; rw [hC]; ring
  have cC : chi (3 : ZMod p) ^ g * chi (X + Y) = 1 := by
    have h := congrArg chi hC
    rw [chi_mul, chi_pow, chi_pow, chi_cube hp3 Cn] at h
    exact h
  have c3 : chi (3 : ZMod p) = chi (1 - t) * (chi (1 - t) * chi t ^ 2) := by
    rw [h3, chi_mul, l3, chi_mul, chi_mul, hm1, one_mul, chi_pow]
  have c2 : chi t * chi (X + Y) = (chi (1 - t) * chi t ^ 2) ^ g * ((chi t ^ 2) ^ j * chi w) := by
    have h := congrArg chi e
    rw [l, l3] at h
    simp only [chi_mul, chi_pow, hm1, chi_cube hp3 dn] at h
    linear_combination h
  rw [c3] at cC
  obtain ⟨e1', he1⟩ := ind hζ3 hζ (chi_cube hp3 ht1)
  obtain ⟨eS, heS⟩ := ind hζ3 hζ (chi_cube hp3 hXY)
  obtain ⟨ew, hew⟩ := ind hζ3 hζ (chi_cube hp3 wn)
  rw [he1, heS] at cC
  rw [he1, heS, hew] at c2
  rw [hew] at hw
  have H1 := zeta_exp hζ3 hζ (show chi t ^ ((2 * e1' + 2) * g + eS) = chi t ^ 0 by
    rcases (show g = 0 ∨ g = 1 by omega) with rfl | rfl <;> (rw [pow_zero, ← cC]; ring))
  have H2 := zeta_exp hζ3 hζ (show chi t ^ (1 + eS) = chi t ^ ((e1' + 2) * g + 2 * j + ew) by
    rcases (show g = 0 ∨ g = 1 by omega) with rfl | rfl <;> (rw [show chi t ^ (1 + eS) = chi t * chi t ^ eS by ring, c2]; ring))
  have H3 := zeta_exp hζ3 hζ (show chi t ^ (a0 + ew) = chi t ^ 0 by rw [pow_zero, ← hw]; ring)
  rcases (show g = 0 ∨ g = 1 by omega) with rfl | rfl <;> omega

/-- **The local relation, `ρ = π̄`** (`p ∣ x + (−1 − r) y`; the residue modulo `π`). -/
theorem loc_pib (hp3 : p % 3 = 1) (hp2 : p % 2 = 1) {t s : ZMod p} (ht : t ^ 2 + t + 1 = 0)
    (hs : s = t ^ 2) (ht1 : 1 - t ≠ 0) (hζ : chi t ≠ 1) {X Y C w d : ZMod p} {g j a0 : ℕ}
    (hg : g < 2) (hX : X + s * Y = 0) (hXY : X + Y ≠ 0) (hC : 3 ^ g * (X + Y) = C ^ 3)
    (hw : chi t ^ a0 * chi w = 1) (e : X + Y * t = (1 - t) ^ g * (t ^ j * (w * d ^ 3))) :
    (j + 2 * a0 + 4 + 2 * g) % 3 = 0 := by
  subst hs
  have t3 : t ^ 3 = 1 := by linear_combination (t - 1) * ht
  have t0 : t ≠ 0 := by rintro rfl; norm_num at t3
  have hζ3 : chi t ^ 3 = 1 := chi_cube hp3 t0
  have hm1 := chi_neg_one hp3 hp2
  have l : X + Y * t = (-1) * (t ^ 2 * (X + Y)) := by
    linear_combination (1 + t ^ 2) * hX - Y * t * t3
  have l3 : 1 - t ^ 2 = (-1) * ((1 - t) * t ^ 2) := by linear_combination (-1 : ZMod p) * t3
  have h3 : (3 : ZMod p) = (1 - t) * (1 - t ^ 2) := by linear_combination ht - t3
  have hs1 : 1 - t ^ 2 ≠ 0 := by
    rw [l3]; exact mul_ne_zero (neg_ne_zero.2 one_ne_zero) (mul_ne_zero ht1 (pow_ne_zero _ t0))
  have h30 : (3 : ZMod p) ≠ 0 := by rw [h3]; exact mul_ne_zero ht1 hs1
  have n1 : X + Y * t ≠ 0 := by
    rw [l]; exact mul_ne_zero (neg_ne_zero.2 one_ne_zero) (mul_ne_zero (pow_ne_zero _ t0) hXY)
  have dn : d ≠ 0 := by rintro rfl; apply n1; rw [e]; ring
  have wn : w ≠ 0 := by rintro rfl; apply n1; rw [e]; ring
  have Cn : C ≠ 0 := by
    rintro rfl; apply mul_ne_zero (pow_ne_zero g h30) hXY; rw [hC]; ring
  have cC : chi (3 : ZMod p) ^ g * chi (X + Y) = 1 := by
    have h := congrArg chi hC
    rw [chi_mul, chi_pow, chi_pow, chi_cube hp3 Cn] at h
    exact h
  have c3 : chi (3 : ZMod p) = chi (1 - t) * (chi (1 - t) * chi t ^ 2) := by
    rw [h3, chi_mul, l3, chi_mul, chi_mul, hm1, one_mul, chi_pow]
  have c2 : chi t ^ 2 * chi (X + Y) = chi (1 - t) ^ g * (chi t ^ j * chi w) := by
    have h := congrArg chi e
    rw [l] at h
    simp only [chi_mul, chi_pow, hm1, chi_cube hp3 dn] at h
    linear_combination h
  rw [c3] at cC
  obtain ⟨e1', he1⟩ := ind hζ3 hζ (chi_cube hp3 ht1)
  obtain ⟨eS, heS⟩ := ind hζ3 hζ (chi_cube hp3 hXY)
  obtain ⟨ew, hew⟩ := ind hζ3 hζ (chi_cube hp3 wn)
  rw [he1, heS] at cC
  rw [he1, heS, hew] at c2
  rw [hew] at hw
  have H1 := zeta_exp hζ3 hζ (show chi t ^ ((2 * e1' + 2) * g + eS) = chi t ^ 0 by
    rcases (show g = 0 ∨ g = 1 by omega) with rfl | rfl <;> (rw [pow_zero, ← cC]; ring))
  have H2 := zeta_exp hζ3 hζ (show chi t ^ (2 + eS) = chi t ^ (e1' * g + j + ew) by
    rcases (show g = 0 ∨ g = 1 by omega) with rfl | rfl <;> (rw [show chi t ^ (2 + eS) = chi t ^ 2 * chi t ^ eS by ring, c2]; ring))
  have H3 := zeta_exp hζ3 hζ (show chi t ^ (a0 + ew) = chi t ^ 0 by rw [pow_zero, ← hw]; ring)
  rcases (show g = 0 ∨ g = 1 by omega) with rfl | rfl <;> omega

end Loc

/-! ## The class from a decomposition of `κ` -/

theorem nK_iota (z : ZW) : nK (iota z) = (nW z : ℚ) := by
  simp only [nK, iota, nW]; push_cast; ring

theorem iota_intCast (n : ℤ) : iota (n : ZW) = cK n := by
  ext <;> simp [iota, cK, re_intCast, im_intCast]

/-- **The class**: `κ = ξᵇ θ ω^E γ³`, `θ = q (1 − ω)^g (1 − ω²)`, `E + 4 + 2g ≡ 0` give `ClsX ξ p Y b`. -/
theorem finish {p : ℕ} (hp0 : p ≠ 0) {X Y : ℚ} (e : Y ^ 2 = X ^ 3 - 432 * (p : ℚ) ^ 2) {ξ γ : KQ}
    (hξ : nK ξ = (p : ℚ) ^ 3) {q : ℚ} {b E g : ℕ} (hg : g < 2)
    (hκ : kap p Y = ξ ^ b * (cK q * ((1 - omK) ^ g * (1 - omK ^ 2))) * omK ^ E * γ ^ 3)
    (hE : (E + 4 + 2 * g) % 3 = 0) : ClsX ξ p Y b := by
  have hX := x_ne_zeroC hp0 e
  have hp' : (p : ℚ) ≠ 0 := by exact_mod_cast hp0
  have hγ0 : γ ≠ 0 := by rintro rfl; apply kap_ne p hp0 Y; rw [hκ]; ring
  have hnγ := nK_ne hγ0
  set θ := cK q * ((1 - omK) ^ g * (1 - omK ^ 2)) with hθ
  have hN := nK_kap (p := p) e
  have hnθ : nK θ = (X / ((p : ℚ) ^ b * nK γ)) ^ 3 := by
    have h1 := congrArg nK hκ
    rw [nK_mul, nK_mul, nK_mul, nK_pow, nK_pow, nK_pow, nK_om, one_pow, mul_one, hξ, hN] at h1
    rw [div_pow, mul_pow, h1]
    field_simp
    ring
  have hden : (p : ℚ) ^ b * nK γ ≠ 0 := mul_ne_zero (pow_ne_zero _ hp') hnγ
  rcases (show g = 0 ∨ g = 1 by omega) with rfl | rfl
  · have hθ' : θ = cK q * (1 - omK ^ 2) := by simp only [θ, pow_zero, one_mul]
    have hc : -(X / ((p : ℚ) ^ b * nK γ)) ≠ 0 := neg_ne_zero.mpr (div_ne_zero hX hden)
    have hsq : θ ^ 2 = omK ^ 2 * cK ((-(X / ((p : ℚ) ^ b * nK γ))) ^ 3) := by
      rw [show (-(X / ((p : ℚ) ^ b * nK γ))) ^ 3 = -((X / ((p : ℚ) ^ b * nK γ)) ^ 3) by ring,
        ← hnθ, hθ', mul_pow, sq_one_sub_om2, nK_mul, nK_cK, nK_one_sub_om2, ← cK_pow]
      simp only [cK_neg, cK_mul]; ring
    have hθc := unit_cube_of_sq hc hsq
    obtain ⟨k, hk⟩ : ∃ k, 2 * 2 + E = 3 * k := ⟨(E + 4) / 3, by omega⟩
    have hω : omK ^ (2 * 2) * omK ^ E = (omK ^ k) ^ 3 := by
      rw [← pow_add, hk, ← pow_mul, mul_comm]
    refine ⟨omK ^ k * (cK (-(X / ((p : ℚ) ^ b * nK γ)))⁻¹ * θ) * γ, ?_⟩
    calc kap p Y = ξ ^ b * θ * omK ^ E * γ ^ 3 := hκ
      _ = ξ ^ b * (omK ^ (2 * 2) * (cK (-(X / ((p : ℚ) ^ b * nK γ)))⁻¹ * θ) ^ 3) * omK ^ E *
          γ ^ 3 := by rw [← hθc]
      _ = ξ ^ b * (omK ^ (2 * 2) * omK ^ E) *
          ((cK (-(X / ((p : ℚ) ^ b * nK γ)))⁻¹ * θ) * γ) ^ 3 := by ring
      _ = _ := by rw [hω]; ring
  · have hθ' : θ = cK (q * 3) := by simp only [θ, pow_one]; rw [one_sub_om_mul, ← cK_mul]
    have hc : X / ((p : ℚ) ^ b * nK γ) ≠ 0 := div_ne_zero hX hden
    have hsq : θ ^ 2 = omK ^ 0 * cK ((X / ((p : ℚ) ^ b * nK γ)) ^ 3) := by
      rw [← hnθ, hθ', nK_cK, ← cK_pow]; ring
    have hθc := unit_cube_of_sq hc hsq
    obtain ⟨k, hk⟩ : ∃ k, 2 * 0 + E = 3 * k := ⟨E / 3, by omega⟩
    have hω : omK ^ (2 * 0) * omK ^ E = (omK ^ k) ^ 3 := by
      rw [← pow_add, hk, ← pow_mul, mul_comm]
    refine ⟨omK ^ k * (cK (X / ((p : ℚ) ^ b * nK γ))⁻¹ * θ) * γ, ?_⟩
    calc kap p Y = ξ ^ b * θ * omK ^ E * γ ^ 3 := hκ
      _ = ξ ^ b * (omK ^ (2 * 0) * (cK (X / ((p : ℚ) ^ b * nK γ))⁻¹ * θ) ^ 3) * omK ^ E *
          γ ^ 3 := by rw [← hθc]
      _ = ξ ^ b * (omK ^ (2 * 0) * omK ^ E) *
          ((cK (X / ((p : ℚ) ^ b * nK γ))⁻¹ * θ) * γ) ^ 3 := by ring
      _ = _ := by rw [hω]; ring

/-! ## The image bound -/

theorem cast_dvd {p : ℕ} {u : ℤ} (h : (p : ℤ) ∣ u) : (u : ZMod p) = 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd u p).2 h

/-- **The image of `κ` for split `p`**: `Y + 12p√−3 ∈ ξᵏ K^×³`. -/
theorem img_split {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) (D : SplitData p) {X Y : ℚ}
    (h : (Ecs p).toAffine.Nonsingular X Y) : ∃ k, ClsX (xiS D) p Y k := by
  haveI : Fact p.Prime := ⟨hp⟩
  have hp0 : p ≠ 0 := hp.ne_zero
  have hpI : IsPrime p := Nat.prime_def.mp hp
  have hp7 : 7 ≤ p := by
    have h2 := hp.two_le
    rcases (show p = 4 ∨ 7 ≤ p by omega) with h4 | h7
    · exact absurd (h4 ▸ hp) (by norm_num)
    · exact h7
  have hp2 : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  have e := eqn_of_nsC h
  have hX := x_ne_zeroC hp0 e
  set u := (36 * p + Y) / (6 * X)
  set v := (36 * p - Y) / (6 * X)
  have huv : u ^ 3 + v ^ 3 = p := by
    simp only [u, v]; field_simp; linear_combination (216 * (p : ℚ)) * e
  have hv : v ≠ 0 := by
    intro h0
    rw [h0] at huv
    exact not_cube_kp 1 (by
      intro hd; exact hp.one_lt.ne' (Nat.dvd_one.mp hd)) u
      (by rw [← huv]; push_cast; ring)
  obtain ⟨x, y, s, hcop, hsol, hs0, hxu, hyv⟩ := coprime_model hp huv hv
  have hkey : kap p Y = cK (2 * X / s) * iota ⟨x, y⟩ * (1 - omK ^ 2) := by
    rw [iota_mk, hxu, hyv]
    have : cK (s * u) + cK (s * v) * omK = cK s * (cK u + cK v * omK) := by
      rw [cK_mul, cK_mul]; ring
    rw [this]
    rw [one_eqK]
    ext
    · simp [kap, cK, omK, u, v, pow_two]; field_simp; ring
    · simp [kap, cK, omK, u, v, pow_two]; field_simp; ring
  obtain ⟨g, j, hg, hj, ρ, δ, hδ, hcase⟩ := beta_split hpI hp7 D.hN D.hr D.hab hcop hsol
  -- the residue maps
  set t : ZMod p := (D.r : ZMod p) with htd
  have ht : t ^ 2 + t + 1 = 0 := by
    have := cast_dvd D.hr; push_cast at this; exact this
  have ht1 : 1 - t ≠ 0 := fun h0 =>
    not_dvd_one_sub hp7 D.hr ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (by push_cast; exact h0))
  set s' : ZMod p := -1 - t with hsd
  have hs' : s' = t ^ 2 := by rw [hsd]; linear_combination (-1 : ZMod p) * ht
  have ht' : s' ^ 2 + s' + 1 = 0 := by rw [hs']; linear_combination (t ^ 2 - t + 1) * ht
  have hζ : chi t ≠ 1 := D.hζ
  have hloc : chi t ^ D.a0 * chi (((D.a - D.b - D.b * D.r : ℤ) : ZMod p)) = 1 := D.hloc
  have e1 := congrArg (phi t) hδ
  have e2 := congrArg (phi s') hδ
  simp only [phi_mk, phi_mul ht, phi_pow ht, phi_sub, phi_one, phi_om] at e1
  simp only [phi_mk, phi_mul ht', phi_pow ht', phi_sub, phi_one, phi_om] at e2
  -- `ι` of the factorisation
  have hι : iota ⟨x, y⟩ = (1 - omK) ^ g * (omK ^ j * (iota ρ * iota δ ^ 3)) := by
    rw [hδ]; simp only [iota_mul, iota_pow, iota_sub, iota_one, iota_om]
  rw [hι] at hkey
  -- `ξ`
  set P := iota ⟨D.a, D.b⟩ with hPd
  set Pb := iota ⟨D.a - D.b, -D.b⟩ with hPbd
  have hPP : P * Pb = cK p := by
    rw [hPd, hPbd, ← iota_mul, show (⟨D.a - D.b, -D.b⟩ : ZW) = cjW ⟨D.a, D.b⟩ from rfl, mul_cjW,
      show nW ⟨D.a, D.b⟩ = (p : ℤ) from D.hN, iota_intCast]
    push_cast; rfl
  have hω3 : (omK ^ D.a0) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, om_cube, one_pow]
  have hinv : cK p * cK (p : ℚ)⁻¹ = 1 := cK_inv (by exact_mod_cast hp0)
  have hξ : nK (xiS D) = (p : ℚ) ^ 3 := by
    simp only [xiS]
    rw [nK_mul, nK_mul, nK_pow, nK_pow, nK_om, one_pow, nK_iota, nK_iota,
      show nW ⟨D.a, D.b⟩ = (p : ℤ) from D.hN,
      show nW ⟨D.a - D.b, -D.b⟩ = (p : ℤ) by rw [← D.hN]; simp only [nW]; ring]
    push_cast; ring
  have hP : P = xiS D ^ 2 * omK ^ D.a0 * cK (p : ℚ)⁻¹ * (cK (p : ℚ)⁻¹ * P) ^ 3 := by
    symm
    calc xiS D ^ 2 * omK ^ D.a0 * cK (p : ℚ)⁻¹ * (cK (p : ℚ)⁻¹ * P) ^ 3
        = (omK ^ D.a0) ^ 3 * ((P * Pb) * cK (p : ℚ)⁻¹) ^ 4 * P := by simp only [xiS]; ring
      _ = P := by rw [hω3, hPP, hinv]; ring
  have hPb : Pb = xiS D * omK ^ (2 * D.a0) * cK (p : ℚ)⁻¹ := by
    symm
    calc xiS D * omK ^ (2 * D.a0) * cK (p : ℚ)⁻¹
        = (omK ^ D.a0) ^ 3 * ((P * Pb) * cK (p : ℚ)⁻¹) * Pb := by simp only [xiS]; ring
      _ = Pb := by rw [hω3, hPP, hinv]; ring
  rcases hcase with ⟨rfl, hpd⟩ | ⟨rfl, hd, hnd, c, hc⟩ | ⟨rfl, hd, hnd, c, hc⟩
  · -- `ρ = 1`
    have hxy : (x : ZMod p) + (y : ZMod p) = 0 := by have := cast_dvd hpd; push_cast at this; exact this
    have hY : (y : ZMod p) ≠ 0 := by
      intro h0
      have hy : (p : ℤ) ∣ y := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 h0
      have hx : (p : ℤ) ∣ x := by
        have := dvd_sub hpd hy; simpa using this
      exact not_cop_dvd hcop (by exact_mod_cast (show 2 ≤ p by omega)) hx hy
    rw [phi_one, one_mul] at e1 e2
    have hE := loc_one hp3 hp2 ht hs' ht1 hζ hg hxy hY e1 e2
    refine ⟨0, finish hp0 e hξ hg (q := 2 * X / s) (E := j) (γ := iota δ) ?_ hE⟩
    rw [hkey, iota_one]; ring
  · -- `ρ = π`
    have hX' : (x : ZMod p) + t * (y : ZMod p) = 0 := by
      have := cast_dvd hd; push_cast at this; linear_combination this
    have hXY : (x : ZMod p) + (y : ZMod p) ≠ 0 := fun h0 =>
      hnd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (by push_cast; exact h0))
    have hC : (3 : ZMod p) ^ g * ((x : ZMod p) + (y : ZMod p)) = (c : ZMod p) ^ 3 := by
      have := congrArg (fun n : ℤ => (n : ZMod p)) hc; push_cast at this; exact this
    have hw : chi t ^ D.a0 * chi (phi s' ⟨D.a, D.b⟩) = 1 := by
      rw [phi_mk, show ((D.a : ZMod p) + (D.b : ZMod p) * s') =
        ((D.a - D.b - D.b * D.r : ℤ) : ZMod p) by rw [hsd, htd]; push_cast; ring]
      exact hloc
    have hE := loc_pi hp3 hp2 ht hs' ht1 hζ hg hX' hXY hC hw e2
    refine ⟨2, finish hp0 e hξ hg (q := 2 * X / s * (p : ℚ)⁻¹) (E := j + D.a0)
      (γ := cK (p : ℚ)⁻¹ * P * iota δ) ?_ (by omega)⟩
    rw [hkey, cK_mul]
    linear_combination (cK (2 * X / s) * (1 - omK) ^ g * omK ^ j * iota δ ^ 3 * (1 - omK ^ 2)) * hP
  · -- `ρ = π̄`
    have hX' : (x : ZMod p) + s' * (y : ZMod p) = 0 := by
      have := cast_dvd hd; push_cast at this; rw [hsd, htd]; linear_combination this
    have hXY : (x : ZMod p) + (y : ZMod p) ≠ 0 := fun h0 =>
      hnd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 (by push_cast; exact h0))
    have hC : (3 : ZMod p) ^ g * ((x : ZMod p) + (y : ZMod p)) = (c : ZMod p) ^ 3 := by
      have := congrArg (fun n : ℤ => (n : ZMod p)) hc; push_cast at this; exact this
    have hw : chi t ^ D.a0 * chi (phi t ⟨D.a - D.b, -D.b⟩) = 1 := by
      rw [phi_mk, show (((D.a - D.b : ℤ) : ZMod p) + ((-D.b : ℤ) : ZMod p) * t) =
        ((D.a - D.b - D.b * D.r : ℤ) : ZMod p) by rw [htd]; push_cast; ring]
      exact hloc
    have hE := loc_pib hp3 hp2 ht hs' ht1 hζ hg hX' hXY hC hw e1
    refine ⟨1, finish hp0 e hξ hg (q := 2 * X / s * (p : ℚ)⁻¹) (E := j + 2 * D.a0)
      (γ := iota δ) ?_ (by omega)⟩
    rw [hkey, cK_mul]
    linear_combination (cK (2 * X / s) * (1 - omK) ^ g * omK ^ j * iota δ ^ 3 * (1 - omK ^ 2)) * hPb

end TDLean.Audit.BridgeBSDCubeR1Split

/-- info: 'TDLean.Audit.BridgeBSDCubeR1Split.img_split' depends on axioms: [propext,
Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Audit.BridgeBSDCubeR1Split.img_split

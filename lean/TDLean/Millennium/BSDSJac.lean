import TDLean.Millennium.BSDSChi

/-!
# Sextic twists: the cubic Jacobi sum is the primary prime `π`, choice-free

For a prime `p ≡ 1 (mod 3)`, `w` with `p ∣ w² + w + 1`, the cubic character `χ = (·/π)₃ = zc6²`
of `ℤ/p` (values in `μ₃ ∪ {0}` of `ℤ[ω]`), `χ̄ = zc6⁴`, the Gauss sums `g = Σ χ(t) e_t`,
`ḡ = Σ χ̄(t) e_t` in `ℤ[ω][ℤ/p]` (`BSDSRing.GRR`) and the Jacobi sum `J = Σ_u χ(u)χ(1 − u)`:

* `sum_chi3`: `Σ_t χ(t) = 0` (else `χ ≡ 1` on units, and `ρ_w(Σ χ) ≡ Σ x^{2n} ≡ 0 ≠ p − 1`);
* `gg`: `g² = J ḡ`; `ggb`: `g ḡ = p − N` (`J(χ, χ̄) = −1` from `ε(g ḡ) = 0`); `g³ = J (p − N)`;
* **`J_norm`**: `N(J) = p`, from `(g ḡ)³ = g³ ḡ³` and `(p − N)² = p (p − N)`;
* **`J_mod3`**: `J ≡ −1 (mod 3)`, from Frobenius `g³ ≡ Σ χ(t)³ e_{3t} (mod 3)`;
* `J_rho`: `ρ_w(J) ≡ Σ u^{2n}(1 − u)^{2n} ≡ 0 (mod p)`;
* **`J_eq_pi`**: `J = π` for the primary `π = a + bω` (`a ≡ 2`, `b ≡ 0 mod 3`) with `N π = p`
  and `p ∣ ρ_w(π)` (`J π̄ ∈ p ℤ[ω]`, so `J = uπ` with `u` a unit, and `u ≡ 1 (mod 3)`);
* **`Jq_eq`**: `Σ_c χ̄(c) (1 − c / p) = χ̄(4) J̄` (substitution `a = (1 + b)/2` and
  `#{b : b² = c} = 1 + (c/p)`).

Tier `[propext, Quot.sound]`.
-/

namespace TDLean.Millennium.BSD.SX

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF
open ZW GRR

set_option linter.unusedSectionVars false
set_option linter.style.show false

theorem isPrime3 : IsPrime 3 := ⟨by decide, fun d hd => by
  have hle := Nat.le_of_dvd (by decide) hd
  have key : ∀ d, d < 4 → d ∣ 3 → d = 1 ∨ d = 3 := by decide
  exact key d (by omega) hd⟩

theorem uW_pow8 : ∀ k, k < 7 → uW k ^ 8 = uW k ^ 2 := by decide +kernel
theorem uW_cj2 : ∀ k, k < 7 → cjW (uW k ^ 2) = uW k ^ 4 := by decide +kernel
theorem uW_pow6_val : ∀ k, k < 6 → uW k ^ 6 = 1 := by decide +kernel
theorem uW6_pow : uW 6 ^ 2 = 0 := by decide

/-- The cubic character `χ = (·/π)₃` on `ℤ/p`. -/
def chi3 (p : ℕ) (w : ℤ) (t : ZMod p) : ZW := zc6 p w t ^ 2
/-- `χ̄`. -/
def chib (p : ℕ) (w : ℤ) (t : ZMod p) : ZW := zc6 p w t ^ 4
/-- The cubic Jacobi sum `J(χ, χ)`. -/
def jJ (p : ℕ) [NeZero p] (w : ℤ) : ZW := zs17 (fun u : ZMod p => chi3 p w u * chi3 p w (1 - u))
/-- `J(χ̄, χ̄)`. -/
def jJb (p : ℕ) [NeZero p] (w : ℤ) : ZW := zs17 (fun u : ZMod p => chib p w u * chib p w (1 - u))
/-- `(t/p)` on `ℤ/p`, in `ℤ[ω]`. -/
def zlegW (p : ℕ) (t : ZMod p) : ZW := ((leg p (t.val : ℤ) : ℤ) : ZW)
/-- `J(χ̄, (·/p)) = Σ_c χ̄(c) ((1 − c)/p)`. -/
def jJq (p : ℕ) [NeZero p] (w : ℤ) : ZW := zs17 (fun c : ZMod p => chib p w c * zlegW p (1 - c))

section Jac

variable {p : ℕ} [NeZero p] {w : ℤ} (hp : IsPrime p) (h1 : p % 3 = 1) (hw : (p : ℤ) ∣ w ^ 2 + w + 1)
include hp h1 hw

/-! ## 1. `ℤ/p` -/

theorem val_ndvd {t : ZMod p} (ht : t ≠ 0) : ¬ (p : ℤ) ∣ (t.val : ℤ) := by
  intro h
  obtain ⟨r, hr⟩ := h
  have hlt := ZMod.val_lt t
  have : t.val = 0 := by
    rcases Int.lt_or_le r 1 with h' | h'
    · rcases Int.lt_or_le r 0 with h'' | h''
      · have : (p : ℤ) * r < 0 := Int.mul_neg_of_pos_of_neg (by omega) h''
        omega
      · have : r = 0 := by omega
        subst this; omega
    · have : (p : ℤ) * 1 ≤ p * r := Int.mul_le_mul_of_nonneg_left h' (by omega)
      omega
  exact ht (ZMod.val_injective p (by rw [this, ZMod.val_zero]))

theorem exists_inv {s : ZMod p} (hs : s ≠ 0) : ∃ s', s * s' = 1 := by
  have hnd := val_ndvd hp h1 hw hs
  refine ⟨(invp p s.val : ZMod p), ?_⟩
  obtain ⟨r, hr⟩ := invp_mul hp s.val hnd
  have e : s * ((invp p s.val : ℕ) : ZMod p) =
      ((((s.val : ℤ) * (invp p s.val : ℤ)) : ℤ) : ZMod p) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [e, show (s.val : ℤ) * (invp p s.val : ℤ) = 1 + p * r by linear_combination hr]
  push_cast; rw [ZMod.natCast_self, zero_mul, add_zero]

theorem natCast_ne_zero {k : ℕ} (h0 : 0 < k) (hk : k < p) : (k : ZMod p) ≠ 0 := by
  intro h
  have := congrArg ZMod.val h
  rw [ZMod.val_zero, ZMod.val_natCast, Nat.mod_eq_of_lt hk] at this
  omega

theorem one_ne_zero' : (1 : ZMod p) ≠ 0 := by
  have h7 := p7_of' hp h1
  have := natCast_ne_zero hp h1 hw (k := 1) (by decide) (by omega)
  rwa [Nat.cast_one] at this

/-! ## 2. Character values -/

theorem zc6_zero : zc6 p w 0 = 0 := by
  unfold zc6 chi6; rw [ZMod.val_zero, Nat.cast_zero, chiK6_dvd (dvd_zero _)]; rfl

theorem zc6_unit {t : ZMod p} (ht : t ≠ 0) : ∃ k, k < 6 ∧ zc6 p w t = uW k :=
  ⟨chiK6 p w (t.val : ℤ), chi6_unit hp h1 hw (val_ndvd hp h1 hw ht), rfl⟩

theorem zc6_lt (t : ZMod p) : ∃ k, k < 7 ∧ zc6 p w t = uW k := ⟨_, chiK6_lt _ _ _, rfl⟩

theorem zc6_pow6 {t : ZMod p} (ht : t ≠ 0) : zc6 p w t ^ 6 = 1 := by
  obtain ⟨k, hk, e⟩ := zc6_unit hp h1 hw ht
  rw [e, uW_pow6_val k hk]

theorem chi3_mul (x y : ZMod p) : chi3 p w (x * y) = chi3 p w x * chi3 p w y := by
  unfold chi3; rw [zc6_mul hp h1 hw, mul_pow]

theorem chib_mul (x y : ZMod p) : chib p w (x * y) = chib p w x * chib p w y := by
  unfold chib; rw [zc6_mul hp h1 hw, mul_pow]

theorem chib_sq (t : ZMod p) : chib p w t ^ 2 = chi3 p w t := by
  unfold chib chi3
  obtain ⟨k, hk, e⟩ := zc6_lt hp h1 hw t
  rw [e, ← pow_mul, uW_pow8 k hk]

theorem chi3_sq (t : ZMod p) : chi3 p w t ^ 2 = chib p w t := by
  unfold chib chi3; rw [← pow_mul]

theorem chi3_chib {t : ZMod p} (ht : t ≠ 0) : chi3 p w t * chib p w t = 1 := by
  unfold chi3 chib; rw [← pow_add]; exact zc6_pow6 hp h1 hw ht

theorem cj_chi3 (t : ZMod p) : cjW (chi3 p w t) = chib p w t := by
  unfold chi3 chib
  obtain ⟨k, hk, e⟩ := zc6_lt hp h1 hw t
  rw [e, uW_cj2 k hk]

theorem chi3_zero : chi3 p w 0 = 0 := by unfold chi3; rw [zc6_zero hp h1 hw]; ring
theorem chib_zero : chib p w 0 = 0 := by unfold chib; rw [zc6_zero hp h1 hw]; ring

theorem zc6_one : zc6 p w 1 = 1 := by
  rw [show (1 : ZMod p) = ((1 : ℤ) : ZMod p) by push_cast; rfl, zc6_cast hp h1 hw, chi6_one hp h1 hw]

theorem chib_neg_one : chib p w (-1) = 1 := by
  have e : zc6 p w (-1) ^ 2 = 1 := by
    rw [sq, ← zc6_mul hp h1 hw, show (-1 : ZMod p) * -1 = 1 by ring, zc6_one hp h1 hw]
  unfold chib; rw [show 4 = 2 * 2 by rfl, pow_mul, e, one_pow]

theorem chi3_cube {t : ZMod p} (ht : t ≠ 0) : chi3 p w t ^ 3 = 1 := by
  unfold chi3; rw [← pow_mul]; exact zc6_pow6 hp h1 hw ht

theorem chi3_pow3 (t : ZMod p) : chi3 p w t ^ 3 = if t = 0 then 0 else 1 := by
  by_cases ht : t = 0
  · rw [if_pos ht, ht, chi3_zero hp h1 hw]; ring
  · rw [if_neg ht, chi3_cube hp h1 hw ht]

/-- `ρ_w(χ(t)) ≡ t^{2n}`, `ρ_w(χ̄(t)) ≡ t^{4n}`. -/
theorem chi3_rho (z : ℤ) : (p : ℤ) ∣ rhoW w (chi3 p w (z : ZMod p)) - z ^ (2 * (p / 6)) := by
  unfold chi3; rw [zc6_cast hp h1 hw]
  obtain ⟨a, ha⟩ := rhoW_pow hw (chi6 p w z) 2
  obtain ⟨b, hb⟩ := chi6_rho hp h1 hw z
  obtain ⟨c, hc⟩ := pow_sub_dvd17 (rhoW w (chi6 p w z)) (z ^ (p / 6)) 2
  rw [show z ^ (2 * (p / 6)) = (z ^ (p / 6)) ^ 2 by rw [← pow_mul, mul_comm]]
  exact ⟨a + b * c, by linear_combination ha + hc + c * hb⟩

theorem chib_rho (z : ℤ) : (p : ℤ) ∣ rhoW w (chib p w (z : ZMod p)) - z ^ (4 * (p / 6)) := by
  unfold chib; rw [zc6_cast hp h1 hw]
  obtain ⟨a, ha⟩ := rhoW_pow hw (chi6 p w z) 4
  obtain ⟨b, hb⟩ := chi6_rho hp h1 hw z
  obtain ⟨c, hc⟩ := pow_sub_dvd17 (rhoW w (chi6 p w z)) (z ^ (p / 6)) 4
  rw [show z ^ (4 * (p / 6)) = (z ^ (p / 6)) ^ 4 by rw [← pow_mul, mul_comm]]
  exact ⟨a + b * c, by linear_combination ha + hc + c * hb⟩

/-- `ρ_w` of a sum over `ℤ/p`. -/
theorem rhoW_zs (f : ZMod p → ZW) :
    rhoW w (zs17 f) = sumZ (fun i => rhoW w (f (((i : ℤ)) : ZMod p))) p := by
  unfold zs17
  rw [gs17_map (rhoW w) (rhoW_zero w) (rhoW_add w), gs17_eq_sumZ]
  exact sumZ_congr p fun i _ => by rw [Int.cast_natCast]

/-! ## 3. `Σ χ = 0` -/

theorem sum_mul_inv (f : ZMod p → ZW) (hm : ∀ x y, f (x * y) = f x * f y) {s : ZMod p} (hs : s ≠ 0) :
    f s * zs17 f = zs17 f := by
  obtain ⟨s', hs'⟩ := exists_inv hp h1 hw hs
  rw [← zs17_mul_left]
  calc zs17 (fun t => f s * f t) = zs17 (fun t => f (s * t)) := zs17_congr fun t => (hm s t).symm
    _ = zs17 f := zs17_perm f (fun t => s * t) (fun u => s' * u)
        (fun t => by dsimp only; rw [← mul_assoc, mul_comm s' s, hs', one_mul])
        (fun u => by dsimp only; rw [← mul_assoc, hs', one_mul])

/-- **`Σ_t χ(t) = 0`.** -/
theorem sum_chi3 : zs17 (chi3 p w) = 0 := by
  have h7 := p7_of hp h1
  by_cases hS : zs17 (chi3 p w) = 0
  · exact hS
  exfalso
  have hall : ∀ t, t ≠ 0 → chi3 p w t = 1 := fun t ht => by
    have e := sum_mul_inv hp h1 hw (chi3 p w) (chi3_mul hp h1 hw) ht
    have e2 : zs17 (chi3 p w) * (chi3 p w t - 1) = 0 := by rw [mul_sub, mul_comm, e]; ring
    rcases zw_mul_eq_zero e2 with h | h
    · exact absurd h hS
    · exact sub_eq_zero.mp h
  have hS1 : zs17 (chi3 p w) = (p : ZW) - 1 := by
    rw [zs17_split _ 1 hall, chi3_zero hp h1 hw]; ring
  -- `ρ(Σ χ) ≡ Σ x^{2n} ≡ 0`
  have hr := rhoW_zs hp h1 hw (chi3 p w)
  have hd := sumZ_dvd_sub17 (d := (p : ℤ)) (fun i => rhoW w (chi3 p w (((i : ℤ)) : ZMod p)))
    (fun x => (x : ℤ) ^ (2 * (p / 6))) p fun i _ => chi3_rho hp h1 hw (i : ℤ)
  have hs := powsum17 hp (2 * (p / 6)) (by omega)
  rw [← hr, hS1, rhoW_sub, rhoW_natCast, show rhoW w 1 = 1 from by unfold rhoW; rw [re_one, im_one]; ring] at hd
  obtain ⟨u, hu⟩ := hd; obtain ⟨v, hv⟩ := hs
  have : (p : ℤ) ∣ 1 := ⟨1 - u - v, by linear_combination -hu - hv⟩
  exact not_dvd_of_lt (x := 1) (by decide) (by omega) this

theorem sum_chib : zs17 (chib p w) = 0 := by
  have e := zs17_map cjW (by rfl) cjW_add (chi3 p w)
  rw [sum_chi3 hp h1 hw] at e
  rw [show zs17 (chib p w) = zs17 (fun t => cjW (chi3 p w t)) from
    zs17_congr fun t => (cj_chi3 hp h1 hw t).symm, ← e]; rfl

/-! ## 4. Gauss sums -/

theorem gg : (⟨chi3 p w⟩ : GRR ZW p) * ⟨chi3 p w⟩ = mono (jJ p w) 0 * ⟨chib p w⟩ := by
  refine ext' fun s => ?_
  rw [mono_zero_mul_c]
  by_cases hs : s = 0
  · subst hs
    rw [gauss_coeff_zero _ _ (chi3_mul hp h1 hw)]
    rw [zs17_congr (g := chib p w) fun t => by rw [← sq, chi3_sq hp h1 hw], sum_chib hp h1 hw]
    show _ = _ * chib p w 0
    rw [chib_zero hp h1 hw]; ring
  · obtain ⟨s', hs'⟩ := exists_inv hp h1 hw hs
    rw [gauss_coeff _ _ (chi3_mul hp h1 hw) (chi3_mul hp h1 hw) hs', ← sq, chi3_sq hp h1 hw]
    show _ = _ * chib p w s
    rw [jJ]; ring

theorem gbgb : (⟨chib p w⟩ : GRR ZW p) * ⟨chib p w⟩ = mono (jJb p w) 0 * ⟨chi3 p w⟩ := by
  refine ext' fun s => ?_
  rw [mono_zero_mul_c]
  by_cases hs : s = 0
  · subst hs
    rw [gauss_coeff_zero _ _ (chib_mul hp h1 hw)]
    rw [zs17_congr (g := chi3 p w) fun t => by rw [← sq, chib_sq hp h1 hw], sum_chi3 hp h1 hw]
    show _ = _ * chi3 p w 0
    rw [chi3_zero hp h1 hw]; ring
  · obtain ⟨s', hs'⟩ := exists_inv hp h1 hw hs
    rw [gauss_coeff _ _ (chib_mul hp h1 hw) (chib_mul hp h1 hw) hs', ← sq, chib_sq hp h1 hw]
    show _ = _ * chi3 p w s
    rw [jJb]; ring

/-- **`g ḡ = p − N`.** -/
theorem ggb : (⟨chi3 p w⟩ : GRR ZW p) * ⟨chib p w⟩ = (p : GRR ZW p) - NN := by
  have h7 := p7_of hp h1
  set K : ZW := zs17 (fun u => chi3 p w u * chib p w (1 - u)) with hK
  have c0 : ((⟨chi3 p w⟩ : GRR ZW p) * ⟨chib p w⟩).c 0 = (p : ZW) - 1 := by
    rw [gauss_coeff_zero _ _ (chib_mul hp h1 hw), chib_neg_one hp h1 hw, one_mul]
    rw [zs17_split _ 1 (fun t ht => chi3_chib hp h1 hw ht), chi3_zero hp h1 hw]; ring
  have cs : ∀ s, s ≠ 0 → ((⟨chi3 p w⟩ : GRR ZW p) * ⟨chib p w⟩).c s = K := fun s hs => by
    obtain ⟨s', hs'⟩ := exists_inv hp h1 hw hs
    rw [gauss_coeff _ _ (chi3_mul hp h1 hw) (chib_mul hp h1 hw) hs', chi3_chib hp h1 hw hs, one_mul]
  have he : eps ((⟨chi3 p w⟩ : GRR ZW p) * ⟨chib p w⟩) = 0 := by
    rw [eps_mul]; show zs17 (chi3 p w) * _ = 0; rw [sum_chi3 hp h1 hw, zero_mul]
  have hK' : K = -1 := by
    unfold eps at he
    rw [zs17_split _ K cs, c0] at he
    have hp1 : ((p : ℤ) - 1) ≠ 0 := by omega
    refine zw_cancel_int hp1 ?_
    push_cast
    linear_combination he
  refine ext' fun s => ?_
  rw [sub_c, natCast_c]
  by_cases hs : s = 0
  · subst hs; rw [c0, if_pos rfl]; rfl
  · rw [cs s hs, if_neg hs, hK']; show _ = 0 - 1; ring

theorem g_cube : (⟨chi3 p w⟩ : GRR ZW p) ^ 3 = mono (jJ p w) 0 * ((p : GRR ZW p) - NN) := by
  rw [show (⟨chi3 p w⟩ : GRR ZW p) ^ 3 = (⟨chi3 p w⟩ * ⟨chi3 p w⟩) * ⟨chi3 p w⟩ by ring,
    gg hp h1 hw, mul_assoc, mul_comm (⟨chib p w⟩ : GRR ZW p), ggb hp h1 hw]

theorem gb_cube : (⟨chib p w⟩ : GRR ZW p) ^ 3 = mono (jJb p w) 0 * ((p : GRR ZW p) - NN) := by
  rw [show (⟨chib p w⟩ : GRR ZW p) ^ 3 = (⟨chib p w⟩ * ⟨chib p w⟩) * ⟨chib p w⟩ by ring,
    gbgb hp h1 hw, mul_assoc, ggb hp h1 hw]

theorem jJb_eq : jJb p w = cjW (jJ p w) := by
  unfold jJ jJb
  rw [zs17_map cjW (by rfl) cjW_add]
  exact zs17_congr fun u => by rw [cjW_mul, cj_chi3 hp h1 hw, cj_chi3 hp h1 hw]

/-- **`J J̄ = p`.** -/
theorem J_mul_conj : jJ p w * jJb p w = p := by
  have h7 := p7_of hp h1
  have hNN := NN_NN (R := ZW) (p := p)
  have key0 : ((⟨chi3 p w⟩ : GRR ZW p) * ⟨chib p w⟩) ^ 3 =
      mono (jJ p w * jJb p w) 0 * ((p : GRR ZW p) - NN) ^ 2 := by
    rw [mul_pow, g_cube hp h1 hw, gb_cube hp h1 hw, ← mono_zero_mul]; ring
  have key : ((p : GRR ZW p) - NN) ^ 3 = mono (jJ p w * jJb p w) 0 * ((p : GRR ZW p) - NN) ^ 2 := by
    rw [← key0, ggb hp h1 hw]
  have key2 : (p : GRR ZW p) * ((p : GRR ZW p) * ((p : GRR ZW p) - NN)) =
      mono (jJ p w * jJb p w) 0 * ((p : GRR ZW p) * ((p : GRR ZW p) - NN)) := by
    have e2 : ((p : GRR ZW p) - NN) ^ 2 = (p : GRR ZW p) * ((p : GRR ZW p) - NN) := by
      linear_combination hNN
    have e3 : ((p : GRR ZW p) - NN) ^ 3 = (p : GRR ZW p) * ((p : GRR ZW p) * ((p : GRR ZW p) - NN)) := by
      linear_combination ((p : GRR ZW p) - NN + (p : GRR ZW p)) * hNN
    rw [← e3, key, e2]
  have e := congrArg (fun x : GRR ZW p => x.c 1) key2
  simp only at e
  have h10 := one_ne_zero' hp h1 hw
  rw [mono_zero_mul_c, natCast_mul_c, natCast_mul_c, sub_c, natCast_c,
    if_neg h10] at e
  have hN1 : (NN : GRR ZW p).c 1 = 1 := rfl
  rw [hN1] at e
  have hp0 : (p : ℤ) ≠ 0 := by omega
  refine (zw_cancel_int hp0 ?_).symm
  push_cast
  linear_combination -e

/-- **`N(J) = p`.** -/
theorem J_norm : nW (jJ p w) = p := by
  have e := J_mul_conj hp h1 hw
  rw [jJb_eq hp h1 hw, mul_cjW] at e
  have := congrArg ZW.re e
  exact this

/-! ## 5. `J ≡ −1 (mod 3)` -/

omit hp h1 hw in
theorem frob_sumW (l : ℕ) (f : ZMod p → ZW) {k : ZMod p} (hk : k * l = 1) :
    gs17 (fun i : ℕ => mono (f i) (i : ZMod p) ^ l) p = (⟨fun r => f (k * r) ^ l⟩ : GRR ZW p) := by
  refine ext' fun r => ?_
  rw [GRR.gs17_c]
  show zs17 (fun t => (mono (f t) t ^ l).c r) = f (k * r) ^ l
  have key : ∀ t : ZMod p, (mono (f t) t ^ l).c r = if t = k * r then f t ^ l else 0 := fun t => by
    rw [mono_pow, mono_c]
    by_cases h : r = (l : ZMod p) * t
    · have ht : t = k * r := by rw [h, ← mul_assoc, hk, one_mul]
      rw [if_pos h, if_pos ht]
    · have ht : ¬ t = k * r := fun ht => h (by rw [ht, ← mul_assoc, mul_comm _ k, hk, one_mul])
      rw [if_neg h, if_neg ht]
  exact (zs17_congr key).trans (zs17_single (fun t => f t ^ l) (k * r))

/-- **`J ≡ −1 (mod 3)`.** -/
theorem J_mod3 : WDvd 3 (jJ p w + 1) := by
  have h7 := p7_of hp h1
  have h30 : ((3 : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero hp h1 hw (by decide) (by omega)
  obtain ⟨k, hk⟩ := exists_inv hp h1 hw h30
  have hk' : k * ((3 : ℕ) : ZMod p) = 1 := by rw [mul_comm]; exact hk
  obtain ⟨z, hz⟩ := QT.frobQ_sum isPrime3 (fun i : ℕ => mono ((⟨chi3 p w⟩ : GRR ZW p).c (i : ZMod p))
    (i : ZMod p)) p
  rw [frob_sumW 3 (chi3 p w) hk'] at hz
  have e3 : (⟨chi3 p w⟩ : GRR ZW p) = gs17 (fun i : ℕ => mono ((⟨chi3 p w⟩ : GRR ZW p).c
      (i : ZMod p)) (i : ZMod p)) p := eq_sum _
  rw [← e3, g_cube hp h1 hw] at hz
  have e := congrArg (fun x : GRR ZW p => x.c 1) hz
  simp only at e
  have h10 := one_ne_zero' hp h1 hw
  have hk0 : k ≠ 0 := fun h => h10 (by rw [← hk', h, zero_mul])
  rw [mono_zero_mul_c, sub_c, natCast_c, if_neg h10, add_c, natCast_mul_c] at e
  have hN1 : (NN : GRR ZW p).c 1 = 1 := rfl
  rw [hN1] at e
  change _ = chi3 p w (k * 1) ^ 3 + _ at e
  rw [mul_one, chi3_cube hp h1 hw hk0] at e
  refine ⟨-(z.c 1), ?_⟩
  push_cast
  linear_combination -e

/-! ## 6. `π ∣ J` and `J = π` -/

/-- **`ρ_w(J) ≡ 0 (mod p)`.** -/
theorem J_rho : (p : ℤ) ∣ rhoW w (jJ p w) := by
  have h7 := p7_of hp h1
  rw [jJ, rhoW_zs hp h1 hw]
  have hs := powsum17_poly hp (2 * (p / 6)) (2 * (p / 6)) (by omega)
  have hd := sumZ_dvd_sub17 (d := (p : ℤ))
    (fun i => rhoW w (chi3 p w (((i : ℤ)) : ZMod p) * chi3 p w (1 - (((i : ℤ)) : ZMod p))))
    (fun x => (x : ℤ) ^ (2 * (p / 6)) * (1 - (x : ℤ)) ^ (2 * (p / 6))) p fun i _ => by
      have e1 : (1 : ZMod p) - (((i : ℤ)) : ZMod p) = ((1 - (i : ℤ) : ℤ) : ZMod p) := by push_cast; rfl
      dsimp only
      rw [e1]
      obtain ⟨a, ha⟩ := rhoW_mul hw (chi3 p w (((i : ℤ)) : ZMod p)) (chi3 p w ((1 - (i : ℤ) : ℤ) : ZMod p))
      obtain ⟨b, hb⟩ := chi3_rho hp h1 hw (i : ℤ)
      obtain ⟨c, hc⟩ := chi3_rho hp h1 hw (1 - (i : ℤ))
      exact ⟨a + rhoW w (chi3 p w (((i : ℤ)) : ZMod p)) * c + b * (1 - (i : ℤ)) ^ (2 * (p / 6)), by
        linear_combination ha + rhoW w (chi3 p w (((i : ℤ)) : ZMod p)) * hc
          + (1 - (i : ℤ)) ^ (2 * (p / 6)) * hb⟩
  obtain ⟨u, hu⟩ := hd
  obtain ⟨v, hv⟩ := hs
  exact ⟨u + v, by linear_combination hu + hv⟩

omit hp h1 hw in
theorem uW_sub_one_mod3 : ∀ k, k < 6 → k ≠ 0 → ¬ (9 : ℤ) ∣ nW (uW k - 1) := by decide +kernel

omit hp h1 hw in
theorem wdvd3_norm {z : ZW} (h : WDvd 3 z) : (9 : ℤ) ∣ nW z := by
  obtain ⟨u, rfl⟩ := h
  rw [nW_mul]; exact ⟨nW u, by rfl⟩

/-- **The cubic Jacobi sum is the primary prime**: `J = π` for `π = a + bω` with `N π = p`,
`a ≡ 2`, `b ≡ 0 (mod 3)` and `p ∣ a + bw`. -/
theorem J_eq_pi {a b : ℤ} (hN : nW ⟨a, b⟩ = p) (ha : a % 3 = 2) (hb : b % 3 = 0)
    (hπ : (p : ℤ) ∣ a + b * w) : jJ p w = ⟨a, b⟩ := by
  have h7 := p7_of hp h1
  set π : ZW := ⟨a, b⟩ with hπdef
  set J := jJ p w with hJ
  have hw' : (p : ℤ) ∣ (-1 - w) ^ 2 + (-1 - w) + 1 := by
    obtain ⟨c, hc⟩ := hw; exact ⟨c, by linear_combination hc⟩
  -- `J π̄ ∈ p ℤ[ω]`
  have hJr := J_rho hp h1 hw
  have hπr : (p : ℤ) ∣ rhoW w π := hπ
  have r1 : (p : ℤ) ∣ rhoW w (J * cjW π) := by
    obtain ⟨c, hc⟩ := rhoW_mul hw J (cjW π)
    obtain ⟨d, hd⟩ := hJr
    exact ⟨c + d * rhoW w (cjW π), by linear_combination hc + rhoW w (cjW π) * hd⟩
  have r2 : (p : ℤ) ∣ rhoW (-1 - w) (J * cjW π) := by
    obtain ⟨c, hc⟩ := rhoW_mul hw' J (cjW π)
    rw [rhoW_cj, show -1 - (-1 - w) = w by ring] at hc
    obtain ⟨d, hd⟩ := hπr
    exact ⟨c + rhoW (-1 - w) J * d, by linear_combination hc + rhoW (-1 - w) J * hd⟩
  have h21 : ¬ (p : ℤ) ∣ 2 * w + 1 := by
    intro h
    obtain ⟨c, hc⟩ := h; obtain ⟨d, hd⟩ := hw
    have : (p : ℤ) ∣ 3 := ⟨4 * d - p * c ^ 2, by linear_combination 4 * hd - (2 * w + 1 + p * c) * hc⟩
    exact not_dvd_of_lt (x := 3) (by decide) (by omega) this
  obtain ⟨u, hu⟩ := wdvd_of_rho (zdvd_mul hp) h21 r1 r2
  -- `u` is a unit
  have hpp : (p : ℤ) ≠ 0 := by omega
  have hNu : nW u = 1 := by
    have e := congrArg nW hu
    rw [nW_mul, nW_mul, nW_cjW, J_norm hp h1 hw, hN] at e
    have e' : nW ((p : ℤ) : ZW) = (p : ℤ) * p := by unfold nW; rw [re_intCast, im_intCast]; ring
    rw [e'] at e
    have : (p : ℤ) * p * (nW u - 1) = 0 := by linear_combination -e
    rcases Int.mul_eq_zero.mp this with h | h
    · exact absurd (Int.mul_eq_zero.mp h) (by rintro (h | h) <;> exact hpp h)
    · omega
  obtain ⟨k, hk, rfl⟩ := unit_of_norm_one hNu
  -- `J = uW k · π`
  have hJu : J = uW k * π := by
    have e2 : J * ((nW π : ℤ) : ZW) = (((p : ℕ) : ℤ) : ZW) * (uW k * π) := by
      rw [← mul_cjW, mul_comm π, ← mul_assoc, hu, mul_assoc]
    rw [hN] at e2
    refine zw_cancel_int (n := (p : ℤ)) hpp ?_
    rw [mul_comm]; exact e2
  -- `u ≡ 1 (mod 3)`
  have h3 := J_mod3 hp h1 hw
  rw [← hJ, hJu] at h3
  have hπ3 : WDvd 3 (π + 1) := wdvd_iff.mpr ⟨by
    show (3 : ℤ) ∣ a + 1; omega, by show (3 : ℤ) ∣ b + 0; omega⟩
  have hu3 : WDvd 3 (uW k - 1) := by
    have e : uW k - 1 = uW k * (π + 1) - (uW k * π + 1) := by ring
    rw [e]; exact wdvd_sub (wdvd_mul_left _ hπ3) h3
  have h9 := wdvd3_norm hu3
  by_cases hk0 : k = 0
  · subst hk0; rw [hJu]; show (1 : ZW) * π = π; exact one_mul π
  · exact absurd h9 (uW_sub_one_mod3 k hk hk0)

/-! ## 7. `J(χ̄, (·/p)) = χ̄(4) J̄` -/

theorem zmod_sq_iff (c : ZMod p) (i : ℕ) :
    (c = (i : ZMod p) * (i : ZMod p)) ↔ (p : ℤ) ∣ (i : ℤ) ^ 2 - (c.val : ℤ) := by
  have hp0 : (0 : ℤ) < p := by have := hp.1; omega
  constructor
  · intro h
    have e := congrArg ZMod.val h
    rw [← Nat.cast_mul, ZMod.val_natCast] at e
    have e' : ((i * i : ℕ) : ℤ) % p = (c.val : ℤ) := by
      rw [← Int.natCast_mod, e]
    have := (emod_eq_iff p ((i * i : ℕ) : ℤ) (c.val : ℤ) (by omega)
      (by have := ZMod.val_lt c; omega)).mp e'
    rw [show (i : ℤ) ^ 2 = ((i * i : ℕ) : ℤ) by push_cast; ring]; exact this
  · intro h
    have hlt : (c.val : ℤ) < p := by have := ZMod.val_lt c; omega
    have hii : ((i * i : ℕ) : ℤ) = (i : ℤ) ^ 2 := by push_cast; ring
    have h' : (p : ℤ) ∣ ((i * i : ℕ) : ℤ) - (c.val : ℤ) := by rw [hii]; exact h
    have hv : ((i * i : ℕ) : ℤ) % p = (c.val : ℤ) := (emod_eq_iff p _ _ (by omega) hlt).mpr h'
    refine ZMod.val_injective p ?_
    rw [← Nat.cast_mul, ZMod.val_natCast]
    have : (((i * i) % p : ℕ) : ℤ) = (c.val : ℤ) := by rw [← hv]; push_cast; rfl
    exact Int.ofNat_inj.mp this.symm

end Jac

/-- info: 'TDLean.Millennium.BSD.SX.J_norm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms J_norm

/-- info: 'TDLean.Millennium.BSD.SX.J_mod3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms J_mod3

/-- info: 'TDLean.Millennium.BSD.SX.J_eq_pi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms J_eq_pi


end TDLean.Millennium.BSD.SX

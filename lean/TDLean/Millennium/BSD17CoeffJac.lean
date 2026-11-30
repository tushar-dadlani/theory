import TDLean.Millennium.BSD17CoeffGauss
import TDLean.Millennium.BSD17CoeffPhi

/-!
# BSD (rank 2, `y² = x³ − 17x`): the quartic Jacobi sum is `±π` or `±iπ`, choice-free

For `p ≡ 1 (mod 4)` prime, `p ∣ I² + 1`, `J = Σ_u χ(u)χ(1 − u)` (`BSD17CoeffGauss`):

* **`J17_norm`**: `N(J) = Re(J)² + Im(J)² = p`. With `g̃ = Σ χ̄(t) e_t` (`χ̄ = χ³`):
  `g g̃ = ε p − ε N` (`ε = χ̄(−1) = ±1`; the constant `J(χ, χ̄) = −ε` is forced by `ε(g g̃) = 0`),
  so `(g g̃)² = p² − pN`, while `g² g̃² = J J̄ G² = J J̄ (p − N)`; compare the `e₁` coefficients.
* **`J17_rho`**: `ρ(J) ≡ Σ_u u^m (1 − u)^m ≡ 0 (mod p)` (`powsum17_poly`), i.e. `π ∣ J` for the
  prime `π` with `ρ(π) ≡ 0`.
-/

namespace TDLean.Millennium.BSD.CF

open TDLean.Factor.EuclidLoop (IsPrime)
open GR17

set_option linter.unusedSectionVars false

/-- Complex conjugation on `ℤ[i]`. -/
def cj17 (z : GaussianInt) : GaussianInt := ⟨z.re, -z.im⟩

theorem cj17_mul (z w : GaussianInt) : cj17 (z * w) = cj17 z * cj17 w := by
  refine Zsqrtd.ext ?_ ?_ <;> simp only [cj17, Zsqrtd.re_mul, Zsqrtd.im_mul] <;> ring

theorem cj17_add (z w : GaussianInt) : cj17 (z + w) = cj17 z + cj17 w := by
  refine Zsqrtd.ext ?_ ?_ <;> simp only [cj17, Zsqrtd.re_add, Zsqrtd.im_add]; ring

theorem cj17_iU : ∀ k, k < 5 → cj17 (iU17 k) = iU17 k ^ 3 := by decide +kernel

section Jac

variable {p : ℕ} [NeZero p] {I : ℤ} (hp : IsPrime p) (h1 : p % 4 = 1) (hI : (p : ℤ) ∣ I ^ 2 + 1)
include hp h1 hI

/-- A totally multiplicative `f` with `f² = (·/p)`: `(Σ f(t) e_t)² = J(f, f) G`. -/
theorem gg_gen17 (f : ZMod p → GaussianInt) (hm : ∀ x y, f (x * y) = f x * f y)
    (hsq : ∀ t, f t ^ 2 = zleg17 p t) :
    (⟨f⟩ : GR17 p) * ⟨f⟩ = mono (zs17 (fun u => f u * f (1 - u))) 0 * gL17 p := by
  refine ext' fun s => ?_
  rw [mono_zero_mul_c]
  by_cases hs : s = 0
  · subst hs
    rw [gauss_coeff17_zero _ _ hm]
    rw [zs17_congr (g := zleg17 p) fun t => by rw [← hsq, sq]]
    rw [sum_zleg17 hp h1 hI, mul_zero]
    show _ = _ * zleg17 p 0
    rw [zleg17_zero hp h1 hI, mul_zero]
  · obtain ⟨s', hs'⟩ := exists_inv17 hp h1 hI hs
    rw [gauss_coeff17 _ _ hm hm hs', ← sq, hsq]
    show _ = _ * zleg17 p s
    ring

/-- `χ̄ = χ³` on `ℤ/p`. -/
def zchb17 (p : ℕ) (I : ℤ) (t : ZMod p) : GaussianInt := zchi17 p I t ^ 3

theorem zchb17_mul (x y : ZMod p) : zchb17 p I (x * y) = zchb17 p I x * zchb17 p I y := by
  unfold zchb17; rw [zchi17_mul hp h1 hI, mul_pow]

theorem zleg17_cube (t : ZMod p) : zleg17 p t ^ 3 = zleg17 p t := by
  by_cases ht : t = 0
  · subst ht; rw [zleg17_zero hp h1 hI]; rfl
  · rw [pow_succ, sq, zleg17_unit hp h1 hI ht, one_mul]

theorem zchb17_sq (t : ZMod p) : zchb17 p I t ^ 2 = zleg17 p t := by
  unfold zchb17
  rw [← pow_mul, show 3 * 2 = 2 * 3 by rfl, pow_mul, zchi17_sq hp h1 hI, zleg17_cube hp h1 hI]

/-- `J̄ = Σ χ̄(u)χ̄(1 − u)`. -/
def jB17 (p : ℕ) (I : ℤ) : GaussianInt :=
  zs17 (fun u : ZMod p => zchb17 p I u * zchb17 p I (1 - u))

omit hp h1 hI in
theorem jB17_eq : jB17 p I = cj17 (jJ17 p I) := by
  unfold jB17 jJ17
  rw [zs17_map cj17 rfl cj17_add]
  refine zs17_congr fun u => ?_
  rw [cj17_mul]
  unfold zchb17
  rw [zchi17_def, zchi17_def, chiG17, chiG17, cj17_iU _ (chiK17_lt' _), cj17_iU _ (chiK17_lt' _)]

theorem eps_gen17 (f : ZMod p → GaussianInt) (hm : ∀ x y, f (x * y) = f x * f y)
    (hsq : ∀ t, f t ^ 2 = zleg17 p t) : eps (⟨f⟩ : GR17 p) = 0 := by
  have e := congrArg eps (gg_gen17 hp h1 hI f hm hsq)
  rw [eps_mul, eps_mul, eps_mono17, eps_gL17 hp h1 hI, mul_zero] at e
  exact gi_sq_zero17 e

theorem one_ne_zero17 : (1 : ZMod p) ≠ 0 := by
  intro h
  have := congrArg ZMod.val h
  rw [ZMod.val_zero, ← Nat.cast_one, ZMod.val_natCast,
    Nat.mod_eq_of_lt (by have := p5_17 hp h1; omega)] at this
  exact Nat.one_ne_zero this

/-- **`N(J) = p`**: `J J̄ = p`. -/
theorem J17_mul_conj : jJ17 p I * jB17 p I = p := by
  have hmc := zchi17_mul (p := p) hp h1 hI
  have hmb := zchb17_mul (p := p) hp h1 hI
  set g : GR17 p := ⟨zchi17 p I⟩ with hg
  set gb : GR17 p := ⟨zchb17 p I⟩ with hgb
  set ε : GaussianInt := zchb17 p I (-1) with hε
  have hε2 : ε * ε = 1 := by
    rw [hε, ← sq, zchb17_sq hp h1 hI, zleg17_neg_one hp h1 hI]
  set K : GaussianInt := zs17 (fun u => zchi17 p I u * zchb17 p I (1 - u)) with hK
  -- coefficients of `g g̃`
  have c0 : (g * gb).c 0 = ε * ((p : GaussianInt) - 1) := by
    rw [hg, hgb, gauss_coeff17_zero _ _ hmb]
    rw [zs17_congr (g := fun t => zleg17 p t * zleg17 p t) fun t => by
      show _ = zleg17 p t * zleg17 p t
      unfold zchb17
      rw [show zchi17 p I t * zchi17 p I t ^ 3 = (zchi17 p I t ^ 2) * (zchi17 p I t ^ 2) by ring,
        zchi17_sq hp h1 hI]]
    rw [sum_zleg17_sq hp h1 hI]
  have cs : ∀ s, s ≠ 0 → (g * gb).c s = K := fun s hs => by
    obtain ⟨s', hs'⟩ := exists_inv17 hp h1 hI hs
    rw [hg, hgb, gauss_coeff17 _ _ hmc hmb hs']
    unfold zchb17
    rw [show zchi17 p I s * zchi17 p I s ^ 3 = (zchi17 p I s ^ 2) * (zchi17 p I s ^ 2) by ring,
      zchi17_sq hp h1 hI, zleg17_unit hp h1 hI hs, one_mul]
    rfl
  -- `ε(g g̃) = 0` forces `K = −ε`
  have he : eps (g * gb) = 0 := by
    rw [eps_mul, eps_gen17 hp h1 hI _ hmc (zchi17_sq hp h1 hI), zero_mul]
  have hK' : K = -ε := by
    unfold eps at he
    rw [zs17_split _ K cs, c0] at he
    have hp1 : ((p : ℤ) - 1) ≠ 0 := by have := p5_17 hp h1; omega
    refine gi_cancel17 hp1 ?_
    push_cast
    linear_combination he
  have hggb : g * gb = mono (ε * p) 0 - mono ε 0 * NN := by
    refine ext' fun s => ?_
    rw [sub_c, mono_zero_mul_c, mono_c]
    by_cases hs : s = 0
    · subst hs; rw [c0, if_pos rfl]; show _ = _ - ε * 1; ring
    · rw [cs s hs, if_neg hs, hK']; show _ = 0 - ε * 1; ring
  -- `(g g̃)² = g² g̃²`
  have hsq1 := gg_gen17 hp h1 hI (zchi17 p I) hmc (zchi17_sq hp h1 hI)
  have hsq2 := gg_gen17 hp h1 hI (zchb17 p I) hmb (zchb17_sq hp h1 hI)
  have hGG := GG17 (p := p) (I := I) hp h1 hI
  have hNN := NN17 (p := p)
  have key : (g * gb) * (g * gb) = mono (jJ17 p I * jB17 p I) 0 * ((p : GR17 p) - NN) := by
    rw [show (g * gb) * (g * gb) = (g * g) * (gb * gb) by ring, hg, hgb, hsq1, hsq2]
    rw [show mono (zs17 fun u => zchi17 p I u * zchi17 p I (1 - u)) 0 * gL17 p *
      (mono (zs17 fun u => zchb17 p I u * zchb17 p I (1 - u)) 0 * gL17 p) =
      (mono (jJ17 p I) 0 * mono (jB17 p I) 0) * (gL17 p * gL17 p) by unfold jJ17 jB17; ring]
    rw [mono_zero_mul17, hGG]
  have hEE : (mono ε 0 : GR17 p) * mono ε 0 = 1 := by rw [mono_zero_mul17, hε2]; rfl
  have hP : (mono (ε * p) 0 : GR17 p) = mono ε 0 * (p : GR17 p) := by
    rw [natCast_eq_mono, mono_zero_mul17]
  rw [hggb, hP] at key
  have key2 : (p : GR17 p) * (p : GR17 p) - (p : GR17 p) * NN =
      mono (jJ17 p I * jB17 p I) 0 * ((p : GR17 p) - NN) := by
    rw [← key]
    linear_combination (-((p : GR17 p) - NN) ^ 2) * hEE - hNN
  have e := congrArg (fun x : GR17 p => x.c 1) key2
  simp only at e
  have h10 := one_ne_zero17 hp h1 hI
  rw [sub_c, mono_zero_mul_c, sub_c, natCast_mul_c, natCast_mul_c, natCast_c17, if_neg h10] at e
  have hN1 : (NN : GR17 p).c 1 = 1 := rfl
  rw [hN1] at e
  linear_combination e

/-- **`N(J) = p`.** -/
theorem J17_norm : (jJ17 p I).re ^ 2 + (jJ17 p I).im ^ 2 = p := by
  have e := congrArg Zsqrtd.re (J17_mul_conj hp h1 hI)
  rw [jB17_eq, Zsqrtd.re_mul] at e
  simp only [cj17, Zsqrtd.re_natCast] at e
  linear_combination e

/-- **`ρ(J) ≡ 0 (mod p)`**. -/
theorem J17_rho : (p : ℤ) ∣ rho17 I (jJ17 p I) := by
  have hρ : rho17 I (jJ17 p I) =
      sumZ (fun i => rho17 I (chiG17 p I (i : ℤ) * chiG17 p I (1 - (i : ℤ)))) p := by
    unfold jJ17 zs17
    rw [gs17_map (rho17 I) (by unfold rho17; rw [Zsqrtd.re_zero, Zsqrtd.im_zero]; ring) (rho17_add I), gs17_eq_sumZ]
    refine sumZ_congr p fun i _ => ?_
    show rho17 I (zchi17 p I (i : ZMod p) * zchi17 p I (1 - (i : ZMod p))) = _
    rw [← Int.cast_natCast (R := ZMod p) i, show (1 : ZMod p) - ((i : ℤ) : ZMod p) =
      ((1 - (i : ℤ) : ℤ) : ZMod p) by push_cast; rfl, zchi17_cast hp h1 hI, zchi17_cast hp h1 hI]
  rw [hρ]
  have hs := powsum17_poly hp (p / 4) (p / 4) (by have := p5_17 hp h1; omega)
  have hd := sumZ_dvd_sub17 (d := (p : ℤ))
    (fun i => rho17 I (chiG17 p I (i : ℤ) * chiG17 p I (1 - (i : ℤ))))
    (fun x => (x : ℤ) ^ (p / 4) * (1 - (x : ℤ)) ^ (p / 4)) p fun i _ => by
      obtain ⟨a, ha⟩ := rho17_mul hI (chiG17 p I (i : ℤ)) (chiG17 p I (1 - (i : ℤ)))
      obtain ⟨b, hb⟩ := chiG17_rho hp h1 hI (i : ℤ)
      obtain ⟨c, hc⟩ := chiG17_rho hp h1 hI (1 - (i : ℤ))
      exact ⟨a + rho17 I (chiG17 p I (i : ℤ)) * c + b * (1 - (i : ℤ)) ^ (p / 4), by
        linear_combination ha + rho17 I (chiG17 p I (i : ℤ)) * hc + (1 - (i : ℤ)) ^ (p / 4) * hb⟩
  obtain ⟨u, hu⟩ := hd
  obtain ⟨v, hv⟩ := hs
  exact ⟨u + v, by linear_combination hu + hv⟩

end Jac

end TDLean.Millennium.BSD.CF

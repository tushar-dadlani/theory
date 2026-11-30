import TDLean.Millennium.BSD17CoeffChi

/-!
# BSD (rank 2, `y² = x³ − 17x`): quartic Gauss sums in `ℤ[i][ℤ/p]`, choice-free

For a prime `p ≡ 1 (mod 4)` and `p ∣ I² + 1`, with `χ` the quartic character of
`BSD17CoeffChi` (on `ℤ/p`), `g = Σ_t χ(t) e_t`, `G = Σ_t (t/p) e_t`, `N = Σ_t e_t` and the Jacobi
sum `J = Σ_u χ(u)χ(1 − u)`:

* `gg17`: `g² = J G`; `GG17`: `G² = p − N`; `Ng17`: `N g = 0`; `NN17`: `N² = pN`;
* **`g17_pow`**: `g¹⁷ = J⁸ p⁴ g`;
* **`g17_frob`**: `g¹⁷ ≡ χ(17)⁻¹ g (mod 17)` (Frobenius, `t ↦ 17t`);
* **`J17_cong`**: `J⁸ p⁴ ≡ χ(17)⁻¹ (mod 17)` in `ℤ[i]` (the `e₁` coefficient);
* **`J17_norm`**: `N(J) = p`, from `(g g̃)² = g² g̃²` with `g̃ = Σ χ̄(t) e_t`.
-/

namespace TDLean.Millennium.BSD.CF

open TDLean.Factor.EuclidLoop (IsPrime)
open GR17

set_option linter.unusedSectionVars false

/-- Reduction mod `p` of an integer, through `ℤ/p`. -/
theorem zval_cong17 {p : ℕ} [NeZero p] (z : ℤ) : (p : ℤ) ∣ (((z : ZMod p)).val : ℤ) - z := by
  have hp0 : (0 : ℤ) < p := by have := NeZero.ne p; omega
  obtain ⟨r, hr⟩ : ∃ r : ℕ, (r : ℤ) = z % p := ⟨(z % p).toNat, Int.toNat_of_nonneg
    (Int.emod_nonneg z (by omega))⟩
  have hrp : r < p := by have := Int.emod_lt_of_pos z hp0; omega
  have hz : z = r + p * (z / p) := by rw [hr]; exact (Int.emod_add_mul_ediv z p).symm
  have e : ((z : ℤ) : ZMod p) = (r : ZMod p) := by
    rw [hz]; push_cast; rw [ZMod.natCast_self, zero_mul, add_zero]
  rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt hrp]
  exact ⟨-(z / p), by linear_combination -hz⟩

theorem zmod_eq_cast17 {p : ℕ} [NeZero p] (x : ZMod p) : x = (((x.val : ℤ)) : ZMod p) := by
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

theorem gs17_eq_sumZ (f : ℕ → ℤ) : ∀ n, gs17 f n = sumZ f n
  | 0 => rfl
  | n + 1 => by show gs17 f n + f n = sumZ f n + f n; rw [gs17_eq_sumZ f n]

theorem gs17_intCast (f : ℕ → ℤ) (n : ℕ) :
    gs17 (fun i => ((f i : ℤ) : GaussianInt)) n = ((sumZ f n : ℤ) : GaussianInt) := by
  rw [← gs17_eq_sumZ]
  exact (gs17_map (fun z : ℤ => (z : GaussianInt)) Int.cast_zero (fun x y => Int.cast_add x y) f n).symm

/-- `z² = 0 ⇒ z = 0` in `ℤ[i]`. -/
theorem gi_sq_zero17 {z : GaussianInt} (h : z * z = 0) : z = 0 := by
  have h1 : z.re * z.re - z.im * z.im = 0 := by
    have := congrArg Zsqrtd.re h; rw [Zsqrtd.re_mul, Zsqrtd.re_zero] at this
    linear_combination this
  have h2 : z.re * z.im + z.im * z.re = 0 := by
    have := congrArg Zsqrtd.im h; rw [Zsqrtd.im_mul, Zsqrtd.im_zero] at this
    linear_combination this
  have h3 : z.re * z.im = 0 := by
    have h4 : 2 * (z.re * z.im) = 0 := by linear_combination h2
    generalize z.re * z.im = X at h4 ⊢
    omega
  have hre : z.re = 0 := by
    rcases Int.mul_eq_zero.mp h3 with e | e
    · exact e
    · rw [e] at h1; exact (Int.mul_eq_zero.mp (by linear_combination h1)).elim id id
  have him : z.im = 0 := by
    rw [hre] at h1; exact (Int.mul_eq_zero.mp (by linear_combination -h1)).elim id id
  exact Zsqrtd.ext hre him

/-- Cancel a nonzero integer in `ℤ[i]`. -/
theorem gi_cancel17 {n : ℤ} (hn : n ≠ 0) {z w : GaussianInt} (h : (n : GaussianInt) * z = n * w) :
    z = w := by
  have h1 := congrArg Zsqrtd.re h
  have h2 := congrArg Zsqrtd.im h
  simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast] at h1 h2
  exact Zsqrtd.ext (Int.eq_of_mul_eq_mul_left hn (by linear_combination h1))
    (Int.eq_of_mul_eq_mul_left hn (by linear_combination h2))

section Gauss

variable {p : ℕ} [NeZero p] {I : ℤ} (hp : IsPrime p) (h1 : p % 4 = 1) (hI : (p : ℤ) ∣ I ^ 2 + 1)
include hp h1 hI

/-- `χ` on `ℤ/p`. -/
def zchi17 (p : ℕ) (I : ℤ) (t : ZMod p) : GaussianInt := chiG17 p I (t.val : ℤ)

omit hp h1 hI in
theorem zchi17_def (t : ZMod p) : zchi17 p I t = chiG17 p I (t.val : ℤ) := rfl

theorem zchi17_cast (z : ℤ) : zchi17 p I (z : ZMod p) = chiG17 p I z :=
  chiG17_congr hp h1 hI (zval_cong17 z)

theorem zchi17_mul (x y : ZMod p) : zchi17 p I (x * y) = zchi17 p I x * zchi17 p I y := by
  rw [zmod_eq_cast17 x, zmod_eq_cast17 y, ← Int.cast_mul, zchi17_cast hp h1 hI,
    zchi17_cast hp h1 hI, zchi17_cast hp h1 hI, chiG17_mul hp h1 hI]

/-- `(t/p)` on `ℤ/p`, in `ℤ[i]`. -/
def zleg17 (p : ℕ) (t : ZMod p) : GaussianInt := ((leg p (t.val : ℤ) : ℤ) : GaussianInt)

theorem zleg17_cast (z : ℤ) : zleg17 p (z : ZMod p) = ((leg p z : ℤ) : GaussianInt) := by
  unfold zleg17; rw [leg_congr p (zval_cong17 z)]

theorem zleg17_mul (x y : ZMod p) : zleg17 p (x * y) = zleg17 p x * zleg17 p y := by
  have h3 : 3 ≤ p := by have := p5_17 hp h1; omega
  rw [zmod_eq_cast17 x, zmod_eq_cast17 y, ← Int.cast_mul, zleg17_cast hp h1 hI,
    zleg17_cast hp h1 hI, zleg17_cast hp h1 hI, leg_mul hp h3, Int.cast_mul]

theorem zchi17_sq (t : ZMod p) : zchi17 p I t ^ 2 = zleg17 p t := chiG17_sq hp h1 hI _

theorem zleg17_zero : zleg17 p 0 = 0 := by
  unfold zleg17; rw [ZMod.val_zero, Nat.cast_zero, leg_dvd hp (dvd_zero _)]; rfl

theorem zleg17_unit {t : ZMod p} (ht : t ≠ 0) : zleg17 p t * zleg17 p t = 1 := by
  have h3 : 3 ≤ p := by have := p5_17 hp h1; omega
  have hnd : ¬ (p : ℤ) ∣ (t.val : ℤ) := by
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
  unfold zleg17
  rcases leg_unit hp h3 _ hnd with e | e <;> rw [e] <;> rfl

theorem zleg17_neg_one : zleg17 p (-1) = 1 := by
  rw [show (-1 : ZMod p) = ((-1 : ℤ) : ZMod p) by push_cast; rfl, zleg17_cast hp h1 hI,
    leg_neg_one hp h1]; rfl

theorem exists_inv17 {s : ZMod p} (hs : s ≠ 0) : ∃ s', s * s' = 1 := by
  have hnd : ¬ (p : ℤ) ∣ (s.val : ℤ) := by
    intro h
    have e := zleg17_unit hp h1 hI hs
    unfold zleg17 at e
    rw [leg_dvd hp h] at e
    exact absurd e (by decide)
  refine ⟨(invp p s.val : ZMod p), ?_⟩
  obtain ⟨r, hr⟩ := invp_mul hp s.val hnd
  have e : s * ((invp p s.val : ℕ) : ZMod p) =
      ((((s.val : ℤ) * (invp p s.val : ℤ)) : ℤ) : ZMod p) := by
    push_cast; rw [ZMod.natCast_zmod_val]
  rw [e, show (s.val : ℤ) * (invp p s.val : ℤ) = 1 + p * r by linear_combination hr]
  push_cast; rw [ZMod.natCast_self, zero_mul, add_zero]

/-- The Gauss sum `g = Σ χ(t) e_t`. -/
def gG17 (p : ℕ) (I : ℤ) : GR17 p := ⟨zchi17 p I⟩
/-- `G = Σ (t/p) e_t`. -/
def gL17 (p : ℕ) : GR17 p := ⟨zleg17 p⟩
/-- The Jacobi sum `J = Σ_u χ(u)χ(1 − u)`. -/
def jJ17 (p : ℕ) (I : ℤ) : GaussianInt := zs17 (fun u : ZMod p => zchi17 p I u * zchi17 p I (1 - u))

theorem sum_zleg17 : zs17 (zleg17 p) = 0 := by
  unfold zs17
  rw [gs17_congr (g := fun i => ((leg p (i : ℤ) : ℤ) : GaussianInt)) p fun i hi => by
    show zleg17 p (i : ZMod p) = _
    rw [← Int.cast_natCast (R := ZMod p) i, zleg17_cast hp h1 hI]]
  rw [gs17_intCast, sum_leg hp]; rfl

theorem sum_zleg17_sq : zs17 (fun t => zleg17 p t * zleg17 p t) = (p : GaussianInt) - 1 := by
  rw [zs17_split _ 1 (fun t ht => zleg17_unit hp h1 hI ht), zleg17_zero hp h1 hI]; ring

/-- **`g² = J G`.** -/
theorem gg17 : gG17 p I * gG17 p I = mono (jJ17 p I) 0 * gL17 p := by
  refine ext' fun s => ?_
  rw [mono_zero_mul_c]
  by_cases hs : s = 0
  · subst hs
    rw [gG17, gauss_coeff17_zero _ _ (zchi17_mul hp h1 hI)]
    rw [zs17_congr (g := zleg17 p) fun t => by rw [← zchi17_sq hp h1 hI, sq]]
    rw [sum_zleg17 hp h1 hI, mul_zero]
    show _ = _ * zleg17 p 0
    rw [zleg17_zero hp h1 hI, mul_zero]
  · obtain ⟨s', hs'⟩ := exists_inv17 hp h1 hI hs
    rw [gG17, gauss_coeff17 _ _ (zchi17_mul hp h1 hI) (zchi17_mul hp h1 hI) hs', ← sq,
      zchi17_sq hp h1 hI]
    show _ = _ * zleg17 p s
    rw [jJ17]; ring

/-- `J((·/p), (·/p)) = −1`. -/
theorem jL17 : zs17 (fun u : ZMod p => zleg17 p u * zleg17 p (1 - u)) = -1 := by
  have h3 : 3 ≤ p := by have := p5_17 hp h1; omega
  unfold zs17
  rw [gs17_congr (g := fun i => ((leg p (((i : ℤ) + 0) * ((i : ℤ) + -1)) : ℤ) : GaussianInt)) p
    fun i hi => by
      show zleg17 p (i : ZMod p) * zleg17 p (1 - (i : ZMod p)) = _
      rw [← Int.cast_natCast (R := ZMod p) i, show (1 : ZMod p) - ((i : ℤ) : ZMod p) = ((1 - (i : ℤ) : ℤ) : ZMod p) by push_cast; rfl,
        zleg17_cast hp h1 hI, zleg17_cast hp h1 hI, ← Int.cast_mul, ← leg_mul hp h3]
      rw [show (i : ℤ) * (1 - i) = -1 * (((i : ℤ) + 0) * ((i : ℤ) + -1)) by ring, leg_mul hp h3,
        leg_neg_one hp h1, one_mul]]
  rw [gs17_intCast, sum_leg_quad hp h3 0 (-1) (by
    rw [show (0 : ℤ) - -1 = 1 by rfl]; exact ndvd17_one hp h1)]
  rfl

omit hp h1 hI in
theorem natCast_c17 (n : ℕ) (s : ZMod p) :
    ((n : GR17 p)).c s = if s = 0 then (n : GaussianInt) else 0 := by
  rw [natCast_eq_mono, mono_c]

/-- **`G² = p − N`.** -/
theorem GG17 : gL17 p * gL17 p = (p : GR17 p) - NN := by
  refine ext' fun s => ?_
  rw [sub_c, natCast_c17]
  by_cases hs : s = 0
  · subst hs
    rw [gL17, gauss_coeff17_zero _ _ (zleg17_mul hp h1 hI), zleg17_neg_one hp h1 hI, one_mul,
      sum_zleg17_sq hp h1 hI, if_pos rfl]; rfl
  · obtain ⟨s', hs'⟩ := exists_inv17 hp h1 hI hs
    rw [gL17, gauss_coeff17 _ _ (zleg17_mul hp h1 hI) (zleg17_mul hp h1 hI) hs',
      zleg17_unit hp h1 hI hs, jL17 hp h1 hI, if_neg hs]
    show _ = 0 - 1; ring

omit hp h1 hI in
theorem eps_mono17 (c : GaussianInt) : eps (mono c 0 : GR17 p) = c := by
  show zs17 (fun t => if t = 0 then c else 0) = c
  exact zs17_single (fun _ => c) 0

theorem eps_gL17 : eps (gL17 p) = 0 := sum_zleg17 hp h1 hI

theorem eps_gG17 : eps (gG17 p I) = 0 := by
  have e := congrArg eps (gg17 hp h1 hI)
  rw [eps_mul, eps_mul, eps_gL17 hp h1 hI, mul_zero] at e
  exact gi_sq_zero17 e

theorem Ng17 : NN * gG17 p I = 0 := by
  rw [NN_mul, eps_gG17 hp h1 hI, mono_zero, zero_mul]

omit hp h1 hI in
theorem NN17 : (NN : GR17 p) * NN = (p : GR17 p) * NN := by
  rw [NN_mul, eps_NN, natCast_eq_mono]

omit hp h1 hI in
theorem mono_zero_mul17 (c d : GaussianInt) : (mono c 0 : GR17 p) * mono d 0 = mono (c * d) 0 := by
  rw [mono_mul, add_zero]

/-- **`g¹⁷ = J⁸ p⁴ g`.** -/
theorem g17_pow : gG17 p I ^ 17 = mono (jJ17 p I ^ 8 * (p : GaussianInt) ^ 4) 0 * gG17 p I := by
  have hg := gg17 hp h1 hI
  have hG := GG17 hp h1 hI
  have hNg := Ng17 hp h1 hI
  generalize gG17 p I = g at *
  generalize gL17 p = G at *
  generalize hS : (mono (jJ17 p I) 0 : GR17 p) = S at *
  have eS : mono (jJ17 p I ^ 8 * (p : GaussianInt) ^ 4) 0 = S ^ 8 * (p : GR17 p) ^ 4 := by
    rw [← hS, natCast_eq_mono, mono_pow, mono_pow, mul_zero, mul_zero, mono_zero_mul17]
  rw [eS]
  calc g ^ 17 = (g * g) ^ 8 * g := by ring
    _ = (S * G) ^ 8 * g := by rw [hg]
    _ = S ^ 8 * (G * G) ^ 4 * g := by ring
    _ = S ^ 8 * ((p : GR17 p) - NN) ^ 4 * g := by rw [hG]
    _ = S ^ 8 * (p : GR17 p) ^ 4 * g := by
        linear_combination (S ^ 8 * (-4 * (p : GR17 p) ^ 3 + 6 * (p : GR17 p) ^ 2 * NN
          - 4 * (p : GR17 p) * NN ^ 2 + NN ^ 3)) * hNg

omit hp h1 hI in
theorem frob_sum_eq17 (f : ZMod p → GaussianInt) (hf : ∀ t, f t ^ 17 = f t) {k : ZMod p}
    (hk : k * 17 = 1) (hmul : ∀ r, f (k * r) = f k * f r) :
    gs17 (fun i : ℕ => mono (f i) (i : ZMod p) ^ 17) p = mono (f k) 0 * (⟨f⟩ : GR17 p) := by
  refine ext' fun r => ?_
  rw [gs17_c, mono_zero_mul_c]
  show zs17 (fun t => (mono (f t) t ^ 17).c r) = _
  have key : ∀ t : ZMod p, (mono (f t) t ^ 17).c r = if t = k * r then f t else 0 := fun t => by
    rw [mono_pow, mono_c, hf]
    by_cases h : r = ((17 : ℕ) : ZMod p) * t
    · have ht : t = k * r := by rw [h, ← mul_assoc, Nat.cast_ofNat, hk, one_mul]
      rw [if_pos h, if_pos ht]
    · have ht : ¬ t = k * r := fun ht => h (by
        rw [ht, ← mul_assoc, Nat.cast_ofNat, mul_comm _ k, hk, one_mul])
      rw [if_neg h, if_neg ht]
  exact (zs17_congr key).trans ((zs17_single f (k * r)).trans (hmul r))

/-- **Frobenius**: `g¹⁷ ≡ χ(k) g (mod 17)`, `17k = 1` in `ℤ/p`. -/
theorem g17_frob {k : ZMod p} (hk : k * 17 = 1) :
    ∃ z : GR17 p, gG17 p I ^ 17 = mono (zchi17 p I k) 0 * gG17 p I + 17 * z := by
  have e := eq_sum (gG17 p I)
  obtain ⟨z, hz⟩ := frob17_sum (fun i : ℕ => mono ((gG17 p I).c (i : ZMod p)) (i : ZMod p)) p
  refine ⟨z, ?_⟩
  have e2 : gs17 (fun i : ℕ => mono ((gG17 p I).c (i : ZMod p)) (i : ZMod p) ^ 17) p
      = mono (zchi17 p I k) 0 * gG17 p I :=
    frob_sum_eq17 (zchi17 p I) (fun t => chiG17_pow17 _) hk (fun r => zchi17_mul hp h1 hI k r)
  have e3 : gG17 p I = gs17 (fun i : ℕ => mono ((gG17 p I).c (i : ZMod p)) (i : ZMod p)) p := e
  rw [← e2, ← hz, ← e3]

/-- **`J⁸ p⁴ ≡ χ(k) (mod 17)`** in `ℤ[i]`. -/
theorem J17_cong {k : ZMod p} (hk : k * 17 = 1) :
    ∃ w : GaussianInt, jJ17 p I ^ 8 * (p : GaussianInt) ^ 4 - zchi17 p I k = 17 * w := by
  obtain ⟨z, hz⟩ := g17_frob hp h1 hI hk
  rw [g17_pow hp h1 hI] at hz
  refine ⟨z.c 1, ?_⟩
  have e := congrArg (fun x : GR17 p => x.c 1) hz
  simp only at e
  rw [add_c, mono_zero_mul_c, mono_zero_mul_c, show (17 : GR17 p) = ((17 : ℕ) : GR17 p) from
    (Nat.cast_ofNat).symm, natCast_mul_c] at e
  have h1' : (gG17 p I).c 1 = 1 := by
    show zchi17 p I 1 = 1
    rw [show (1 : ZMod p) = ((1 : ℤ) : ZMod p) by push_cast; rfl, zchi17_cast hp h1 hI,
      chiG17_one hp h1 hI]
  rw [h1', mul_one, mul_one] at e
  rw [e]; push_cast; ring

end Gauss

end TDLean.Millennium.BSD.CF

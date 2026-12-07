import TDLean.Millennium.BSDQFrob

/-!
# Quartic twists: the quartic Gauss sum raised to a symbolic prime `ℓ`, choice-free

For a prime `p ≡ 1 (mod 4)`, `p ∣ I² + 1`, `χ` the quartic character mod `p` of `BSD17CoeffChi`,
`g = Σ χ(t) e_t`, `g̃ = Σ χ̄(t) e_t`, `J = J(χ, χ)` in `ℤ[i][ℤ/p]` (`BSD17CoeffGauss`), and an odd
prime `ℓ ≠ p` with `kℓ = 1` in `ℤ/p`:

* **`gauss_frob1`** (`ℓ = 4j + 1`): `J^{2j} p^j ≡ χ(k) (mod ℓ)`, from `g^ℓ = J^{2j} p^j g`
  (`g² = JG`, `G² = p − N`, `Ng = 0`) and Frobenius `g^ℓ ≡ χ(k) g` (`frobQ_sum`);
* **`gauss_frob3`** (`ℓ = 4j + 3`): `J^{2j+2} p^j ≡ ε χ(k)³ (mod ℓ)`, `ε = χ̄(−1)`, from
  `g^{ℓ+1} = J^{2j+2} p^j (p − N)` and `g^ℓ ≡ χ(k)³ g̃` (now `χ^ℓ = χ³ = χ̄`), with
  `g g̃ = ε p − ε N` (`ggb_eq`).

This is the fixed-17 argument of `BSD17CoeffGauss.J17_cong` with `17` replaced by a variable prime.
-/

namespace TDLean.Millennium.BSD.QT

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF
open TDLean.Millennium.BSD.CF.GR17

set_option linter.unusedSectionVars false

theorem iU_pow4 : ∀ c, c < 4 → iU17 c ^ 4 = 1 := by decide +kernel

/-- `u^{4q + r} = u^r` for `u ∈ {0, ±1, ±i}`, `r ≥ 1`. -/
theorem iU_pow_red {c : ℕ} (hc : c < 5) (q r : ℕ) (hr : 0 < r) : iU17 c ^ (4 * q + r) = iU17 c ^ r := by
  rcases Nat.lt_or_ge c 4 with h | h
  · rw [pow_add, pow_mul, iU_pow4 c h, one_pow, one_mul]
  · have : c = 4 := by omega
    subst this
    show (0 : GaussianInt) ^ (4 * q + r) = (0 : GaussianInt) ^ r
    rw [zero_pow (by omega), zero_pow (by omega)]

section Gauss

variable {p : ℕ} [NeZero p] {I : ℤ} (hp : IsPrime p) (h1 : p % 4 = 1) (hI : (p : ℤ) ∣ I ^ 2 + 1)
include hp h1 hI

omit hp h1 hI in
/-- **Frobenius on monomials**: `Σ_t (f(t) e_t)^ℓ = Σ_r f(kr)^ℓ e_r` for `kℓ = 1`. -/
theorem frob_sumQ (l : ℕ) (f : ZMod p → GaussianInt) {k : ZMod p} (hk : k * l = 1) :
    gs17 (fun i : ℕ => mono (f i) (i : ZMod p) ^ l) p = (⟨fun r => f (k * r) ^ l⟩ : GR17 p) := by
  refine ext' fun r => ?_
  rw [gs17_c]
  show zs17 (fun t => (mono (f t) t ^ l).c r) = f (k * r) ^ l
  have key : ∀ t : ZMod p, (mono (f t) t ^ l).c r = if t = k * r then f t ^ l else 0 := fun t => by
    rw [mono_pow, mono_c]
    by_cases h : r = (l : ZMod p) * t
    · have ht : t = k * r := by rw [h, ← mul_assoc, hk, one_mul]
      rw [if_pos h, if_pos ht]
    · have ht : ¬ t = k * r := fun ht => h (by rw [ht, ← mul_assoc, mul_comm _ k, hk, one_mul])
      rw [if_neg h, if_neg ht]
  exact (zs17_congr key).trans (zs17_single (fun t => f t ^ l) (k * r))

theorem zchi_lt (t : ZMod p) : chiK17 p I (t.val : ℤ) < 5 := chiK17_lt' _

/-- `g^ℓ ≡ (Σ_r χ(kr)^ℓ e_r) (mod ℓ)`. -/
theorem g_frobQ {l : ℕ} (hl : IsPrime l) {k : ZMod p} (hk : k * l = 1) :
    ∃ z : GR17 p, gG17 p I ^ l = (⟨fun r => zchi17 p I (k * r) ^ l⟩ : GR17 p) + (l : GR17 p) * z := by
  obtain ⟨z, hz⟩ := frobQ_sum hl (fun i : ℕ => mono ((gG17 p I).c (i : ZMod p)) (i : ZMod p)) p
  refine ⟨z, ?_⟩
  have e3 : gG17 p I = gs17 (fun i : ℕ => mono ((gG17 p I).c (i : ZMod p)) (i : ZMod p)) p :=
    eq_sum (gG17 p I)
  rw [← frob_sumQ l (zchi17 p I) hk]
  calc gG17 p I ^ l = gs17 (fun i : ℕ => mono ((gG17 p I).c (i : ZMod p)) (i : ZMod p)) p ^ l := by
        rw [← e3]
    _ = _ := hz

omit hp h1 hI in
theorem pNN_pow_mul_g (x : GR17 p) (hx : NN * x = 0) :
    ∀ j : ℕ, ((p : GR17 p) - NN) ^ j * x = (p : GR17 p) ^ j * x
  | 0 => by rw [pow_zero, pow_zero]
  | j + 1 => by
    calc ((p : GR17 p) - NN) ^ (j + 1) * x = ((p : GR17 p) - NN) ^ j * (((p : GR17 p) - NN) * x) := by
          ring
      _ = ((p : GR17 p) - NN) ^ j * ((p : GR17 p) * x) := by rw [sub_mul, hx, sub_zero]
      _ = (p : GR17 p) * (((p : GR17 p) - NN) ^ j * x) := by ring
      _ = (p : GR17 p) * ((p : GR17 p) ^ j * x) := by rw [pNN_pow_mul_g x hx j]
      _ = _ := by ring

omit hp h1 hI in
theorem pNN_pow : ∀ j : ℕ, ((p : GR17 p) - NN) ^ (j + 1) = (p : GR17 p) ^ j * ((p : GR17 p) - NN)
  | 0 => by rw [pow_one, pow_zero, one_mul]
  | j + 1 => by
    rw [pow_succ, pNN_pow j]
    have hNN := NN17 (p := p)
    linear_combination (p : GR17 p) ^ j * hNN

/-- **`g^{4j+1} = J^{2j} p^j g`.** -/
theorem g_pow1 (j : ℕ) :
    gG17 p I ^ (4 * j + 1) = mono (jJ17 p I ^ (2 * j) * (p : GaussianInt) ^ j) 0 * gG17 p I := by
  have hg := gg17 hp h1 hI
  have hG := GG17 hp h1 hI
  have hNg := Ng17 hp h1 hI
  have e : mono (jJ17 p I ^ (2 * j) * (p : GaussianInt) ^ j) 0 =
      (mono (jJ17 p I) 0 : GR17 p) ^ (2 * j) * (p : GR17 p) ^ j := by
    rw [natCast_eq_mono, mono_pow, mono_pow, mul_zero, mul_zero, mono_zero_mul17]
  rw [e]
  calc gG17 p I ^ (4 * j + 1) = (gG17 p I * gG17 p I) ^ (2 * j) * gG17 p I := by
        rw [← sq, ← pow_mul]; ring
    _ = (mono (jJ17 p I) 0 * gL17 p) ^ (2 * j) * gG17 p I := by rw [hg]
    _ = (mono (jJ17 p I) 0 : GR17 p) ^ (2 * j) * ((gL17 p * gL17 p) ^ j * gG17 p I) := by
        rw [mul_pow, pow_mul, sq]; ring
    _ = _ := by rw [hG, pNN_pow_mul_g _ hNg j]; ring

/-- **`g^{4j+4} = J^{2j+2} p^j (p − N)`.** -/
theorem g_pow3 (j : ℕ) :
    gG17 p I ^ (4 * j + 4) = mono (jJ17 p I ^ (2 * j + 2) * (p : GaussianInt) ^ j) 0 *
      ((p : GR17 p) - NN) := by
  have hg := gg17 hp h1 hI
  have hG := GG17 hp h1 hI
  have e : mono (jJ17 p I ^ (2 * j + 2) * (p : GaussianInt) ^ j) 0 =
      (mono (jJ17 p I) 0 : GR17 p) ^ (2 * j + 2) * (p : GR17 p) ^ j := by
    rw [natCast_eq_mono, mono_pow, mono_pow, mul_zero, mul_zero, mono_zero_mul17]
  rw [e]
  calc gG17 p I ^ (4 * j + 4) = (gG17 p I * gG17 p I) ^ (2 * j + 2) := by
        rw [← sq, ← pow_mul]; ring_nf
    _ = (mono (jJ17 p I) 0 * gL17 p) ^ (2 * j + 2) := by rw [hg]
    _ = (mono (jJ17 p I) 0 : GR17 p) ^ (2 * j + 2) * (gL17 p * gL17 p) ^ (j + 1) := by
        rw [mul_pow, show 2 * j + 2 = 2 * (j + 1) by ring, pow_mul (gL17 p), sq]
    _ = _ := by rw [hG, pNN_pow j]; ring

theorem gG_one : (gG17 p I).c 1 = 1 := by
  show zchi17 p I 1 = 1
  rw [show (1 : ZMod p) = ((1 : ℤ) : ZMod p) by push_cast; rfl, zchi17_cast hp h1 hI,
    chiG17_one hp h1 hI]

/-- **`ℓ = 4j + 1`: `J^{2j} p^j ≡ χ(k) (mod ℓ)`**, `kℓ = 1` in `ℤ/p`. -/
theorem gauss_frob1 {l : ℕ} (hl : IsPrime l) (hl1 : l % 4 = 1) {k : ZMod p} (hk : k * l = 1) :
    GDvd l (jJ17 p I ^ (2 * (l / 4)) * (p : GaussianInt) ^ (l / 4) - zchi17 p I k) := by
  obtain ⟨z, hz⟩ := g_frobQ hp h1 hI hl hk
  have hpow := g_pow1 hp h1 hI (l / 4)
  rw [show 4 * (l / 4) + 1 = l by omega] at hpow
  rw [hpow] at hz
  have e := congrArg (fun x : GR17 p => x.c 1) hz
  simp only at e
  rw [mono_zero_mul_c, gG_one hp h1 hI, mul_one, add_c, natCast_mul_c] at e
  change _ = zchi17 p I (k * 1) ^ l + _ at e
  rw [mul_one] at e
  have hu : zchi17 p I k ^ l = zchi17 p I k := by
    rw [show l = 4 * (l / 4) + 1 by omega, zchi17_def, chiG17, iU_pow_red (chiK17_lt' _) _ _
      (by decide), pow_one]
  rw [hu] at e
  exact ⟨z.c 1, by rw [e]; ring⟩

/-- `g g̃ = ε p − ε N`, `ε = χ̄(−1)`. -/
theorem ggb_eq : gG17 p I * (⟨zchb17 p I⟩ : GR17 p) =
    mono (zchb17 p I (-1) * p) 0 - mono (zchb17 p I (-1)) 0 * NN := by
  have hmc := zchi17_mul (p := p) hp h1 hI
  have hmb := zchb17_mul (p := p) hp h1 hI
  set ε : GaussianInt := zchb17 p I (-1) with hε
  set K : GaussianInt := zs17 (fun u => zchi17 p I u * zchb17 p I (1 - u)) with hK
  have c0 : (gG17 p I * ⟨zchb17 p I⟩).c 0 = ε * ((p : GaussianInt) - 1) := by
    rw [gG17, gauss_coeff17_zero _ _ hmb]
    rw [zs17_congr (g := fun t => zleg17 p t * zleg17 p t) fun t => by
      show _ = zleg17 p t * zleg17 p t
      unfold zchb17
      rw [show zchi17 p I t * zchi17 p I t ^ 3 = (zchi17 p I t ^ 2) * (zchi17 p I t ^ 2) by ring,
        zchi17_sq hp h1 hI]]
    rw [sum_zleg17_sq hp h1 hI]
  have cs : ∀ s, s ≠ 0 → (gG17 p I * ⟨zchb17 p I⟩).c s = K := fun s hs => by
    obtain ⟨s', hs'⟩ := exists_inv17 hp h1 hI hs
    rw [gG17, gauss_coeff17 _ _ hmc hmb hs']
    unfold zchb17
    rw [show zchi17 p I s * zchi17 p I s ^ 3 = (zchi17 p I s ^ 2) * (zchi17 p I s ^ 2) by ring,
      zchi17_sq hp h1 hI, zleg17_unit hp h1 hI hs, one_mul]
    rfl
  have he : eps (gG17 p I * ⟨zchb17 p I⟩) = 0 := by
    rw [eps_mul, eps_gG17 hp h1 hI, zero_mul]
  have hK' : K = -ε := by
    unfold eps at he
    rw [zs17_split _ K cs, c0] at he
    have hp1 : ((p : ℤ) - 1) ≠ 0 := by have := p5_17 hp h1; omega
    refine gi_cancel17 hp1 ?_
    push_cast
    linear_combination he
  refine ext' fun s => ?_
  rw [sub_c, mono_zero_mul_c, mono_c]
  by_cases hs : s = 0
  · subst hs; rw [c0, if_pos rfl]; show _ = _ - ε * 1; ring
  · rw [cs s hs, if_neg hs, hK']; show _ = 0 - ε * 1; ring

/-- **`ℓ = 4j + 3`: `J^{2j+2} p^j ≡ ε χ(k)³ (mod ℓ)`**, `ε = χ̄(−1)`, `kℓ = 1` in `ℤ/p`. -/
theorem gauss_frob3 {l : ℕ} (hl : IsPrime l) (hl3 : l % 4 = 3) {k : ZMod p} (hk : k * l = 1) :
    GDvd l (jJ17 p I ^ (2 * (l / 4) + 2) * (p : GaussianInt) ^ (l / 4) -
      zchb17 p I (-1) * zchi17 p I k ^ 3) := by
  obtain ⟨z, hz⟩ := g_frobQ hp h1 hI hl hk
  -- the Frobenius image is `χ(k)³ g̃`
  have hF : (⟨fun r => zchi17 p I (k * r) ^ l⟩ : GR17 p) =
      mono (zchi17 p I k ^ 3) 0 * ⟨zchb17 p I⟩ := by
    refine ext' fun r => ?_
    rw [mono_zero_mul_c]
    show zchi17 p I (k * r) ^ l = zchi17 p I k ^ 3 * zchb17 p I r
    rw [show l = 4 * (l / 4) + 3 by omega, zchi17_def, chiG17, iU_pow_red (chiK17_lt' _) _ _
      (by decide), ← chiG17, ← zchi17_def, zchi17_mul hp h1 hI, mul_pow]
    rfl
  rw [hF] at hz
  have hpow := g_pow3 hp h1 hI (l / 4)
  rw [show 4 * (l / 4) + 4 = l + 1 by omega, pow_succ, hz] at hpow
  have hgg := ggb_eq hp h1 hI
  have e2 : (mono (zchi17 p I k ^ 3) 0 * ⟨zchb17 p I⟩ + (l : GR17 p) * z) * gG17 p I =
      mono (zchi17 p I k ^ 3) 0 * (mono (zchb17 p I (-1) * p) 0 - mono (zchb17 p I (-1)) 0 * NN)
        + (l : GR17 p) * (z * gG17 p I) := by
    rw [← hgg]; ring
  rw [e2] at hpow
  have e := congrArg (fun x : GR17 p => x.c 1) hpow
  simp only at e
  have h10 := one_ne_zero17 hp h1 hI
  rw [add_c, mono_zero_mul_c, sub_c, mono_c, if_neg h10, mono_zero_mul_c, natCast_mul_c,
    mono_zero_mul_c, sub_c, natCast_c17, if_neg h10] at e
  have hN1 : (NN : GR17 p).c 1 = 1 := rfl
  rw [hN1] at e
  exact ⟨-(z * gG17 p I).c 1, by linear_combination e⟩

end Gauss

/-- info: 'TDLean.Millennium.BSD.QT.gauss_frob1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms gauss_frob1

/-- info: 'TDLean.Millennium.BSD.QT.gauss_frob3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms gauss_frob3

end TDLean.Millennium.BSD.QT

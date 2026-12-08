import TDLean.Millennium.BSDSXTable

/-!
# Sextic twists, `D ≡ 16 (mod 64)`: `aₙ(y² + y = x³ + k)` are the Hecke coefficients of `ψ̃`,
choice-free

`WXc k : y² + y = x³ + k` is `y² = x³ + D`, `D = 16(4k + 1)`, via `X = 4x`, `Y = 8y + 4`
(`eqn_change`: `E_D(4x, 8y + 4) = 64 · WX(x, y)`). It has good reduction at `2`.

Curve side:

* `cntW_change`: at every odd prime the affine counts agree (affine reindexing, `CF.reindex`), so
  `a_p`, the good/bad type and all `a_{pᵏ}` agree (`apkZ_change`), hence **`aN_WX_odd`**:
  `aₙ(WX k) = aₙ(E_D)` for odd `n`;
* at `2`: `a₂ = 0` (`apZ_WX2`, literal count), `2 ∤ Δ = −27(4k + 1)²`, so
  `a_{2^{j+2}} = −2 a_{2^j}` (`apkZ_WX2_rec`).

Theta side, with `E = 4k + 1`, `thetaG (chiX E) n = Σ_{α primary, N α = n} Tr ψ̃(α)`:

* `thetaX_odd`: equal to `thetaS D n` for odd `n` (`chiX_eq_chiD`);
* `thetaG_2zero`: `P(2m) = 0` for odd `m` (`2` is inert); `thetaX_4`: `P(4m) = −2 P(m)`
  (`psiX_neg2`, `tsW_scale` at `k = −2`).

**`thetaX_eq_aN`**: `thetaG (chiX (4k + 1)) n = 2 aₙ(y² + y = x³ + k)` for every `k`, `n ≥ 1`.
Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.SX

open TDLean.Constructive TDLean.Factor TDLean.Factor.FactorGraph
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF (tcBox tcIn tcBox_congr tcBox_add tcBox_mul tcBox_zero tcBox_one
  zdvd_of_emod emod_of_zdvd aN apkZ apZ goodZ goodZ_iff cntW cntY eqnZ sumN sumN_congr zmodz
  zmodz_iff zmodz_congr zmodz_eq_of_iff reindex dvd_sub_emod zdvd_mul)
open ZW

set_option linter.unusedSectionVars false
set_option linter.style.show false

/-! ## 1. The curve `y² + y = x³ + k` -/

/-- `y² + y = x³ + k`. -/
def WXc (k : ℤ) : WeierstrassCurve ℤ := ⟨0, 0, 1, 0, k⟩

theorem WXc_disc (k : ℤ) : (WXc k).Δ = -27 * (4 * k + 1) ^ 2 := by
  simp only [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄, WeierstrassCurve.b₆,
    WeierstrassCurve.b₈, WXc]
  ring

/-- **The model change** `X = 4x`, `Y = 8y + 4`. -/
theorem eqn_change (k x y : ℤ) :
    eqnZ (ED (16 * (4 * k + 1))) (4 * x) (8 * y + 4) = 64 * eqnZ (WXc k) x y := by
  simp only [eqnZ, ED, WXc]; ring

theorem not_dvd_two_pow {p : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) (j : ℕ) : ¬ (p : ℤ) ∣ 2 ^ j :=
  CF.dvd_two_pow hp (CF.not_dvd_of_lt (p := p) (x := 2) (by decide) (by omega)) j

theorem dvd64_iff {p : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) (u : ℤ) :
    (p : ℤ) ∣ 64 * u ↔ (p : ℤ) ∣ u := by
  constructor
  · intro h
    rcases zdvd_mul hp 64 u h with h' | h'
    · exact absurd (show (p : ℤ) ∣ 2 ^ 6 from h') (not_dvd_two_pow hp h3 6)
    · exact h'
  · intro h; exact Int.dvd_trans h (Int.dvd_mul_left _ _)

theorem gED_periodic (D X : ℤ) (p : ℕ) (z : ℤ) :
    CF.ind (zmodz p (eqnZ (ED D) X z)) = CF.ind (zmodz p (eqnZ (ED D) X (z % p))) := by
  congr 1
  apply zmodz_congr
  obtain ⟨c, hc⟩ := dvd_sub_emod p z
  exact ⟨c * (z + z % p), by simp only [eqnZ, ED]; linear_combination (z + z % p) * hc⟩

theorem cntY_ED_periodic (D : ℤ) (p : ℕ) (X : ℤ) : cntY (ED D) p X = cntY (ED D) p (X % p) := by
  refine sumN_congr p (fun Y _ => ?_)
  show CF.ind _ = CF.ind _
  congr 1
  apply zmodz_congr
  obtain ⟨c, hc⟩ := dvd_sub_emod p X
  refine ⟨-(c * (X ^ 2 + X * (X % p) + (X % p) ^ 2)), ?_⟩
  simp only [eqnZ, ED]
  linear_combination (-(X ^ 2 + X * (X % p) + (X % p) ^ 2)) * hc

theorem pow_succ_emod {p : ℕ} (hp3 : 3 ≤ p) : ∀ j : ℕ, (((p : ℤ) + 1) ^ j) % p = 1
  | 0 => by rw [pow_zero]; exact Int.emod_eq_of_lt (by decide) (by omega)
  | j + 1 => by
    have h1 : ((p : ℤ) + 1) % p = 1 := by
      rw [show (p : ℤ) + 1 = 1 + p * 1 by ring, Int.add_mul_emod_self_left]
      exact Int.emod_eq_of_lt (by decide) (by omega)
    rw [pow_succ, Int.mul_emod, pow_succ_emod hp3 j, h1]
    exact Int.emod_eq_of_lt (by decide) (by omega)

/-- `2ʲ · ((p + 1)/2)ʲ ≡ 1 (mod p)` for odd `p`. -/
theorem inv2pow {p : ℕ} (hp3 : 3 ≤ p) (hodd : p % 2 = 1) (j : ℕ) :
    ((2 : ℤ) ^ j * (((p : ℤ) + 1) / 2) ^ j) % p = 1 := by
  have e : 2 * (((p : ℤ) + 1) / 2) = p + 1 := by omega
  rw [← mul_pow, e]; exact pow_succ_emod hp3 j

theorem cntY_change {k : ℤ} {p : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) (hodd : p % 2 = 1) (x : ℤ) :
    cntY (WXc k) p x = cntY (ED (16 * (4 * k + 1))) p (4 * x) := by
  have hp0 : 0 < p := by omega
  let g : ℤ → ℕ := fun Y => CF.ind (zmodz p (eqnZ (ED (16 * (4 * k + 1))) (4 * x) Y))
  calc cntY (WXc k) p x = sumN (fun y => g (8 * y + 4)) p := by
        refine sumN_congr p (fun y _ => ?_)
        show CF.ind _ = CF.ind _
        congr 1
        apply zmodz_eq_of_iff
        rw [eqn_change]
        exact (dvd64_iff hp h3 _).symm
    _ = sumN (fun y => g y) p :=
        reindex p hp0 g (fun z => gED_periodic _ _ p z) 8 ((((p : ℤ) + 1) / 2) ^ 3) 4
          (by have := inv2pow h3 hodd 3; rwa [show (2 : ℤ) ^ 3 = 8 by decide] at this)
    _ = _ := rfl

/-- **The affine counts of `WX k` and `E_{16(4k+1)}` agree at every odd prime.** -/
theorem cntW_change {k : ℤ} {p : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) (hodd : p % 2 = 1) :
    cntW (WXc k) p = cntW (ED (16 * (4 * k + 1))) p := by
  calc cntW (WXc k) p = sumN (fun x => cntY (ED (16 * (4 * k + 1))) p (4 * x + 0)) p :=
        sumN_congr p (fun x _ => by rw [cntY_change hp h3 hodd x, Int.add_zero])
    _ = sumN (fun x => cntY (ED (16 * (4 * k + 1))) p x) p :=
        reindex p (by omega) (cntY (ED (16 * (4 * k + 1))) p) (cntY_ED_periodic _ p) 4
          ((((p : ℤ) + 1) / 2) ^ 2) 0
          (by have := inv2pow h3 hodd 2; rwa [show (2 : ℤ) ^ 2 = 4 by decide] at this)
    _ = _ := rfl

theorem goodZ_change {k : ℤ} {p : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) :
    goodZ (WXc k) p = goodZ (ED (16 * (4 * k + 1))) p := by
  unfold goodZ
  congr 1
  apply zmodz_eq_of_iff
  rw [WXc_disc, ED_disc, show -432 * (16 * (4 * k + 1)) ^ 2 = 2 ^ 12 * (-27 * (4 * k + 1) ^ 2) by
    ring]
  constructor
  · intro h; exact Int.dvd_trans h (Int.dvd_mul_left _ _)
  · intro h
    rcases zdvd_mul hp _ _ h with h' | h'
    · exact absurd h' (not_dvd_two_pow hp h3 12)
    · exact h'

/-- Equal `a_p` and good/bad type give equal `a_{pᵏ}`. -/
theorem apkZ_eq_of {W W' : WeierstrassCurve ℤ} {p : ℕ} (ha : apZ W p = apZ W' p)
    (hg : goodZ W p = goodZ W' p) : ∀ j, apkZ W p j = apkZ W' p j
  | 0 => rfl
  | 1 => ha
  | j + 2 => by
    show apZ W p * apkZ W p (j + 1) - (if goodZ W p then (p : ℤ) else 0) * apkZ W p j =
      apZ W' p * apkZ W' p (j + 1) - (if goodZ W' p then (p : ℤ) else 0) * apkZ W' p j
    rw [ha, hg, apkZ_eq_of ha hg (j + 1), apkZ_eq_of ha hg j]

theorem apkZ_change {k : ℤ} {p : ℕ} (hp : IsPrime p) (hodd : p % 2 = 1) :
    ∀ j, apkZ (WXc k) p j = apkZ (ED (16 * (4 * k + 1))) p j := by
  have h3 : 3 ≤ p := by have := hp.1; omega
  refine apkZ_eq_of ?_ (goodZ_change hp h3)
  unfold apZ; rw [cntW_change hp h3 hodd]

theorem odd_of_dvd_odd' {m n : ℕ} (hd : m ∣ n) (hn : n % 2 = 1) : m % 2 = 1 := by
  rcases Nat.lt_or_ge (m % 2) 1 with h | h
  · exfalso
    obtain ⟨c, rfl⟩ := hd
    have : (m * c) % 2 = 0 := by rw [Nat.mul_mod, show m % 2 = 0 by omega, Nat.zero_mul]
    omega
  · omega

/-- Curves with the same `a_{pᵏ}` at all odd primes have the same `aₙ` at odd `n`. -/
theorem aN_eq_odd {W W' : WeierstrassCurve ℤ}
    (h : ∀ p : ℕ, IsPrime p → p % 2 = 1 → ∀ j, apkZ W p j = apkZ W' p j) :
    ∀ n : ℕ, 0 < n → n % 2 = 1 → aN W n = aN W' n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn hodd
    by_cases h1 : n = 1
    · subst h1
      rw [show aN W 1 = 1 from TDLean.Constructive.Cx.mulN_at_one _ (fun _ => rfl),
        show aN W' 1 = 1 from TDLean.Constructive.Cx.mulN_at_one _ (fun _ => rfl)]
    · obtain ⟨i, -, hi⟩ := CF.exists_exp_pos (show 2 ≤ n by omega)
      have hdvd : nthPrime i ∣ n := by
        have := ZGraph.prime_dvd_eval hi; rwa [eval_ofNat n hn] at this
      have hp := CF.isPrime_nth i
      obtain ⟨k, m, e, hm0, hm⟩ := CF.tc_decomp hp.1 n hn
      have hk : k ≠ 0 := by
        rintro rfl; rw [pow_zero, Nat.one_mul] at e; subst e; exact hm hdvd
      have hmn : m < n := by
        have h2 : nthPrime i ≤ nthPrime i ^ k := Nat.le_self_pow hk _
        have h3 : 2 * m ≤ nthPrime i ^ k * m := Nat.mul_le_mul_right m (by have := hp.1; omega)
        omega
      have hpo := odd_of_dvd_odd hp hdvd hodd
      have hmo : m % 2 = 1 := odd_of_dvd_odd' ⟨nthPrime i ^ k, by rw [e, Nat.mul_comm]⟩ hodd
      rw [e, CF.aN_split W hm0 hm, CF.aN_split W' hm0 hm, h _ hp hpo k, ih m hmn hm0 hmo]

/-- **`aₙ(WX k) = aₙ(E_{16(4k+1)})` for odd `n`.** -/
theorem aN_WX_odd (k : ℤ) {n : ℕ} (hn : 0 < n) (hodd : n % 2 = 1) :
    aN (WXc k) n = aN (ED (16 * (4 * k + 1))) n :=
  aN_eq_odd (fun _ hp hpo => apkZ_change hp hpo) n hn hodd

/-! ## 2. The prime `2` -/

theorem zmodz2_t {u : ℤ} (h : u % 2 = 0) : zmodz 2 u = true := by
  show (u % (2 : ℤ) == 0) = true; rw [h]; rfl

theorem zmodz2_f {u : ℤ} (h : u % 2 = 1) : zmodz 2 u = false := by
  show (u % (2 : ℤ) == 0) = false; rw [h]; rfl

/-- **`a₂(WX k) = 0`**: two affine points mod `2` for every `k`. -/
theorem apZ_WX2 (k : ℤ) : apZ (WXc k) 2 = 0 := by
  have e00 : eqnZ (WXc k) 0 0 = -k := by
    show (0 : ℤ) ^ 2 + 0 * 0 * 0 + 1 * 0 - (0 ^ 3 + 0 * 0 ^ 2 + 0 * 0 + k) = -k; ring
  have e01 : eqnZ (WXc k) 0 1 = 2 - k := by
    show (1 : ℤ) ^ 2 + 0 * 0 * 1 + 1 * 1 - (0 ^ 3 + 0 * 0 ^ 2 + 0 * 0 + k) = 2 - k; ring
  have e10 : eqnZ (WXc k) 1 0 = -1 - k := by
    show (0 : ℤ) ^ 2 + 0 * 1 * 0 + 1 * 0 - (1 ^ 3 + 0 * 1 ^ 2 + 0 * 1 + k) = -1 - k; ring
  have e11 : eqnZ (WXc k) 1 1 = 1 - k := by
    show (1 : ℤ) ^ 2 + 0 * 1 * 1 + 1 * 1 - (1 ^ 3 + 0 * 1 ^ 2 + 0 * 1 + k) = 1 - k; ring
  have hc : cntW (WXc k) 2 = (0 + (0 + CF.ind (zmodz 2 (eqnZ (WXc k) 0 0)) +
      CF.ind (zmodz 2 (eqnZ (WXc k) 0 1)))) + (0 + CF.ind (zmodz 2 (eqnZ (WXc k) 1 0)) +
      CF.ind (zmodz 2 (eqnZ (WXc k) 1 1))) := rfl
  have h2 : cntW (WXc k) 2 = 2 := by
    rw [hc, e00, e01, e10, e11]
    rcases (show k % 2 = 0 ∨ k % 2 = 1 by omega) with h | h
    · rw [zmodz2_t (by omega), zmodz2_t (by omega), zmodz2_f (by omega), zmodz2_f (by omega)]
      rfl
    · rw [zmodz2_f (by omega), zmodz2_f (by omega), zmodz2_t (by omega), zmodz2_t (by omega)]
      rfl
  unfold apZ; rw [h2]; rfl

theorem goodZ_WX2 (k : ℤ) : goodZ (WXc k) 2 = true := by
  rw [goodZ_iff, WXc_disc]
  intro h
  have : (-27 * (4 * k + 1) ^ 2) % 2 = 0 := Int.emod_eq_zero_of_dvd h
  rw [show -27 * (4 * k + 1) ^ 2 = 2 * (-27 * (8 * k ^ 2 + 4 * k)) + -27 by ring] at this
  omega

theorem apkZ_WX2_rec (k : ℤ) (j : ℕ) :
    apkZ (WXc k) 2 (j + 2) = -2 * apkZ (WXc k) 2 j := by
  show apZ (WXc k) 2 * apkZ (WXc k) 2 (j + 1) -
    (if goodZ (WXc k) 2 then ((2 : ℕ) : ℤ) else 0) * apkZ (WXc k) 2 j = _
  rw [apZ_WX2, goodZ_WX2, if_pos rfl]; push_cast; ring

/-! ## 3. The theta side -/

/-- `P(n) = thetaS D n` at odd `n`, `D = 16E`. -/
theorem thetaX_odd {E : ℤ} (hE : E % 4 = 1) {n : ℕ} (hn : n % 2 = 1) :
    thetaG (chiX E) n = thetaS (16 * E) n := by
  unfold thetaG thetaS
  exact tsW_congr fun x y _ _ hN => by
    show trW (cjW (chiX E ⟨x, y⟩) * ⟨x, y⟩) = trW (cjW (chiD (16 * E) ⟨x, y⟩) * ⟨x, y⟩)
    have h2 : nW ⟨x, y⟩ % 2 = 1 := by
      have e : nW ⟨x, y⟩ = (n : ℤ) := hN
      rw [e]; omega
    rw [chiX_eq_chiD hE h2]

/-- `P(2m) = 0` for odd `m` (`2` is inert in `ℤ[ω]`). -/
theorem thetaG_2zero (χ : ZW → ZW) {m : ℕ} (hm : ¬ 2 ∣ m) : thetaG χ (2 * m) = 0 :=
  tcBox_zero fun x y _ _ => by
    by_cases hQ : tsW (2 * m) (fun x y => trW (psiG χ ⟨x, y⟩)) x y = 0
    · exact hQ
    · exfalso
      obtain ⟨-, -, c3⟩ := tsW_ne hQ
      have : ((2 : ℕ) : ℤ) ∣ x ^ 2 - x * y + y ^ 2 := ⟨m, by rw [c3]; push_cast; rfl⟩
      obtain ⟨hx, hy⟩ := inert_xy isPrime2 (by decide) this
      exact hm (dvd_m_of3 (le_refl 2) hx hy c3)

/-- **`P(4m) = −2 P(m)`** (`ψ̃(−2) = −2`). -/
theorem thetaX_4 {E : ℤ} (hE : E % 2 = 1) (m : ℕ) :
    thetaG (chiX E) (2 * 2 * m) = -2 * thetaG (chiX E) m := by
  have hs : tcBox m (tsW m fun u v => trW (psiG (chiX E) ⟨-2 * u, -2 * v⟩)) =
      -2 * thetaG (chiX E) m := by
    unfold thetaG
    rw [← tsW_mul]
    exact tsW_congr fun u v hu hv _ => by
      have e : (⟨-2 * u, -2 * v⟩ : ZW) = ((-2 : ℤ) : ZW) * ⟨u, v⟩ :=
        ZW.ext (by rw [re_mul, re_intCast, im_intCast]; ring)
          (by rw [im_mul, re_intCast, im_intCast]; ring)
      show trW (psiX E ⟨-2 * u, -2 * v⟩) = -2 * trW (psiX E ⟨u, v⟩)
      rw [e, psiX_neg2 hE (z := ⟨u, v⟩) ⟨hu, hv⟩]
      unfold trW; rw [re_mul, im_mul, re_intCast, im_intCast]; ring
  rw [← hs, ← tsW_scale (fun x y => trW (psiG (chiX E) ⟨x, y⟩)) (k := -2) (by decide)
    (by decide) (q := 2 * 2) (by decide) m]
  unfold thetaG
  exact tcBox_congr fun x y _ _ => by
    by_cases hQ : tsW (2 * 2 * m) (fun x y => trW (psiG (chiX E) ⟨x, y⟩)) x y = 0
    · rw [hQ]; split <;> rfl
    · obtain ⟨-, -, c3⟩ := tsW_ne hQ
      have : ((2 : ℕ) : ℤ) ∣ x ^ 2 - x * y + y ^ 2 := ⟨2 * m, by rw [c3]; push_cast; ring⟩
      obtain ⟨hx, hy⟩ := inert_xy isPrime2 (by decide) this
      rw [if_pos ⟨emod_of_zdvd (Int.neg_dvd.mpr hx), emod_of_zdvd (Int.neg_dvd.mpr hy)⟩]

/-- **`P(2ᵉm) = a_{2ᵉ}(WX k) P(m)`** for odd `m`. -/
theorem thetaX_pow (k : ℤ) {m : ℕ} (hm : ¬ 2 ∣ m) :
    ∀ e, thetaG (chiX (4 * k + 1)) (2 ^ e * m) = apkZ (WXc k) 2 e * thetaG (chiX (4 * k + 1)) m := by
  have hE : (4 * k + 1) % 2 = 1 := by omega
  suffices HH : ∀ e, thetaG (chiX (4 * k + 1)) (2 ^ e * m) =
      apkZ (WXc k) 2 e * thetaG (chiX (4 * k + 1)) m ∧
      thetaG (chiX (4 * k + 1)) (2 ^ (e + 1) * m) =
        apkZ (WXc k) 2 (e + 1) * thetaG (chiX (4 * k + 1)) m from fun e => (HH e).1
  intro e
  induction e with
  | zero =>
    refine ⟨by rw [pow_zero, Nat.one_mul]; exact (Int.one_mul _).symm, ?_⟩
    rw [Nat.zero_add, pow_one, thetaG_2zero _ hm, show apkZ (WXc k) 2 1 = apZ (WXc k) 2 from rfl,
      apZ_WX2, Int.zero_mul]
  | succ e ih =>
    refine ⟨ih.2, ?_⟩
    rw [show 2 ^ (e + 1 + 1) * m = 2 * 2 * (2 ^ e * m) by ring, thetaX_4 hE, ih.1,
      apkZ_WX2_rec]
    ring

theorem nthPrime_zero' : nthPrime 0 = 2 := by decide

/-- **`P(n) = 2 aₙ(y² + y = x³ + k)`** for every `k` and `n ≥ 1`. -/
theorem thetaX_eq_aN (k : ℤ) (n : ℕ) (hn : 0 < n) :
    thetaG (chiX (4 * k + 1)) n = 2 * aN (WXc k) n := by
  have hD0 : 16 * (4 * k + 1) ≠ 0 := by omega
  obtain ⟨e, m, he, hm0, hm⟩ := CF.tc_decomp (p := 2) (le_refl 2) n hn
  have hmo : m % 2 = 1 := by
    rcases Nat.lt_or_ge (m % 2) 1 with h | h
    · exact absurd (Nat.dvd_of_mod_eq_zero (by omega)) hm
    · omega
  have hm' : ¬ nthPrime 0 ∣ m := by rw [nthPrime_zero']; exact hm
  have hsplit := CF.aN_split (WXc k) (i := 0) (k := e) hm0 hm'
  rw [nthPrime_zero'] at hsplit
  rw [he, hsplit, thetaX_pow k hm e, thetaX_odd (by omega) hmo,
    thetaS_eq_aN _ hD0 m hm0, aN_WX_odd k hm0 hmo]
  ring

end TDLean.Millennium.BSD.SX

/-- info: 'TDLean.Millennium.BSD.SX.cntW_change' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.cntW_change

/-- info: 'TDLean.Millennium.BSD.SX.aN_WX_odd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.aN_WX_odd

/-- info: 'TDLean.Millennium.BSD.SX.apZ_WX2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.apZ_WX2

/-- info: 'TDLean.Millennium.BSD.SX.thetaX_4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.thetaX_4

/-- info: 'TDLean.Millennium.BSD.SX.thetaX_eq_aN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.thetaX_eq_aN

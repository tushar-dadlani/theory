import TDLean.Constructive.CxBSDkFour
import TDLean.Millennium.BSDnCont

/-!
# BSD family `E_n : y² = x³ − n²x`, `n = ∏ ps` squarefree odd: the coefficients are the `χ_n`-twist of
those of `y² = x³ − x`, and the completed `L`-function given the theta transformation; choice-free

`Wp n = y² = x³ − n²x` is the quadratic twist of `W32` by the Jacobi symbol `χ_n = ∏_{p ∈ ps} (·/p)`
(`Cx.legK`). For distinct odd primes `ps`:

* **`ap_Wk`**: `a_ℓ(W_n) = χ_n(ℓ) a_ℓ(W32)` at every prime `ℓ` (`ℓ = 2`: both `0`; `ℓ ∈ ps`: additive
  reduction; otherwise `a_ℓ = (n/ℓ) a_ℓ(W32)` by `phi_scale`, which vanishes for `ℓ ≡ 3 mod 4` and equals
  `χ_n(ℓ) a_ℓ(W32)` for `ℓ ≡ 1 mod 4` by reciprocity `legP_recip`, prime by prime, `legK_recip1`);
* `apk_Wk`, **`aN_Wk`**: `aₙ(W_n) = χ_n(m) aₘ(W32)` for all `m ≥ 1`;
* **`cK_eq_aN`**: the constructive coefficient `cK ps m = χ_n(m) aₘ(32a2)` is `aₘ(W_n)`;
* `cK_bd`, `LamK ps = Λ_n` (root number `+1`), `ThetaFEK ps` (the theta transformation, a hypothesis here),
  **`L_Wk_cf_of_theta`**: given `ThetaFEK`, `Λ_n` is entire, `Λ_n(2 − w) = Λ_n(w)`, and
  `Λ_n(w) = (√(32n²)/2π)^w Γ(w) Σ aₘ(W_n) m^{−w}` on `Re w ≥ 3 + 1/(j+1)`.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.CF

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Constructive TDLean.Constructive.Cx TDLean.Factor TDLean.Factor.FactorGraph

theorem legK_recip1 {l : ℕ} (hl : IsPrime l) (h4 : l % 4 = 1) :
    ∀ ps : List ℕ, OddPrimes ps → l ∉ ps → legK ps (l : ℤ) = leg l ((ps.prod : ℕ) : ℤ)
  | [], _, _ => by
    rw [List.prod_nil, Nat.cast_one, leg_one hl (by have := hl.1; omega)]; rfl
  | p :: ps, hps, hn => by
    show leg p (l : ℤ) * legK ps (l : ℤ) = _
    have hp := hps p List.mem_cons_self
    rw [legP_recip hp.1 hl hp.2 h4 (fun e => hn (e ▸ List.mem_cons_self)),
      legK_recip1 hl h4 ps (fun x hx => hps x (List.mem_cons_of_mem _ hx))
        (fun hm => hn (List.mem_cons_of_mem _ hm)),
      List.prod_cons, Nat.cast_mul, leg_mul hl (by have := hl.1; omega)]

theorem legK_mem {l : ℕ} : ∀ {ps : List ℕ}, OddPrimes ps → l ∈ ps → ∀ z : ℤ, (l : ℤ) ∣ z → legK ps z = 0
  | [], _, h, _, _ => absurd h List.not_mem_nil
  | p :: ps, hps, h, z, hz => by
    show leg p z * legK ps z = 0
    rcases List.mem_cons.mp h with e | e
    · subst e; rw [leg_dvd (hps l List.mem_cons_self).1 hz, Int.zero_mul]
    · rw [legK_mem (fun x hx => hps x (List.mem_cons_of_mem _ hx)) e z hz, Int.mul_zero]

theorem legK_sq_one : ∀ {ps : List ℕ}, OddPrimes ps → ∀ z : ℤ, (∀ p ∈ ps, ¬ (p : ℤ) ∣ z) →
    legK ps z * legK ps z = 1
  | [], _, _, _ => rfl
  | p :: ps, hps, z, hz => by
    show leg p z * legK ps z * (leg p z * legK ps z) = 1
    have h1 := legK_sq_one (fun x hx => hps x (List.mem_cons_of_mem _ hx)) z
      (fun x hx => hz x (List.mem_cons_of_mem _ hx))
    have hp := hps p List.mem_cons_self
    calc leg p z * legK ps z * (leg p z * legK ps z) = (leg p z * leg p z) * (legK ps z * legK ps z) := by ring
      _ = 1 := by
        rw [h1]
        rcases leg_unit hp.1 hp.2 z (hz p List.mem_cons_self) with h | h <;> rw [h] <;> rfl

/-- `a_ℓ(W_n) = 0` at `ℓ ∈ ps` (additive reduction). -/
theorem ap_Wk_mem {ps : List ℕ} {l : ℕ} (hl : IsPrime l) (h3 : 3 ≤ l) (h : l ∈ ps) :
    apZ (Wp ps.prod) l = 0 := by
  obtain ⟨c, hc⟩ := dvd_prod_of_memK h
  rw [ap_Wp_phi, phi_congr l (c' := 0) ⟨-(l : ℤ) * (c : ℤ) ^ 2, by rw [hc]; push_cast; ring⟩, phi_zero hl h3]
  rfl

/-- **`a_ℓ(W_n) = χ_n(ℓ) a_ℓ(W32)` at every prime `ℓ`.** -/
theorem ap_Wk {ps : List ℕ} (hps : OddPrimes ps) {l : ℕ} (hl : IsPrime l) :
    apZ (Wp ps.prod) l = legK ps (l : ℤ) * apZ W32 l := by
  have hodd : ps.prod % 2 = 1 := prod_oddK ps fun x hx => prime_odd (hps x hx).1 (hps x hx).2
  by_cases h2 : l = 2
  · subst h2
    rw [ap_Wp_two hodd, ap_W32_two, Int.mul_zero]
  have hl3 : 3 ≤ l := by have := hl.1; omega
  by_cases hm : l ∈ ps
  · rw [ap_Wk_mem hl hl3 hm, legK_mem hps hm _ ⟨1, by ring⟩, Int.zero_mul]
  have hnd : ¬ (l : ℤ) ∣ ((ps.prod : ℕ) : ℤ) := not_dvd_prodK hl (fun x hx => (hps x hx).1) hm
  have e := phi_scale hl hl3 (-1) ((ps.prod : ℕ) : ℤ) hnd
  rw [ap_Wp_phi, e, ap_eq_phi hl]
  by_cases h4 : l % 4 = 1
  · rw [legK_recip1 hl h4 ps hps hm]
    ring
  · have h43 : l % 4 = 3 := by have := prime_odd hl hl3; omega
    have z := ap_W32_three hl h43
    rw [ap_eq_phi hl] at z
    have z' : phi l (-1) = 0 := by omega
    rw [z']
    ring

/-- **`a_{ℓᵏ}(W_n) = χ_n(ℓ)ᵏ a_{ℓᵏ}(W32)` at every prime `ℓ`.** -/
theorem apk_Wk {ps : List ℕ} (hps : OddPrimes ps) {l : ℕ} (hl : IsPrime l) (k : ℕ) :
    apkZ (Wp ps.prod) l k = (legK ps (l : ℤ)) ^ k * apkZ W32 l k := by
  have ha := ap_Wk hps hl
  by_cases h2 : l = 2
  · subst h2
    rw [apkZ_bad (Wp ps.prod) 2 (bad_Wp_two ps.prod), apkZ_bad W32 2 bad_W32_two, ha, mul_pow]
  by_cases hbad : (l : ℤ) ∣ (Wp ps.prod).Δ
  · rw [apkZ_bad (Wp ps.prod) l hbad, ha]
    have hz : legK ps (l : ℤ) = 0 := by
      rw [Wp_disc] at hbad
      rcases zdvd_mul hl _ _ hbad with h' | h'
      · exact absurd h' (dvd_two_pow hl (not_dvd_two hl h2) 6)
      · have hN : (l : ℤ) ∣ ((ps.prod : ℕ) : ℤ) := by
          by_cases hd : (l : ℤ) ∣ ((ps.prod : ℕ) : ℤ)
          · exact hd
          · exact absurd h' (dvd_two_pow hl hd 6)
        exact legK_mem hps (mem_of_dvd_prodK hl ps (fun x hx => (hps x hx).1)
          (Int.natAbs_dvd_natAbs.mpr hN)) _ ⟨1, by ring⟩
    rw [hz, Int.zero_mul]
    cases k with
    | zero => rfl
    | succ k => rw [zero_pow (Nat.succ_ne_zero k), Int.zero_mul]
  have g1 : goodZ (Wp ps.prod) l = true := by rw [goodZ_iff]; exact hbad
  have g2 := good_W32 hl h2
  have hrec : ∀ (W : WeierstrassCurve ℤ), goodZ W l = true → ∀ k,
      apkZ W l (k + 2) = apZ W l * apkZ W l (k + 1) - l * apkZ W l k := fun W hg k => by
    change apZ W l * apkZ W l (k + 1) - (if goodZ W l then (l : ℤ) else 0) * apkZ W l k = _
    rw [hg]; rfl
  have hχ : legK ps (l : ℤ) * legK ps (l : ℤ) = 1 := by
    refine legK_sq_one hps _ fun p hp hd => hbad ?_
    have hp' := hps p hp
    rw [← eq_of_dvd_primeP hl hp'.1 hd]
    obtain ⟨c, hc⟩ := dvd_prod_of_memK hp
    exact ⟨2 ^ 6 * (p : ℤ) ^ 5 * (c : ℤ) ^ 6, by rw [Wp_disc, hc]; push_cast; ring⟩
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, ih with
    | 0, _ => rw [pow_zero]; rfl
    | 1, _ =>
      change apZ (Wp ps.prod) l = (legK ps (l : ℤ)) ^ 1 * apZ W32 l
      rw [pow_one]; exact ha
    | k + 2, ih =>
      rw [hrec (Wp ps.prod) g1, hrec W32 g2, ih (k + 1) (by omega), ih k (by omega), ha]
      linear_combination ((legK ps (l : ℤ)) ^ k * l * apkZ W32 l k) * hχ

theorem zprod_oneK : ∀ n, zprod (fun _ => (1 : ℤ)) n = 1
  | 0 => rfl
  | n + 1 => by show zprod _ n * 1 = 1; rw [zprod_oneK n]; rfl

theorem mulN_legK : ∀ {ps : List ℕ}, OddPrimes ps → ∀ {n : ℕ}, 0 < n →
    mulN (fun i k => legK ps ((nthPrime i : ℕ) : ℤ) ^ k) n = legK ps (n : ℤ)
  | [], _, n, _ => by
    show zprod (fun i => (1 : ℤ) ^ _) _ = 1
    rw [zprod_congr _ (fun i _ => one_pow _), zprod_oneK]
  | p :: ps, hps, n, hn => by
    have hp := hps p List.mem_cons_self
    have e : (fun i k => legK (p :: ps) ((nthPrime i : ℕ) : ℤ) ^ k) =
        fun i k => leg p ((nthPrime i : ℕ) : ℤ) ^ k * legK ps ((nthPrime i : ℕ) : ℤ) ^ k :=
      funext fun i => funext fun k => mul_pow _ _ _
    rw [e, mulN_mul, mulN_legP hp.1 hp.2 hn, mulN_legK (fun x hx => hps x (List.mem_cons_of_mem _ hx)) hn]
    rfl

/-- **`aₘ(W_n) = χ_n(m) aₘ(W32)`** for distinct odd primes `ps`, `n = ∏ ps`, and every `m ≥ 1`. -/
theorem aN_Wk {ps : List ℕ} (hps : OddPrimes ps) {m : ℕ} (hm : 0 < m) :
    aN (Wp ps.prod) m = legK ps (m : ℤ) * aN W32 m := by
  have hc : cW (Wp ps.prod) = fun i k => legK ps ((nthPrime i : ℕ) : ℤ) ^ k * cW W32 i k :=
    funext fun i => funext fun k => apk_Wk hps (isPrime_nth i) k
  unfold aN
  rw [hc, mulN_mul, mulN_legK hps hm]

/-- The constructive coefficient `χ_n(m) aₘ(32a2)`. -/
def cK (ps : List ℕ) (m : ℕ) : ℤ := chiK ps m * aN W32 m

/-- **`cK ps (m+1) = aₘ₊₁(y² = x³ − n²x)`**. -/
theorem cK_eq_aN {ps : List ℕ} (hps : OddPrimes ps) (m : ℕ) :
    cK ps (m + 1) = aN (Wp ps.prod) (m + 1) := by
  unfold cK chiK
  rw [aN_Wk hps (Nat.succ_pos m)]

end TDLean.Millennium.BSD.CF

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q
open TDLean.Factor.EuclidLoop (IsPrime)

/-- `|cK ps (m+1)| ≤ 256(m+1)`. -/
theorem cK_bd {ps : List ℕ} (hps : OddPrimes ps) : CBd (CF.cK ps) 256 := fun m => by
  unfold CF.cK
  rw [Int.natAbs_mul]
  have := Nat.mul_le_mul (chiK_natAbs hps (m + 1)) (aN_W32_bd m)
  rw [Nat.one_mul] at this
  exact this

/-- **`Λ_n`**, the tower's completed `L`-function of `y² = x³ − n²x`, `n = ∏ ps` (root number `+1`). -/
abbrev LamK (ps : List ℕ) (hps : OddPrimes ps) : Cx → Cx :=
  LamP ps.prod 1 (CF.cK ps) (cK_bd hps)

/-- **The theta transformation of `E_n`** (root number `+1`), as a hypothesis. -/
abbrev ThetaFEK (ps : List ℕ) (hps : OddPrimes ps) : Prop :=
  ThetaFEP ps.prod 1 (CF.cK ps) (cK_bd hps)

/-- **`L(y² = x³ − n²x, s)`: coefficients, entire continuation and functional equation, given the theta
transformation**, `n = ∏ ps` for distinct odd primes. -/
theorem L_Wk_cf_of_theta {ps : List ℕ} (hps : OddPrimes ps) (hΘ : ThetaFEK ps hps) :
    (∀ m, CF.cK ps (m + 1) = CF.aN (CF.Wp ps.prod) (m + 1)) ∧
    (∀ S : Nat, HoloOn (Ball S) (fun w _ => LamK ps hps w)) ∧
    (∀ w : Cx, Eqv (LamK ps hps (two + -w)) (ofZ 1 * LamK ps hps w)) ∧
    ∀ {j S : Nat} {w : Cx} (hσ : SigB j w) (hS : R.Le (norm w) (R.ofQ (mq S))),
      Eqv (LamK ps hps w)
        ((exp (-(w * ofR (lB + -R.lnat (ps.prod - 1)))) * Gam 1 S w (zstripB hσ) hS) *
          LB (CF.cK ps) (cK_bd hps) hσ) :=
  ⟨CF.cK_eq_aN hps, LamP_continuation ps.prod 1 (CF.cK ps) (cK_bd hps) rfl hΘ⟩

end TDLean.Millennium.BSD.MCx

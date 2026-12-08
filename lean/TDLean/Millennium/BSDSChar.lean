import TDLean.Millennium.BSDSRecip

/-!
# Sextic twists: the Hecke character `ψ_D` on all primary `α`, choice-free

For `D ≠ 0` and `α ∈ ℤ[ω]` define

* the **cubic part** `C_D(α) = Π_{ℓ^e ∥ 4|D|} χ_ℓ(α)^e` (`cubD`), with `χ_ℓ = chiL` for `ℓ ≠ 3` and
  the supplement `χ_3(α) = ω^{2((−Im α) mod 9)/3}` (`chi3S`);
* the **quadratic part** `Q_D(n) = χ₄(n)^{[D<0]} Π_{ℓ^e ∥ |D|} q_ℓ(n)^e` (`qD`), with
  `q_2 = χ₈`, `q_ℓ = (·/ℓ)` for `ℓ ≡ 1 (4)`, `q_ℓ = (·/ℓ) χ₄` for `ℓ ≡ 3 (4)`;
* `χ_D(α) = Q_D(Nα) · conj C_D(α)` (`chiD`) and **`ψ_D(α) = conj χ_D(α) · α`** (`psiS`).

Then (`α ≡ 1 mod 3` = *primary*):

* **`psiS_prime`**: at every prime `p ≡ 1 (mod 3)`, `p ∤ D`, with `π = a + bω` primary of norm
  `p` (`a ≡ 2`, `b ≡ 0 mod 3`; `−π ≡ 1 mod 3`): `ψ_D(−π) = psiD p w D π`, so (`ap_ED`)
  `a_p(E_D) = Tr ψ_D(−π)` (`ap_ED_psiS`). Proof: cubic reciprocity (`recipL`, `c3_three`) for the
  cubic part, quadratic reciprocity (`QRCF.qr`, `leg_two_c8`) for the quadratic part.
* **`chiD_mul`**: `χ_D(αβ) = χ_D(α) χ_D(β)` for primary `α, β`;
* **`chiD_congr`** (periodicity): `α ≡ β (mod 72D)` ⇒ `χ_D(α) = χ_D(β)`;
* **`chiD_int`**: `χ_D(k) = 1` for `k ∈ ℤ` prime to `2D`; **`chiD_bad`**: `χ_D(α) = 0` when a prime
  `ℓ ∣ 2D` divides `Nα`.

Tier `[propext, Quot.sound]`.
-/

namespace TDLean.Millennium.BSD.SX

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF
open ZW GRR

set_option linter.unusedSectionVars false
set_option linter.style.show false

/-! ## 1. Products over the least-factor factorisation -/

/-- `pf g f n = Π_{ℓ^e ∥ n} g(ℓ)^e` (with fuel `f ≥ n`). -/
def pf {M : Type*} [CommRing M] (g : ℕ → M) : ℕ → ℕ → M
  | 0, _ => 1
  | f + 1, n => if 2 ≤ n then g (TDLean.Factor.EuclidLoop.lf n) *
      pf g f (n / TDLean.Factor.EuclidLoop.lf n) else 1

section PF

variable {M : Type*} [CommRing M]

theorem pf_congr {g h : ℕ → M} : ∀ f n : ℕ, n ≤ f →
    (∀ l, IsPrime l → l ∣ n → g l = h l) → pf g f n = pf h f n
  | 0, _, _, _ => rfl
  | f + 1, n, hn, hgh => by
    unfold pf
    by_cases h2 : 2 ≤ n
    · rw [if_pos h2, if_pos h2]
      obtain ⟨hlp, hl2, he, hlt, hm0⟩ := TDLean.Millennium.BSD.QT.lf_facts h2
      have hdl : TDLean.Factor.EuclidLoop.lf n ∣ n := ⟨_, he⟩
      have hdm : n / TDLean.Factor.EuclidLoop.lf n ∣ n := ⟨TDLean.Factor.EuclidLoop.lf n, by
        rw [Nat.mul_comm]; exact he⟩
      rw [hgh _ hlp hdl, pf_congr f _ (by omega) (fun l hl hd => hgh l hl (Nat.dvd_trans hd hdm))]
    · rw [if_neg h2, if_neg h2]

theorem pf_mul (g h : ℕ → M) : ∀ f n : ℕ, pf (fun l => g l * h l) f n = pf g f n * pf h f n
  | 0, _ => by unfold pf; ring
  | f + 1, n => by
    unfold pf
    by_cases h2 : 2 ≤ n
    · rw [if_pos h2, if_pos h2, if_pos h2, pf_mul g h f]; ring
    · rw [if_neg h2, if_neg h2, if_neg h2]; ring

theorem pf_eval {g φ : ℕ → M} (h1 : φ 1 = 1) (hm : ∀ x y, φ (x * y) = φ x * φ y) :
    ∀ f n : ℕ, n ≤ f → 0 < n → (∀ l, IsPrime l → l ∣ n → g l = φ l) → pf g f n = φ n
  | 0, n, hn, h0, _ => absurd h0 (by omega)
  | f + 1, n, hn, h0, hg => by
    unfold pf
    by_cases h2 : 2 ≤ n
    · rw [if_pos h2]
      obtain ⟨hlp, hl2, he, hlt, hm0⟩ := TDLean.Millennium.BSD.QT.lf_facts h2
      have hdl : TDLean.Factor.EuclidLoop.lf n ∣ n := ⟨_, he⟩
      have hdm : n / TDLean.Factor.EuclidLoop.lf n ∣ n := ⟨TDLean.Factor.EuclidLoop.lf n, by
        rw [Nat.mul_comm]; exact he⟩
      rw [hg _ hlp hdl, pf_eval h1 hm f _ (by omega) hm0
        (fun l hl hd => hg l hl (Nat.dvd_trans hd hdm)), ← hm, ← he]
    · rw [if_neg h2]
      have : n = 1 := by omega
      rw [this, h1]

theorem pf_zero {g : ℕ → M} : ∀ f n : ℕ, n ≤ f → 0 < n → ∀ l, IsPrime l → l ∣ n → g l = 0 →
    pf g f n = 0
  | 0, n, hn, h0, _, _, _, _ => by exfalso; omega
  | f + 1, n, hn, h0, l, hl, hd, hg => by
    have h2 : 2 ≤ n := by
      obtain ⟨k, hk⟩ := hd
      have := hl.1
      rcases Nat.eq_zero_or_pos k with e | e
      · rw [e, Nat.mul_zero] at hk; omega
      · have := Nat.mul_le_mul (Nat.le_refl l) e; omega
    unfold pf
    rw [if_pos h2]
    obtain ⟨hlp, hl2, he, hlt, hm0⟩ := TDLean.Millennium.BSD.QT.lf_facts h2
    generalize TDLean.Factor.EuclidLoop.lf n = q at hlp hl2 he hlt hm0 ⊢
    generalize n / q = m at hlt hm0 he ⊢
    subst he
    have hd' : (l : ℤ) ∣ (q : ℤ) * (m : ℤ) := by
      obtain ⟨k, hk⟩ := hd; exact ⟨k, by rw [← Nat.cast_mul, hk]; push_cast; rfl⟩
    rcases zdvd_mul hl _ _ hd' with h | h
    · rcases hlp.2 l (Int.ofNat_dvd.mp h) with e | e
      · exfalso; have := hl.1; omega
      · rw [← e, hg, zero_mul]
    · rw [pf_zero f m (by omega) hm0 l hl (Int.ofNat_dvd.mp h) hg, mul_zero]

end PF

/-! ## 2. Residue characters `χ₄`, `χ₈` on `ℤ` -/

theorem res_mul {m : ℤ} (hm : 0 < m) (t u : ℤ) :
    ((t * u) % m).toNat = ((t % m).toNat * (u % m).toNat) % m.toNat := by
  have hm0 : m ≠ 0 := fun e => by rw [e] at hm; exact absurd hm (by decide)
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg t hm0)
  obtain ⟨s, hs⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg u hm0)
  obtain ⟨M, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.le_of_lt hm)
  rw [Int.mul_emod, hr, hs, Int.toNat_natCast, Int.toNat_natCast, Int.toNat_natCast,
    ← Nat.cast_mul, ← Int.natCast_mod, Int.toNat_natCast]

theorem res_lt {m : ℤ} (hm : 0 < m) (t : ℤ) : (t % m).toNat < m.toNat := by
  have hm0 : m ≠ 0 := fun e => by rw [e] at hm; exact absurd hm (by decide)
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg t hm0)
  have := Int.emod_lt_of_pos t hm
  obtain ⟨M, rfl⟩ := Int.eq_ofNat_of_zero_le (Int.le_of_lt hm)
  rw [hr, Int.toNat_natCast, Int.toNat_natCast]; omega

theorem res4 (t u : ℤ) : ((t * u) % 4).toNat = ((t % 4).toNat * (u % 4).toNat) % 4 :=
  res_mul (m := 4) (by decide) t u

theorem res8 (t u : ℤ) : ((t * u) % 8).toNat = ((t % 8).toNat * (u % 8).toNat) % 8 :=
  res_mul (m := 8) (by decide) t u

theorem rlt4 (t : ℤ) : (t % 4).toNat < 4 := res_lt (m := 4) (by decide) t

theorem rlt8 (t : ℤ) : (t % 8).toNat < 8 := res_lt (m := 8) (by decide) t

def c4r (r : ℕ) : ℤ := if r = 1 then 1 else if r = 3 then -1 else 0

/-- `χ₄(t) = (−1/t)`. -/
def chi4s (t : ℤ) : ℤ := c4r ((t % 4).toNat)

/-- `χ₈(t) = (2/t)`. -/
def c8s (t : ℤ) : ℤ := TDLean.Millennium.BSD.BC.c8r ((t % 8).toNat)

theorem c4r_mul : ∀ x, x < 4 → ∀ y, y < 4 → c4r ((x * y) % 4) = c4r x * c4r y := by decide

theorem chi4s_mul (t u : ℤ) : chi4s (t * u) = chi4s t * chi4s u := by
  unfold chi4s
  rw [res4 t u]
  exact c4r_mul _ (rlt4 t) _ (rlt4 u)

theorem c8s_mul (t u : ℤ) : c8s (t * u) = c8s t * c8s u := by
  unfold c8s
  rw [res8 t u]
  exact TDLean.Millennium.BSD.BC.c8r_mul _ (rlt8 t) _ (rlt8 u)

theorem chi4s_congr {t u : ℤ} (h : (4 : ℤ) ∣ t - u) : chi4s t = chi4s u := by
  unfold chi4s; obtain ⟨k, hk⟩ := h; rw [show t % 4 = u % 4 by omega]

theorem c8s_congr {t u : ℤ} (h : (8 : ℤ) ∣ t - u) : c8s t = c8s u := by
  unfold c8s; obtain ⟨k, hk⟩ := h; rw [show t % 8 = u % 8 by omega]

theorem c8s_nat (n : ℕ) : c8s (n : ℤ) = TDLean.Millennium.BSD.BC.c8 n := by
  unfold c8s TDLean.Millennium.BSD.BC.c8
  rw [show (n : ℤ) % 8 = ((n % 8 : ℕ) : ℤ) by omega, Int.toNat_natCast]

theorem neg_one_pow_par : ∀ k : ℕ, ((-1 : ℤ) ^ k = 1 ∧ k % 2 = 0) ∨ ((-1 : ℤ) ^ k = -1 ∧ k % 2 = 1)
  | 0 => Or.inl ⟨rfl, rfl⟩
  | k + 1 => by
    rcases neg_one_pow_par k with ⟨h, hk⟩ | ⟨h, hk⟩
    · right; refine ⟨by rw [pow_succ, h]; rfl, by omega⟩
    · left; refine ⟨by rw [pow_succ, h]; rfl, by omega⟩

theorem chi4s_odd {p : ℕ} (hodd : p % 2 = 1) : (-1 : ℤ) ^ ((p - 1) / 2) = chi4s p := by
  unfold chi4s c4r
  rw [show (p : ℤ) % 4 = ((p % 4 : ℕ) : ℤ) by omega, Int.toNat_natCast]
  rcases neg_one_pow_par ((p - 1) / 2) with ⟨h, hk⟩ | ⟨h, hk⟩
  · rw [h, if_pos (by omega)]
  · rw [h, if_neg (by omega), if_pos (by omega)]

/-- `(−1/p) = χ₄(p)`. -/
theorem leg_neg_one {p : ℕ} (hp : IsPrime p) (h3 : 3 ≤ p) : leg p (-1) = chi4s p := by
  rw [← chi4s_odd (prime_odd hp h3)]
  obtain ⟨c, hc⟩ := euler_leg hp h3 (-1)
  have l1 := leg_le hp h3 (-1)
  rcases neg_one_pow_cases ((p - 1) / 2) with e | e <;> rw [e] at hc ⊢
  · have := small_zero h3 (d := 1 - leg p (-1)) (by omega) (by omega) ⟨c, hc⟩; omega
  · have := small_zero h3 (d := -1 - leg p (-1)) (by omega) (by omega) ⟨c, hc⟩; omega

/-! ## 3. The quadratic part -/

/-- The local quadratic factor at `ℓ ∣ D`. -/
def qL (l : ℕ) (t : ℤ) : ℤ :=
  if l = 2 then c8s t else if l % 4 = 1 then leg l t else leg l t * chi4s t

/-- **The quadratic part** `Q_D(t)`, a character of `t` mod `8|D|`. -/
def qD (D : ℤ) (t : ℤ) : ℤ :=
  (if D < 0 then chi4s t else 1) * pf (fun l => qL l t) D.natAbs D.natAbs

theorem prime_ge3 {l : ℕ} (hl : IsPrime l) (h2 : l ≠ 2) : 3 ≤ l := by
  have := hl.1
  rcases Nat.lt_or_ge l 3 with h | h
  · exact absurd (by omega : l = 2) h2
  · exact h

theorem qL_mul {l : ℕ} (hl : IsPrime l) (t u : ℤ) : qL l (t * u) = qL l t * qL l u := by
  unfold qL
  by_cases h2 : l = 2
  · rw [if_pos h2, if_pos h2, if_pos h2]; exact c8s_mul t u
  · have h3 := prime_ge3 hl h2
    rw [if_neg h2, if_neg h2, if_neg h2]
    by_cases h4 : l % 4 = 1
    · rw [if_pos h4, if_pos h4, if_pos h4]; exact leg_mul hl h3 t u
    · rw [if_neg h4, if_neg h4, if_neg h4, leg_mul hl h3, chi4s_mul]; ring

theorem qD_mul (D t u : ℤ) : qD D (t * u) = qD D t * qD D u := by
  unfold qD
  rw [pf_congr (h := fun l => qL l t * qL l u) _ _ (le_refl _) (fun l hl _ => qL_mul hl t u),
    pf_mul]
  by_cases hD : D < 0
  · rw [if_pos hD, if_pos hD, if_pos hD, chi4s_mul]; ring
  · rw [if_neg hD, if_neg hD, if_neg hD]; ring

theorem qL_congr {l : ℕ} {M t u : ℤ} (hl : (l : ℤ) ∣ M) (h8 : (8 : ℤ) ∣ M) (h : M ∣ t - u) :
    qL l t = qL l u := by
  unfold qL
  rw [c8s_congr (dvd_trans h8 h), leg_congr l (dvd_trans hl h),
    chi4s_congr (dvd_trans (dvd_trans ⟨2, rfl⟩ h8) h)]

theorem qD_congr {D t u : ℤ} (h : 8 * D ∣ t - u) : qD D t = qD D u := by
  unfold qD
  have h4 : (4 : ℤ) ∣ t - u := dvd_trans ⟨2 * D, by ring⟩ h
  rw [chi4s_congr h4]
  congr 1
  refine pf_congr _ _ (le_refl _) (fun l hl hd => qL_congr (M := 8 * D) ?_ ⟨D, rfl⟩ h)
  obtain ⟨k, hk⟩ := hd
  rcases Int.natAbs_eq D with e | e
  · exact ⟨8 * k, by rw [e, hk]; push_cast; ring⟩
  · exact ⟨-8 * k, by rw [e, hk]; push_cast; ring⟩

/-- The quadratic local factor at a prime `p ∤ D` is `(ℓ/p)`, by quadratic reciprocity. -/
theorem qL_prime {l p : ℕ} (hl : IsPrime l) (hp : IsPrime p) (h5 : 5 ≤ p) (hlp : l ≠ p) :
    qL l p = leg p l := by
  have hp3 : 3 ≤ p := by omega
  unfold qL
  by_cases h2 : l = 2
  · rw [if_pos h2, h2, c8s_nat, show ((2 : ℕ) : ℤ) = 2 from rfl, TDLean.Millennium.BSD.BC.leg_two_c8 hp hp3]
  · have h3 := prime_ge3 hl h2
    rw [if_neg h2]
    by_cases h4 : l % 4 = 1
    · rw [if_pos h4]; exact QRCF.qr_one_mod4 hl hp h4 hp3 hlp
    · rw [if_neg h4]
      have hq := QRCF.qr hp hl hp3 h3 (Ne.symm hlp)
      have hl4 : l % 4 = 3 := by have := prime_odd hl h3; omega
      obtain ⟨j, hj⟩ : ∃ j, (l - 1) / 2 = 2 * j + 1 := ⟨(l - 1) / 4, by omega⟩
      rw [hj, pow_mul, pow_succ, pow_mul, chi4s_odd (prime_odd hp hp3)] at hq
      have hsq : chi4s p ^ 2 = 1 := by
        rw [← chi4s_odd (prime_odd hp hp3), ← pow_mul, Nat.mul_comm, pow_mul]; norm_num
      have hnd : ¬ (l : ℤ) ∣ (p : ℤ) := fun h => by
        rcases hp.2 l (Int.ofNat_dvd.mp h) with e | e
        · have := hl.1; omega
        · exact hlp e
      have hu := leg_unit hl h3 p hnd
      rw [hsq, one_pow, one_mul] at hq
      rcases hu with e | e <;> rw [e] at hq ⊢
      · linear_combination -hq
      · linear_combination hq

theorem natAbs_dvd_of {D : ℤ} {l : ℕ} (h : l ∣ D.natAbs) : (l : ℤ) ∣ D := by
  obtain ⟨k, hk⟩ := h
  rcases Int.natAbs_eq D with e | e
  · exact ⟨k, by rw [e, hk]; push_cast; rfl⟩
  · exact ⟨-k, by rw [e, hk]; push_cast; ring⟩

/-- **`Q_D(p) = (D/p)`** at every prime `p ≥ 5`, `p ∤ D`. -/
theorem qD_prime {D : ℤ} (hD0 : D ≠ 0) {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p)
    (hD : ¬ (p : ℤ) ∣ D) : qD D p = leg p D := by
  have hp3 : 3 ≤ p := by omega
  unfold qD
  have hD0' : 0 < D.natAbs := by
    rcases Nat.eq_zero_or_pos D.natAbs with e | e
    · exact absurd (Int.natAbs_eq_zero.mp e) hD0
    · exact e
  rw [pf_eval (φ := fun n : ℕ => leg p (n : ℤ)) (by exact leg_one hp hp3)
    (fun x y => by push_cast; exact leg_mul hp hp3 _ _) _ _ (le_refl _) hD0'
    (fun l hl hd => qL_prime hl hp h5 (fun e => hD (by rw [← e]; exact natAbs_dvd_of hd)))]
  by_cases hneg : D < 0
  · rw [if_pos hneg, ← leg_neg_one hp hp3, ← leg_mul hp hp3]
    congr 1; omega
  · rw [if_neg hneg, one_mul]; congr 1; omega

/-! ## 4. The cubic part -/

/-- The supplementary symbol `χ_3(α) = ω^{2((−Im α) mod 9)/3}` (for primary `α`). -/
def chi3S (z : ZW) : ZW := om (2 * (((-z.im) % 9).toNat / 3))

/-- The local cubic symbol at any prime `ℓ`: `χ_ℓ` for `ℓ ≠ 3`, the supplement at `3`. -/
def chiL' (l : ℕ) (z : ZW) : ZW := if l = 3 then chi3S z else chiL l z

/-- **The cubic part** `C_D(α) = Π_{ℓ^e ∥ 4|D|} χ_ℓ(α)^e`. -/
def cubD (D : ℤ) (z : ZW) : ZW := pf (fun l => chiL' l z) (4 * D.natAbs) (4 * D.natAbs)

/-- **The sextic character** `χ_D(α) = Q_D(Nα) · conj C_D(α)`. -/
def chiD (D : ℤ) (z : ZW) : ZW := ((qD D (nW z) : ℤ) : ZW) * cjW (cubD D z)

/-- **The Hecke character** `ψ_D(α) = conj χ_D(α) · α` (on primary `α`). -/
def psiS (D : ℤ) (z : ZW) : ZW := cjW (chiD D z) * z

/-- Primary: `α ≡ 1 (mod 3)`. -/
def Prim (z : ZW) : Prop := z.re % 3 = 1 ∧ z.im % 3 = 0

theorem prim_mul {z u : ZW} (hz : Prim z) (hu : Prim u) : Prim (z * u) := by
  obtain ⟨h1, h2⟩ := hz; obtain ⟨h3, h4⟩ := hu
  obtain ⟨a, ha⟩ : ∃ a, z.re = 3 * a + 1 := ⟨z.re / 3, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, z.im = 3 * b := ⟨z.im / 3, by omega⟩
  obtain ⟨c, hc⟩ : ∃ c, u.re = 3 * c + 1 := ⟨u.re / 3, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, u.im = 3 * d := ⟨u.im / 3, by omega⟩
  constructor
  · rw [re_mul, ha, hb, hc, hd]
    rw [show (3 * a + 1) * (3 * c + 1) - 3 * b * (3 * d) = 3 * (3 * a * c + a + c - 3 * b * d) + 1 by
      ring]; omega
  · rw [im_mul, ha, hb, hc, hd]
    rw [show (3 * a + 1) * (3 * d) + 3 * b * (3 * c + 1) - 3 * b * (3 * d) =
      3 * (3 * a * d + d + 3 * b * c + b - 3 * b * d) by ring]; omega

theorem chi3S_mul {z u : ZW} (hz : Prim z) (hu : Prim u) : chi3S (z * u) = chi3S z * chi3S u := by
  obtain ⟨h1, h2⟩ := hz; obtain ⟨h3, h4⟩ := hu
  obtain ⟨a, ha⟩ : ∃ a, z.re = 3 * a + 1 := ⟨z.re / 3, by omega⟩
  obtain ⟨b, hb⟩ : ∃ b, z.im = 3 * b := ⟨z.im / 3, by omega⟩
  obtain ⟨c, hc⟩ : ∃ c, u.re = 3 * c + 1 := ⟨u.re / 3, by omega⟩
  obtain ⟨d, hd⟩ : ∃ d, u.im = 3 * d := ⟨u.im / 3, by omega⟩
  have e : (z * u).im = z.im + u.im + 9 * (a * d + b * c - b * d) := by
    rw [im_mul, ha, hb, hc, hd]; ring
  unfold chi3S
  rw [← om_add]
  obtain ⟨r, hr9, hr⟩ := e9_res (-z.im)
  obtain ⟨s, hs9, hs⟩ := e9_res (-u.im)
  obtain ⟨t, ht9, ht⟩ := e9_res (-(z * u).im)
  rw [hr, hs, ht, Int.toNat_natCast, Int.toNat_natCast, Int.toNat_natCast, ← om_mod,
    ← om_mod (2 * (r / 3) + 2 * (s / 3))]
  congr 1
  rw [e] at ht
  omega

theorem om_ne_zero_aux : ∀ j, j < 3 → om j ≠ 0 := by decide

theorem chiL'_mul {l : ℕ} (hl : IsPrime l) {z u : ZW} (hz : Prim z) (hu : Prim u) :
    chiL' l (z * u) = chiL' l z * chiL' l u := by
  unfold chiL'
  by_cases h3 : l = 3
  · rw [if_pos h3, if_pos h3, if_pos h3]; exact chi3S_mul hz hu
  · rw [if_neg h3, if_neg h3, if_neg h3]; exact chiL_mul hl h3 z u

theorem cubD_mul (D : ℤ) {z u : ZW} (hz : Prim z) (hu : Prim u) :
    cubD D (z * u) = cubD D z * cubD D u := by
  unfold cubD
  rw [pf_congr (h := fun l => chiL' l z * chiL' l u) _ _ (le_refl _)
    (fun l hl _ => chiL'_mul hl hz hu), pf_mul]

/-- **`χ_D` is multiplicative on primary elements.** -/
theorem chiD_mul (D : ℤ) {z u : ZW} (hz : Prim z) (hu : Prim u) :
    chiD D (z * u) = chiD D z * chiD D u := by
  unfold chiD
  rw [nW_mul, qD_mul, cubD_mul D hz hu, cjW_mul]; push_cast; ring

theorem psiS_mul (D : ℤ) {z u : ZW} (hz : Prim z) (hu : Prim u) :
    psiS D (z * u) = psiS D z * psiS D u := by
  unfold psiS; rw [chiD_mul D hz hu, cjW_mul]; ring

/-! ## 5. Periodicity mod `72 D` -/

theorem wdvd_of_dvd {l M : ℤ} {z : ZW} (hl : l ∣ M) (h : WDvd M z) : WDvd l z := by
  obtain ⟨h1, h2⟩ := wdvd_iff.mp h
  exact wdvd_iff.mpr ⟨dvd_trans hl h1, dvd_trans hl h2⟩

theorem chi3S_congr {z u : ZW} (h : (9 : ℤ) ∣ z.im - u.im) : chi3S z = chi3S u := by
  unfold chi3S; obtain ⟨k, hk⟩ := h; rw [show (-z.im) % 9 = (-u.im) % 9 by omega]

theorem dvd_4D {D : ℤ} {l : ℕ} (hd : l ∣ 4 * D.natAbs) : (l : ℤ) ∣ 4 * D := by
  have h4 : (l : ℤ) ∣ 4 * (D.natAbs : ℤ) := by
    obtain ⟨c, hc⟩ := hd; exact ⟨c, by rw [← Nat.cast_mul, ← hc, Nat.cast_mul]; rfl⟩
  exact dvd_trans h4 (mul_dvd_mul_left 4 (Int.natAbs_dvd.mpr (dvd_refl D)))

theorem dvd_72D {D : ℤ} {l : ℕ} (hd : l ∣ 4 * D.natAbs) : (l : ℤ) ∣ 72 * D :=
  dvd_trans (dvd_4D hd) ⟨18, by ring⟩

/-- **`χ_D` is periodic mod `72 D`.** -/
theorem chiD_congr (D : ℤ) {z u : ZW} (h : WDvd (72 * D) (z - u)) : chiD D z = chiD D u := by
  unfold chiD
  rw [qD_congr (D := D) (dvd_trans ⟨9, by ring⟩ (nW_sub_dvd h))]
  congr 2
  unfold cubD
  refine pf_congr _ _ (le_refl _) (fun l hl hd => ?_)
  unfold chiL'
  by_cases h3 : l = 3
  · rw [if_pos h3, if_pos h3]
    exact chi3S_congr (by
      have := (wdvd_iff.mp (wdvd_of_dvd (l := 9) ⟨8 * D, by ring⟩ h)).2
      rwa [im_sub] at this)
  · rw [if_neg h3, if_neg h3]
    exact chiL_congr hl h3 (wdvd_of_dvd (dvd_72D hd) h)

/-! ## 6. Values at rational integers and at bad primes -/

theorem c4r_sq : ∀ r, r < 4 → r % 2 = 1 → c4r ((r * r) % 4) = 1 := by decide

theorem c8r_sq : ∀ r, r < 8 → r % 2 = 1 → TDLean.Millennium.BSD.BC.c8r ((r * r) % 8) = 1 := by
  decide

theorem chi4s_sq {k : ℤ} (hk : k % 2 = 1) : chi4s (k * k) = 1 := by
  unfold chi4s; rw [res4]
  refine c4r_sq _ (rlt4 k) ?_
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg k (by decide : (4 : ℤ) ≠ 0))
  rw [hr, Int.toNat_natCast]; omega

theorem c8s_sq {k : ℤ} (hk : k % 2 = 1) : c8s (k * k) = 1 := by
  unfold c8s; rw [res8]
  refine c8r_sq _ (rlt8 k) ?_
  obtain ⟨r, hr⟩ := Int.eq_ofNat_of_zero_le (Int.emod_nonneg k (by decide : (8 : ℤ) ≠ 0))
  rw [hr, Int.toNat_natCast]; omega

theorem pf_one_of {M : Type*} [CommRing M] {g : ℕ → M} (f n : ℕ) (hn : n ≤ f)
    (h : ∀ l, IsPrime l → l ∣ n → g l = 1) : pf g f n = 1 := by
  rw [pf_congr (h := fun _ => (1 : M)) f n hn h]
  clear h hn
  induction f generalizing n with
  | zero => rfl
  | succ f ih =>
    unfold pf
    by_cases h2 : 2 ≤ n
    · rw [if_pos h2, ih, one_mul]
    · rw [if_neg h2]

/-- **`χ_D(k) = 1`** for every rational integer `k` prime to `2D`. -/
theorem chiD_int (D : ℤ) {k : ℤ} (h2 : k % 2 = 1) (hk : ∀ l : ℕ, IsPrime l → (l : ℤ) ∣ D → ¬ (l : ℤ) ∣ k) :
    chiD D (k : ZW) = 1 := by
  unfold chiD
  have hN : nW (k : ZW) = k * k := by unfold nW; rw [re_intCast, im_intCast]; ring
  have hq : qD D (nW (k : ZW)) = 1 := by
    rw [hN]; unfold qD
    rw [pf_one_of _ _ (le_refl _) (fun l hl hd => ?_)]
    · by_cases hD : D < 0
      · rw [if_pos hD, chi4s_sq h2]; rfl
      · rw [if_neg hD]; rfl
    · rw [qL_mul hl]
      have hlk := hk l hl (natAbs_dvd_of hd)
      unfold qL
      by_cases e2 : l = 2
      · rw [if_pos e2, ← c8s_mul, c8s_sq h2]
      · have h3 := prime_ge3 hl e2
        rw [if_neg e2]
        have hsq : leg l k * leg l k = 1 := by
          rw [← leg_mul hl h3, ← sq]; exact leg_sq hl h3 k hlk
        by_cases e4 : l % 4 = 1
        · rw [if_pos e4]; exact hsq
        · rw [if_neg e4, show leg l k * chi4s k * (leg l k * chi4s k) =
            (leg l k * leg l k) * chi4s (k * k) by rw [chi4s_mul]; ring, hsq, chi4s_sq h2]; rfl
  have hc : cubD D (k : ZW) = 1 := by
    unfold cubD
    refine pf_one_of _ _ (le_refl _) (fun l hl hd => ?_)
    unfold chiL'
    by_cases e3 : l = 3
    · rw [if_pos e3]; unfold chi3S; rw [im_intCast]; rfl
    · rw [if_neg e3]
      refine chiL_int hl e3 (fun hlk => ?_)
      by_cases e2 : l = 2
      · subst e2; obtain ⟨c, hc⟩ := hlk; omega
      · -- `ℓ ∣ 4|D|`, `ℓ` odd ⇒ `ℓ ∣ D`
        have h4 : (l : ℤ) ∣ 4 * (D.natAbs : ℤ) := by
          obtain ⟨c, hc⟩ := hd; exact ⟨c, by rw [← Nat.cast_mul, ← hc, Nat.cast_mul]; rfl⟩
        have h3 := prime_ge3 hl e2
        have n2 : ¬ (l : ℤ) ∣ 2 := not_dvd_of_lt (p := l) (x := 2) (by decide) (by omega)
        have : (l : ℤ) ∣ D := by
          rcases zdvd_mul hl _ _ h4 with h | h
          · exfalso
            rcases zdvd_mul hl 2 2 (by rw [show (2 : ℤ) * 2 = 4 by rfl]; exact h) with h' | h' <;>
              exact n2 h'
          · exact natAbs_dvd_of (Int.ofNat_dvd.mp h)
        exact hk l hl this hlk
  rw [hq, hc]; decide

theorem natAbs_pos {D : ℤ} (hD0 : D ≠ 0) : 0 < D.natAbs := by
  rcases Nat.eq_zero_or_pos D.natAbs with e | e
  · exact absurd (Int.natAbs_eq_zero.mp e) hD0
  · exact e

/-- **`χ_D(α) = 0`** when a prime `ℓ ∣ 2D` divides `Nα`. -/
theorem chiD_bad {D : ℤ} (hD0 : D ≠ 0) {z : ZW} {l : ℕ} (hl : IsPrime l) (hlD : (l : ℤ) ∣ 2 * D)
    (hlN : (l : ℤ) ∣ nW z) : chiD D z = 0 := by
  unfold chiD
  by_cases e2 : l = 2
  · subst e2
    have hc : cubD D z = 0 := by
      unfold cubD
      refine pf_zero _ _ (le_refl _) (by have := natAbs_pos hD0; omega) 2 hl
        ⟨2 * D.natAbs, by ring⟩ ?_
      unfold chiL'; rw [if_neg (by decide)]
      exact chiL_dvdN hl (by decide) hlN
    rw [hc, show cjW 0 = 0 by decide, mul_zero]
  · have h3 := prime_ge3 hl e2
    have n2 : ¬ (l : ℤ) ∣ 2 := not_dvd_of_lt (p := l) (x := 2) (by decide) (by omega)
    have hlD' : (l : ℤ) ∣ D := (zdvd_mul hl _ _ hlD).resolve_left n2
    have hq : qD D (nW z) = 0 := by
      unfold qD
      rw [pf_zero _ _ (le_refl _) (natAbs_pos hD0) l hl (Int.ofNat_dvd_left.mp hlD') (by
        unfold qL; rw [if_neg e2, leg_dvd hl hlN]
        by_cases e4 : l % 4 = 1
        · rw [if_pos e4]
        · rw [if_neg e4, zero_mul]), mul_zero]
    rw [hq]; push_cast; rw [zero_mul]

theorem uW_dec : ∀ k, k < 6 → uW k = uW k ^ 3 * cjW (uW k ^ 2) := by decide +kernel

/-! ## 7. Agreement with the `a_p` formula -/

section AtPrime

variable {p : ℕ} {w : ℤ} (hp : IsPrime p) (h1 : p % 3 = 1) (hw : (p : ℤ) ∣ w ^ 2 + w + 1)
  {a b : ℤ} (hN : nW ⟨a, b⟩ = p) (ha : a % 3 = 2) (hb : b % 3 = 0) (hπ : (p : ℤ) ∣ a + b * w)
  {D : ℤ} (hD : ¬ (p : ℤ) ∣ D)
include hp h1 hw hN ha hb hπ hD

theorem D_ne_zero : D ≠ 0 := fun e => hD ⟨0, by rw [e]; ring⟩

theorem c3_natAbs : c3 p w (4 * D) = c3 p w (4 * (D.natAbs : ℤ)) := by
  rcases Int.natAbs_eq D with e | e
  · rw [← e]
  · nth_rw 1 [e]
    rw [show (4 : ℤ) * -(D.natAbs : ℤ) = -1 * (4 * (D.natAbs : ℤ)) by ring, c3_mul hp h1 hw,
      c3_neg_one hp h1 hw, one_mul]

theorem chiL'_prime {l : ℕ} (hl : IsPrime l) (hd : l ∣ 4 * D.natAbs) :
    chiL' l (-⟨a, b⟩) = c3 p w l := by
  have h7 := p7_of hp h1
  have hlp : l ≠ p := by
    rintro rfl
    rcases zdvd_mul hp _ _ (dvd_4D hd) with h | h
    · exact not_dvd_of_lt (p := l) (x := 4) (by decide) (by omega) h
    · exact hD h
  unfold chiL'
  by_cases h3 : l = 3
  · subst h3
    rw [if_pos rfl]
    unfold chi3S
    rw [show -(-(⟨a, b⟩ : ZW)).im = b from by show -(-b) = b; ring]
    exact (c3_three hp h1 hw hN ha hb hπ).symm
  · rw [if_neg h3, show -(⟨a, b⟩ : ZW) = ((-1 : ℤ) : ZW) * ⟨a, b⟩ by push_cast; ring,
      chiL_mul hl h3, chiL_int hl h3 (fun h => not_dvd_of_lt (p := l) (x := 1) (by decide)
        (by have := hl.1; omega) (by obtain ⟨c, hc⟩ := h; exact ⟨-c, by push_cast; linear_combination -hc⟩)),
      one_mul]
    exact (recipL hp h1 hw hN ha hb hπ hl h3 hlp).symm

theorem cubD_prime : cubD D (-⟨a, b⟩) = c3 p w (4 * D) := by
  unfold cubD
  rw [pf_eval (φ := fun n : ℕ => c3 p w (n : ℤ)) (c3_one' hp h1 hw hN ha hb hπ)
    (fun x y => by push_cast; exact c3_mul hp h1 hw _ _) _ _ (le_refl _)
    (by have := natAbs_pos (D_ne_zero hp h1 hw hN ha hb hπ hD); omega)
    (fun l hl hd => chiL'_prime hp h1 hw hN ha hb hπ hD hl hd),
    c3_natAbs hp h1 hw hN ha hb hπ hD, Nat.cast_mul]
  rfl

/-- **`χ_D(−π) = (4D/π)₆`** at every primary prime `π` of norm `p ≡ 1 (mod 3)`, `p ∤ D`. -/
theorem chiD_prime : chiD D (-⟨a, b⟩) = chi6 p w (4 * D) := by
  have h7 := p7_of hp h1
  have h3 : 3 ≤ p := by omega
  have h4D : ¬ (p : ℤ) ∣ 4 * D := fun h => by
    rcases zdvd_mul hp _ _ h with h' | h'
    · exact not_dvd_of_lt (p := p) (x := 4) (by decide) (by omega) h'
    · exact hD h'
  unfold chiD
  rw [nW_neg, hN, qD_prime (D_ne_zero hp h1 hw hN ha hb hπ hD) hp (by omega) hD,
    cubD_prime hp h1 hw hN ha hb hπ hD]
  have hleg : leg p D = leg p (4 * D) := by
    rw [leg_mul hp h3, show (4 : ℤ) = 2 ^ 2 by rfl,
      leg_sq hp h3 2 (not_dvd_of_lt (p := p) (x := 2) (by decide) (by omega)), one_mul]
  rw [hleg, ← chi6_cube hp h1 hw]
  unfold c3 chi6
  exact (uW_dec _ (chi6_unit hp h1 hw h4D)).symm

/-- **`ψ_D(−π) = psiD p w D π`**: the Hecke character reproduces the `a_p` formula's Frobenius. -/
theorem psiS_prime : psiS D (-⟨a, b⟩) = psiD p w D ⟨a, b⟩ := by
  unfold psiS psiD; rw [chiD_prime hp h1 hw hN ha hb hπ hD]; ring

/-- **`a_p(E_D) = Tr ψ_D(−π)`.** -/
theorem ap_ED_psiS : apZ (ED D) p = trW (psiS D (-⟨a, b⟩)) := by
  rw [psiS_prime hp h1 hw hN ha hb hπ hD]; exact ap_ED D hp h1 hD hN ha hb hw hπ

end AtPrime

/-- **Every prime `p ≡ 1 (mod 3)` has a primary prime factor** `π = a + bω` (`a ≡ 2`, `b ≡ 0
mod 3`, `N π = p`) and a root `w` of `w² + w + 1` mod `p` with `p ∣ a + bw`: take `π = J`, the
cubic Jacobi sum. -/
theorem prim_exists {p : ℕ} (hp : IsPrime p) (h1 : p % 3 = 1) :
    ∃ w a b : ℤ, (p : ℤ) ∣ w ^ 2 + w + 1 ∧ nW ⟨a, b⟩ = p ∧ a % 3 = 2 ∧ b % 3 = 0 ∧
      (p : ℤ) ∣ a + b * w := by
  have h7 := p7_of hp h1
  haveI : NeZero p := ⟨by omega⟩
  have hw := wS_spec hp h1
  obtain ⟨h3r, h3i⟩ := wdvd_iff.mp (J_mod3 hp h1 hw)
  rw [re_add, re_one] at h3r
  rw [im_add, im_one] at h3i
  refine ⟨wS p, (jJ p (wS p)).re, (jJ p (wS p)).im, hw, J_norm hp h1 hw, ?_, ?_, J_rho hp h1 hw⟩
  · obtain ⟨c, hc⟩ := h3r; omega
  · obtain ⟨c, hc⟩ := h3i; omega

end TDLean.Millennium.BSD.SX

/-- info: 'TDLean.Millennium.BSD.SX.pf_eval' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.pf_eval

/-- info: 'TDLean.Millennium.BSD.SX.pf_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.pf_zero

/-- info: 'TDLean.Millennium.BSD.SX.qD_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.qD_mul

/-- info: 'TDLean.Millennium.BSD.SX.qD_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.qD_congr

/-- info: 'TDLean.Millennium.BSD.SX.qD_prime' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.qD_prime

/-- info: 'TDLean.Millennium.BSD.SX.chiD_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.chiD_mul

/-- info: 'TDLean.Millennium.BSD.SX.psiS_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.psiS_mul

/-- info: 'TDLean.Millennium.BSD.SX.chiD_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.chiD_congr

/-- info: 'TDLean.Millennium.BSD.SX.chiD_int' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.chiD_int

/-- info: 'TDLean.Millennium.BSD.SX.chiD_bad' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.chiD_bad

/-- info: 'TDLean.Millennium.BSD.SX.chiD_prime' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.chiD_prime

/-- info: 'TDLean.Millennium.BSD.SX.psiS_prime' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.psiS_prime

/-- info: 'TDLean.Millennium.BSD.SX.ap_ED_psiS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.ap_ED_psiS

/-- info: 'TDLean.Millennium.BSD.SX.prim_exists' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.prim_exists

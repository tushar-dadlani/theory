/-
  TDLean.Millennium.BSDCubeApFast -- **the head coefficients of `x³ + y³ = p` without theta rows**
  (choice-free).

  Every certificate for `x³ + y³ = p` (`BSDCubeCertM3`, `BSDCube2CertM`, `BSDCubeDerM`, `BSDCubeDer2nd3`,
  `BSDRVZU1`) checks its head `a₁, …, a_{N+1}` of `y² + y = x³ + k` against a table whose prime-power entries are
  theta coefficients, `O(√n)` rows each (47–66% of the module time, `docs/bsd_cube_frontier_model.md`). Here
  the table is checked with the **character formula** instead:

  * **`primeF_ok`**: primality by trial division over odd `d ≤ √q` (`tdOF`);
  * **`aN_ppF`**: `a_{qᵉ} = apkZ q e` at every prime `q` (so `aN_WX_powF`: the Hecke recursion
    `a_{q^{e+2}} = a_q a_{q^{e+1}} − [q good] q a_{qᵉ}`);
  * **`aN_WX_mod3F`**: `aₙ = 0` for `n ≢ 1 (mod 3)` (`thetaX_eq_aN`, `thetaG_mod3M`);
  * **`aN_WX_primeF`**: at a prime `q ≡ 1 (mod 3)`, `q ∤ 16(4k + 1)`, with `π = a + bω` primary of norm `q`
    and `w² + w + 1 ≡ 0`, `a + bw ≡ 0 (mod q)`: `a_q = Tr(−conj((4D/π)₆) π)`, `D = 16(4k + 1)`
    (`ap_ED`, `apkZ_change`), the sextic symbol by a power mod `q` (`chiK6M`); `aN_WX_badF`: `a_q = 0` for
    `q ∣ 16(4k + 1)` (`ap_ED_bad`);
  * **`tb_aNF`**: from the decidable `TbOKF` (zero off `n ≡ 1 (mod 3)`, `a₁ = 1`, a prime with its data
    `(a, b, w)`, a coprime split, or a prime power by the Hecke recursion), `aₙ = tr[n − 1]` for the whole
    head, for every `k`;
  * the certificates with it: **`cube_certF_apart`** (`p ≡ 5 (mod 9)`), **`cube2_certF_apart`**
    (`p ≡ 2 (mod 9)`), **`cube_der_apartCF`**, **`cube_der_apartKF`** (`Λ'`, `p ≡ 4, 7, 8 (mod 9)`), with the
    conclusions of `cube_certR_apart`, `cube2_certR_apart`, `cube_der_apartCM`, `cube_der_apartKM`.

  The generated certificates write their tables with the compact literals of `BSDCubeTreeLit` (`btmZ%`, …).

  A prime entry costs `O(√q)` trial divisions and one power mod `q` in place of `O(√q)` theta rows, each with
  a Newton square root and a power mod `p`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDerM
import TDLean.Millennium.BSDCube2CertM
import TDLean.Millennium.BSDSXHecke
import TDLean.Millennium.BSDSApZ
import TDLean.Millennium.BSDCubeTreeLit

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF (apkZ apZ goodZ goodZ_iff)
open ZW

set_option linter.unusedSectionVars false
set_option linter.style.show false
set_option linter.style.longLine false

/-! ## 1. Primality by trial division -/

/-- Trial division by `d, d + 2, …` while `d² ≤ q` (fuel `f`; `false` when the fuel runs out). -/
def tdOF (q : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => if q < d * d then true else if q % d = 0 then false else tdOF q f (d + 2)

theorem tdOF_ok (q : ℕ) : ∀ f d, tdOF q f d = true →
    ∀ e, d ≤ e → e * e ≤ q → e % 2 = d % 2 → q % e ≠ 0
  | 0, _, h, _, _, _, _ => by unfold tdOF at h; exact absurd h (by decide)
  | f + 1, d, h, e, hde, hee, hpar => by
    unfold tdOF at h
    by_cases h1 : q < d * d
    · exfalso
      have := Nat.mul_le_mul hde hde
      omega
    · rw [if_neg h1] at h
      by_cases h2 : q % d = 0
      · rw [if_pos h2] at h; exact absurd h (by decide)
      · rw [if_neg h2] at h
        rcases Nat.eq_or_lt_of_le hde with hd | hd
        · rw [← hd]; exact h2
        · exact tdOF_ok q f (d + 2) h e (by omega) hee (by omega)

/-- **The primality check**: `q = 2`, or `q > 2` odd without odd divisors `3 ≤ d ≤ √q` (`q < 4·10⁶`). -/
def primeF (q : ℕ) : Bool := q == 2 || (decide (2 < q) && q % 2 == 1 && tdOF q 1000 3)

theorem isPrime_twoF : IsPrime 2 := ⟨by decide, fun d hd => by
  have h := Nat.le_of_dvd (by decide) hd
  interval_cases d <;> first | (left; rfl) | (right; rfl) | exact absurd hd (by decide)⟩

theorem odd_of_dvd_oddF {d c q : ℕ} (hc : q = d * c) (hq : q % 2 = 1) : d % 2 = 1 := by
  have e : q % 2 = (d % 2) * (c % 2) % 2 := by rw [hc, Nat.mul_mod]
  rcases Nat.mod_two_eq_zero_or_one d with h0 | h0
  · rw [h0, Nat.zero_mul] at e; omega
  · exact h0

theorem not_small_divF {q d c : ℕ} (ht : tdOF q 1000 3 = true) (hq : q % 2 = 1) (hc : q = d * c)
    (hd2 : 2 ≤ d) (hdd : d * d ≤ q) : False := by
  have hdo := odd_of_dvd_oddF hc hq
  have := tdOF_ok q 1000 3 ht d (by omega) hdd (by omega)
  exact this (Nat.mod_eq_zero_of_dvd ⟨c, hc⟩)

/-- **`primeF q = true` gives `IsPrime q`.** -/
theorem primeF_ok {q : ℕ} (h : primeF q = true) : IsPrime q := by
  unfold primeF at h
  rw [Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, beq_iff_eq, beq_iff_eq, decide_eq_true_eq] at h
  rcases h with h | ⟨⟨hq2, hodd⟩, ht⟩
  · rw [h]; exact isPrime_twoF
  · refine ⟨by omega, fun d hd => ?_⟩
    obtain ⟨c, hc⟩ := hd
    by_cases hd1 : d = 1
    · exact Or.inl hd1
    by_cases hdq : d = q
    · exact Or.inr hdq
    exfalso
    have hd0 : d ≠ 0 := by
      intro e; rw [e, Nat.zero_mul] at hc; omega
    have hc0 : c ≠ 0 := by
      intro e; rw [e, Nat.mul_zero] at hc; omega
    have hc1 : c ≠ 1 := by
      intro e; rw [e, Nat.mul_one] at hc; exact hdq hc.symm
    rcases Nat.le_total d c with hle | hle
    · exact not_small_divF ht hodd hc (by omega) (by rw [hc]; exact Nat.mul_le_mul_left d hle)
    · exact not_small_divF ht hodd (show q = c * d by rw [hc, Nat.mul_comm]) (by omega)
        (by rw [hc, Nat.mul_comm d c]; exact Nat.mul_le_mul_left c hle)

/-- `n` is a power of `q` (fuel `f`). -/
def ppF (q : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, n => if n = 1 then true else if n % q = 0 ∧ 0 < n then ppF q f (n / q) else false

theorem ppF_ok (q : ℕ) : ∀ f n, ppF q f n = true → ∃ e, n = q ^ e
  | 0, _, h => by unfold ppF at h; exact absurd h (by decide)
  | f + 1, n, h => by
    unfold ppF at h
    by_cases h1 : n = 1
    · exact ⟨0, by rw [h1, pow_zero]⟩
    · rw [if_neg h1] at h
      by_cases h2 : n % q = 0 ∧ 0 < n
      · rw [if_pos h2] at h
        obtain ⟨e, he⟩ := ppF_ok q f (n / q) h
        refine ⟨e + 1, ?_⟩
        rw [pow_succ, ← he]
        exact (Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero h2.1)).symm
      · rw [if_neg h2] at h; exact absurd h (by decide)

/-! ## 2. The coefficients at prime powers -/

/-- **`a_{qᵉ} = apkZ q e`** at every prime `q`. -/
theorem aN_ppF (W : WeierstrassCurve ℤ) {q : ℕ} (hq : IsPrime q) (e : ℕ) :
    CF.aN W (q ^ e) = apkZ W q e := by
  obtain ⟨i, hi⟩ := TDLean.Factor.nthPrime_surj ((TDLean.Factor.EuclidLoop.isPrime_iff q).mp hq)
  have hn : ¬ TDLean.Factor.nthPrime i ∣ 1 := fun h => by
    have h1 := Nat.le_of_dvd (by decide) h
    have h2 := hq.1
    rw [hi] at h1
    omega
  have := CF.aN_split W (i := i) (k := e) (m := 1) (by decide) hn
  rw [Nat.mul_one, show CF.aN W 1 = 1 from mulN_at_one _ (fun _ => rfl), Int.mul_one, hi] at this
  exact this

/-- **The Hecke recursion at a prime `q`.** -/
theorem aN_WX_powF (W : WeierstrassCurve ℤ) {q : ℕ} (hq : IsPrime q) (e : ℕ) :
    CF.aN W (q ^ (e + 2)) =
      CF.aN W q * CF.aN W (q ^ (e + 1)) - (if goodZ W q then (q : ℤ) else 0) * CF.aN W (q ^ e) := by
  have e1 := aN_ppF W hq 1
  rw [pow_one] at e1
  rw [aN_ppF W hq, aN_ppF W hq, aN_ppF W hq, e1]
  rfl

/-- `[q good] q` for `y² + y = x³ + k` (`Δ = −27(4k + 1)²`). -/
theorem goodZ_WXF (k : ℤ) (q : ℕ) :
    (if goodZ (SX.WXc k) q then (q : ℤ) else 0) =
      if (27 * ((4 * k + 1) * (4 * k + 1))) % (q : ℤ) = 0 then 0 else (q : ℤ) := by
  have hD : (SX.WXc k).Δ = -(27 * ((4 * k + 1) * (4 * k + 1))) := by rw [SX.WXc_disc]; ring
  cases hg : goodZ (SX.WXc k) q with
  | true =>
    have hn := (goodZ_iff (SX.WXc k) q).mp hg
    rw [hD] at hn
    have : ¬ (27 * ((4 * k + 1) * (4 * k + 1))) % (q : ℤ) = 0 := fun h0 =>
      hn (Int.dvd_neg.mpr (Int.dvd_of_emod_eq_zero h0))
    rw [if_neg this]; rfl
  | false =>
    have hn : (q : ℤ) ∣ (SX.WXc k).Δ := by
      cases Int.decEq ((SX.WXc k).Δ % (q : ℤ)) 0 with
      | isTrue e => exact Int.dvd_of_emod_eq_zero e
      | isFalse ne =>
        exfalso
        have := (goodZ_iff (SX.WXc k) q).mpr (fun hd => ne (Int.emod_eq_zero_of_dvd hd))
        rw [hg] at this; exact absurd this (by decide)
    rw [hD] at hn
    rw [if_pos (Int.emod_eq_zero_of_dvd (Int.dvd_neg.mp hn))]; rfl

/-- **`aₙ = 0` for `n ≢ 1 (mod 3)`.** -/
theorem aN_WX_mod3F (k : ℤ) {n : ℕ} (hn : 0 < n) (h : n % 3 ≠ 1) : CF.aN (SX.WXc k) n = 0 := by
  have h1 := SX.thetaX_eq_aN k n hn
  rw [thetaG_mod3M _ h] at h1
  omega

theorem odd_of_prime3F {q : ℕ} (hq : IsPrime q) (h1 : q % 3 = 1) : q % 2 = 1 := by
  rcases Nat.mod_two_eq_zero_or_one q with h0 | h0
  · rcases hq.2 2 (Nat.dvd_of_mod_eq_zero h0) with e | e
    · exact absurd e (by decide)
    · rw [← e] at h1; exact absurd h1 (by decide)
  · exact h0

/-- `a_q = Tr(−conj((4D/π)₆) π)`, the sextic symbol by a power mod `q`. -/
def apFv (q : ℕ) (w D a b : ℤ) : ℤ := trW (-(cjW (uW (chiK6M q w (4 * D))) * ⟨a, b⟩))

/-- **`a_q` at a good prime `q ≡ 1 (mod 3)` by the character formula.** -/
theorem aN_WX_primeF (k : ℤ) {q : ℕ} (hq : IsPrime q) (h1 : q % 3 = 1) (hD : ¬ (q : ℤ) ∣ 16 * (4 * k + 1))
    {a b w : ℤ} (hN : nW ⟨a, b⟩ = q) (ha : a % 3 = 2) (hb : b % 3 = 0) (hw : (q : ℤ) ∣ w ^ 2 + w + 1)
    (hπ : (q : ℤ) ∣ a + b * w) : CF.aN (SX.WXc k) q = apFv q w (16 * (4 * k + 1)) a b := by
  have e1 := aN_ppF (SX.WXc k) hq 1
  rw [pow_one] at e1
  rw [e1, SX.apkZ_change hq (odd_of_prime3F hq h1) 1]
  show apZ (SX.ED (16 * (4 * k + 1))) q = _
  rw [SX.ap_ED _ hq h1 hD hN ha hb hw hπ]
  unfold apFv SX.psiD SX.chi6
  rw [chiK6M_eq]

/-- **`a_q = 0` at a prime `q ∣ 16(4k + 1)`, `q ≥ 3`.** -/
theorem aN_WX_badF (k : ℤ) {q : ℕ} (hq : IsPrime q) (h3 : 3 ≤ q) (hodd : q % 2 = 1)
    (hD : (q : ℤ) ∣ 16 * (4 * k + 1)) : CF.aN (SX.WXc k) q = 0 := by
  have e1 := aN_ppF (SX.WXc k) hq 1
  rw [pow_one] at e1
  rw [e1, SX.apkZ_change hq hodd 1]
  exact SX.ap_ED_bad _ hq h3 hD

/-! ## 3. The table check -/

/-- **A prime entry** `n` with value `v` and data `d = (a, b, w)`: `n` prime and either `n ∣ 16E`, `v = 0`, or
`π = a + bω` primary of norm `n`, `w² + w + 1 ≡ 0`, `a + bw ≡ 0 (mod n)` and `v = Tr(−conj((64E/π)₆) π)`. -/
abbrev PrOKF (E v : ℤ) (d : ℤ × ℤ × ℤ) (n : ℕ) : Prop :=
  primeF n = true ∧
    ((16 * E) % (n : ℤ) = 0 ∧ v = 0 ∨
      (¬ (16 * E) % (n : ℤ) = 0 ∧ d.1 * d.1 - d.1 * d.2.1 + d.2.1 * d.2.1 = n ∧ d.1 % 3 = 2 ∧ d.2.1 % 3 = 0 ∧
        (d.2.2 * d.2.2 + d.2.2 + 1) % (n : ℤ) = 0 ∧ (d.1 + d.2.1 * d.2.2) % (n : ℤ) = 0 ∧
        v = apFv n d.2.2 (16 * E) d.1 d.2.1))

/-- **A prime-power entry** `m + 1 = q^{e+2}`: the Hecke recursion from the entries at `q`, `q^{e+1}`, `qᵉ`. -/
abbrev PpOKF (E : ℤ) (tr : BTM ℤ) (q m : ℕ) : Prop :=
  primeF q = true ∧ (m + 1) % q = 0 ∧ ((m + 1) / q) % q = 0 ∧ ppF q 64 ((m + 1) / q / q) = true ∧
    tr.get 0 m = tr.get 0 (q - 1) * tr.get 0 ((m + 1) / q - 1) -
      (if (27 * (E * E)) % (q : ℤ) = 0 then 0 else (q : ℤ)) * tr.get 0 ((m + 1) / q / q - 1)

/-- **One table entry**: zero off `n ≡ 1 (mod 3)`; else `a₁ = 1`, a prime (`st[m] = 0`, data `pd[m]`), a
coprime split `n = u·v` (`u = st[m]`), or a prime power of `q = st[m]`. -/
abbrev TbOKF (E : ℤ) (tr : BTM ℤ) (st : BTM ℕ) (pd : BTM (ℤ × ℤ × ℤ)) (m : ℕ) : Prop :=
  ((m + 1) % 3 = 1 ∨ tr.get 0 m = 0) ∧
  ((m + 1) % 3 = 1 →
    (m = 0 ∧ tr.get 0 m = 1) ∨
    (st.get 0 m = 0 ∧ PrOKF E (tr.get 0 m) (pd.get (0, 0, 0) m) (m + 1)) ∨
    (1 < st.get 0 m ∧ 1 < (m + 1) / st.get 0 m ∧ st.get 0 m * ((m + 1) / st.get 0 m) = m + 1 ∧
      Nat.gcd (st.get 0 m) ((m + 1) / st.get 0 m) = 1 ∧
      tr.get 0 m = tr.get 0 (st.get 0 m - 1) * tr.get 0 ((m + 1) / st.get 0 m - 1)) ∨
    PpOKF E tr (st.get 0 m) m)

instance (E : ℤ) (tr : BTM ℤ) (st : BTM ℕ) (pd : BTM (ℤ × ℤ × ℤ)) (m : ℕ) :
    Decidable (TbOKF E tr st pd m) := by
  unfold TbOKF PpOKF PrOKF; infer_instance

theorem prime_caseF {k v : ℤ} {d : ℤ × ℤ × ℤ} {n : ℕ} (h3 : n % 3 = 1) (h : PrOKF (4 * k + 1) v d n) :
    CF.aN (SX.WXc k) n = v := by
  obtain ⟨hp, hc⟩ := h
  have hq := primeF_ok hp
  have hodd := odd_of_prime3F hq h3
  rcases hc with ⟨hD, hv⟩ | ⟨hD, hN, ha, hb, hw, hπ, hv⟩
  · rw [hv]
    exact aN_WX_badF k hq (by have := hq.1; omega) hodd (Int.dvd_of_emod_eq_zero hD)
  · rw [hv]
    refine aN_WX_primeF k hq h3 (fun hd => hD (Int.emod_eq_zero_of_dvd hd)) ?_ ha hb ?_
      (Int.dvd_of_emod_eq_zero hπ)
    · show d.1 ^ 2 - d.1 * d.2.1 + d.2.1 ^ 2 = n
      rw [← hN]; ring
    · have := Int.dvd_of_emod_eq_zero hw
      rwa [show d.2.2 * d.2.2 + d.2.2 + 1 = d.2.2 ^ 2 + d.2.2 + 1 by ring] at this

theorem two_le_mulF {q A : ℕ} (hq : 2 ≤ q) : 2 * A ≤ q * A := Nat.mul_le_mul_right A hq

theorem pp_caseF {k : ℤ} {tr : BTM ℤ} {q m : ℕ} (h : PpOKF (4 * k + 1) tr q m)
    (ih : ∀ j, j < m → CF.aN (SX.WXc k) (j + 1) = tr.get 0 j) :
    CF.aN (SX.WXc k) (m + 1) = tr.get 0 m := by
  obtain ⟨hp, hd1, hd2, hpp, ht⟩ := h
  have hq := primeF_ok hp
  have hq2 := hq.1
  obtain ⟨e, he⟩ := ppF_ok q 64 _ hpp
  generalize hA : (m + 1) / q = A at hd2 he ht
  generalize hB : A / q = B at he ht
  have hM : m + 1 = q * A := by rw [← hA]; exact (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd1)).symm
  have hAB : A = q * B := by rw [← hB]; exact (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hd2)).symm
  have hB1 : 1 ≤ B := by rw [he]; exact Nat.one_le_pow e q (by omega)
  have l1 := two_le_mulF (A := A) hq2
  have l2 := two_le_mulF (A := B) hq2
  have hA2 : 2 ≤ A := by omega
  have l3 : q * 2 ≤ q * A := Nat.mul_le_mul_left q hA2
  have hA': q ^ (e + 1) = A := by rw [pow_succ, ← he, hAB, Nat.mul_comm]
  have hm' : q ^ (e + 2) = m + 1 := by rw [pow_succ, hA', hM, Nat.mul_comm]
  have iq := ih (q - 1) (by omega)
  have iA := ih (A - 1) (by omega)
  have iB := ih (B - 1) (by omega)
  rw [show q - 1 + 1 = q by omega] at iq
  rw [show A - 1 + 1 = A by omega] at iA
  rw [show B - 1 + 1 = B by omega] at iB
  rw [ht, ← hm', aN_WX_powF _ hq e, hA', ← he, iq, iA, iB, goodZ_WXF]

/-- **The head coefficients from the trees**: `aₙ(y² + y = x³ + k) = tr[n − 1]` for `n ≤ N + 1`. -/
theorem tb_aNF {k : ℤ} {tr : BTM ℤ} {st : BTM ℕ} {pd : BTM (ℤ × ℤ × ℤ)} {N : ℕ}
    (h : ∀ m, m < N + 1 → TbOKF (4 * k + 1) tr st pd m) :
    ∀ m, m < N + 1 → CF.aN (SX.WXc k) (m + 1) = tr.get 0 m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    obtain ⟨h1, h2⟩ := h m hm
    by_cases h3 : (m + 1) % 3 = 1
    · rcases h2 h3 with ⟨hm0, hv⟩ | ⟨-, hP⟩ | ⟨hu, hv, huv, hg, ht⟩ | hpp
      · rw [hv, hm0]; exact mulN_at_one _ (fun _ => rfl)
      · exact prime_caseF h3 hP
      · generalize st.get 0 m = u at hu hv huv hg ht
        generalize (m + 1) / u = v at hv huv hg ht
        obtain ⟨lu, lv⟩ := lt_of_mul_gt1M hu hv huv
        have iu := ih (u - 1) (by omega) (by omega)
        have iv := ih (v - 1) (by omega) (by omega)
        rw [show u - 1 + 1 = u by omega] at iu
        rw [show v - 1 + 1 = v by omega] at iv
        rw [ht, ← huv, aN_copM _ (by omega) (by omega) hg, iu, iv]
      · exact pp_caseF hpp fun j hj => ih j hj (by omega)
    · rcases h1 with h1 | h1
      · exact absurd h1 h3
      · rw [h1]; exact aN_WX_mod3F k (by omega) h3

theorem tb_aNF_list {k : ℤ} {tr : BTM ℤ} {st : BTM ℕ} {pd : BTM (ℤ × ℤ × ℤ)} {N : ℕ}
    (h : ∀ m, m < N + 1 → TbOKF (4 * k + 1) tr st pd m) :
    ∀ m, m < N + 1 → (tr.toL (N + 1)).getD m 0 ≤ CF.aN (SX.WXc k) (m + 1) := fun m hm =>
  Int.le_of_eq ((BTM.toL_get tr hm).trans (tb_aNF h m hm).symm)

/-! ## 4. The rank-0 head pass in checkpoints

`CCertM.Valid.hheadM` holds the whole head pass `sumGoM` over `C.tbl` in one kernel check; at `N0 ≈ 1.3·10⁴` that
one declaration took 2.2 GB on top of the imports (`BSDCubeCertF1409`). Here the pass reads the tree directly
(`goT`, strict like `sumGoF`), `goT_add` cuts it at literal checkpoints, and `CCertM.hhead_of_T` gives `hheadM`
from the end state; each piece is its own declaration (and may sit in its own module). -/

section PassT

variable (rL rH XL XH : Q) (tr : BTM ℤ)

/-- `k` steps of the head pass from term `m`, state `(pl, ph, S)`, the terms read off the tree. -/
def goT : ℕ → ℕ → ℤ × ℤ × ℤ → ℤ × ℤ × ℤ
  | 0, _, s => s
  | k + 1, m, s =>
    frcM (stLM rL s.1) fun pl' => frcM (stHM rH s.2.1) fun ph' =>
      frcM (s.2.2 + loFM XL XH (tr.get 0 m) m pl' ph') fun S' => goT k (m + 1) (pl', ph', S')

theorem goT_succ (k m : ℕ) (s : ℤ × ℤ × ℤ) :
    goT rL rH XL XH tr (k + 1) m s = goT rL rH XL XH tr k (m + 1)
      (stLM rL s.1, stHM rH s.2.1, s.2.2 + loFM XL XH (tr.get 0 m) m (stLM rL s.1) (stHM rH s.2.1)) := by
  show frcM _ _ = _
  rw [frcM_eq, frcM_eq, frcM_eq]

/-- **Cutting the pass**: `k₁ + k₂` steps are `k₁` steps, then `k₂`. -/
theorem goT_add : ∀ (k₁ k₂ m : ℕ) (s : ℤ × ℤ × ℤ),
    goT rL rH XL XH tr (k₁ + k₂) m s = goT rL rH XL XH tr k₂ (m + k₁) (goT rL rH XL XH tr k₁ m s)
  | 0, k₂, m, s => by rw [Nat.zero_add, Nat.add_zero]; rfl
  | k₁ + 1, k₂, m, s => by
    rw [show k₁ + 1 + k₂ = (k₁ + k₂) + 1 by omega, goT_succ, goT_succ, goT_add k₁ k₂ (m + 1),
      show m + 1 + k₁ = m + (k₁ + 1) by omega]

/-- One checkpoint step: from the state after `a` steps and a chunk of `k` steps, the state after `a'`. -/
theorem goT_step {a k a' : ℕ} {s0 s s' : ℤ × ℤ × ℤ} (h1 : goT rL rH XL XH tr a 0 s0 = s)
    (h2 : goT rL rH XL XH tr k a s = s') (h : a + k = a') : goT rL rH XL XH tr a' 0 s0 = s' := by
  rw [← h, goT_add, Nat.zero_add, h1, h2]

/-- The pass over a list read off the tree. -/
theorem sumGoM_goT : ∀ (l : List ℤ) (m : ℕ) (pl ph S : ℤ), (∀ i, i < l.length → l.getD i 0 = tr.get 0 (m + i)) →
    sumGoM rL rH XL XH l m pl ph S =
      ((goT rL rH XL XH tr l.length m (pl, ph, S)).2.1, (goT rL rH XL XH tr l.length m (pl, ph, S)).2.2)
  | [], _, _, _, _, _ => rfl
  | t :: l, m, pl, ph, S, h => by
    have ht : t = tr.get 0 m := by have := h 0 (by simp only [List.length_cons]; omega); rwa [Nat.add_zero] at this
    have hl : ∀ i, i < l.length → l.getD i 0 = tr.get 0 (m + 1 + i) := fun i hi => by
      have := h (i + 1) (by simp only [List.length_cons]; omega)
      rw [show m + (i + 1) = m + 1 + i by omega] at this
      exact this
    show sumGoM rL rH XL XH l (m + 1) (stLM rL pl) (stHM rH ph) (S + loFM XL XH t m (stLM rL pl) (stHM rH ph)) = _
    rw [List.length_cons, goT_succ, sumGoM_goT l (m + 1) _ _ _ hl, ht]

end PassT

/-- **The head condition from the checkpointed pass.** -/
theorem CCertM.hhead_of_T {p : ℕ} (C : CCertM p) {pl ph S : ℤ}
    (hfin : goT C.rL C.rH (C.qEl * ilo17) (C.qEh * iq17) C.tr (C.N0 + 1) 0
      ((C.ld + 1 : ℕ), (C.ld + 1 : ℕ), 0) = (pl, ph, S))
    (h : Q.Le (C.T + C.D * ⟨ph, C.ld + 1, Nat.succ_pos _⟩) ⟨S, C.ld + 1, Nat.succ_pos _⟩) :
    Q.Le (C.T + C.D * ⟨C.fin.1, C.ld + 1, Nat.succ_pos _⟩) ⟨C.fin.2, C.ld + 1, Nat.succ_pos _⟩ := by
  have e : C.fin = (ph, S) := by
    unfold CCertM.fin
    rw [sumGoM_goT _ _ _ _ C.tr C.tbl 0 _ _ _ fun i hi => by
      rw [Nat.zero_add]; exact BTM.toL_get C.tr (by rwa [C.tbl_len] at hi), C.tbl_len, hfin]
  rw [e]; exact h

/-! ## 5. The certificates with the fast table -/

section R0

variable {p : ℕ} (hp : IsPrime p) {k : ℤ} (hk : 4 * k + 1 = Ec p)
include hp hk

/-- **The cheap certificate**, `p ≡ 5 (mod 9)`, with the fast table: `Λ_p(1)` is apart from `0`. -/
def cube_certF_apart (hp9 : p % 9 = 5) (C : CCertM p) (V : C.Valid (p_ge5C hp hp9)) (pd : BTM (ℤ × ℤ × ℤ))
    (htb : ∀ m, m < C.N0 + 1 → TbOKF (4 * k + 1) C.tr C.st pd m) :
    Apart0 (LamPE (scC p (p_ge5C hp hp9)) 1 (CF.aN (SX.WXc k)) (a_kC_bd hp hp9 hk) oneB) :=
  apart_of_re (d := C.dd) (R.le_trans (R.ofQ_le V.hT)
    (Lam_one_reC V.toV (a_kC_bd hp hp9 hk) fun m hm => by
      rw [tb_aNF htb m hm]
      exact (BTM.toL_get C.tr hm).symm))

/-- **The cheap certificate**, `p ≡ 2 (mod 9)`, with the fast table: `Λ_p(1)` is apart from `0`. -/
def cube2_certF_apart (hp9 : p % 9 = 2) (hp2 : p ≠ 2) (C : CCertM p) (V : C.Valid2 (p_ge5K hp hp9 hp2))
    (pd : BTM (ℤ × ℤ × ℤ)) (htb : ∀ m, m < C.N0 + 1 → TbOKF (4 * k + 1) C.tr C.st pd m) :
    Apart0 (LamPE (scK p (p_ge5K hp hp9 hp2)) 1 (CF.aN (SX.WXc k)) (a_kK2_bd hp hp9 hp2 hk) oneB) :=
  apart_of_re (d := C.dd) (R.le_trans (R.ofQ_le V.hT)
    (Lam_one_reK2 V.toV2 (sbnd_scK V.toV2) (a_kK2_bd hp hp9 hp2 hk) fun m hm => by
      rw [tb_aNF htb m hm]
      exact (BTM.toL_get C.tr hm).symm))

end R0

section R1

variable {p : ℕ} (h5 : 5 ≤ p) {k : ℤ}

/-- **The `Λ'` certificate at `scC p`** (`p ≡ 4, 8 (mod 9)`) with the fast table. -/
def cube_der_apartCF {B : ℕ} (hb : CBd (CF.aN (SX.WXc k)) B) {g : GQ} (V : GQValidC p h5 g) {a b : ℕ} {e0 : Q}
    (hG : R.Le (GkE g 1) (R.ofQ (rr a b))) (he0 : R.Le (R.ofQ e0) (R.exp (-R.exp (LbPE (scC p h5) 0))))
    (he00 : Q.Le 0 e0) {kk : ℕ} {U L : List Q} {M : ℕ} (ht : TabsE g (rr a b) e0 kk U L M) (tr : BTM ℤ)
    (st : BTM ℕ) (pd : BTM (ℤ × ℤ × ℤ)) (N0 : ℕ) (hNM : N0 ≤ M)
    (htb : ∀ m, m < N0 + 1 → TbOKF (4 * k + 1) tr st pd m) {T : Q}
    (hC : Q.Le T (CcE g a b 12 U L (tr.toL (N0 + 1)) N0)) {d : ℕ} (hT : Q.Le (invSucc d) (T + T)) :
    Apart0 (LamPED (scC p h5) (-1) (CF.aN (SX.WXc k)) hb oneB) :=
  apart_of_re (d := d) (R.le_trans (R.ofQ_le hT) (LamPED_one_geE (scC p h5) g V.ok (CF.aN (SX.WXc k)) hb hG he0 he00
    ht (tr.toL (N0 + 1)) N0 hNM (tb_aNF_list htb) (a_kX_bd k) hC))

/-- **The `Λ'` certificate at `scK p`** (`p ≡ 7 (mod 9)`) with the fast table. -/
def cube_der_apartKF {B : ℕ} (hb : CBd (CF.aN (SX.WXc k)) B) {g : GQ} (V : GQValidK p h5 g) {a b : ℕ} {e0 : Q}
    (hG : R.Le (GkE g 1) (R.ofQ (rr a b))) (he0 : R.Le (R.ofQ e0) (R.exp (-R.exp (LbPE (scK p h5) 0))))
    (he00 : Q.Le 0 e0) {kk : ℕ} {U L : List Q} {M : ℕ} (ht : TabsE g (rr a b) e0 kk U L M) (tr : BTM ℤ)
    (st : BTM ℕ) (pd : BTM (ℤ × ℤ × ℤ)) (N0 : ℕ) (hNM : N0 ≤ M)
    (htb : ∀ m, m < N0 + 1 → TbOKF (4 * k + 1) tr st pd m) {T : Q}
    (hC : Q.Le T (CcE g a b 12 U L (tr.toL (N0 + 1)) N0)) {d : ℕ} (hT : Q.Le (invSucc d) (T + T)) :
    Apart0 (LamPED (scK p h5) (-1) (CF.aN (SX.WXc k)) hb oneB) :=
  apart_of_re (d := d) (R.le_trans (R.ofQ_le hT) (LamPED_one_geE (scK p h5) g V.ok (CF.aN (SX.WXc k)) hb hG he0 he00
    ht (tr.toL (N0 + 1)) N0 hNM (tb_aNF_list htb) (a_kX_bd k) hC))

end R1

/-! ## 6. Smoke tests -/

theorem primeF_test : primeF 7 = true ∧ primeF 9 = false ∧ primeF 13 = true ∧ primeF 1 = false ∧
    primeF 2 = true ∧ primeF 4 = false ∧ primeF 10007 = true ∧ primeF 10001 = false := by decide +kernel

end TDLean.Millennium.BSD.SX.CS.AD

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.primeF_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.primeF_ok

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.aN_ppF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.aN_ppF

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.aN_WX_primeF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.aN_WX_primeF

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.tb_aNF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.tb_aNF

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.cube_certF_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.cube_certF_apart

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.cube2_certF_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.cube2_certF_apart

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.cube_der_apartCF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.cube_der_apartCF

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.cube_der_apartKF' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.cube_der_apartKF

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.goT_add' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.goT_add

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.CCertM.hhead_of_T' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.CCertM.hhead_of_T

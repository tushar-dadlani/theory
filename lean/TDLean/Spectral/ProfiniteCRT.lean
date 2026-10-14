/-
  TDLean.Spectral.ProfiniteCRT

  ORACLE: spectral-theory/ProfiniteCRT.v

  What is proved (over ℤ, `%` = `Int.emod`):
    * congruence ↔ divisibility plumbing (`mod_eq_sub`, `sub_of_mod_eq`,
      `mul_divide_of_coprime`);
    * the Bezout reconstruction `recon u v m n a b = a·(v n) + b·(u m)` inverts the
      reduction pair (`crt_proj_m`, `crt_proj_n`, `crt_roundtrip`, packaged as `crt_iso`);
    * reduction respects `+`, `·` (`red_add`, `red_mul`);
    * reduction maps commute along divisibility (`proj_compat`), the prime-power tower is an
      instance (`tower_proj`), and the index set is directed (`system_directed`);
    * `profinite_crt`: the conjunction.

  Mathlib identifications (the bundled objects the Coq file describes in prose):
    * `crt_iso_eq_chineseRemainder`: the reduction pair `x ↦ (x mod m, x mod n)` *is*
      `ZMod.chineseRemainder : ZMod (m n) ≃+* ZMod m × ZMod n` on integer representatives,
      so the Coq "ring isomorphism" is mathlib's ring equivalence.
    * `proj_compat_castHom`: the bonding maps are `ZMod.castHom : ZMod n →+* ZMod d`, and they
      compose (`ZMod.castHom_comp`) — the inverse system `n ↦ ZMod n`.
    * `tower_proj_padic`: the prime-power tower is the one whose limit is `ℤ_[p]`:
      `ZMod.castHom ∘ PadicInt.toZModPow (k+1) = PadicInt.toZModPow k`.
    See also `TDLean.MonoidAlgebra.PrimorialLimit`, which shows the *primorial* (squarefree)
    tower has limit `∏_p 𝔽_p`, not `∏_p ℤ_p`; this file's tower is the prime-power one.

  Conventions / findings.
    * Coq's `Z.modulo` is floor-mod (`Int.fmod`); Lean's `%` is Euclidean. They agree for a
      nonnegative modulus (`Int.fmod_eq_emod_of_nonneg`), which covers every statement with
      positive moduli. `mod_eq_sub`, `sub_of_mod_eq`, `red_add`, `red_mul` quantify over all
      moduli and are stated here with `%`; they are true in either convention.
    * Coq `rel_prime m n` (gcd = 1) is stated as `IsCoprime m n` (Bezout), equivalent over ℤ
      by `Int.isCoprime_iff_gcd_eq_one`.
    * `red_add` / `red_mul` are Coq `Definition` aliases of stdlib lemmas; given counterparts.
    * Nothing is false or vacuous. The Coq file proves the *finite levels* and the
      compatibility data; it never constructs the limit `Ẑ` (see `ProfiniteInteger`).
-/
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.Padics.RingHoms

namespace TDLean.Spectral.ProfiniteCRT

/-- ORACLE: spectral-theory/ProfiniteCRT.v : mod_eq_sub. -/
theorem mod_eq_sub (n a b : ℤ) (_hn : n ≠ 0) (h : n ∣ a - b) : a % n = b % n :=
  (Int.modEq_of_dvd h).symm

/-- ORACLE: spectral-theory/ProfiniteCRT.v : sub_of_mod_eq. -/
theorem sub_of_mod_eq (n a b : ℤ) (_hn : n ≠ 0) (h : a % n = b % n) : n ∣ a - b :=
  Int.ModEq.dvd h.symm

/-- ORACLE: spectral-theory/ProfiniteCRT.v : mul_divide_of_coprime. -/
theorem mul_divide_of_coprime (m n k : ℤ) (h : IsCoprime m n) (hm : m ∣ k) (hn : n ∣ k) :
    m * n ∣ k :=
  h.mul_dvd hm hn

/-- Bezout reconstruction. -/
def recon (u v m n a b : ℤ) : ℤ := a * (v * n) + b * (u * m)

/-- ORACLE: spectral-theory/ProfiniteCRT.v : crt_proj_m. -/
theorem crt_proj_m (u v m n a b : ℤ) (hbez : u * m + v * n = 1) (hm : m ≠ 0) :
    recon u v m n a b % m = a % m := by
  apply mod_eq_sub m _ _ hm
  exact ⟨u * (b - a), by unfold recon; linear_combination a * hbez⟩

/-- ORACLE: spectral-theory/ProfiniteCRT.v : crt_proj_n. -/
theorem crt_proj_n (u v m n a b : ℤ) (hbez : u * m + v * n = 1) (hn : n ≠ 0) :
    recon u v m n a b % n = b % n := by
  apply mod_eq_sub n _ _ hn
  exact ⟨v * (a - b), by unfold recon; linear_combination b * hbez⟩

/-- ORACLE: spectral-theory/ProfiniteCRT.v : crt_roundtrip. -/
theorem crt_roundtrip (u v m n x : ℤ) (hm : 0 < m) (hn : 0 < n) (hcop : IsCoprime m n)
    (hbez : u * m + v * n = 1) :
    recon u v m n (x % m) (x % n) % (m * n) = x % (m * n) := by
  apply mod_eq_sub _ _ _ (by positivity)
  apply mul_divide_of_coprime _ _ _ hcop
  · apply sub_of_mod_eq _ _ _ hm.ne'
    rw [crt_proj_m u v m n _ _ hbez hm.ne', Int.emod_emod]
  · apply sub_of_mod_eq _ _ _ hn.ne'
    rw [crt_proj_n u v m n _ _ hbez hn.ne', Int.emod_emod]

/-- ORACLE: spectral-theory/ProfiniteCRT.v : crt_iso.
  The reduction pair has an explicit two-sided inverse on residues. -/
theorem crt_iso (m n : ℤ) (hm : 0 < m) (hn : 0 < n) (hcop : IsCoprime m n) :
    ∃ rec : ℤ → ℤ → ℤ,
      (∀ a b, rec a b % m = a % m) ∧ (∀ a b, rec a b % n = b % n) ∧
      (∀ x, rec (x % m) (x % n) % (m * n) = x % (m * n)) := by
  obtain ⟨u, v, hbez⟩ := hcop
  exact ⟨recon u v m n, fun a b => crt_proj_m u v m n a b hbez hm.ne',
    fun a b => crt_proj_n u v m n a b hbez hn.ne',
    fun x => crt_roundtrip u v m n x hm hn ⟨u, v, hbez⟩ hbez⟩

/-- ORACLE: spectral-theory/ProfiniteCRT.v : red_add. (Coq alias of `Zplus_mod`.) -/
theorem red_add (x y k : ℤ) : (x + y) % k = (x % k + y % k) % k := Int.add_emod x y k

/-- ORACLE: spectral-theory/ProfiniteCRT.v : red_mul. (Coq alias of `Zmult_mod`.) -/
theorem red_mul (x y k : ℤ) : (x * y) % k = (x % k * (y % k)) % k := Int.mul_emod x y k

/-- ORACLE: spectral-theory/ProfiniteCRT.v : proj_compat. -/
theorem proj_compat (d n x : ℤ) (_hd : 0 < d) (_hn : 0 < n) (h : d ∣ n) :
    x % n % d = x % d :=
  Int.emod_emod_of_dvd x h

/-- ORACLE: spectral-theory/ProfiniteCRT.v : tower_proj. -/
theorem tower_proj (p : ℤ) (k : ℕ) (x : ℤ) (hp : 0 < p) :
    x % p ^ (k + 1) % p ^ k = x % p ^ k :=
  proj_compat _ _ x (pow_pos hp k) (pow_pos hp _) (pow_dvd_pow p (Nat.le_succ k))

/-- ORACLE: spectral-theory/ProfiniteCRT.v : system_directed. -/
theorem system_directed (m n : ℤ) : m ∣ m * n ∧ n ∣ m * n :=
  ⟨dvd_mul_right m n, dvd_mul_left n m⟩

/-- ORACLE: spectral-theory/ProfiniteCRT.v : profinite_crt. Conjunction of the above. -/
theorem profinite_crt :
    (∀ m n : ℤ, 0 < m → 0 < n → IsCoprime m n →
      ∃ rec : ℤ → ℤ → ℤ,
        (∀ a b, rec a b % m = a % m) ∧ (∀ a b, rec a b % n = b % n) ∧
        (∀ x, rec (x % m) (x % n) % (m * n) = x % (m * n))) ∧
    (∀ x y k : ℤ, (x + y) % k = (x % k + y % k) % k) ∧
    (∀ x y k : ℤ, (x * y) % k = (x % k * (y % k)) % k) ∧
    (∀ d n x : ℤ, 0 < d → 0 < n → d ∣ n → x % n % d = x % d) ∧
    (∀ m n : ℤ, m ∣ m * n ∧ n ∣ m * n) :=
  ⟨crt_iso, red_add, red_mul, proj_compat, system_directed⟩

/-! ### Mathlib identifications -/

/-- Coq's `Z.modulo` (floor-mod) and Lean's `%` agree for a nonnegative modulus. -/
theorem fmod_eq_emod (a b : ℤ) (hb : 0 ≤ b) : a.fmod b = a % b :=
  Int.fmod_eq_emod_of_nonneg a hb

/-- The reduction pair of `crt_iso` is mathlib's CRT ring equivalence
  `ZMod.chineseRemainder : ZMod (m n) ≃+* ZMod m × ZMod n`: on the class of an integer `x`
  it returns the classes of `x mod m` and `x mod n`. -/
theorem crt_iso_eq_chineseRemainder {m n : ℕ} (h : m.Coprime n) (x : ℤ) :
    ZMod.chineseRemainder h (x : ZMod (m * n)) =
      (((x % m : ℤ) : ZMod m), ((x % n : ℤ) : ZMod n)) := by
  rw [map_intCast]
  ext <;> simp [ZMod.intCast_mod]

/-- The bundled CRT isomorphism (an edge to mathlib). -/
noncomputable def crtRingEquiv {m n : ℕ} (h : m.Coprime n) : ZMod (m * n) ≃+* ZMod m × ZMod n :=
  ZMod.chineseRemainder h

/-- `proj_compat` as ring homomorphisms: the bonding maps `ZMod.castHom` compose. -/
theorem proj_compat_castHom {d m n : ℕ} (hdm : d ∣ m) (hmn : m ∣ n) :
    (ZMod.castHom hdm (ZMod d)).comp (ZMod.castHom hmn (ZMod m)) =
      ZMod.castHom (hdm.trans hmn) (ZMod d) :=
  ZMod.castHom_comp hdm hmn

/-- `tower_proj` lifted to the limit: the prime-power tower is the tower of `ℤ_[p]`. -/
theorem tower_proj_padic (p : ℕ) [Fact p.Prime] (k : ℕ) :
    (ZMod.castHom (pow_dvd_pow p (Nat.le_succ k)) (ZMod (p ^ k))).comp
        (PadicInt.toZModPow (k + 1)) = PadicInt.toZModPow (p := p) k :=
  PadicInt.zmod_cast_comp_toZModPow k (k + 1) (Nat.le_succ k)

/-- Non-vacuity: `crt_iso` at `m = 3`, `n = 5` (`2·3 − 1·5 = 1`). -/
theorem crt_iso_nonvacuous : recon 2 (-1) 3 5 1 4 % 15 = 4 := by decide

end TDLean.Spectral.ProfiniteCRT

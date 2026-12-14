/-
  TDLean.Physics.Resonance -- `physics/OrbitalResonanceStructure.v`: the joint phase of two
  periodic orbits, its exact period, and when it fills the phase torus.

  ORACLE: physics/OrbitalResonanceStructure.v

  WHAT THE ROCQ FILE DOES. `Parameter T_1 T_2 : nat` with `Axiom T_1_pos, T_2_pos`; the joint
  phase is `t ↦ (t mod T_1, t mod T_2)`. It proves that `p·T_1` is *a* period under a
  `p : q` resonance, admits the existence of CRT "separatrix" times, and defines the
  "Gödel point" as the literal `1`. The Kirkwood-gap claim ("0.3% error") lives in a Python
  script and has no Rocq content. Banner: "0 axioms beyond Stdlib + Lia" (there are two
  `Parameter`s, two `Axiom`s and one `Admitted`).

  FINDINGS.
  * `separatrix_times_exist` (`:127`, Admitted) is **false** at `p = q = 1` (`t mod 1 = 1` is
    impossible), which its hypotheses `p ≥ 1`, `q ≥ 1` allow (`separatrix_times_exist_false`).
    True for `p, q ≥ 2` coprime (`separatrix_times`, CRT).
  * The header's "the joint phase fills all `pq` cells of `ℤ/p × ℤ/q`" is muddled: the joint
    phase lives in `ℤ/T_1 × ℤ/T_2`, and it fills it **iff `gcd(T_1, T_2) = 1`**
    (`jointPhase_surjective_iff`); a coprime resonance does not suffice (`T_1 = T_2 = 2`,
    `p = q = 1`: `fills_false`).
  * `joint_period_under_resonance` is confirmed without the positivity axioms, and
    strengthened: the periods of the joint phase are exactly the multiples of
    `lcm(T_1, T_2)` (`period_iff_lcm_dvd`), and under a coprime `p : q` resonance
    `lcm(T_1, T_2) = p·T_1`, so `p·T_1` is the *least* period (`lcm_eq_of_resonance`),
    which the Rocq comment asserts and never proves.
  * The axiom set `T_1_pos, T_2_pos` is consistent (`T_1 = T_2 = 1`); here it is a hypothesis
    where used.
-/
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace TDLean.Physics.Resonance

/-- `OrbitalResonanceStructure.v:65 joint_phase`, with the periods as arguments. -/
def jointPhase (T₁ T₂ t : ℕ) : ℕ × ℕ := (t % T₁, t % T₂)

/-- **`p·T₁` is a period of the joint phase under a `p : q` resonance** (confirmed). No
  positivity or coprimality is needed.
  ORACLE: physics/OrbitalResonanceStructure.v : joint_period_under_resonance -/
theorem joint_period_under_resonance {T₁ T₂ p q : ℕ} (h : p * T₁ = q * T₂) (t : ℕ) :
    jointPhase T₁ T₂ (t + p * T₁) = jointPhase T₁ T₂ t := by
  simp only [jointPhase, Prod.mk.injEq]
  refine ⟨Nat.add_mul_mod_self_right t p T₁, ?_⟩
  rw [h]
  exact Nat.add_mul_mod_self_right t q T₂

/-- **The periods of the joint phase are exactly the multiples of `lcm(T₁, T₂)`.**
  ORACLE: physics/OrbitalResonanceStructure.v : joint_period_under_resonance -/
theorem period_iff_lcm_dvd (T₁ T₂ s : ℕ) :
    (∀ t, jointPhase T₁ T₂ (t + s) = jointPhase T₁ T₂ t) ↔ Nat.lcm T₁ T₂ ∣ s := by
  constructor
  · intro h
    have h0 := h 0
    simp only [jointPhase, Prod.mk.injEq, zero_add, Nat.zero_mod] at h0
    exact Nat.lcm_dvd (Nat.dvd_of_mod_eq_zero h0.1) (Nat.dvd_of_mod_eq_zero h0.2)
  · intro h t
    obtain ⟨a, ha⟩ := (Nat.dvd_lcm_left T₁ T₂).trans h
    obtain ⟨b, hb⟩ := (Nat.dvd_lcm_right T₁ T₂).trans h
    simp only [jointPhase, Prod.mk.injEq]
    constructor
    · rw [ha, mul_comm]; exact Nat.add_mul_mod_self_right t a T₁
    · rw [hb, mul_comm]; exact Nat.add_mul_mod_self_right t b T₂

/-- **Under a coprime `p : q` resonance the joint period is exactly `p·T₁`**:
  `lcm(T₁, T₂) = p·T₁`. Rocq's comment calls `p·T₁` "the smallest time after which the
  joint phase returns" but proves only that it is a period.
  ORACLE: physics/OrbitalResonanceStructure.v : joint_period_under_resonance, crt_resonance -/
theorem lcm_eq_of_resonance {T₁ T₂ p q : ℕ} (hT₂ : 0 < T₂) (h : p * T₁ = q * T₂)
    (hpq : Nat.Coprime p q) : Nat.lcm T₁ T₂ = p * T₁ := by
  apply Nat.dvd_antisymm
  · exact Nat.lcm_dvd (Dvd.intro_left p rfl) (h ▸ Dvd.intro_left q rfl)
  · obtain ⟨a, ha⟩ := Nat.dvd_lcm_left T₁ T₂
    obtain ⟨b, hb⟩ := Nat.dvd_lcm_right T₁ T₂
    -- `q a = p b`, from `p·lcm = p T₁ a = q T₂ a` and `p·lcm = p T₂ b`.
    have hqa : q * a = p * b := by
      have h1 : T₂ * (q * a) = T₂ * (p * b) := by
        calc T₂ * (q * a) = (q * T₂) * a := by ring
          _ = (p * T₁) * a := by rw [h]
          _ = p * (T₁ * a) := by ring
          _ = p * (T₂ * b) := by rw [← ha, ← hb]
          _ = T₂ * (p * b) := by ring
      exact Nat.eq_of_mul_eq_mul_left hT₂ h1
    have hpa : p ∣ a := hpq.dvd_of_dvd_mul_left (by rw [hqa]; exact Dvd.intro b rfl)
    obtain ⟨c, rfl⟩ := hpa
    exact ⟨c, by rw [ha]; ring⟩

/-- **Least period**: under a coprime `p : q` resonance, `s` is a period of the joint phase
  iff `p·T₁ ∣ s`.
  ORACLE: physics/OrbitalResonanceStructure.v : joint_period_under_resonance,
  ORBITAL_RESONANCE_STRUCTURE -/
theorem joint_period_exact {T₁ T₂ p q : ℕ} (hT₂ : 0 < T₂) (h : p * T₁ = q * T₂)
    (hpq : Nat.Coprime p q) (s : ℕ) :
    (∀ t, jointPhase T₁ T₂ (t + s) = jointPhase T₁ T₂ t) ↔ p * T₁ ∣ s := by
  rw [period_iff_lcm_dvd, lcm_eq_of_resonance hT₂ h hpq]

/-- **The joint phase fills `ℤ/T₁ × ℤ/T₂` iff `gcd(T₁, T₂) = 1`** (CRT and its converse).
  ORACLE: physics/OrbitalResonanceStructure.v : crt_resonance -/
theorem jointPhase_surjective_iff {T₁ T₂ : ℕ} (h₁ : 0 < T₁) (h₂ : 0 < T₂) :
    (∀ a < T₁, ∀ b < T₂, ∃ t, jointPhase T₁ T₂ t = (a, b)) ↔ Nat.Coprime T₁ T₂ := by
  constructor
  · intro h
    rcases Nat.lt_or_ge 1 T₂ with h1 | h1
    · obtain ⟨t, ht⟩ := h 0 h₁ 1 h1
      simp only [jointPhase, Prod.mk.injEq] at ht
      have hd1 : Nat.gcd T₁ T₂ ∣ t :=
        (Nat.gcd_dvd_left T₁ T₂).trans (Nat.dvd_of_mod_eq_zero ht.1)
      have hd2 : Nat.gcd T₁ T₂ ∣ T₂ * (t / T₂) :=
        (Nat.gcd_dvd_right T₁ T₂).trans (Dvd.intro _ rfl)
      have hsplit : T₂ * (t / T₂) + 1 = t := by
        have := Nat.div_add_mod t T₂; rw [ht.2] at this; exact this
      have : Nat.gcd T₁ T₂ ∣ 1 := (Nat.dvd_add_right hd2).mp (by rw [hsplit]; exact hd1)
      exact Nat.eq_one_of_dvd_one this
    · have : T₂ = 1 := by omega
      subst this; exact Nat.coprime_one_right T₁
  · intro hco a ha b hb
    refine ⟨Nat.chineseRemainder hco a b, ?_⟩
    have h1 : (Nat.chineseRemainder hco a b : ℕ) % T₁ = a % T₁ := (Nat.chineseRemainder hco a b).2.1
    have h2 : (Nat.chineseRemainder hco a b : ℕ) % T₂ = b % T₂ := (Nat.chineseRemainder hco a b).2.2
    simp only [jointPhase, Prod.mk.injEq]
    rw [h1, h2, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
    exact ⟨rfl, rfl⟩

/-- **A coprime resonance does not make the joint phase fill the torus.** `T₁ = T₂ = 2`,
  `p = q = 1` is a coprime `1 : 1` resonance, and the cell `(0, 1)` is never visited.
  ORACLE: physics/OrbitalResonanceStructure.v : crt_resonance -/
theorem fills_false :
    (1 * 2 = 1 * 2 ∧ Nat.gcd 1 1 = 1) ∧ ¬ ∃ t, jointPhase 2 2 t = (0, 1) := by
  refine ⟨⟨rfl, rfl⟩, ?_⟩
  rintro ⟨t, ht⟩
  have h1 : t % 2 = 0 := congrArg Prod.fst ht
  have h2 : t % 2 = 1 := congrArg Prod.snd ht
  omega

/-- **`separatrix_times_exist` (Admitted) is false**: its hypotheses allow `p = q = 1`, and
  `t mod 1 = 1` has no solution.
  ORACLE: physics/OrbitalResonanceStructure.v : separatrix_times_exist -/
theorem separatrix_times_exist_false :
    ¬ ∀ p q : ℕ, 1 ≤ p → 1 ≤ q → Nat.gcd p q = 1 →
      ∃ tp tq : ℕ, tp < p * q ∧ tq < p * q ∧
        tp % p = 0 ∧ tp % q = 1 ∧ tq % p = 1 ∧ tq % q = 0 := by
  intro h
  obtain ⟨tp, tq, -, -, -, h4, -⟩ := h 1 1 le_rfl le_rfl rfl
  omega

/-- **The separatrix times exist for `p, q ≥ 2` coprime** (the true version; CRT, with the
  bound `< pq`).
  ORACLE: physics/OrbitalResonanceStructure.v : separatrix_times_exist -/
theorem separatrix_times {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hco : Nat.Coprime p q) :
    ∃ tp tq : ℕ, tp < p * q ∧ tq < p * q ∧
      tp % p = 0 ∧ tp % q = 1 ∧ tq % p = 1 ∧ tq % q = 0 := by
  have hp0 : p ≠ 0 := by omega
  have hq0 : q ≠ 0 := by omega
  refine ⟨Nat.chineseRemainder hco 0 1, Nat.chineseRemainder hco 1 0,
    Nat.chineseRemainder_lt_mul hco 0 1 hp0 hq0, Nat.chineseRemainder_lt_mul hco 1 0 hp0 hq0,
    ?_, ?_, ?_, ?_⟩
  · have := (Nat.chineseRemainder hco 0 1).2.1
    rw [Nat.ModEq] at this; simpa using this
  · have := (Nat.chineseRemainder hco 0 1).2.2
    rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < q)] at this; exact this
  · have := (Nat.chineseRemainder hco 1 0).2.1
    rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : 1 < p)] at this; exact this
  · have := (Nat.chineseRemainder hco 1 0).2.2
    rw [Nat.ModEq] at this; simpa using this

/-- **The "Gödel point" is the literal `1`**: it is `1 mod p` and `1 mod q`, and `< pq` --
  facts about the number `1` (confirmed-but-trivial). Nothing connects it to a dynamical
  fixed point or to the Kirkwood gaps.
  ORACLE: physics/OrbitalResonanceStructure.v : godel_point_unique_unit, godel_point_in_range,
  ORBITAL_RESONANCE_STRUCTURE -/
theorem godel_point_facts {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    1 % p = 1 ∧ 1 % q = 1 ∧ 1 < p * q :=
  ⟨Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
    Nat.lt_of_lt_of_le (by decide : 1 < 2 * 2) (Nat.mul_le_mul hp hq)⟩

end TDLean.Physics.Resonance

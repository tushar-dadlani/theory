/-
  TDLean.Spectral.CEisensteinPrimary

  ORACLE: spectral-theory/CEisensteinPrimary.v

  What the Rocq file proves. In `ℤ[ω]` (`CEisenstein.Eis`, `a + bω`), with
  `primary z := a ≡ 2 ∧ b ≡ 0 (mod 3)`:
  * residues mod 3 (`mod3_cases`, `mod3_of`, `mod3_split`); `enorm_mod3_form`: `N(a + bω)` mod
    3 depends only on `a, b` mod 3; `three_ndvd_norm_cases`: if `3 ∤ N(z)` then `(a, b) mod 3`
    is one of six classes;
  * `emul_u_1` … `emul_u_mom2`: multiplication by each of the six units in coordinates;
  * `primary_exists`: `3 ∤ N(z)` ⟹ some unit `u` makes `z u` primary;
  * `primary_unit_one`: `w`, `w u` primary with `u` a unit ⟹ `u = 1`; `eunit_econj`,
    `eunit_econj_inv`: `ū` is a unit and `u ū = 1`;
  * `primary_unique`, `primary_unit_unique`: the primary associate is unique, and (`z ≠ 0`) so
    is the unit; `primary_prime`: for `N(π) = p` prime `≠ 3`, `π` has a primary associate of
    norm `p`.

  Transcription. Rocq's `Z.modulo` by `3` is Lean's `%` on `ℤ` (both floor, in `[0, 3)`);
  `(3 | n)` is `3 ∣ n`; `prime p` (`p : ℤ`) is `PrimeFactorizationN.ZPrime p`.

  mathlib identifications (`toQA : Eis ≃+* QuadraticAlgebra ℤ (-1) (-1)`).
  * `primary z ↔ primaryQA (toQA z)` with `primaryQA x := x.re % 3 = 2 ∧ x.im % 3 = 0`.
  * `primary_exists` + `primary_unit_unique` are the statement that the unit group acts simply
    transitively on the six classes: `existsUnique_unit_primary`:
    `¬ 3 ∣ norm x → ∃! u : (ℤ[ω])ˣ, primaryQA (x * u)`, and `existsUnique_associated_primary`:
    `∃! y, Associated x y ∧ primaryQA y`.
  * `eunit_econj_inv` is `u * star u = norm u = 1`; units have norm one.

  Findings. All true as stated, not vacuous. In `primary_unit_unique` the hypothesis
  `z ≠ 0` is implied by the others (`primary 0` fails: `0 % 3 ≠ 2`), see
  `primary_unit_unique'`. Axioms: Rocq closed; Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CEisensteinUnique
import TDLean.Spectral.CEisensteinSplit
import TDLean.Spectral.PrimeFactorizationN

namespace TDLean.Spectral.CEisensteinPrimary

open TDLean.Spectral.CEisenstein TDLean.Spectral.CEisensteinDiv TDLean.Spectral.CEisensteinGcd
  TDLean.Spectral.CEisensteinUFD TDLean.Spectral.CEisensteinUnique
open TDLean.Spectral.CEisensteinUnits (eunit eunit_iff_isUnit eunit_norm norm_eunit econj
  enorm_econj emul_econj eunits_six)

/-! ## A. residues mod 3 -/

/-- ORACLE: spectral-theory/CEisensteinPrimary.v : mod3_cases. -/
theorem mod3_cases (a : ℤ) : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega

/-- ORACLE: spectral-theory/CEisensteinPrimary.v : mod3_of. -/
theorem mod3_of (k r : ℤ) (hr : 0 ≤ r ∧ r < 3) : (3 * k + r) % 3 = r := by omega

/-- ORACLE: spectral-theory/CEisensteinPrimary.v : mod3_split. -/
theorem mod3_split (a : ℤ) : ∃ k, a = 3 * k + a % 3 := ⟨a / 3, by omega⟩

/-! ## B. the norm mod 3 sees only the residues -/

/-- ORACLE: spectral-theory/CEisensteinPrimary.v : enorm_mod3_form. -/
theorem enorm_mod3_form (a b : ℤ) : ∃ k : ℤ,
    a * a - a * b + b * b
      = 3 * k + ((a % 3) * (a % 3) - (a % 3) * (b % 3) + (b % 3) * (b % 3)) := by
  obtain ⟨qa, ha⟩ := mod3_split a
  obtain ⟨qb, hb⟩ := mod3_split b
  set ra := a % 3
  set rb := b % 3
  refine ⟨3*qa*qa + 2*qa*ra + 3*qb*qb + 2*qb*rb - 3*qa*qb - qa*rb - ra*qb, ?_⟩
  rw [ha, hb]; ring

/-- ORACLE: spectral-theory/CEisensteinPrimary.v : three_ndvd_norm_cases. -/
theorem three_ndvd_norm_cases (z : Eis) (h : ¬ (3 : ℤ) ∣ enorm z) :
    (z.ea % 3 = 0 ∧ z.eb % 3 = 1) ∨ (z.ea % 3 = 0 ∧ z.eb % 3 = 2) ∨
      (z.ea % 3 = 1 ∧ z.eb % 3 = 0) ∨ (z.ea % 3 = 1 ∧ z.eb % 3 = 1) ∨
      (z.ea % 3 = 2 ∧ z.eb % 3 = 0) ∨ (z.ea % 3 = 2 ∧ z.eb % 3 = 2) := by
  obtain ⟨a, b⟩ := z
  simp only [CEisenstein.enorm] at h ⊢
  obtain ⟨k, hk⟩ := enorm_mod3_form a b
  rcases mod3_cases a with ha | ha | ha <;> rcases mod3_cases b with hb | hb | hb <;>
    rw [ha, hb] at hk <;> rw [hk] at h <;> omega

/-! ## C. primary -/

/-- ORACLE: spectral-theory/CEisensteinPrimary.v : primary. -/
def primary (z : Eis) : Prop := z.ea % 3 = 2 ∧ z.eb % 3 = 0

/-- ORACLE: spectral-theory/CEisensteinPrimary.v : emul_u_1. -/
theorem emul_u_1 (a b : ℤ) : emul ⟨a, b⟩ eone = ⟨a, b⟩ := by ext <;> simp [emul, eone]

/-- ORACLE: spectral-theory/CEisensteinPrimary.v : emul_u_m1. -/
theorem emul_u_m1 (a b : ℤ) : emul ⟨a, b⟩ ⟨-1, 0⟩ = ⟨-a, -b⟩ := by ext <;> simp [emul]

/-- ORACLE: spectral-theory/CEisensteinPrimary.v : emul_u_om. -/
theorem emul_u_om (a b : ℤ) : emul ⟨a, b⟩ ⟨0, 1⟩ = ⟨-b, a - b⟩ := by
  ext <;> simp only [emul] <;> ring

/-- ORACLE: spectral-theory/CEisensteinPrimary.v : emul_u_mom. -/
theorem emul_u_mom (a b : ℤ) : emul ⟨a, b⟩ ⟨0, -1⟩ = ⟨b, b - a⟩ := by
  ext <;> simp only [emul] <;> ring

/-- ORACLE: spectral-theory/CEisensteinPrimary.v : emul_u_om2. -/
theorem emul_u_om2 (a b : ℤ) : emul ⟨a, b⟩ ⟨-1, -1⟩ = ⟨b - a, -a⟩ := by
  ext <;> simp only [emul] <;> ring

/-- ORACLE: spectral-theory/CEisensteinPrimary.v : emul_u_mom2. -/
theorem emul_u_mom2 (a b : ℤ) : emul ⟨a, b⟩ ⟨1, 1⟩ = ⟨a - b, a⟩ := by
  ext <;> simp only [emul] <;> ring

/-! ## D. existence -/

/-- ORACLE: spectral-theory/CEisensteinPrimary.v : primary_exists. -/
theorem primary_exists (z : Eis) (h : ¬ (3 : ℤ) ∣ enorm z) :
    ∃ u, eunit u ∧ primary (emul z u) := by
  have hc := three_ndvd_norm_cases z h
  obtain ⟨a, b⟩ := z
  simp only at hc
  rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨⟨1, 1⟩, norm_eunit _ (by decide), by rw [emul_u_mom2]; constructor <;> simp <;> omega⟩
  · exact ⟨⟨-1, -1⟩, norm_eunit _ (by decide), by rw [emul_u_om2]; constructor <;> simp <;> omega⟩
  · exact ⟨⟨-1, 0⟩, norm_eunit _ (by decide), by rw [emul_u_m1]; constructor <;> simp <;> omega⟩
  · exact ⟨⟨0, 1⟩, norm_eunit _ (by decide), by rw [emul_u_om]; constructor <;> simp <;> omega⟩
  · exact ⟨eone, eunit_one, by rw [emul_u_1]; exact ⟨h1, h2⟩⟩
  · exact ⟨⟨0, -1⟩, norm_eunit _ (by decide), by rw [emul_u_mom]; constructor <;> simp <;> omega⟩

/-! ## E. uniqueness -/

/-- ORACLE: spectral-theory/CEisensteinPrimary.v : primary_unit_one. -/
theorem primary_unit_one (w u : Eis) (hu : eunit u) (hw : primary w)
    (hwu : primary (emul w u)) : u = eone := by
  obtain ⟨a, b⟩ := w
  obtain ⟨ha, hb⟩ := hw
  simp only at ha hb
  rcases eunits_six u hu with rfl | rfl | rfl | rfl | rfl | rfl
  · rfl
  · rw [emul_u_m1] at hwu; obtain ⟨h, -⟩ := hwu; simp at h; omega
  · rw [emul_u_om] at hwu; obtain ⟨h, -⟩ := hwu; simp at h; omega
  · rw [emul_u_mom] at hwu; obtain ⟨h, -⟩ := hwu; simp at h; omega
  · rw [emul_u_mom2] at hwu; obtain ⟨-, h⟩ := hwu; simp at h; omega
  · rw [emul_u_om2] at hwu; obtain ⟨-, h⟩ := hwu; simp at h; omega

/-- ORACLE: spectral-theory/CEisensteinPrimary.v : eunit_econj. -/
theorem eunit_econj (u : Eis) (hu : eunit u) : eunit (econj u) :=
  norm_eunit _ (by rw [enorm_econj]; exact eunit_norm u hu)

/-- ORACLE: spectral-theory/CEisensteinPrimary.v : eunit_econj_inv. -/
theorem eunit_econj_inv (u : Eis) (hu : eunit u) : emul u (econj u) = eone := by
  rw [emul_econj, eunit_norm u hu]; rfl

/-- ORACLE: spectral-theory/CEisensteinPrimary.v : primary_unique. -/
theorem primary_unique (z u v : Eis) (hu : eunit u) (hv : eunit v)
    (hzu : primary (emul z u)) (hzv : primary (emul z v)) : emul z u = emul z v := by
  set t := emul (econj u) v
  have ht : eunit t := eunit_mul _ _ (eunit_econj u hu) hv
  have hstep : emul (emul z u) t = emul z v := by
    apply toQA.injective
    have h1 := congrArg toQA (eunit_econj_inv u hu)
    simp only [t, toQA_emul, toQA_eone] at h1 ⊢
    calc toQA z * toQA u * (toQA (econj u) * toQA v)
        = toQA z * (toQA u * toQA (econj u)) * toQA v := by ring
      _ = toQA z * toQA v := by rw [h1, mul_one]
  have hone : t = eone := primary_unit_one _ t ht hzu (by rw [hstep]; exact hzv)
  apply toQA.injective
  rw [← hstep, hone, toQA_emul, toQA_emul, toQA_emul]; exact (mul_one _).symm

/-- ORACLE: spectral-theory/CEisensteinPrimary.v : primary_unit_unique. -/
theorem primary_unit_unique (z u v : Eis) (hu : eunit u) (hv : eunit v) (hz : z ≠ ezero)
    (hzu : primary (emul z u)) (hzv : primary (emul z v)) : u = v :=
  emul_cancel z _ _ hz (primary_unique z u v hu hv hzu hzv)

/-- `primary_unit_unique` without `z ≠ 0` (implied: `0` has no primary associate). -/
theorem primary_unit_unique' (z u v : Eis) (hu : eunit u) (hv : eunit v)
    (hzu : primary (emul z u)) (hzv : primary (emul z v)) : u = v := by
  refine primary_unit_unique z u v hu hv (fun h0 => ?_) hzu hzv
  subst h0
  have : emul ezero u = ezero := by rw [emul_comm]; exact emul_0 u
  rw [this] at hzu; exact absurd hzu.1 (by decide)

/-! ## F. packaged for a prime norm -/

/-- ORACLE: spectral-theory/CEisensteinPrimary.v : primary_prime.
Rocq's `prime p` is `ZPrime p`. -/
theorem primary_prime (π : Eis) (p : ℤ) (hp : PrimeFactorizationN.ZPrime p) (h3 : p ≠ 3)
    (hn : enorm π = p) : ∃ u, eunit u ∧ primary (emul π u) ∧ enorm (emul π u) = p := by
  have hnd : ¬ (3 : ℤ) ∣ enorm π := by
    rw [hn]; intro hd
    have ha := Int.prime_three.associated_of_dvd hp.1 hd
    have := hp.2
    rcases Int.associated_iff.1 ha with h | h <;> omega
  obtain ⟨u, hu, hpr⟩ := primary_exists π hnd
  exact ⟨u, hu, hpr, by rw [CEisenstein.enorm_mul, eunit_norm u hu, hn, mul_one]⟩

/-! ## mathlib form: the units act simply transitively on the primary classes -/

/-- `primary` on mathlib's `ℤ[ω]`. -/
def primaryQA (x : EisQA) : Prop := x.re % 3 = 2 ∧ x.im % 3 = 0

theorem primary_iff (z : Eis) : primary z ↔ primaryQA (toQA z) := Iff.rfl

/-- Every `x` with `3 ∤ N(x)` has exactly one unit `u` with `x u` primary. -/
theorem existsUnique_unit_primary (x : EisQA) (h : ¬ (3 : ℤ) ∣ QuadraticAlgebra.norm x) :
    ∃! u : EisQAˣ, primaryQA (x * u) := by
  set z := toQA.symm x
  have hz : toQA z = x := toQA.apply_symm_apply x
  have hnd : ¬ (3 : ℤ) ∣ enorm z := by rwa [enorm_eq_norm, hz]
  obtain ⟨u, hu, hpr⟩ := primary_exists z hnd
  have hU : IsUnit (toQA u) := (eunit_iff_isUnit u).1 hu
  refine ⟨hU.unit, ?_, fun v hv => ?_⟩
  · change primaryQA (x * (hU.unit : EisQA))
    rw [IsUnit.unit_spec, ← hz, ← toQA_emul]; exact hpr
  · have hv' : eunit (toQA.symm v) := (eunit_iff_isUnit _).2 (by simp)
    have hzv : primary (emul z (toQA.symm v)) := by
      rw [primary_iff, toQA_emul, hz, RingEquiv.apply_symm_apply]; exact hv
    have := primary_unit_unique' z _ _ hv' hu hzv hpr
    apply Units.ext
    rw [IsUnit.unit_spec, ← this, RingEquiv.apply_symm_apply]

/-- … equivalently, exactly one associate of `x` is primary. -/
theorem existsUnique_associated_primary (x : EisQA)
    (h : ¬ (3 : ℤ) ∣ QuadraticAlgebra.norm x) : ∃! y, Associated x y ∧ primaryQA y := by
  obtain ⟨u, hu, huniq⟩ := existsUnique_unit_primary x h
  refine ⟨x * u, ⟨⟨u, rfl⟩, hu⟩, fun y ⟨⟨v, hv⟩, hy⟩ => ?_⟩
  subst hv
  rw [huniq v hy]

end TDLean.Spectral.CEisensteinPrimary

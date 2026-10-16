/-
  TDLean.NumberTheory.KroneckerBridge

  ORACLE: number-theory/kronecker_bridge.v

  What the Rocq file proves. `kron_nat n = (n mod 2, n mod 3)` and
  `kron72 n = (n mod 8, n mod 9)`. It proves, by finite computation and `lia`:
  * `kron_nat` maps `{0,…,5}` bijectively onto `{0,1} × {0,1,2}` (`crt_surjective`,
    `crt_injective_fin6`, `crt_table`), and is compatible with `+` and `*` reduced
    componentwise mod `(2, 3)` (`kron_nat_hom`, `kron_nat_mul_hom`);
  * the fibres `kron_nat n = (1,1)` and `(1,2)` are the classes `n ≡ 1` and `n ≡ 5 (mod 6)`;
  * elementary div/mod identities: `n mod 3 = (n mod 6) mod 3`, `(n/2) mod 3 = (n mod 6)/2`,
    `n mod 6 = 2·((n/2) mod 3) + n mod 2`;
  * the mod-72 analogues `n mod 8 = n mod 9 = 1 ↔ n mod 72 = 1` and
    `n mod 72 = 8·((n/8) mod 9) + n mod 8`.

  mathlib identification. All of this is the Chinese remainder theorem for `6 = 2·3` and
  `72 = 8·9`, i.e. `ZMod.chineseRemainder`:
  * `crt : ZMod 6 ≃+* ZMod 2 × ZMod 3` and `crt72 : ZMod 72 ≃+* ZMod 8 × ZMod 9`;
  * `kron_nat_eq_crt : kron_nat n = valPair (crt n)` and `kron72_eq_crt`;
  * `kron_add_valPair : kron_add (valPair x) (valPair y) 2 3 = valPair (x + y)`, so the
    Rocq `kron_add` is addition in the ring `ZMod 2 × ZMod 3` read through `ZMod.val`;
  * `on_diagonal_iff_zmod : on_diagonal n ↔ (n : ZMod 6) = 1`.

  Findings.
  * The name "Kronecker" is not the Kronecker product (`Matrix.kronecker`): no matrices or
    tensor products appear. `kron_nat` is the CRT decomposition, nothing more.
  * `complete_bridge` comments "kron72 is the CRT map for Z/72Z", but the Rocq file never
    proves `kron72` surjective or injective; it only proves the fibre over `(1,1)` and a
    div/mod identity. Here `kron72_eq_crt` + `crt72` supply the bijectivity honestly
    (`kron72_bijective_fin72`).
  * The section "KRON_NAT IS A RING HOMOMORPHISM" is proved correctly (componentwise
    compatibility with `+`, `*`); the bundled form is `natCast_kron : ℕ →+* ZMod 2 × ZMod 3`.
  No `Admitted` in the Rocq file.
-/
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Data.Nat.Find
import TDLean.NumberTheory.ZModChoiceFree

namespace TDLean.NumberTheory.KroneckerBridge

/-! ## Section 1: the map -/

/-- ORACLE: kronecker_bridge.v : kron_nat. -/
def kron_nat (n : ℕ) : ℕ × ℕ := (n % 2, n % 3)

/-- ORACLE: kronecker_bridge.v : gen_proj. -/
def gen_proj (n : ℕ) : ℕ := (kron_nat n).1

/-- ORACLE: kronecker_bridge.v : att_proj. -/
def att_proj (n : ℕ) : ℕ := (kron_nat n).2

/-- ORACLE: kronecker_bridge.v : on_diagonal. -/
def on_diagonal (n : ℕ) : Prop := kron_nat n = (1, 1)

theorem kron_nat_eq_iff (n a b : ℕ) : kron_nat n = (a, b) ↔ n % 2 = a ∧ n % 3 = b :=
  ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩, fun ⟨h1, h2⟩ => by
    change (n % 2, n % 3) = (a, b); rw [h1, h2]⟩

/-! ## Section 2: bijectivity on `{0,…,5}` -/

/-- ORACLE: number-theory/kronecker_bridge.v : crt_table. The graph of `kron_nat` on
  `{0,…,5}`; by `kron_nat_eq_crt` this is the graph of `ZMod.chineseRemainder`. -/
theorem crt_table :
    [0, 1, 2, 3, 4, 5].map kron_nat = [(0, 0), (1, 1), (0, 2), (1, 0), (0, 1), (1, 2)] := by
  decide

/-- ORACLE: number-theory/kronecker_bridge.v : crt_surjective. Explicit witness
  `(3a + 4b) mod 6`. -/
theorem crt_surjective (a b : ℕ) (ha : a < 2) (hb : b < 3) :
    ∃ n, n < 6 ∧ kron_nat n = (a, b) :=
  ⟨(3 * a + 4 * b) % 6, by omega, by rw [kron_nat_eq_iff]; exact ⟨by omega, by omega⟩⟩

/-- ORACLE: number-theory/kronecker_bridge.v : crt_injective_fin6. -/
theorem crt_injective_fin6 (m n : ℕ) (hm : m < 6) (hn : n < 6)
    (h : kron_nat m = kron_nat n) : m = n := by
  simp only [kron_nat, Prod.ext_iff] at h
  omega

/-! ## Section 3: compatibility with `+` and `*` -/

/-- ORACLE: kronecker_bridge.v : kron_add. Componentwise addition reduced mod `(m2, m3)`. -/
def kron_add (p q : ℕ × ℕ) (m2 m3 : ℕ) : ℕ × ℕ :=
  ((p.1 + q.1) % m2, (p.2 + q.2) % m3)

/-- ORACLE: number-theory/kronecker_bridge.v : kron_nat_hom. -/
theorem kron_nat_hom (m n : ℕ) :
    kron_nat (m + n) = kron_add (kron_nat m) (kron_nat n) 2 3 := by
  simp only [kron_nat, kron_add]
  exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)

/-- ORACLE: number-theory/kronecker_bridge.v : kron_nat_mul_hom. -/
theorem kron_nat_mul_hom (m n : ℕ) :
    kron_nat (m * n) =
      (((kron_nat m).1 * (kron_nat n).1) % 2, ((kron_nat m).2 * (kron_nat n).2) % 3) := by
  simp only [kron_nat, Nat.mul_mod m n 2, Nat.mul_mod m n 3]

/-! ## Section 4: the fibres over `(1,1)` and `(1,2)` -/

/-- ORACLE: number-theory/kronecker_bridge.v : diagonal_is_fiber_1_1. -/
theorem diagonal_is_fiber_1_1 (n : ℕ) : on_diagonal n ↔ n % 6 = 1 := by
  rw [on_diagonal, kron_nat_eq_iff]
  exact ⟨fun ⟨h1, h2⟩ => by omega, fun h => ⟨by omega, by omega⟩⟩

/-- ORACLE: number-theory/kronecker_bridge.v : second_arm_is_fiber_1_2. -/
theorem second_arm_is_fiber_1_2 (n : ℕ) : kron_nat n = (1, 2) ↔ n % 6 = 5 := by
  rw [kron_nat_eq_iff]
  exact ⟨fun ⟨h1, h2⟩ => by omega, fun h => ⟨by omega, by omega⟩⟩

/-! ## Section 5: div/mod identities -/

/-- ORACLE: number-theory/kronecker_bridge.v : gen_proj_is_mod2. Definitional. -/
theorem gen_proj_is_mod2 (n : ℕ) : gen_proj n = n % 2 := rfl

/-- ORACLE: number-theory/kronecker_bridge.v : att_proj_is_mod3. Definitional. -/
theorem att_proj_is_mod3 (n : ℕ) : att_proj n = n % 3 := rfl

/-- ORACLE: number-theory/kronecker_bridge.v : att_proj_stable. `3 ∣ 6`. -/
theorem att_proj_stable (n : ℕ) : att_proj n = att_proj (n % 6) := by
  simp only [att_proj, kron_nat]; omega

/-- ORACLE: number-theory/kronecker_bridge.v : gen_through_att. -/
theorem gen_through_att (n : ℕ) : (n / 2) % 3 = (n % 6) / 2 := by omega

/-- ORACLE: number-theory/kronecker_bridge.v : diagonal_from_projections. This is the
  mixed-radix expansion of `n mod 6` in radices `(2, 3)`. -/
theorem diagonal_from_projections (n : ℕ) : n % 6 = 2 * ((n / 2) % 3) + n % 2 := by omega

/-! ## Section 6: the bridge theorem -/

/-- ORACLE: number-theory/kronecker_bridge.v : kronecker_bridge. Conjunction of the seven
  results above. -/
theorem kronecker_bridge :
    (∀ a b, a < 2 → b < 3 → ∃ n, n < 6 ∧ kron_nat n = (a, b)) ∧
    (∀ m n, kron_nat (m + n) = kron_add (kron_nat m) (kron_nat n) 2 3) ∧
    (∀ n, on_diagonal n ↔ n % 6 = 1) ∧
    (∀ n, kron_nat n = (1, 2) ↔ n % 6 = 5) ∧
    (∀ n, att_proj n = att_proj (n % 6)) ∧
    (∀ n, (n / 2) % 3 = (n % 6) / 2) ∧
    (∀ n, n % 6 = 2 * ((n / 2) % 3) + n % 2) :=
  ⟨crt_surjective, kron_nat_hom, diagonal_is_fiber_1_1, second_arm_is_fiber_1_2,
    att_proj_stable, gen_through_att, diagonal_from_projections⟩

/-! ## Section 7: mod 72 -/

/-- ORACLE: kronecker_bridge.v : kron72. -/
def kron72 (n : ℕ) : ℕ × ℕ := (n % 8, n % 9)

/-- ORACLE: kronecker_bridge.v : on_diagonal72. -/
def on_diagonal72 (n : ℕ) : Prop := kron72 n = (1, 1)

/-- ORACLE: number-theory/kronecker_bridge.v : kron72_hom. -/
theorem kron72_hom (m n : ℕ) : kron72 (m + n) = kron_add (kron72 m) (kron72 n) 8 9 := by
  simp only [kron72, kron_add, Prod.ext_iff]
  omega

/-- ORACLE: number-theory/kronecker_bridge.v : diagonal72_is_fiber. -/
theorem diagonal72_is_fiber (n : ℕ) : on_diagonal72 n ↔ n % 72 = 1 :=
  ⟨fun h => by
    have h1 : n % 8 = 1 := congrArg Prod.fst h
    have h2 : n % 9 = 1 := congrArg Prod.snd h
    omega,
   fun h => by
    change (n % 8, n % 9) = (1, 1)
    exact Prod.ext (by dsimp only; omega) (by dsimp only; omega)⟩

/-- ORACLE: number-theory/kronecker_bridge.v : diagonal72_from_projections. -/
theorem diagonal72_from_projections (n : ℕ) : n % 72 = 8 * ((n / 8) % 9) + n % 8 := by
  omega

/-! ## Section 8: the complete bridge -/

/-- ORACLE: number-theory/kronecker_bridge.v : complete_bridge. Conjunction. Note: its
  conjunct commented "kron72 is the CRT map for Z/72Z" only states the fibre over `(1,1)`;
  the actual bijectivity is `kron72_bijective_fin72` below. -/
theorem complete_bridge :
    (∀ a b, a < 2 → b < 3 → ∃ n, n < 6 ∧ kron_nat n = (a, b)) ∧
    (∀ m n, kron_nat (m + n) = kron_add (kron_nat m) (kron_nat n) 2 3) ∧
    (∀ n, on_diagonal n ↔ n % 6 = 1) ∧
    (∀ n, (kron_nat n).2 = (n % 6) % 3) ∧
    (∀ n, (n / 2) % 3 = (n % 6) / 2) ∧
    (∀ n, n % 6 = 2 * ((n / 2) % 3) + n % 2) ∧
    (∀ n, on_diagonal72 n ↔ n % 72 = 1) ∧
    (∀ n, n % 72 = 8 * ((n / 8) % 9) + n % 8) :=
  ⟨crt_surjective, kron_nat_hom, diagonal_is_fiber_1_1, att_proj_stable, gen_through_att,
    diagonal_from_projections, diagonal72_is_fiber, diagonal72_from_projections⟩

/-! ## mathlib: `kron_nat` and `kron72` are `ZMod.chineseRemainder` -/

/-- The CRT ring isomorphism `ℤ/6 ≃+* ℤ/2 × ℤ/3`. -/
def crt : ZMod 6 ≃+* ZMod 2 × ZMod 3 := ZMod.chineseRemainder (by decide : Nat.Coprime 2 3)

/-- The CRT ring isomorphism `ℤ/72 ≃+* ℤ/8 × ℤ/9`. -/
def crt72 : ZMod 72 ≃+* ZMod 8 × ZMod 9 :=
  ZMod.chineseRemainder (by decide : Nat.Coprime 8 9)

/-- Read a pair of residues as a pair of naturals (canonical representatives). -/
def valPair {a b : ℕ} (x : ZMod a × ZMod b) : ℕ × ℕ := (x.1.val, x.2.val)

/-- The bundled ring homomorphism `ℕ →+* ℤ/2 × ℤ/3`. -/
def natCast_kron : ℕ →+* ZMod 2 × ZMod 3 := Nat.castRingHom _

theorem crt_natCast (n : ℕ) : crt n = ((n : ZMod 2), (n : ZMod 3)) := by
  rw [map_natCast]; rfl

/-- `kron_nat` is the Chinese remainder isomorphism, applied to `n mod 6`. -/
theorem kron_nat_eq_crt (n : ℕ) : kron_nat n = valPair (crt (n : ZMod 6)) := by
  simp [valPair, kron_nat, ZMod.val_natCast]

/-- `kron_nat` is the ring homomorphism `ℕ → ℤ/2 × ℤ/3`, read through `ZMod.val`. -/
theorem kron_nat_eq_natCast_kron (n : ℕ) : kron_nat n = valPair (natCast_kron n) := by
  simp [natCast_kron, valPair, kron_nat, ZMod.val_natCast]

/-- The Rocq `kron_add · · 2 3` is addition in `ZMod 2 × ZMod 3`. -/
theorem kron_add_valPair (x y : ZMod 2 × ZMod 3) :
    kron_add (valPair x) (valPair y) 2 3 = valPair (x + y) := by
  simp [kron_add, valPair, ZMod.val_add]

/-- `valPair` is injective on `ZMod 2 × ZMod 3`. -/
theorem valPair_injective : Function.Injective (valPair (a := 2) (b := 3)) := by
  intro x y h
  simp only [valPair, Prod.mk.injEq] at h
  exact Prod.ext (ZMod.val_injective _ h.1) (ZMod.val_injective _ h.2)

/-- Honest form of `crt_surjective` + `crt_injective_fin6`: `kron_nat` restricted to
  `{0,…,5}` is a bijection onto `{0,1} × {0,1,2}`, because `crt` is. -/
theorem kron_nat_bijective_fin6 :
    Function.Bijective (fun n : Fin 6 => crt (n.val : ZMod 6)) := by
  change Function.Bijective (crt ∘ (fun n : Fin 6 => ((n.val : ℕ) : ZMod 6)))
  refine crt.bijective.comp ⟨fun a b hab => ?_, fun x => ⟨⟨x.val, ZMod.val_lt x⟩, ?_⟩⟩
  · simpa [ZModChoiceFree.natCast_eq_natCast_iff', Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt,
      Fin.ext_iff] using hab
  · simp

theorem crt72_natCast (n : ℕ) : crt72 n = ((n : ZMod 8), (n : ZMod 9)) := by
  rw [map_natCast]; rfl

/-- `kron72` is the Chinese remainder isomorphism `ℤ/72 ≃ ℤ/8 × ℤ/9`, applied to `n mod 72`. -/
theorem kron72_eq_crt (n : ℕ) : kron72 n = valPair (crt72 (n : ZMod 72)) := by
  simp [valPair, kron72, ZMod.val_natCast]

/-- What `complete_bridge`'s comment claims but the Rocq file does not prove: `kron72` is a
  bijection from `{0,…,71}` onto `{0,…,7} × {0,…,8}`. -/
theorem kron72_bijective_fin72 :
    (∀ m n, m < 72 → n < 72 → kron72 m = kron72 n → m = n) ∧
    (∀ a b, a < 8 → b < 9 → ∃ n, n < 72 ∧ kron72 n = (a, b)) := by
  refine ⟨fun m n hm hn h => ?_, fun a b ha hb => ?_⟩
  · -- injective: agreement mod 8 and mod 9 is agreement mod 72 (choice-free CRT, no `crt72`)
    have h1 : m % 8 = n % 8 := congrArg Prod.fst h
    have h2 : m % 9 = n % 9 := congrArg Prod.snd h
    have h3 : m % (8 * 9) = n % (8 * 9) :=
      (ZModChoiceFree.modEq_and_modEq_iff_modEq_mul (by decide)).1 ⟨h1, h2⟩
    omega
  · -- surjective, with the explicit idempotents `9 ≡ (1, 0)` and `64 ≡ (0, 1)`
    refine ⟨(9 * a + 64 * b) % 72, Nat.mod_lt _ (by decide), ?_⟩
    have key : ∀ a, a < 8 → ∀ b, b < 9 →
        ((9 * a + 64 * b) % 72 % 8, (9 * a + 64 * b) % 72 % 9) = (a, b) := by decide
    exact key a ha b hb

/-- The diagonal is the class of `1` in `ZMod 6`. -/
theorem on_diagonal_iff_zmod (n : ℕ) : on_diagonal n ↔ (n : ZMod 6) = 1 := by
  rw [diagonal_is_fiber_1_1, ← Nat.cast_one (R := ZMod 6), ZModChoiceFree.natCast_eq_natCast_iff']

/-- The diagonal is the fibre of `crt` over `1 = (1, 1)`. -/
theorem on_diagonal_iff_crt (n : ℕ) : on_diagonal n ↔ crt (n : ZMod 6) = 1 := by
  rw [on_diagonal_iff_zmod, ← map_one crt, crt.injective.eq_iff]

end TDLean.NumberTheory.KroneckerBridge

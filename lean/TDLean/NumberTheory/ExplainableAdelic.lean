/-
  TDLean.NumberTheory.ExplainableAdelic

  ORACLE: number-theory/ExplainableAdelic.v

  What the Rocq file proves. Facts about residues mod 2 and mod 3 of naturals:
  * two records `coord_parity`, `coord_three` carry the numbers 2 and 3 (and are distinct);
  * `classify n` (F if `3 ∣ n`, else I if `2 ∣ n`, else N) depends only on `n mod 6`;
  * `(r + c) mod 2 = r mod 2` when `c` is even; `= 1 - r` when `c` is odd and `r < 2`;
  * `crt_reconstruct r3 r2 = (4·r3 + 3·r2) mod 6` satisfies
    `crt_reconstruct r3 r2 ≡ r3 (mod 3)`, `≡ r2 (mod 2)` for `r3 < 3`, `r2 < 2`;
  * `explain n` is a two-element list carrying `n mod 2` and `n mod 3`, and is injective
    on `{0,…,5}`.
  `ADELIC_IS_EXPLAINABLE` is the conjunction of these. The words "explainable",
  "audit", "certificate", "minimum-entropy" are interpretation; nothing about entropy or
  minimality is stated or proved.

  mathlib identification.
  * `crt : ZMod 6 ≃+* ZMod 3 × ZMod 2` (`ZMod.chineseRemainder`), with
    `crt_reconstruct_eq_crt_symm : crt_reconstruct r3 r2 = (crt.symm (r3, r2)).val`
    for all `r3 r2`.
  * The "Bezout coefficients" `4, 3` are the CRT orthogonal idempotents of `ZMod 6`
    (`bezout_are_idempotents`): `crt.symm (1,0) = 4`, `crt.symm (0,1) = 3`, `4 + 3 = 1`.
  * `classify` factors through `ZMod 6` (`classify_eq_classify_val`); `explain` is
    injective exactly modulo 6 (`explain_eq_iff`).
  * `SymType` is the shared alphabet `Sym3` (`I | N | F`) of `TDLean.NumberTheory.Symbols`;
    this file uses only the labels, not `Sym3.op`.

  Findings.
  * `coordinates_are_independent` is `x = x ∧ y = y` (vacuous).
  * `audit_parity_static`'s comment says "unchanged iff c is even"; the statement is one
    direction only. The iff is `audit_parity_static_iff`.
  * `bezout_sum_invariant`, `certificate_verifiable`, `certificate_is_reconstruction`,
    `audit_three_shifts`, `explanation_*` are definitional (`rfl`); the bounds hypotheses
    of `certificate_verifiable` are unused. "4 + 3 = 7" is meaningful only as
    `4 + 3 = 1` in `ZMod 6`.
  * `classify` is not multiplicative w.r.t. the `{I, N, F}` sign monoid `Sym3.op`
    (`classify_not_mul`: `classify 25 = N` but `N · N = I`), so the "semantic types" do
    not interact with the ring structure.
  * `classify_residue` (used by `explain`) ignores its `p` argument and is a different
    rule from `classify` (it tests `r = 0` rather than `3 ∣ r`).
  No `Admitted` in the Rocq file.
-/
import TDLean.NumberTheory.Symbols
import Mathlib.Data.ZMod.QuotientRing

namespace TDLean.NumberTheory.ExplainableAdelic

/-! ## Part 1: named coordinates -/

/-- ORACLE: ExplainableAdelic.v : SymType (`Sym_I | Sym_N | Sym_F`). This is the shared
  alphabet `Sym3` (`I | N | F`); only the labels are used here. -/
abbrev SymType := Sym3

/-- ORACLE: ExplainableAdelic.v : NamedCoord. -/
structure NamedCoord where
  coord_prime : ℕ
  coord_label : List ℕ
  deriving DecidableEq

/-- ORACLE: ExplainableAdelic.v : coord_parity (label = char codes of "parity"). -/
def coord_parity : NamedCoord := ⟨2, [112, 97, 114, 105, 116, 121]⟩

/-- ORACLE: ExplainableAdelic.v : coord_three (label = char codes of "three"). -/
def coord_three : NamedCoord := ⟨3, [116, 104, 114, 101, 101]⟩

/-- ORACLE: number-theory/ExplainableAdelic.v : coord_parity_names_2. Definitional. -/
theorem coord_parity_names_2 : coord_parity.coord_prime = 2 := rfl

/-- ORACLE: number-theory/ExplainableAdelic.v : coord_three_names_3. Definitional. -/
theorem coord_three_names_3 : coord_three.coord_prime = 3 := rfl

/-- ORACLE: number-theory/ExplainableAdelic.v : coordinates_distinct. `2 ≠ 3`. -/
theorem coordinates_distinct : coord_parity.coord_prime ≠ coord_three.coord_prime := by
  decide

/-! ## Part 2: the classifier -/

/-- ORACLE: ExplainableAdelic.v : classify. -/
def classify (n : ℕ) : SymType :=
  if n % 3 = 0 then .F else if n % 2 = 0 then .I else .N

/-- ORACLE: number-theory/ExplainableAdelic.v : classify_total. Trivial: `SymType` has three
  constructors. -/
theorem classify_total (n : ℕ) :
    classify n = .I ∨ classify n = .N ∨ classify n = .F := by
  cases classify n <;> simp

/-- ORACLE: number-theory/ExplainableAdelic.v : classify_only_depends_on_residues. -/
theorem classify_only_depends_on_residues (n m : ℕ) (h : n % 6 = m % 6) :
    classify n = classify m := by
  have h2 : n % 2 = m % 2 := by omega
  have h3 : n % 3 = m % 3 := by omega
  simp only [classify, h2, h3]

/-- `classify` factors through `ZMod 6`. -/
theorem classify_eq_classify_val (n : ℕ) : classify n = classify (n : ZMod 6).val := by
  rw [ZMod.val_natCast]
  exact classify_only_depends_on_residues _ _ (Nat.mod_mod n 6).symm

/-- Finding: `classify` is not a monoid map to `({I, N, F}, Sym3.op) ≅ SignType`:
  `classify 25 = N`, `classify 5 = N`, but `N · N = I`. -/
theorem classify_not_mul : classify (5 * 5) ≠ classify 5 * classify 5 := by decide

/-! ## Part 3: updates -/

/-- ORACLE: ExplainableAdelic.v : update_parity. -/
def update_parity (r2 c : ℕ) : ℕ := (r2 + c) % 2

/-- ORACLE: ExplainableAdelic.v : update_three. -/
def update_three (r3 c : ℕ) : ℕ := (r3 + c) % 3

/-- ORACLE: number-theory/ExplainableAdelic.v : audit_parity_static. The comment says "iff";
  the statement is only the `←` direction. See `audit_parity_static_iff`. -/
theorem audit_parity_static (r2 c : ℕ) (hc : c % 2 = 0) : update_parity r2 c = r2 % 2 := by
  unfold update_parity; omega

/-- The honest "iff": for a residue `r2 < 2`, the update `+c` fixes it iff `c` is even. -/
theorem audit_parity_static_iff (r2 c : ℕ) (hr : r2 < 2) :
    update_parity r2 c = r2 ↔ c % 2 = 0 := by
  unfold update_parity; omega

/-- ORACLE: number-theory/ExplainableAdelic.v : audit_parity_flip. -/
theorem audit_parity_flip (r2 c : ℕ) (hr : r2 < 2) (hc : c % 2 = 1) :
    update_parity r2 c = 1 - r2 := by
  unfold update_parity; omega

/-- ORACLE: number-theory/ExplainableAdelic.v : audit_three_shifts. Definitional. -/
theorem audit_three_shifts (r3 c : ℕ) : update_three r3 c = (r3 + c) % 3 := rfl

/-- ORACLE: number-theory/ExplainableAdelic.v : coordinates_are_independent. Vacuous:
  `x = x ∧ y = y`. The real content (each coordinate's update reads only its own residue)
  is already visible in the types of `update_parity`, `update_three`. -/
theorem coordinates_are_independent (r2 r3 c : ℕ) :
    update_parity r2 c = update_parity r2 c ∧ update_three r3 c = update_three r3 c :=
  ⟨rfl, rfl⟩

/-- ORACLE: number-theory/ExplainableAdelic.v : audit_noop_changes_nothing. -/
theorem audit_noop_changes_nothing (r2 r3 : ℕ) (h2 : r2 < 2) (h3 : r3 < 3) :
    update_parity r2 0 = r2 ∧ update_three r3 0 = r3 := by
  unfold update_parity update_three; omega

/-- The updates are addition in `ZMod 2`, `ZMod 3`. -/
theorem update_parity_eq_zmod (r2 c : ℕ) :
    (update_parity r2 c : ZMod 2) = (r2 : ZMod 2) + (c : ZMod 2) := by
  rw [update_parity, ZMod.natCast_mod, Nat.cast_add]

theorem update_three_eq_zmod (r3 c : ℕ) :
    (update_three r3 c : ZMod 3) = (r3 : ZMod 3) + (c : ZMod 3) := by
  rw [update_three, ZMod.natCast_mod, Nat.cast_add]

/-! ## Part 4: the reconstruction certificate -/

/-- ORACLE: ExplainableAdelic.v : crt_reconstruct. -/
def crt_reconstruct (r3 r2 : ℕ) : ℕ := (4 * r3 + 3 * r2) % 6

/-- ORACLE: ExplainableAdelic.v : CRTCertificate. -/
structure CRTCertificate where
  cert_value : ℕ
  cert_r3 : ℕ
  cert_r2 : ℕ
  cert_bezout_3 : ℕ
  cert_bezout_2 : ℕ

/-- ORACLE: ExplainableAdelic.v : certify. -/
def certify (r3 r2 : ℕ) : CRTCertificate :=
  { cert_value := crt_reconstruct r3 r2, cert_r3 := r3, cert_r2 := r2,
    cert_bezout_3 := 4, cert_bezout_2 := 3 }

/-- ORACLE: number-theory/ExplainableAdelic.v : bezout_sum_invariant. Definitional: `certify`
  stores the constants 4 and 3. The meaningful fact is `4 + 3 = 1` in `ZMod 6`
  (`bezout_are_idempotents`). -/
theorem bezout_sum_invariant (c : CRTCertificate) (hc : c = certify c.cert_r3 c.cert_r2) :
    c.cert_bezout_3 + c.cert_bezout_2 = 7 := by
  rw [hc]; rfl

/-- ORACLE: number-theory/ExplainableAdelic.v : certificate_verifiable. Definitional; the
  bound hypotheses are unused. -/
theorem certificate_verifiable (r3 r2 : ℕ) (_h3 : r3 < 3) (_h2 : r2 < 2) :
    let cert := certify r3 r2
    cert.cert_value = (cert.cert_bezout_3 * cert.cert_r3 + cert.cert_bezout_2 * cert.cert_r2) % 6 :=
  rfl

/-- ORACLE: number-theory/ExplainableAdelic.v : certificate_is_reconstruction. Definitional. -/
theorem certificate_is_reconstruction (r3 r2 : ℕ) :
    (certify r3 r2).cert_value = crt_reconstruct r3 r2 := rfl

/-- ORACLE: number-theory/ExplainableAdelic.v : certificate_round_trip. The CRT inverse
  property; see `crt_reconstruct_eq_crt_symm` for the identification with mathlib. -/
theorem certificate_round_trip (r3 r2 : ℕ) (h3 : r3 < 3) (h2 : r2 < 2) :
    (certify r3 r2).cert_value % 3 = r3 ∧ (certify r3 r2).cert_value % 2 = r2 := by
  simp only [certify, crt_reconstruct]; exact ⟨by omega, by omega⟩

/-- The CRT ring isomorphism `ℤ/6 ≃+* ℤ/3 × ℤ/2`. -/
def crt : ZMod 6 ≃+* ZMod 3 × ZMod 2 := ZMod.chineseRemainder (by decide : Nat.Coprime 3 2)

/-- `crt_reconstruct` computes `crt.symm`, for all naturals `r3 r2`. -/
theorem crt_symm_natCast (r3 r2 : ℕ) :
    crt.symm ((r3 : ZMod 3), (r2 : ZMod 2)) = ((crt_reconstruct r3 r2 : ℕ) : ZMod 6) := by
  rw [RingEquiv.symm_apply_eq, map_natCast, Prod.ext_iff, Prod.fst_natCast,
    Prod.snd_natCast, ZMod.natCast_eq_natCast_iff', ZMod.natCast_eq_natCast_iff']
  unfold crt_reconstruct
  omega

theorem crt_reconstruct_eq_crt_symm (r3 r2 : ℕ) :
    crt_reconstruct r3 r2 = (crt.symm ((r3 : ZMod 3), (r2 : ZMod 2))).val := by
  rw [crt_symm_natCast, ZMod.val_natCast]
  unfold crt_reconstruct
  omega

/-- The "Bezout coefficients" `4, 3` are the CRT orthogonal idempotents of `ZMod 6`. -/
theorem bezout_are_idempotents :
    crt.symm (1, 0) = 4 ∧ crt.symm (0, 1) = 3 ∧
    (4 : ZMod 6) * 4 = 4 ∧ (3 : ZMod 6) * 3 = 3 ∧ (4 : ZMod 6) * 3 = 0 ∧
    (4 : ZMod 6) + 3 = 1 := by
  refine ⟨?_, ?_, by decide, by decide, by decide, by decide⟩
  · simpa [crt_reconstruct] using crt_symm_natCast 1 0
  · simpa [crt_reconstruct] using crt_symm_natCast 0 1

/-! ## Part 5: the explanation function -/

/-- ORACLE: ExplainableAdelic.v : Explanation. -/
structure Explanation where
  exp_prime : ℕ
  exp_value : ℕ
  exp_class : SymType
  deriving DecidableEq

/-- ORACLE: ExplainableAdelic.v : classify_residue. Note: `p` is unused, and the rule differs
  from `classify` (tests `r = 0`, not `3 ∣ r`). -/
def classify_residue (_p r : ℕ) : SymType :=
  if r = 0 then .F else if r % 2 = 0 then .I else .N

/-- ORACLE: ExplainableAdelic.v : explain. -/
def explain (n : ℕ) : List Explanation :=
  [⟨2, n % 2, classify_residue 2 (n % 2)⟩, ⟨3, n % 3, classify_residue 3 (n % 3)⟩]

/-- Rocq's default element `mkExp 0 0 Sym_F` for `nth`. -/
def dflt : Explanation := ⟨0, 0, .F⟩

/-- ORACLE: number-theory/ExplainableAdelic.v : explanation_has_two_parts. Definitional. -/
theorem explanation_has_two_parts (n : ℕ) : (explain n).length = 2 := rfl

/-- ORACLE: number-theory/ExplainableAdelic.v : explanation_carries_residues. Definitional. -/
theorem explanation_carries_residues (n : ℕ) :
    ((explain n).getD 0 dflt).exp_value = n % 2 ∧
    ((explain n).getD 1 dflt).exp_value = n % 3 := ⟨rfl, rfl⟩

/-- ORACLE: number-theory/ExplainableAdelic.v : explanation_names_primes. Definitional. -/
theorem explanation_names_primes (n : ℕ) :
    ((explain n).getD 0 dflt).exp_prime = 2 ∧ ((explain n).getD 1 dflt).exp_prime = 3 :=
  ⟨rfl, rfl⟩

/-- Honest form: two naturals have the same explanation iff they agree mod 6. -/
theorem explain_eq_iff (n m : ℕ) : explain n = explain m ↔ n % 6 = m % 6 := by
  constructor
  · intro h
    simp only [explain, List.cons.injEq, Explanation.mk.injEq] at h
    omega
  · intro h
    have h2 : n % 2 = m % 2 := by omega
    have h3 : n % 3 = m % 3 := by omega
    simp only [explain, h2, h3]

/-- ORACLE: number-theory/ExplainableAdelic.v : same_explanation_implies_same_residues.
  Injectivity of `explain` on `{0,…,5}`; a special case of `explain_eq_iff`. -/
theorem same_explanation_implies_same_residues (n m : ℕ) (hn : n < 6) (hm : m < 6)
    (h : explain n = explain m) : n = m := by
  have := (explain_eq_iff n m).1 h
  omega

/-! ## Part 6: the capstone -/

/-- ORACLE: number-theory/ExplainableAdelic.v : ADELIC_IS_EXPLAINABLE. Conjunction of the
  above; all conjuncts except (4) are definitional or `2 ≠ 3` or `c` even ⇒ parity fixed;
  (4) is the CRT inverse property on `{0,1,2} × {0,1}`. -/
theorem ADELIC_IS_EXPLAINABLE :
    (coord_parity.coord_prime = 2 ∧ coord_three.coord_prime = 3 ∧
      coord_parity.coord_prime ≠ coord_three.coord_prime) ∧
    (∀ r2 c, c % 2 = 0 → update_parity r2 c = r2 % 2) ∧
    (∀ r3 r2, (certify r3 r2).cert_bezout_3 + (certify r3 r2).cert_bezout_2 = 7) ∧
    (∀ r3 r2, r3 < 3 → r2 < 2 →
      (certify r3 r2).cert_value % 3 = r3 ∧ (certify r3 r2).cert_value % 2 = r2) ∧
    (∀ n, (explain n).length = 2 ∧ ((explain n).getD 0 dflt).exp_prime = 2 ∧
      ((explain n).getD 1 dflt).exp_prime = 3) :=
  ⟨⟨coord_parity_names_2, coord_three_names_3, coordinates_distinct⟩, audit_parity_static,
    fun _ _ => rfl, certificate_round_trip,
    fun n => ⟨explanation_has_two_parts n, explanation_names_primes n⟩⟩

end TDLean.NumberTheory.ExplainableAdelic

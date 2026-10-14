/-
  TDLean.NumberTheory.TriadicPrimes

  ORACLE: number-theory/triadic_primes.v

  WHAT THE ROCQ FILE PROVES (mathematically). A "triadic number" `TNum` is a pair
  (value `n : ℕ`, phase `I | N | F`). Phases multiply by the table `F` absorbing,
  `N·N = I`, `I` neutral; `tmul` multiplies values and phases, except that anything with an
  `F` factor becomes `Ω = (0, F)`. A triadic prime is: any `F`-phase number, or an `I`/`N`
  number with prime value. The closed results are all either (a) one- or two-line case
  checks on the phase table (the "phase laws", parity law for TWO factors), (b) evaluations
  at 2, 3, 5, 6, 15, or (c) constructor distinctness `(n, I) ≠ (n, N)`.

  IDENTIFICATIONS WITH MATHLIB.
  * `TPhase` with `phase_mul` is the shared alphabet `Sym3` (`TPhase.toSym3`, `phase_mul_eq`),
    i.e. the monoid `SignType = ({+1, -1, 0}, ×)` (`TPhase.mulEquiv : TPhase ≃* SignType`):
    I = +1, N = −1, F = 0.
  * `toInt (n, I) = n`, `toInt (n, N) = -n`, `toInt (_, F) = 0` is multiplicative for ALL
    pairs (`toInt_tmul`) and surjective onto `ℤ`. Under it, I-primes/N-primes are exactly
    the positive/negative primes of `ℤ` (`t_prime_iff_prime_toInt`), and `F` maps to `0`.
  * `nat_prime n ↔ Nat.Prime n` (`nat_prime_iff`); `t_prime p ↔ p.tph = F ∨ p.tval.Prime`.
  * I-phase divisibility is `Nat` divisibility of values (`i_divides_iff_dvd`).

  FINDINGS.
  * "FTA FAILS" (`fta_fails`) is exactly the sign ambiguity `4 = 2·2 = (−2)(−2)` in `ℤ`: the
    two factorisations map to associated primes `2 ~ −2` (`fta_fails_is_unit_ambiguity`). The
    FTA in `ℤ` (uniqueness up to units) is not contradicted; nothing about ℕ changes.
  * `omega_is_prime` is `True` by definition (`t_prime` of any F-phase number is `True`,
    whatever its value).
  * `i_n_prime_distinct`: both hypotheses are unused; it is constructor distinctness.
  * `i_semiprime_dual_factorization`: the variable `n` (and `n ≥ 4`) is unused; the witnesses
    are always `2·2 = 4`. The honest "every I-semiprime has an NN form" is
    `i_semiprime_dual_factorization_general`.
  * `i_semiprime_has_exactly_2_uniform_factorizations`: proves existence of two (II and NN)
    and their distinctness, NOT "exactly 2"; the primality hypotheses are unused. The count
    is proved here as `exactly_two_phase_pairs_give_I` (a 9-case enumeration).
  * `count_sp_species` is the constant function `4` (ignores its argument).
  * `phase_parity_law` covers two factors only; the claimed generalisation to `n` factors is
    proved here (`phase_prod_eq`). The "triadic Legendre symbol" is the sign of a product in
    `ℤ`; no quadratic-residue content is involved. The prose claim that a product of `k`
    primes has `2^k` triadic factorisations of a given target phase is off by a factor 2:
    the target phase fixes the parity, leaving `2^(k-1)` (not formalised beyond k = 2).
  * `i_prime_5_is_prime` is about `i_twin_5`; `tadd` has no theorems in the file.
-/
import TDLean.NumberTheory.Symbols
import Mathlib.RingTheory.Int.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Group.Nat.Even

namespace TDLean.NumberTheory.TriadicPrimes

/-! ## Section 1: triadic numbers -/

/-- ORACLE: number-theory/triadic_primes.v : TPhase. -/
inductive TPhase | PhI | PhN | PhF
  deriving DecidableEq, Fintype, Repr

open TPhase

/-- ORACLE: number-theory/triadic_primes.v : tphase_eq_dec. (Decidable equality; Rocq `Defined`
  sumbool, here the derived `DecidableEq` instance.) -/
def tphase_eq_dec (a b : TPhase) : Decidable (a = b) := inferInstance

/-- ORACLE: triadic_primes.v : TNum. -/
structure TNum where
  tval : ℕ
  tph : TPhase
  deriving DecidableEq, Repr

/-- ORACLE: triadic_primes.v : tn_zero. -/
def tn_zero : TNum := ⟨0, PhI⟩
/-- ORACLE: triadic_primes.v : tn_one. -/
def tn_one : TNum := ⟨1, PhI⟩
/-- ORACLE: triadic_primes.v : tn_omega. -/
def tn_omega : TNum := ⟨0, PhF⟩

/-- ORACLE: triadic_primes.v : phase_mul, verbatim. -/
def phase_mul (p q : TPhase) : TPhase :=
  match p, q with
  | PhF, _ => PhF
  | _, PhF => PhF
  | PhI, PhI => PhI
  | PhN, PhN => PhI
  | PhI, PhN => PhN
  | PhN, PhI => PhN

namespace TPhase

instance : Mul TPhase := ⟨phase_mul⟩

/-- `PhI ↦ I`, `PhN ↦ N`, `PhF ↦ F`: the shared alphabet `Sym3`. -/
def toSym3 : TPhase ≃ Sym3 where
  toFun | PhI => .I | PhN => .N | PhF => .F
  invFun | .I => PhI | .N => PhN | .F => PhF
  left_inv := by decide
  right_inv := by decide

/-- `phase_mul` is `Sym3.op` (= `field_op` of adelic_padic.v). -/
theorem phase_mul_eq (p q : TPhase) :
    toSym3 (phase_mul p q) = Sym3.op (toSym3 p) (toSym3 q) := by
  revert p q; decide

/-- `(TPhase, phase_mul) ≃* (SignType, ×)`: I = +1, N = −1, F = 0. -/
def mulEquiv : TPhase ≃* SignType :=
  { toSym3.trans Sym3.toSignType with
    map_mul' := by decide }

end TPhase

/-- ORACLE: triadic_primes.v : tmul, verbatim. -/
def tmul (a b : TNum) : TNum :=
  match a.tph, b.tph with
  | PhF, _ => tn_omega
  | _, PhF => tn_omega
  | p, q => ⟨a.tval * b.tval, phase_mul p q⟩

/-- ORACLE: triadic_primes.v : tadd, verbatim. (No theorems use it.) -/
def tadd (a b : TNum) : TNum :=
  match a.tph, b.tph with
  | PhF, _ => tn_omega
  | _, PhF => tn_omega
  | PhI, PhI => ⟨a.tval + b.tval, PhI⟩
  | PhN, PhN => ⟨a.tval + b.tval, PhN⟩
  | PhI, PhN => tn_omega
  | PhN, PhI => tn_omega

/-- Signed value: `(n, I) ↦ n`, `(n, N) ↦ -n`, `(_, F) ↦ 0`. -/
def toInt (x : TNum) : ℤ :=
  match x.tph with
  | PhI => x.tval
  | PhN => -(x.tval : ℤ)
  | PhF => 0

/-- `tmul` is multiplication in `ℤ` under `toInt` (for all pairs, including `F`). -/
theorem toInt_tmul (a b : TNum) : toInt (tmul a b) = toInt a * toInt b := by
  obtain ⟨m, p⟩ := a
  obtain ⟨n, q⟩ := b
  cases p <;> cases q <;> simp [tmul, toInt, phase_mul, tn_omega]

theorem toInt_surjective : Function.Surjective toInt := by
  intro z
  rcases Int.eq_nat_or_neg z with ⟨n, rfl | rfl⟩
  · exact ⟨⟨n, PhI⟩, rfl⟩
  · exact ⟨⟨n, PhN⟩, rfl⟩

/-- ORACLE: number-theory/triadic_primes.v : tmul_phase. -/
theorem tmul_phase (a b : TNum) (ha : a.tph ≠ PhF) (hb : b.tph ≠ PhF) :
    (tmul a b).tph = phase_mul a.tph b.tph := by
  obtain ⟨m, p⟩ := a
  obtain ⟨n, q⟩ := b
  cases p <;> cases q <;> simp_all [tmul]

/-- ORACLE: number-theory/triadic_primes.v : n_times_n_is_i. -/
theorem n_times_n_is_i (a b : TNum) (ha : a.tph = PhN) (hb : b.tph = PhN) :
    (tmul a b).tph = PhI := by
  simp [tmul, ha, hb, phase_mul]

/-! ## Section 2: divisibility -/

/-- ORACLE: triadic_primes.v : tdivides. -/
def tdivides (a b : TNum) : Prop := a.tph = PhF ∨ ∃ k : TNum, tmul a k = b

/-- ORACLE: number-theory/triadic_primes.v : omega_divides_all. -/
theorem omega_divides_all (b : TNum) : tdivides tn_omega b := Or.inl rfl

/-- ORACLE: number-theory/triadic_primes.v : i_divides_classical. -/
theorem i_divides_classical (a b : TNum) (ha : a.tph = PhI) (hb : b.tph = PhI) :
    tdivides a b ↔ ∃ k : ℕ, b.tval = a.tval * k := by
  obtain ⟨m, p⟩ := a
  obtain ⟨n, q⟩ := b
  simp only at ha hb
  subst ha hb
  constructor
  · rintro (h | ⟨⟨k, r⟩, hk⟩)
    · cases h
    · cases r <;> simp [tmul, phase_mul, tn_omega] at hk
      · exact ⟨k, hk.symm⟩
  · rintro ⟨k, hk⟩
    simp only at hk
    exact Or.inr ⟨⟨k, PhI⟩, by simp [tmul, phase_mul, hk]⟩

/-- I-phase divisibility is divisibility of values in `ℕ`. -/
theorem i_divides_iff_dvd (a b : TNum) (ha : a.tph = PhI) (hb : b.tph = PhI) :
    tdivides a b ↔ a.tval ∣ b.tval :=
  i_divides_classical a b ha hb

/-- ORACLE: number-theory/triadic_primes.v : n_divides_i_via_n. -/
theorem n_divides_i_via_n (a b : TNum) (ha : a.tph = PhN) (hb : b.tph = PhI) :
    tdivides a b ↔ ∃ k : TNum, k.tph = PhN ∧ b.tval = a.tval * k.tval := by
  obtain ⟨m, p⟩ := a
  obtain ⟨n, q⟩ := b
  simp only at ha hb
  subst ha hb
  constructor
  · rintro (h | ⟨⟨k, r⟩, hk⟩)
    · cases h
    · cases r <;> simp [tmul, phase_mul, tn_omega] at hk
      · exact ⟨⟨k, PhN⟩, rfl, hk.symm⟩
  · rintro ⟨⟨k, r⟩, hr, hk⟩
    simp only at hr hk
    subst hr
    exact Or.inr ⟨⟨k, PhN⟩, by simp [tmul, phase_mul, hk]⟩

/-! ## Section 3: triadic primes -/

/-- ORACLE: triadic_primes.v : nat_prime. -/
def nat_prime (n : ℕ) : Prop :=
  n ≥ 2 ∧ ∀ d : ℕ, d > 0 → (∃ k, n = d * k) → d = 1 ∨ d = n

/-- `nat_prime` is `Nat.Prime`. -/
theorem nat_prime_iff (n : ℕ) : nat_prime n ↔ n.Prime := by
  rw [Nat.prime_def]
  constructor
  · rintro ⟨h2, h⟩
    refine ⟨h2, fun m hm => ?_⟩
    rcases Nat.eq_zero_or_pos m with rfl | hpos
    · rw [Nat.zero_dvd] at hm; omega
    · exact h m hpos hm
  · rintro ⟨h2, h⟩
    exact ⟨h2, fun d _ hd => h d hd⟩

/-- ORACLE: triadic_primes.v : t_prime. -/
def t_prime (p : TNum) : Prop :=
  match p.tph with
  | PhI => nat_prime p.tval
  | PhN => nat_prime p.tval
  | PhF => True

theorem t_prime_iff (p : TNum) : t_prime p ↔ p.tph = PhF ∨ p.tval.Prime := by
  obtain ⟨n, q⟩ := p
  cases q <;> simp [t_prime, nat_prime_iff]

/-- For I/N phases, triadic primes are exactly the (positive resp. negative) primes of `ℤ`. -/
theorem t_prime_iff_prime_toInt (p : TNum) (hp : p.tph ≠ PhF) :
    t_prime p ↔ Prime (toInt p) := by
  obtain ⟨n, q⟩ := p
  rw [Int.prime_iff_natAbs_prime]
  cases q <;> simp_all [t_prime, toInt, nat_prime_iff]

/-- ORACLE: number-theory/triadic_primes.v : omega_is_prime. (True by definition.) -/
theorem omega_is_prime : t_prime tn_omega := trivial

/-- ORACLE: triadic_primes.v : i_prime_2. -/
def i_prime_2 : TNum := ⟨2, PhI⟩
/-- ORACLE: triadic_primes.v : n_prime_2. -/
def n_prime_2 : TNum := ⟨2, PhN⟩
/-- ORACLE: triadic_primes.v : i_prime_3. -/
def i_prime_3 : TNum := ⟨3, PhI⟩
/-- ORACLE: triadic_primes.v : n_prime_3. -/
def n_prime_3 : TNum := ⟨3, PhN⟩

/-- ORACLE: number-theory/triadic_primes.v : i_prime_2_is_prime. -/
theorem i_prime_2_is_prime : t_prime i_prime_2 := (nat_prime_iff 2).2 Nat.prime_two

/-- ORACLE: number-theory/triadic_primes.v : n_prime_2_is_prime. -/
theorem n_prime_2_is_prime : t_prime n_prime_2 := (nat_prime_iff 2).2 Nat.prime_two

/-- ORACLE: number-theory/triadic_primes.v : i_prime_3_is_prime. -/
theorem i_prime_3_is_prime : t_prime i_prime_3 := (nat_prime_iff 3).2 Nat.prime_three

/-- ORACLE: number-theory/triadic_primes.v : i_n_prime_distinct. Both hypotheses are unused:
  this is constructor distinctness. -/
theorem i_n_prime_distinct (n : ℕ) (_hn : nat_prime n) (_h : i_prime_2 ≠ n_prime_2) :
    (⟨n, PhI⟩ : TNum) ≠ ⟨n, PhN⟩ := by
  simp

/-- ORACLE: number-theory/triadic_primes.v : two_triadic_primes_per_classical. -/
theorem two_triadic_primes_per_classical (n : ℕ) (hn : nat_prime n) :
    t_prime ⟨n, PhI⟩ ∧ t_prime ⟨n, PhN⟩ ∧ (⟨n, PhI⟩ : TNum) ≠ ⟨n, PhN⟩ :=
  ⟨hn, hn, by simp⟩

/-! ## Section 4: "FTA fails" -/

/-- ORACLE: triadic_primes.v : i_four. -/
def i_four : TNum := ⟨4, PhI⟩

/-- ORACLE: number-theory/triadic_primes.v : i_factorization_of_4. -/
theorem i_factorization_of_4 : tmul i_prime_2 i_prime_2 = i_four := rfl

/-- ORACLE: number-theory/triadic_primes.v : n_factorization_of_4. -/
theorem n_factorization_of_4 : tmul n_prime_2 n_prime_2 = i_four := rfl

/-- ORACLE: number-theory/triadic_primes.v : two_factorizations_use_different_primes. -/
theorem two_factorizations_use_different_primes : i_prime_2 ≠ n_prime_2 := by decide

/-- ORACLE: number-theory/triadic_primes.v : fta_fails. Witnesses `4 = 2_I·2_I = 2_N·2_N`;
  under `toInt` this is `4 = 2·2 = (−2)(−2)` (`fta_fails_is_unit_ambiguity`). -/
theorem fta_fails :
    ∃ n p1 p2 q1 q2 : TNum,
      t_prime p1 ∧ t_prime p2 ∧ t_prime q1 ∧ t_prime q2 ∧
      tmul p1 p2 = n ∧ tmul q1 q2 = n ∧ p1 ≠ q1 :=
  ⟨i_four, i_prime_2, i_prime_2, n_prime_2, n_prime_2, i_prime_2_is_prime, i_prime_2_is_prime,
    n_prime_2_is_prime, n_prime_2_is_prime, rfl, rfl, two_factorizations_use_different_primes⟩

/-- The `fta_fails` factors are `2` and `−2` in `ℤ`: associated primes (they differ by the
  unit `−1`), so this is the usual "unique up to units" of the FTA in `ℤ`. -/
theorem fta_fails_is_unit_ambiguity :
    toInt i_prime_2 = 2 ∧ toInt n_prime_2 = -2 ∧ toInt i_four = 4 ∧
      Associated (toInt i_prime_2) (toInt n_prime_2) :=
  ⟨rfl, rfl, rfl, ⟨-1, by decide⟩⟩

/-! ## Section 5: semiprimes -/

/-- ORACLE: triadic_primes.v : SemiprimeSpecies. -/
inductive SemiprimeSpecies | SP_II | SP_NN | SP_IN | SP_NI | SP_F
  deriving DecidableEq, Repr

open SemiprimeSpecies

/-- ORACLE: triadic_primes.v : TSemiprime. -/
structure TSemiprime where
  sp_val : TNum
  sp_p : TNum
  sp_q : TNum
  sp_p_prime : t_prime sp_p
  sp_q_prime : t_prime sp_q
  sp_eq : tmul sp_p sp_q = sp_val

/-- ORACLE: triadic_primes.v : sp_species. -/
def sp_species (s : TSemiprime) : SemiprimeSpecies :=
  match s.sp_p.tph, s.sp_q.tph with
  | PhF, _ => SP_F
  | _, PhF => SP_F
  | PhI, PhI => SP_II
  | PhN, PhN => SP_NN
  | PhI, PhN => SP_IN
  | PhN, PhI => SP_NI

/-- ORACLE: triadic_primes.v : sp_6_II. -/
def sp_6_II : TSemiprime := ⟨⟨6, PhI⟩, i_prime_2, i_prime_3, i_prime_2_is_prime,
  i_prime_3_is_prime, rfl⟩

/-- ORACLE: number-theory/triadic_primes.v : sp_6_II_correct. -/
theorem sp_6_II_correct : tmul i_prime_2 i_prime_3 = ⟨6, PhI⟩ := rfl

/-- ORACLE: number-theory/triadic_primes.v : sp_6_II_species. -/
theorem sp_6_II_species : sp_species sp_6_II = SP_II := rfl

/-- ORACLE: number-theory/triadic_primes.v : n_prime_3_is_prime. -/
theorem n_prime_3_is_prime : t_prime n_prime_3 := (nat_prime_iff 3).2 Nat.prime_three

/-- ORACLE: number-theory/triadic_primes.v : nn_gives_i_phase. -/
theorem nn_gives_i_phase : tmul n_prime_2 n_prime_3 = ⟨6, PhI⟩ := rfl

/-- ORACLE: triadic_primes.v : sp_6_NN. -/
def sp_6_NN : TSemiprime := ⟨⟨6, PhI⟩, n_prime_2, n_prime_3, n_prime_2_is_prime,
  n_prime_3_is_prime, nn_gives_i_phase⟩

/-- ORACLE: number-theory/triadic_primes.v : sp_6_NN_species. -/
theorem sp_6_NN_species : sp_species sp_6_NN = SP_NN := rfl

/-- ORACLE: number-theory/triadic_primes.v : same_value_two_semiprime_species. (Under
  `toInt`: `6 = 2·3 = (−2)(−3)`.) -/
theorem same_value_two_semiprime_species :
    sp_6_II.sp_val = sp_6_NN.sp_val ∧ sp_species sp_6_II ≠ sp_species sp_6_NN :=
  ⟨rfl, by decide⟩

/-- ORACLE: number-theory/triadic_primes.v : in_gives_n_phase. -/
theorem in_gives_n_phase : tmul i_prime_2 n_prime_3 = ⟨6, PhN⟩ := rfl

/-- ORACLE: triadic_primes.v : sp_6_IN. -/
def sp_6_IN : TSemiprime := ⟨⟨6, PhN⟩, i_prime_2, n_prime_3, i_prime_2_is_prime,
  n_prime_3_is_prime, in_gives_n_phase⟩

/-- ORACLE: number-theory/triadic_primes.v : sp_6_IN_species. -/
theorem sp_6_IN_species : sp_species sp_6_IN = SP_IN := rfl

/-- ORACLE: number-theory/triadic_primes.v : ni_gives_n_phase. -/
theorem ni_gives_n_phase : tmul n_prime_2 i_prime_3 = ⟨6, PhN⟩ := rfl

/-- ORACLE: triadic_primes.v : sp_6_NI. -/
def sp_6_NI : TSemiprime := ⟨⟨6, PhN⟩, n_prime_2, i_prime_3, n_prime_2_is_prime,
  i_prime_3_is_prime, ni_gives_n_phase⟩

/-- ORACLE: number-theory/triadic_primes.v : sp_6_NI_species. -/
theorem sp_6_NI_species : sp_species sp_6_NI = SP_NI := rfl

/-- ORACLE: number-theory/triadic_primes.v : omega_semiprime. -/
theorem omega_semiprime : tmul tn_omega i_prime_2 = tn_omega := rfl

/-! ## Section 6: the four phase laws -/

/-- ORACLE: number-theory/triadic_primes.v : law1_II_gives_I. -/
theorem law1_II_gives_I (p q : TNum) (hp : p.tph = PhI) (hq : q.tph = PhI) :
    (tmul p q).tph = PhI := by
  simp [tmul, hp, hq, phase_mul]

/-- ORACLE: number-theory/triadic_primes.v : law2_NN_gives_I. -/
theorem law2_NN_gives_I (p q : TNum) (hp : p.tph = PhN) (hq : q.tph = PhN) :
    (tmul p q).tph = PhI := by
  simp [tmul, hp, hq, phase_mul]

/-- ORACLE: number-theory/triadic_primes.v : law3_IN_gives_N. -/
theorem law3_IN_gives_N (p q : TNum) (hp : p.tph = PhI) (hq : q.tph = PhN) :
    (tmul p q).tph = PhN := by
  simp [tmul, hp, hq, phase_mul]

/-- ORACLE: number-theory/triadic_primes.v : law4_NI_gives_N. -/
theorem law4_NI_gives_N (p q : TNum) (hp : p.tph = PhN) (hq : q.tph = PhI) :
    (tmul p q).tph = PhN := by
  simp [tmul, hp, hq, phase_mul]

/-- ORACLE: number-theory/triadic_primes.v : i_semiprime_dual_factorization.
  The bound variable `n` and the hypothesis `n ≥ 4` are unused: the witnesses are always
  `2_I, 2_I, 2_N, 2_N`, so this states one fact about `4`. See
  `i_semiprime_dual_factorization_general`. -/
theorem i_semiprime_dual_factorization (n : ℕ) (_hn : n ≥ 4) :
    ∃ p q r s : TNum,
      t_prime p ∧ p.tph = PhI ∧ t_prime q ∧ q.tph = PhI ∧
      t_prime r ∧ r.tph = PhN ∧ t_prime s ∧ s.tph = PhN ∧
      (tmul p q).tval = (tmul r s).tval ∧ (tmul p q).tph = PhI ∧ (tmul r s).tph = PhI :=
  ⟨i_prime_2, i_prime_2, n_prime_2, n_prime_2, i_prime_2_is_prime, rfl, i_prime_2_is_prime,
    rfl, n_prime_2_is_prime, rfl, n_prime_2_is_prime, rfl, rfl, rfl, rfl⟩

/-- Honest version: every I-phase semiprime `(pq)_I` is both `p_I · q_I` and `p_N · q_N`. -/
theorem i_semiprime_dual_factorization_general (p q : ℕ) :
    tmul ⟨p, PhI⟩ ⟨q, PhI⟩ = ⟨p * q, PhI⟩ ∧ tmul ⟨p, PhN⟩ ⟨q, PhN⟩ = ⟨p * q, PhI⟩ :=
  ⟨rfl, rfl⟩

/-! ## Section 7: counting -/

/-- ORACLE: triadic_primes.v : count_sp_species. The constant `4`; its argument is ignored. -/
def count_sp_species (_n : ℕ) : ℕ := 4

/-- ORACLE: number-theory/triadic_primes.v : four_species_for_6. -/
theorem four_species_for_6 :
    sp_species sp_6_II = SP_II ∧ sp_species sp_6_NN = SP_NN ∧
    sp_species sp_6_IN = SP_IN ∧ sp_species sp_6_NI = SP_NI ∧
    SP_II ≠ SP_NN ∧ SP_II ≠ SP_IN ∧ SP_II ≠ SP_NI ∧
    SP_NN ≠ SP_IN ∧ SP_NN ≠ SP_NI ∧ SP_IN ≠ SP_NI := by
  refine ⟨rfl, rfl, rfl, rfl, ?_⟩
  decide

/-! ## Section 8: phase parity -/

/-- ORACLE: triadic_primes.v : count_n_primes_2. -/
def count_n_primes_2 (p q : TNum) : ℕ :=
  (match p.tph with | PhN => 1 | _ => 0) + (match q.tph with | PhN => 1 | _ => 0)

/-- ORACLE: number-theory/triadic_primes.v : phase_parity_law. (Two factors only; the
  general statement is `phase_prod_eq`.) -/
theorem phase_parity_law (p q : TNum) (hp : p.tph ≠ PhF) (hq : q.tph ≠ PhF) :
    (count_n_primes_2 p q % 2 = 0 → (tmul p q).tph = PhI) ∧
    (count_n_primes_2 p q % 2 = 1 → (tmul p q).tph = PhN) := by
  obtain ⟨m, a⟩ := p
  obtain ⟨n, b⟩ := q
  cases a <;> cases b <;> simp_all [count_n_primes_2, tmul, phase_mul]

/-- ORACLE: number-theory/triadic_primes.v : nn_even_parity. -/
theorem nn_even_parity (p q : TNum) (hp : p.tph = PhN) (hq : q.tph = PhN) :
    count_n_primes_2 p q % 2 = 0 := by
  simp [count_n_primes_2, hp, hq]

/-- ORACLE: number-theory/triadic_primes.v : in_odd_parity. -/
theorem in_odd_parity (p q : TNum) (hp : p.tph = PhI) (hq : q.tph = PhN) :
    count_n_primes_2 p q % 2 = 1 := by
  simp [count_n_primes_2, hp, hq]

/-- Phase of a product of a list of phases. -/
def phase_prod (l : List TPhase) : TPhase := l.foldr phase_mul PhI

/-- The parity law for any number of factors: without `F`, the product phase is `I` iff the
  number of `N`s is even (the sign of a product in `ℤ`). -/
theorem phase_prod_eq (l : List TPhase) (hl : PhF ∉ l) :
    phase_prod l = if Even (l.count PhN) then PhI else PhN := by
  induction l with
  | nil => simp [phase_prod]
  | cons x l ih =>
    simp only [List.mem_cons, not_or] at hl
    have h := ih hl.2
    simp only [phase_prod, List.foldr_cons] at h ⊢
    rw [h]
    cases x
    · by_cases he : Even (l.count PhN) <;> simp [he, phase_mul]
    · by_cases he : Even (l.count PhN) <;>
        simp [Nat.even_add_one, he, phase_mul]
    · exact absurd rfl hl.1

/-! ## Section 9: restricted FTA -/

/-- ORACLE: number-theory/triadic_primes.v : i_semiprime_has_exactly_2_uniform_factorizations.
  Proves only that the II and NN forms both land in phase I and are different; NOT that there
  are exactly two. The primality hypotheses are unused. The count is
  `exactly_two_phase_pairs_give_I`. -/
theorem i_semiprime_has_exactly_2_uniform_factorizations (m n : ℕ) (_hm : nat_prime m)
    (_hn : nat_prime n) :
    (tmul ⟨m, PhI⟩ ⟨n, PhI⟩).tph = PhI ∧ (tmul ⟨m, PhN⟩ ⟨n, PhN⟩).tph = PhI ∧
      (⟨m, PhI⟩ : TNum) ≠ ⟨m, PhN⟩ :=
  ⟨rfl, rfl, by simp⟩

/-- Exactly two phase assignments `(x, y) ∈ {I, N}²` give an I-phase product. -/
theorem exactly_two_phase_pairs_give_I :
    (Finset.univ.filter fun xy : TPhase × TPhase =>
      xy.1 ≠ PhF ∧ xy.2 ≠ PhF ∧ phase_mul xy.1 xy.2 = PhI) = {(PhI, PhI), (PhN, PhN)} := by
  decide

/-! ## Section 10: twins -/

/-- ORACLE: number-theory/triadic_primes.v : phase_twin_product. -/
theorem phase_twin_product (p : ℕ) : (tmul ⟨p, PhI⟩ ⟨p, PhN⟩).tph = PhN := rfl

/-- ORACLE: number-theory/triadic_primes.v : double_phase_twin_i_phase. -/
theorem double_phase_twin_i_phase (p : ℕ) :
    let pt := tmul ⟨p, PhI⟩ ⟨p, PhN⟩
    (tmul pt pt).tph = PhI := rfl

/-- ORACLE: triadic_primes.v : i_twin_3. -/
def i_twin_3 : TNum := ⟨3, PhI⟩
/-- ORACLE: triadic_primes.v : i_twin_5. -/
def i_twin_5 : TNum := ⟨5, PhI⟩
/-- ORACLE: triadic_primes.v : n_twin_5. -/
def n_twin_5 : TNum := ⟨5, PhN⟩

/-- ORACLE: number-theory/triadic_primes.v : i_prime_5_is_prime. (About `i_twin_5`.) -/
theorem i_prime_5_is_prime : t_prime i_twin_5 := (nat_prime_iff 5).2 Nat.prime_five

/-- ORACLE: number-theory/triadic_primes.v : i_twin_product. -/
theorem i_twin_product : tmul i_twin_3 i_twin_5 = ⟨15, PhI⟩ := rfl

/-- ORACLE: number-theory/triadic_primes.v : cross_twin_product. -/
theorem cross_twin_product : tmul i_twin_3 n_twin_5 = ⟨15, PhN⟩ := rfl

end TDLean.NumberTheory.TriadicPrimes

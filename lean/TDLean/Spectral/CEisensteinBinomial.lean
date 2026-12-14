/-
  TDLean.Spectral.CEisensteinBinomial

  ORACLE: spectral-theory/CEisensteinBinomial.v

  WHAT IS PROVED. All 26 Rocq results (lemmas, instances, the ring registration) and the two
  definitions `cnat`, `bterm`.
  * Binomial coefficients (Rocq's Pascal `binomial` = `Nat.choose`, `BitDensity`):
    `binom_S`, `binom_1`, the absorption identity `(k+1) C(n+1,k+1) = (n+1) C(n,k)`
    (`binom_absorb`, mathlib `Nat.add_one_mul_choose_eq`), and `q ∣ C(q,k)` for `q` prime,
    `0 < k < q` (`prime_dvd_binom`, mathlib `Nat.Prime.dvd_choose_self`).
  * `Cyc` (the group ring `ℤ[ω][ℤ/p]`, `CEisensteinCyc`) as a setoid ring under `beq p`:
    `cyc_equiv` (an `Equivalence`), `cyc_ring` (Rocq's `ring_theory` record, transcribed as
    `SRingTheory` with the setoid equality), `cyc_ext` (`ring_eq_ext`, `RingEqExt`), and the
    `Proper` instances `cadd_Proper`, `cmul_Proper`, `copp_Proper`.
  * `cnat c = cemb p (eZ c)` is a semiring map up to `beq` (`cnat_add/_mul/_0/_1`); the `Csum`
    laws (`Csum_nil/_cons/_app_beq/_add/_cmul_l/_seq_cons/_seq_snoc`, `Esum_app`).
  * The binomial theorem `(a+b)^n = Σ_{k ≤ n} C(n,k) a^k b^{n−k}` in `Cyc` (`binom_thm`), with
    the Pascal steps `bterm_zero`, `bterm_split`, `bterm_first`.

  MATHLIB IDENTIFICATION. Every statement here is proved through `CEisensteinCyc.toAMA`, the
  identification of `Cyc / beq` with mathlib's `AddMonoidAlgebra EisQA (ZMod p)`:
  `toAMA_Csum` (list sums), `toAMA_cnat` (`cnat c ↦ (c : ℤ[ω][ℤ/p])`), `toAMA_bterm`, and
  `binom_thm` is mathlib's `add_pow` transported. Beyond Rocq: the setoid `cycSetoid p` and the
  equivalence `quotEquivAMA : Quotient (cycSetoid p) ≃ AddMonoidAlgebra EisQA (ZMod p)`
  — Rocq's "setoid ring" is literally the quotient ring `ℤ[ω][ℤ/p]`.

  FINDINGS. All true as stated, none vacuous. The Rocq section hypothesis `1 ≤ p` is needed
  only by results involving `cmul`/`cpow`; `cnat_add`, `cnat_0`, `cnat_1`, the `Csum` laws
  other than `Csum_cmul_l`, `cyc_equiv`, `copp_Proper` hold for every `p`. Rocq's
  `prime (Z.of_nat q)` is `q.Prime`; `seq 0 n` is `List.range' 0 n`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CEisensteinGaussSum
import TDLean.Spectral.BitDensity
import Mathlib.Data.Nat.Choose.Dvd
import TDLean.Factor.PureUnique

namespace TDLean.Spectral.CEisensteinBinomial

open TDLean.Spectral.CEisenstein TDLean.Spectral.CEisensteinResidue
  TDLean.Spectral.CEisensteinSum TDLean.Spectral.CEisensteinCyc TDLean.Spectral.CEisensteinFermat
  TDLean.Spectral.CEisensteinDiv
open TDLean.Spectral.BitDensity (binomial binomial_eq_choose binom_0_r binom_gt)

/-! ## A. binomial coefficients: `q ∣ C(q,k)` for `0 < k < q` -/

/-- ORACLE: spectral-theory/CEisensteinBinomial.v : binom_S. -/
theorem binom_S (n k : ℕ) : binomial (n + 1) (k + 1) = binomial n k + binomial n (k + 1) := rfl

/-- ORACLE: spectral-theory/CEisensteinBinomial.v : binom_1. -/
theorem binom_1 (n : ℕ) : binomial n 1 = n := by
  rw [binomial_eq_choose, Nat.choose_one_right]

/-- ORACLE: spectral-theory/CEisensteinBinomial.v : binom_absorb.
The absorption identity `(k+1) C(n+1,k+1) = (n+1) C(n,k)` (mathlib `Nat.add_one_mul_choose_eq`). -/
theorem binom_absorb (n k : ℕ) :
    (k + 1) * binomial (n + 1) (k + 1) = (n + 1) * binomial n k := by
  rw [binomial_eq_choose, binomial_eq_choose, Nat.add_one_mul_choose_eq, mul_comm]

/-- ORACLE: spectral-theory/CEisensteinBinomial.v : prime_dvd_binom.
`q ∣ C(q,k)` for `q` prime and `0 < k < q` (mathlib `Nat.Prime.dvd_choose_self`). -/
theorem prime_dvd_binom (q : ℕ) (hq : q.Prime) (k : ℕ) (hk : 0 < k ∧ k < q) :
    q ∣ binomial q k := by
  rw [binomial_eq_choose]
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk.1)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt (Nat.lt_trans hk.1 hk.2))
  have hp : TDLean.Factor.EuclidLoop.IsPrime (m + 1) :=
    ⟨hq.two_le, fun d hd => hq.eq_one_or_self_of_dvd d hd⟩
  rcases TDLean.Factor.Pure.euclid_lemma hp _ _ ⟨Nat.choose m j, (Nat.succ_mul_choose_eq m j).symm⟩
    with h | h
  · exact h
  · exact absurd (Nat.le_of_dvd (Nat.succ_pos j) h) (Nat.not_le_of_lt hk.2)

/-- ORACLE: spectral-theory/CEisensteinBinomial.v : Esum_app. -/
theorem Esum_app (f : ℕ → Eis) (l1 l2 : List ℕ) :
    Esum f (l1 ++ l2) = eadd (Esum f l1) (Esum f l2) := by
  apply toQA_injective
  simp only [toQA_Esum, toQA_eadd, List.map_append, List.sum_append]

/-! ## B. `Cyc` as a setoid ring -/

/-- Rocq's `Ring_theory.ring_theory` record for a setoid equality `req`, field by field. -/
structure SRingTheory {R : Type*} (r0 r1 : R) (radd rmul rsub : R → R → R) (ropp : R → R)
    (req : R → R → Prop) : Prop where
  Radd_0_l : ∀ x, req (radd r0 x) x
  Radd_comm : ∀ x y, req (radd x y) (radd y x)
  Radd_assoc : ∀ x y z, req (radd x (radd y z)) (radd (radd x y) z)
  Rmul_1_l : ∀ x, req (rmul r1 x) x
  Rmul_comm : ∀ x y, req (rmul x y) (rmul y x)
  Rmul_assoc : ∀ x y z, req (rmul x (rmul y z)) (rmul (rmul x y) z)
  Rdistr_l : ∀ x y z, req (rmul (radd x y) z) (radd (rmul x z) (rmul y z))
  Rsub_def : ∀ x y, req (rsub x y) (radd x (ropp y))
  Ropp_def : ∀ x, req (radd x (ropp x)) r0

/-- Rocq's `Ring_theory.ring_eq_ext`: the operations respect `req`. -/
structure RingEqExt {R : Type*} (radd rmul : R → R → R) (ropp : R → R)
    (req : R → R → Prop) : Prop where
  Radd_ext : ∀ x x', req x x' → ∀ y y', req y y' → req (radd x y) (radd x' y')
  Rmul_ext : ∀ x x', req x x' → ∀ y y', req y y' → req (rmul x y) (rmul x' y')
  Ropp_ext : ∀ x x', req x x' → req (ropp x) (ropp x')

variable {p : ℕ}

/-- ORACLE: spectral-theory/CEisensteinBinomial.v : cyc_equiv. `beq p` is an equivalence. -/
theorem cyc_equiv : Equivalence (beq p) :=
  ⟨beq_refl, fun h => beq_sym _ _ h, fun h1 h2 => beq_trans _ _ _ h1 h2⟩

/-- ORACLE: spectral-theory/CEisensteinBinomial.v : cyc_ring.
`Cyc` with `czero, cone, cadd, cmul, csub, copp` is a commutative ring up to `beq p`. -/
theorem cyc_ring (hp1 : 1 ≤ p) : SRingTheory czero (cone p) cadd (cmul p) csub copp (beq p) := by
  haveI : NeZero p := ⟨by omega⟩
  refine ⟨fun x => ?_, fun x y => ?_, fun x y z => ?_, fun x => ?_, fun x y => ?_,
    fun x y z => ?_, fun x y z => ?_, fun x y => csub_spec x y, fun x => ?_⟩ <;>
  simp only [beq_iff_toAMA, toAMA_cadd, toAMA_czero, toAMA_cone, toAMA_cmul, toAMA_copp] <;>
  ring

/-- ORACLE: spectral-theory/CEisensteinBinomial.v : cyc_ext. -/
theorem cyc_ext (hp1 : 1 ≤ p) : RingEqExt cadd (cmul p) copp (beq p) :=
  ⟨fun _ _ hx _ _ hy => beq_cadd _ _ _ _ hx hy, fun _ _ hx _ _ hy => beq_cmul hp1 _ _ _ _ hx hy,
    fun _ _ hx => beq_copp _ _ hx⟩

variable (p) in
/-- ORACLE: spectral-theory/CEisensteinBinomial.v : cnat. Naturals in the group ring. -/
def cnat (c : ℕ) : Cyc := cemb p (eZ (c : ℤ))

/-- ORACLE: spectral-theory/CEisensteinBinomial.v : cnat_add. -/
theorem cnat_add (a b : ℕ) : beq p (cnat p (a + b)) (cadd (cnat p a) (cnat p b)) := by
  rw [cnat, Nat.cast_add, ← CEisensteinNormJ.eZ_add]; exact cemb_add _ _

/-- `cnat c` is the natural number `c` of mathlib's group ring. -/
theorem toAMA_cnat [NeZero p] (c : ℕ) :
    toAMA p (cnat p c) = (c : AddMonoidAlgebra EisQA (ZMod p)) := by
  rw [cnat, toAMA_cemb, toQA_eZ, AddMonoidAlgebra.natCast_def]; push_cast; rfl

/-- ORACLE: spectral-theory/CEisensteinBinomial.v : cnat_mul. -/
theorem cnat_mul (hp1 : 1 ≤ p) (a b : ℕ) :
    beq p (cnat p (a * b)) (cmul p (cnat p a) (cnat p b)) := by
  haveI : NeZero p := ⟨by omega⟩
  rw [beq_iff_toAMA, toAMA_cmul, toAMA_cnat, toAMA_cnat, toAMA_cnat, Nat.cast_mul]

/-- ORACLE: spectral-theory/CEisensteinBinomial.v : cnat_0. -/
theorem cnat_0 : beq p (cnat p 0) czero := fun _ _ => by
  simp only [cnat, cemb, cscale, czero]; apply toQA_injective; simp [toQA_emul, toQA_eZ, toQA_ezero]

/-- ORACLE: spectral-theory/CEisensteinBinomial.v : cnat_1. -/
theorem cnat_1 : beq p (cnat p 1) (cone p) := fun _ _ => by
  simp only [cnat, cemb, cscale]; apply toQA_injective; simp [toQA_emul, toQA_eZ]

/-! ## C. sums of ring elements -/

/-- ORACLE: spectral-theory/CEisensteinBinomial.v : Csum_nil. -/
theorem Csum_nil (F : ℕ → Cyc) : Csum F [] = czero := rfl

/-- ORACLE: spectral-theory/CEisensteinBinomial.v : Csum_cons. -/
theorem Csum_cons (F : ℕ → Cyc) (x : ℕ) (l : List ℕ) : Csum F (x :: l) = cadd (F x) (Csum F l) :=
  rfl

/-- `Csum` is the list sum in mathlib's group ring. -/
theorem toAMA_Csum [NeZero p] (F : ℕ → Cyc) (l : List ℕ) :
    toAMA p (Csum F l) = (l.map fun k => toAMA p (F k)).sum := by
  induction l with
  | nil => rw [Csum_nil, toAMA_czero, List.map_nil, List.sum_nil]
  | cons x l ih => rw [Csum_cons, toAMA_cadd, ih, List.map_cons, List.sum_cons]

/-- ORACLE: spectral-theory/CEisensteinBinomial.v : Csum_app_beq. -/
theorem Csum_app_beq (F : ℕ → Cyc) (l1 l2 : List ℕ) :
    beq p (Csum F (l1 ++ l2)) (cadd (Csum F l1) (Csum F l2)) := fun _ _ => Esum_app _ _ _

/-- ORACLE: spectral-theory/CEisensteinBinomial.v : Csum_add. -/
theorem Csum_add (F G : ℕ → Cyc) (l : List ℕ) :
    beq p (Csum (fun k => cadd (F k) (G k)) l) (cadd (Csum F l) (Csum G l)) := fun _ _ =>
  CEisensteinNormJ.Esum_add _ _ _

/-- ORACLE: spectral-theory/CEisensteinBinomial.v : Csum_cmul_l. -/
theorem Csum_cmul_l (hp1 : 1 ≤ p) (f : Cyc) (G : ℕ → Cyc) (l : List ℕ) :
    beq p (cmul p f (Csum G l)) (Csum (fun k => cmul p f (G k)) l) := by
  haveI : NeZero p := ⟨by omega⟩
  rw [beq_iff_toAMA, toAMA_cmul, toAMA_Csum, toAMA_Csum]
  simp only [toAMA_cmul]
  rw [List.sum_map_mul_left]

/-- ORACLE: spectral-theory/CEisensteinBinomial.v : Csum_seq_cons. -/
theorem Csum_seq_cons (F : ℕ → Cyc) (m : ℕ) :
    beq p (Csum F (List.range' 0 (m + 1)))
      (cadd (F 0) (Csum (fun j => F (j + 1)) (List.range' 0 m))) := fun u _ => by
  rw [List.range'_succ, Csum_cons]
  simp only [cadd, Csum]
  congr 1
  rw [CEisensteinCyc.Esum_comp (fun k => F k u) (· + 1)]
  congr 1
  simp [List.range'_eq_map_range, Nat.add_comm]

/-- ORACLE: spectral-theory/CEisensteinBinomial.v : Csum_seq_snoc. -/
theorem Csum_seq_snoc (F : ℕ → Cyc) (m : ℕ) :
    beq p (Csum F (List.range' 0 (m + 1))) (cadd (Csum F (List.range' 0 m)) (F m)) := by
  intro u hu
  rw [List.range'_concat, Csum_app_beq F _ _ u hu]
  simp only [cadd, Csum, Esum_cons, Esum_nil, zero_add]
  congr 1
  apply toQA_injective; simp [toQA_eadd, toQA_ezero]

/-- ORACLE: spectral-theory/CEisensteinBinomial.v : cadd_Proper. -/
theorem cadd_Proper (f f' g g' : Cyc) (h1 : beq p f f') (h2 : beq p g g') :
    beq p (cadd f g) (cadd f' g') := beq_cadd _ _ _ _ h1 h2

/-- ORACLE: spectral-theory/CEisensteinBinomial.v : cmul_Proper. -/
theorem cmul_Proper (hp1 : 1 ≤ p) (f f' g g' : Cyc) (h1 : beq p f f') (h2 : beq p g g') :
    beq p (cmul p f g) (cmul p f' g') := beq_cmul hp1 _ _ _ _ h1 h2

/-- ORACLE: spectral-theory/CEisensteinBinomial.v : copp_Proper. -/
theorem copp_Proper (f f' : Cyc) (h : beq p f f') : beq p (copp f) (copp f') := beq_copp _ _ h

/-! ## D. the binomial theorem -/

variable (p) in
/-- ORACLE: spectral-theory/CEisensteinBinomial.v : bterm. `C(m,k) a^k b^{m−k}`. -/
def bterm (a b : Cyc) (m k : ℕ) : Cyc :=
  cmul p (cnat p (binomial m k)) (cmul p (cpow p a k) (cpow p b (m - k)))

theorem toAMA_bterm [NeZero p] (a b : Cyc) (m k : ℕ) :
    toAMA p (bterm p a b m k) = (m.choose k : AddMonoidAlgebra EisQA (ZMod p)) *
      (toAMA p a ^ k * toAMA p b ^ (m - k)) := by
  rw [bterm, toAMA_cmul, toAMA_cnat, binomial_eq_choose, toAMA_cmul, toAMA_cpow, toAMA_cpow]

/-- ORACLE: spectral-theory/CEisensteinBinomial.v : bterm_zero. -/
theorem bterm_zero (hp1 : 1 ≤ p) (a b : Cyc) (n j : ℕ) (hj : n < j) :
    beq p (bterm p a b n j) czero := by
  haveI : NeZero p := ⟨by omega⟩
  rw [beq_iff_toAMA, toAMA_bterm, toAMA_czero, Nat.choose_eq_zero_of_lt hj, Nat.cast_zero,
    zero_mul]

/-- ORACLE: spectral-theory/CEisensteinBinomial.v : bterm_split. Pascal's rule. -/
theorem bterm_split (hp1 : 1 ≤ p) (a b : Cyc) (n j : ℕ) (hj : j ≤ n) :
    beq p (bterm p a b (n + 1) (j + 1))
      (cadd (cmul p a (bterm p a b n j)) (cmul p b (bterm p a b n (j + 1)))) := by
  haveI : NeZero p := ⟨by omega⟩
  rw [beq_iff_toAMA, toAMA_cadd, toAMA_cmul, toAMA_cmul, toAMA_bterm, toAMA_bterm, toAMA_bterm,
    Nat.choose_succ_succ, Nat.cast_add, Nat.add_sub_add_right]
  rcases hj.lt_or_eq with h | rfl
  · obtain ⟨d, rfl⟩ : ∃ d, n = j + 1 + d := ⟨n - (j + 1), by omega⟩
    rw [show j + 1 + d - j = d + 1 by omega, show j + 1 + d - (j + 1) = d by omega]
    ring
  · rw [Nat.choose_succ_self, Nat.sub_self]; push_cast; ring

/-- ORACLE: spectral-theory/CEisensteinBinomial.v : bterm_first. -/
theorem bterm_first (hp1 : 1 ≤ p) (a b : Cyc) (n : ℕ) :
    beq p (bterm p a b (n + 1) 0) (cmul p b (bterm p a b n 0)) := by
  haveI : NeZero p := ⟨by omega⟩
  rw [beq_iff_toAMA, toAMA_cmul, toAMA_bterm, toAMA_bterm]
  simp only [Nat.choose_zero_right, Nat.sub_zero, pow_zero, pow_succ]
  ring

theorem list_range_sum {M : Type*} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    ((List.range' 0 n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range'_concat, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- ORACLE: spectral-theory/CEisensteinBinomial.v : binom_thm.
**The binomial theorem in `Cyc`**: `(a+b)^n = Σ_{k ≤ n} C(n,k) a^k b^{n−k}` up to `beq p`;
mathlib's `add_pow` transported along `toAMA`. -/
theorem binom_thm (hp1 : 1 ≤ p) (a b : Cyc) (n : ℕ) :
    beq p (cpow p (cadd a b) n) (Csum (bterm p a b n) (List.range' 0 (n + 1))) := by
  haveI : NeZero p := ⟨by omega⟩
  rw [beq_iff_toAMA, toAMA_cpow, toAMA_cadd, toAMA_Csum, list_range_sum, add_pow]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [toAMA_bterm]; ring

/-! ## Beyond Rocq: the setoid ring is the quotient `ℤ[ω][ℤ/p]` -/

variable (p) in
/-- `beq p` as a `Setoid` on `Cyc`. -/
def cycSetoid : Setoid Cyc := ⟨beq p, cyc_equiv⟩

/-- **`Cyc / beq ≃ ℤ[ω][ZMod p]`**, induced by `toAMA`. -/
noncomputable def quotEquivAMA [NeZero p] :
    Quotient (cycSetoid p) ≃ AddMonoidAlgebra EisQA (ZMod p) :=
  Equiv.ofBijective (Quotient.lift (toAMA p) fun _ _ h => (beq_iff_toAMA _ _).1 h)
    ⟨fun x y => Quotient.inductionOn₂ x y fun _ _ h => Quotient.sound ((beq_iff_toAMA _ _).2 h),
      fun y => let ⟨f, hf⟩ := toAMA_surjective y; ⟨⟦f⟧, hf⟩⟩

theorem quotEquivAMA_mk [NeZero p] (f : Cyc) :
    quotEquivAMA (p := p) ⟦f⟧ = toAMA p f := rfl

end TDLean.Spectral.CEisensteinBinomial

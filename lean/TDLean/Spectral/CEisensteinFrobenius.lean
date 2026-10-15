/-
  TDLean.Spectral.CEisensteinFrobenius

  ORACLE: spectral-theory/CEisensteinFrobenius.v

  WHAT IS PROVED. All 20 Rocq lemmas/theorems, the four section instances (`cyc_equiv'`,
  `cadd_Proper'`, `cmul_Proper'`, `copp_Proper'`) and the definitions `ccong`, `cmono`, `dq`.
  In the group ring `Cyc = ℤ[ω][ℤ/p]` (`CEisensteinCyc`, `1 ≤ p`):
  * `ccong d f g`: coefficientwise congruence mod `d` (on indices `< p`); an equivalence
    compatible with `+` (`ccong_refl/_sym/_trans/_cadd/_of_beq/_weaken`);
  * monomials `cmono c t = c·xᵗ`: `cdelta_mul`, `cmono_mul` (exponents add mod `p`),
    `cmono_pow` (`(c xᵗ)^k = c^k x^{tk mod p}`), and `monomial_decomp` (`f = Σ_t f(t) xᵗ`);
  * for a prime `q`: the freshman's dream `(a+b)^q ≡ a^q + b^q (mod q)` (`frob_add`), its
    list version (`frob_Csum`), and **the Frobenius** `f^q ≡ Σ_t f(t)^q x^{tq mod p} (mod q)`
    (`frob_pow`).

  MATHLIB IDENTIFICATIONS (through `CEisensteinCyc.toAMA : Cyc → AddMonoidAlgebra EisQA (ZMod p)`,
  `beq` = equality, `CEisensteinCyc.beq_iff_toAMA`).
  * `ccong_iff`: `ccong d f g ↔ ∀ x, toQA d ∣ (toAMA f − toAMA g) x`.
  * `ccong_eZ_iff`: for `d = q ∈ ℕ`, `ccong` is divisibility by `q` in `ℤ[ω][ZMod p]`, and
    `ccong_eZ_iff_mk`: equality in the quotient ring `ℤ[ω][ZMod p] ⧸ (q)`.
  * `toAMA_cmono`: `cmono c t ↦ single t c`; `cmono_pow` is `AddMonoidAlgebra.single_pow`,
    `monomial_decomp` is `Finsupp.univ_sum_single`, `frob_add` is `add_pow_prime_eq'`.
  * Beyond Rocq: `frob_AMA`, the Frobenius for every `x : ℤ[ω][ZMod p]`:
    `q ∣ x^q − Σ_t single (t q) (x t ^ q)`.

  FINDINGS. All true as stated, none vacuous. Several Rocq hypotheses are not needed:
  `cdelta_mul`, `cmono_mul` hold without `a, b < p`; `madd_mulmod` without `t < p` (and any
  `p`); `cmono_pow` without `t < p`; `ccong_cnat_mul` and the `ccong` lemmas for every `p`
  (for `p = 0` `ccong` is trivially true). Rocq's `Add Ring CycR2` is the registration of
  `CEisensteinBinomial.cyc_ring` (no separate Lean counterpart). Note `q = p` is allowed; then
  every exponent `tq mod p` is `0`. Rocq's `prime (Z.of_nat q)` is `q.Prime`; `seq 0 p` is
  `List.range' 0 p`.

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.ZmodPStar
import TDLean.Spectral.BitDensity
import TDLean.Spectral.CEisensteinBinomial
import TDLean.Spectral.CEisensteinCycQuot
import TDLean.Spectral.CEisensteinJacobi
import TDLean.Spectral.CEisensteinNormJ
import TDLean.Spectral.CEisensteinCubicFun
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.BigOperators.Finsupp.Basic

namespace TDLean.Spectral.CEisensteinFrobenius

open TDLean.Spectral.CEisenstein TDLean.Spectral.CEisensteinDiv TDLean.Spectral.CEisensteinGcd
  TDLean.Spectral.CEisensteinResidue TDLean.Spectral.CEisensteinFermat
  TDLean.Spectral.CEisensteinSum TDLean.Spectral.CEisensteinCyc TDLean.Spectral.CycIndex
open TDLean.Spectral.CEisensteinUnits (edvd edvd_iff_dvd)
open TDLean.Spectral.BitDensity (binomial binomial_eq_choose)
open TDLean.Spectral.CEisensteinBinomial (cnat toAMA_cnat list_range_sum SRingTheory RingEqExt)

/-- The freshman's dream in any commutative ring: `q ∣ (x+y)^q − (x^q + y^q)`. -/
theorem natCast_dvd_add_pow_sub {R : Type*} [CommRing R] {q : ℕ} (hq : q.Prime) (x y : R) :
    (q : R) ∣ (x + y) ^ q - (x ^ q + y ^ q) := by
  rw [add_pow_prime_eq' hq x y, add_sub_cancel_left]
  exact dvd_mul_right _ _

/-- The freshman's dream for a list sum. -/
theorem natCast_dvd_list_sum_pow_sub {R : Type*} [CommRing R] {q : ℕ} (hq : q.Prime)
    (l : List R) : (q : R) ∣ l.sum ^ q - (l.map (· ^ q)).sum := by
  induction l with
  | nil => simp [zero_pow hq.ne_zero]
  | cons x l ih =>
    rw [List.sum_cons, List.map_cons, List.sum_cons]
    have e : (x + l.sum) ^ q - (x ^ q + (l.map (· ^ q)).sum) =
        ((x + l.sum) ^ q - (x ^ q + l.sum ^ q)) + (l.sum ^ q - (l.map (· ^ q)).sum) := by ring
    rw [e]
    exact dvd_add (natCast_dvd_add_pow_sub hq _ _) ih

/-- The freshman's dream for a `Finset` sum. -/
theorem natCast_dvd_sum_pow_sub {R ι : Type*} [CommRing R] {q : ℕ} (hq : q.Prime)
    (s : Finset ι) (f : ι → R) : (q : R) ∣ (∑ i ∈ s, f i) ^ q - ∑ i ∈ s, f i ^ q := by
  have h := natCast_dvd_list_sum_pow_sub hq (s.toList.map f)
  rwa [List.map_map, Finset.sum_map_toList, Finset.sum_map_toList] at h

/-- ORACLE: spectral-theory/CEisensteinFrobenius.v : Esum_dvd. -/
theorem Esum_dvd (d : Eis) (f : ℕ → Eis) (l : List ℕ) (h : ∀ x ∈ l, edvd d (f x)) :
    edvd d (Esum f l) := by
  rw [edvd_iff_dvd, toQA_Esum]
  refine List.dvd_sum fun y hy => ?_
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  exact (edvd_iff_dvd _ _).1 (h x hx)

variable {p : ℕ}

/-- ORACLE: spectral-theory/CEisensteinFrobenius.v : cyc_equiv'. -/
theorem cyc_equiv' : Equivalence (beq p) := CEisensteinBinomial.cyc_equiv

/-- ORACLE: spectral-theory/CEisensteinFrobenius.v : cadd_Proper'. -/
theorem cadd_Proper' (f f' g g' : Cyc) (h1 : beq p f f') (h2 : beq p g g') :
    beq p (cadd f g) (cadd f' g') := beq_cadd _ _ _ _ h1 h2

/-- ORACLE: spectral-theory/CEisensteinFrobenius.v : cmul_Proper'. -/
theorem cmul_Proper' (hp1 : 1 ≤ p) (f f' g g' : Cyc) (h1 : beq p f f') (h2 : beq p g g') :
    beq p (cmul p f g) (cmul p f' g') := beq_cmul hp1 _ _ _ _ h1 h2

/-- ORACLE: spectral-theory/CEisensteinFrobenius.v : copp_Proper'. -/
theorem copp_Proper' (f f' : Cyc) (h : beq p f f') : beq p (copp f) (copp f') := beq_copp _ _ h

/-! ## A. congruence of group-ring elements modulo a coefficient -/

variable (p) in
/-- ORACLE: spectral-theory/CEisensteinFrobenius.v : ccong. `f ≡ g (mod d)` coefficientwise. -/
def ccong (d : Eis) (f g : Cyc) : Prop := ∀ u, u < p → edvd d (esub (f u) (g u))

theorem AMA_sub_apply (f g : AddMonoidAlgebra EisQA (ZMod p)) (x : ZMod p) :
    (f - g) x = f x - g x := rfl

theorem AMA_nsmul_apply (n : ℕ) (f : AddMonoidAlgebra EisQA (ZMod p)) (x : ZMod p) :
    (n • f) x = n • f x := rfl

theorem ccong_pt (d : Eis) (f g : Cyc) :
    ccong p d f g ↔ ∀ u, u < p → toQA d ∣ toQA (f u) - toQA (g u) := by
  simp only [ccong, edvd_iff_dvd, toQA_esub]

/-- **`ccong` in mathlib's group ring**: `d` divides every coefficient of `f − g`. -/
theorem ccong_iff [NeZero p] (d : Eis) (f g : Cyc) :
    ccong p d f g ↔ ∀ x : ZMod p, toQA d ∣ (toAMA p f - toAMA p g) x := by
  rw [ccong_pt]
  constructor
  · intro h x
    rw [AMA_sub_apply, toAMA_apply, toAMA_apply]
    exact h _ (ZMod.val_lt x)
  · intro h u hu
    have := h (u : ZMod p)
    rwa [AMA_sub_apply, toAMA_apply, toAMA_apply, ZMod.val_natCast,
      Nat.mod_eq_of_lt hu] at this

/-- **`ccong` modulo a rational integer `q` is divisibility by `q` in `ℤ[ω][ZMod p]`.** -/
theorem ccong_eZ_iff [NeZero p] (q : ℕ) (f g : Cyc) :
    ccong p (eZ (q : ℤ)) f g ↔
      (q : AddMonoidAlgebra EisQA (ZMod p)) ∣ toAMA p f - toAMA p g := by
  rw [ccong_iff, toQA_eZ, Int.cast_natCast]
  constructor
  · intro h
    choose c hc using h
    refine ⟨Finsupp.equivFunOnFinite.symm c, ?_⟩
    rw [← nsmul_eq_mul]
    refine AddMonoidAlgebra.ext fun x => ?_
    rw [AMA_nsmul_apply, nsmul_eq_mul, hc x]; rfl
  · rintro ⟨h, hh⟩ x
    rw [hh, ← nsmul_eq_mul, AMA_nsmul_apply, nsmul_eq_mul]
    exact dvd_mul_right _ _

/-- `ccong` modulo `q` is equality in the quotient ring `ℤ[ω][ZMod p] ⧸ (q)`. -/
theorem ccong_eZ_iff_mk [NeZero p] (q : ℕ) (f g : Cyc) :
    ccong p (eZ (q : ℤ)) f g ↔
      Ideal.Quotient.mk (Ideal.span {(q : AddMonoidAlgebra EisQA (ZMod p))}) (toAMA p f) =
        Ideal.Quotient.mk _ (toAMA p g) := by
  rw [ccong_eZ_iff, Ideal.Quotient.eq, Ideal.mem_span_singleton]

/-- ORACLE: spectral-theory/CEisensteinFrobenius.v : ccong_refl. -/
theorem ccong_refl (d : Eis) (f : Cyc) : ccong p d f f := by
  rw [ccong_pt]; intro u _; rw [sub_self]; exact dvd_zero _

/-- ORACLE: spectral-theory/CEisensteinFrobenius.v : ccong_of_beq. -/
theorem ccong_of_beq (d : Eis) (f g : Cyc) (h : beq p f g) : ccong p d f g := by
  rw [ccong_pt]; intro u hu; rw [h u hu, sub_self]; exact dvd_zero _

/-- ORACLE: spectral-theory/CEisensteinFrobenius.v : ccong_sym. -/
theorem ccong_sym (d : Eis) (f g : Cyc) (h : ccong p d f g) : ccong p d g f := by
  rw [ccong_pt] at *; intro u hu; rw [← dvd_neg, neg_sub]; exact h u hu

/-- ORACLE: spectral-theory/CEisensteinFrobenius.v : ccong_trans. -/
theorem ccong_trans (d : Eis) (f g h : Cyc) (h1 : ccong p d f g) (h2 : ccong p d g h) :
    ccong p d f h := by
  rw [ccong_pt] at *; intro u hu
  rw [← sub_add_sub_cancel _ (toQA (g u))]; exact dvd_add (h1 u hu) (h2 u hu)

/-- ORACLE: spectral-theory/CEisensteinFrobenius.v : ccong_cadd. -/
theorem ccong_cadd (d : Eis) (f f' g g' : Cyc) (h1 : ccong p d f f') (h2 : ccong p d g g') :
    ccong p d (cadd f g) (cadd f' g') := by
  rw [ccong_pt] at *; intro u hu
  simp only [cadd, toQA_eadd]
  convert dvd_add (h1 u hu) (h2 u hu) using 1; ring

/-- ORACLE: spectral-theory/CEisensteinFrobenius.v : ccong_weaken. -/
theorem ccong_weaken (d d' : Eis) (f g : Cyc) (hd : edvd d' d) (h : ccong p d f g) :
    ccong p d' f g := fun u hu => CEisensteinUnits.edvd_trans d' d _ hd (h u hu)

/-! ## B. monomials -/

/-- ORACLE: spectral-theory/CEisensteinFrobenius.v : madd_msub_l. -/
theorem madd_msub_l (hp1 : 1 ≤ p) (n a : ℕ) (hn : n < p) (ha : a < p) :
    madd p a (msub p n a) = n :=
  eq_of_cast_eq (madd_lt p hp1 _ _) hn (by rw [cast_madd, cast_msub p n a ha.le]; ring)

/-- ORACLE: spectral-theory/CEisensteinFrobenius.v : cpow_czero. -/
theorem cpow_czero (hp1 : 1 ≤ p) (k : ℕ) (hk : 1 ≤ k) : beq p (cpow p czero k) czero := by
  haveI : NeZero p := ⟨by omega⟩
  rw [beq_iff_toAMA, toAMA_cpow, toAMA_czero, zero_pow (by omega)]

variable (p) in
/-- ORACLE: spectral-theory/CEisensteinFrobenius.v : cmono. The monomial `c·xᵗ`. -/
def cmono (c : Eis) (t : ℕ) : Cyc := cscale c (cdelta p t)

/-- `cmono c t` is mathlib's `single t c`. -/
theorem toAMA_cmono [NeZero p] (c : Eis) (t : ℕ) :
    toAMA p (cmono p c t) = AddMonoidAlgebra.single (t : ZMod p) (toQA c) := by
  rw [cmono, toAMA_cscale, toAMA_cdelta, AddMonoidAlgebra.single_mul_single, zero_add, mul_one]

/-- ORACLE: spectral-theory/CEisensteinFrobenius.v : cdelta_mul. (Holds without `a, b < p`.) -/
theorem cdelta_mul (hp1 : 1 ≤ p) (a b : ℕ) :
    beq p (cmul p (cdelta p a) (cdelta p b)) (cdelta p (madd p a b)) := by
  haveI : NeZero p := ⟨by omega⟩
  rw [beq_iff_toAMA, toAMA_cmul, toAMA_cdelta, toAMA_cdelta, toAMA_cdelta,
    AddMonoidAlgebra.single_mul_single, cast_madd, mul_one]

/-- ORACLE: spectral-theory/CEisensteinFrobenius.v : cmono_mul. (Holds without `a, b < p`.) -/
theorem cmono_mul (hp1 : 1 ≤ p) (c1 c2 : Eis) (a b : ℕ) :
    beq p (cmul p (cmono p c1 a) (cmono p c2 b)) (cmono p (emul c1 c2) (madd p a b)) := by
  haveI : NeZero p := ⟨by omega⟩
  rw [beq_iff_toAMA, toAMA_cmul, toAMA_cmono, toAMA_cmono, toAMA_cmono,
    AddMonoidAlgebra.single_mul_single, cast_madd, toQA_emul]

/-- ORACLE: spectral-theory/CEisensteinFrobenius.v : madd_mulmod.
(Holds for every `p` and `t`.) -/
theorem madd_mulmod (t k : ℕ) : madd p t ((t * k) % p) = (t * (k + 1)) % p := by
  rw [madd, Nat.add_mod_mod]; ring_nf

/-- ORACLE: spectral-theory/CEisensteinFrobenius.v : cmono_pow.
`(c xᵗ)^k = c^k x^{tk mod p}` (mathlib `AddMonoidAlgebra.single_pow`; no need for `t < p`). -/
theorem cmono_pow (hp1 : 1 ≤ p) (c : Eis) (t k : ℕ) :
    beq p (cpow p (cmono p c t) k) (cmono p (epow c k) ((t * k) % p)) := by
  haveI : NeZero p := ⟨by omega⟩
  rw [beq_iff_toAMA, toAMA_cpow, toAMA_cmono, toAMA_cmono, AddMonoidAlgebra.single_pow,
    toQA_epow, ZMod.natCast_mod, nsmul_eq_mul, Nat.cast_mul, mul_comm]

/-- A list sum over `seq 0 p` is a sum over `ZMod p` (any additive monoid). -/
theorem sum_range'_eq' {M : Type*} [AddCommMonoid M] [NeZero p] (F : ℕ → M) :
    ((List.range' 0 p).map F).sum = ∑ x : ZMod p, F x.val := by
  rw [← List.sum_toFinset _ List.nodup_range']
  have hfs : (List.range' 0 p).toFinset = Finset.range p := by
    ext k; simp [List.mem_range'_1]
  rw [hfs]
  refine Finset.sum_nbij' (fun n : ℕ => (n : ZMod p)) ZMod.val (by simp)
    (fun x _ => Finset.mem_range.2 (ZMod.val_lt x)) (fun n hn => ?_)
    (fun x _ => ZMod.natCast_zmod_val x) (fun n hn => ?_)
  · rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.1 hn)]
  · rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.1 hn)]

/-- `toAMA (Σ_t cmono (F t) (G t)) = Σ_x single (G x) (F x)` over `seq 0 p`. -/
theorem toAMA_Csum_cmono [NeZero p] (F : ℕ → Eis) (G : ℕ → ℕ) :
    toAMA p (Csum (fun t => cmono p (F t) (G t)) (List.range' 0 p)) =
      ∑ x : ZMod p, AddMonoidAlgebra.single ((G x.val : ℕ) : ZMod p) (toQA (F x.val)) := by
  rw [CEisensteinBinomial.toAMA_Csum, sum_range'_eq']
  simp only [toAMA_cmono]

/-- ORACLE: spectral-theory/CEisensteinFrobenius.v : monomial_decomp.
`f = Σ_{t < p} f(t) xᵗ` (mathlib `Finsupp.univ_sum_single`). -/
theorem monomial_decomp (hp1 : 1 ≤ p) (f : Cyc) :
    beq p f (Csum (fun t => cmono p (f t) t) (List.range' 0 p)) := by
  haveI : NeZero p := ⟨by omega⟩
  rw [beq_iff_toAMA, toAMA_Csum_cmono (G := fun t => t)]
  conv_lhs => rw [← Finsupp.univ_sum_single (toAMA p f)]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [ZMod.natCast_zmod_val, toAMA_apply]

/-! ## C. the freshman's dream -/

section Frob

variable {q : ℕ}

/-- ORACLE: spectral-theory/CEisensteinFrobenius.v : Hq2. -/
theorem Hq2 (hq : q.Prime) : 2 ≤ q := hq.two_le

/-- ORACLE: spectral-theory/CEisensteinFrobenius.v : dq. `C(q,k) / q`. -/
def dq (q k : ℕ) : ℕ := binomial q k / q

/-- ORACLE: spectral-theory/CEisensteinFrobenius.v : dq_spec. -/
theorem dq_spec (hq : q.Prime) (k : ℕ) (hk : 0 < k ∧ k < q) : binomial q k = q * dq q k := by
  obtain ⟨c, hc⟩ := CEisensteinBinomial.prime_dvd_binom q hq k hk
  rw [dq, hc, Nat.mul_div_cancel_left _ hq.pos]

/-- ORACLE: spectral-theory/CEisensteinFrobenius.v : ccong_cnat_mul. (Every `p`.) -/
theorem ccong_cnat_mul (Y : Cyc) : ccong p (eZ (q : ℤ)) (cmul p (cnat p q) Y) czero := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · intro u hu; omega
  haveI : NeZero p := ⟨hp.ne'⟩
  rw [ccong_eZ_iff, toAMA_cmul, toAMA_cnat, toAMA_czero, sub_zero]
  exact dvd_mul_right _ _

/-- ORACLE: spectral-theory/CEisensteinFrobenius.v : frob_add.
`(a+b)^q ≡ a^q + b^q (mod q)` in `ℤ[ω][ℤ/p]`. -/
theorem frob_add (hp1 : 1 ≤ p) (hq : q.Prime) (a b : Cyc) :
    ccong p (eZ (q : ℤ)) (cpow p (cadd a b) q) (cadd (cpow p a q) (cpow p b q)) := by
  haveI : NeZero p := ⟨by omega⟩
  rw [ccong_eZ_iff, toAMA_cpow, toAMA_cadd, toAMA_cadd, toAMA_cpow, toAMA_cpow]
  exact natCast_dvd_add_pow_sub hq _ _

/-- ORACLE: spectral-theory/CEisensteinFrobenius.v : frob_Csum.
`(Σ_l F)^q ≡ Σ_l F^q (mod q)`. -/
theorem frob_Csum (hp1 : 1 ≤ p) (hq : q.Prime) (F : ℕ → Cyc) (l : List ℕ) :
    ccong p (eZ (q : ℤ)) (cpow p (Csum F l) q) (Csum (fun k => cpow p (F k) q) l) := by
  haveI : NeZero p := ⟨by omega⟩
  rw [ccong_eZ_iff, toAMA_cpow, CEisensteinBinomial.toAMA_Csum,
    CEisensteinBinomial.toAMA_Csum]
  simp only [toAMA_cpow]
  have h := natCast_dvd_list_sum_pow_sub hq (l.map fun k => toAMA p (F k))
  rwa [List.map_map] at h

/-- ORACLE: spectral-theory/CEisensteinFrobenius.v : frob_pow.
**The Frobenius on the group ring**: `f^q ≡ Σ_t f(t)^q x^{tq mod p} (mod q)`. -/
theorem frob_pow (hp1 : 1 ≤ p) (hq : q.Prime) (f : Cyc) :
    ccong p (eZ (q : ℤ)) (cpow p f q)
      (Csum (fun t => cmono p (epow (f t) q) ((t * q) % p)) (List.range' 0 p)) := by
  refine ccong_trans _ _ (cpow p (Csum (fun t => cmono p (f t) t) (List.range' 0 p)) q) _
    (ccong_of_beq _ _ _ (beq_cpow hp1 _ _ q (monomial_decomp hp1 f))) ?_
  refine ccong_trans _ _ (Csum (fun t => cpow p (cmono p (f t) t) q) (List.range' 0 p)) _
    (frob_Csum hp1 hq _ _) (ccong_of_beq _ _ _ ?_)
  exact beq_Csum _ _ _ fun t _ => cmono_pow hp1 _ _ _

/-- **Beyond Rocq: the Frobenius in mathlib's group ring.** For every `x : ℤ[ω][ZMod p]`,
`x^q ≡ Σ_t x(t)^q · X^{tq} (mod q)`. -/
theorem frob_AMA [NeZero p] (hq : q.Prime) (x : AddMonoidAlgebra EisQA (ZMod p)) :
    (q : AddMonoidAlgebra EisQA (ZMod p)) ∣
      x ^ q - ∑ t : ZMod p, AddMonoidAlgebra.single (t * q) (x t ^ q) := by
  have e : ∀ t : ZMod p, AddMonoidAlgebra.single (t * q) (x t ^ q) =
      AddMonoidAlgebra.single t (x t) ^ q := fun t => by
    rw [AddMonoidAlgebra.single_pow, nsmul_eq_mul, mul_comm]
  simp only [e]
  have h := natCast_dvd_sum_pow_sub hq Finset.univ fun t => AddMonoidAlgebra.single t (x t)
  have hx : ∑ t, AddMonoidAlgebra.single t (x t) = x := Finsupp.univ_sum_single x
  convert h using 3
  exact hx.symm

end Frob

end TDLean.Spectral.CEisensteinFrobenius

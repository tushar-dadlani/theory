/-
  TDLean.Spectral.CEisensteinCyc

  ORACLE: spectral-theory/CEisensteinCyc.v

  WHAT IS PROVED. The group ring `ℤ[ω][x]/(xᵖ − 1)` with carrier `Cyc := ℕ → Eis`, read only on
  `[0, p)`, and equality the pointwise relation `beq p f g := ∀ u < p, f u = g u`. Operations:
  `cadd`, `copp`, `csub`, `cscale`, `cbar` (coefficientwise conjugation), the cyclic convolution
  `cmul p f g n = Σ_{i<p} f i · g (n − i mod p)`, `cpow`, `cdelta`/`cone`/`czeta`, `cemb`,
  `Csum`. All 38 Rocq results are ported: the three reindexings of `seq 0 p` (`Esum_rotate`,
  `Esum_reflect`, `Esum_mulperm`), `beq` is an equivalence and a congruence for every operation,
  the commutative-ring laws up to `beq`, `cmul_delta_l` (convolving with `δ_a` shifts by `a`),
  `cpow_czeta` (`ζᵏ = δ_{k mod p}`), the scalar laws, and `cbar` is a ring map.

  MATHLIB IDENTIFICATION (beyond Rocq). For `p ≥ 1`, `toAMA p f := (x ↦ toQA (f x.val))` lands in
  mathlib's group ring `AddMonoidAlgebra (QuadraticAlgebra ℤ (-1) (-1)) (ZMod p)`, and
  * `beq p f g ↔ toAMA p f = toAMA p g` (`beq_iff_toAMA`), `toAMA` is surjective
    (`toAMA_surjective`), so `Cyc / beq` is in bijection with `ℤ[ω][ℤ/p]`;
  * `toAMA` sends `cadd, copp, cmul, cpow, cone, cdelta a, czeta, cscale c, cemb c` to
    `+, −, *, ^, 1, single a 1, single 1 1, single 0 c * ·, single 0 c` (`toAMA_cmul`, …).
  The Rocq file builds the ring by hand to avoid functional extensionality; here the ring laws
  (`cmul_comm`, `cmul_assoc`, `cmul_distr_l`, `cmul_1_l`, …) and `cpow_czeta` are *derived*
  from mathlib's `CommRing` structure on `AddMonoidAlgebra` (and `single_pow`) through this map.

  FINDINGS. All true as stated, nothing vacuous. The hypothesis `2 ≤ p` of `msub1_iff` and
  `cpow_czeta` is unnecessary: both hold for `p = 1` (`msub1_iff'`, `cpow_czeta'`). `cmul_per`
  and `cbar_mul` hold at every index, not only up to `beq`. Primality enters only
  `Esum_mulperm` (Rocq `prime (Z.of_nat p)` is `Nat.Prime p`, as in `CycIndex`).
  `econj_invol`, `Esum_opp` duplicate earlier modules (`CEisensteinNormJ.Esum_opp`).

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CEisensteinNormJ
import TDLean.Spectral.CycIndex
import Mathlib.Algebra.MonoidAlgebra.Defs

namespace TDLean.Spectral.CEisensteinCyc

open TDLean.Spectral.CEisenstein TDLean.Spectral.CEisensteinDiv
  TDLean.Spectral.CEisensteinFermat TDLean.Spectral.CEisensteinSum TDLean.Spectral.CycIndex
open TDLean.Spectral.CEisensteinUnits (econj)
open TDLean.Spectral.CEisensteinJacobi (econj_add econj_Esum)
open TDLean.Spectral.CEisensteinNormJ (econj_mul)

/-- ORACLE: spectral-theory/CEisensteinCyc.v : econj_invol. -/
theorem econj_invol (z : Eis) : econj (econj z) = z := by
  ext <;> simp [econj]

/-- ORACLE: spectral-theory/CEisensteinCyc.v : Esum_opp. -/
theorem Esum_opp (f : ℕ → Eis) (l : List ℕ) :
    Esum (fun x => eopp (f x)) l = eopp (Esum f l) :=
  CEisensteinNormJ.Esum_opp f l

/-- Reindexing an `Esum` along a map is summing over the mapped list. -/
theorem Esum_comp (F : ℕ → Eis) (g : ℕ → ℕ) (l : List ℕ) :
    Esum (fun x => F (g x)) l = Esum F (l.map g) := by
  unfold Esum; rw [List.map_map]; rfl

variable {p : ℕ}

/-! ## A. three reindexings over `seq 0 p` -/

/-- ORACLE: spectral-theory/CEisensteinCyc.v : Esum_rotate. -/
theorem Esum_rotate (hp1 : 1 ≤ p) (F : ℕ → Eis) (c : ℕ) :
    Esum (fun k => F (madd p k c)) (List.range' 0 p) = Esum F (List.range' 0 p) :=
  (Esum_comp F (fun k => madd p k c) _).trans (Esum_perm F _ _ (rotation_perm p hp1 c))

/-- ORACLE: spectral-theory/CEisensteinCyc.v : Esum_reflect. -/
theorem Esum_reflect (hp1 : 1 ≤ p) (F : ℕ → Eis) (n : ℕ) :
    Esum (fun i => F (msub p n i)) (List.range' 0 p) = Esum F (List.range' 0 p) :=
  (Esum_comp F (msub p n) _).trans (Esum_perm F _ _ (reflect_perm p hp1 n))

/-- ORACLE: spectral-theory/CEisensteinCyc.v : Esum_mulperm. -/
theorem Esum_mulperm (hp1 : 1 ≤ p) (hp : p.Prime) (F : ℕ → Eis) (m : ℕ) (hm : ¬ p ∣ m) :
    Esum (fun k => F ((m * k) % p)) (List.range' 0 p) = Esum F (List.range' 0 p) :=
  (Esum_comp F (fun k => (m * k) % p) _).trans
    (Esum_perm F _ _ (mulmod_perm0 p hp1 hp m hm))

/-! ## B. the carrier and its operations -/

/-- ORACLE: spectral-theory/CEisensteinCyc.v : Cyc. -/
abbrev Cyc := ℕ → Eis

/-- ORACLE: spectral-theory/CEisensteinCyc.v : czero. -/
def czero : Cyc := fun _ => ezero

/-- ORACLE: spectral-theory/CEisensteinCyc.v : cdelta. -/
def cdelta (p a : ℕ) : Cyc := fun u => if u % p = a % p then eone else ezero

/-- ORACLE: spectral-theory/CEisensteinCyc.v : cone. -/
def cone (p : ℕ) : Cyc := cdelta p 0

/-- ORACLE: spectral-theory/CEisensteinCyc.v : czeta. -/
def czeta (p : ℕ) : Cyc := cdelta p 1

/-- ORACLE: spectral-theory/CEisensteinCyc.v : cadd. -/
def cadd (f g : Cyc) : Cyc := fun u => eadd (f u) (g u)

/-- ORACLE: spectral-theory/CEisensteinCyc.v : copp. -/
def copp (f : Cyc) : Cyc := fun u => eopp (f u)

/-- ORACLE: spectral-theory/CEisensteinCyc.v : csub. -/
def csub (f g : Cyc) : Cyc := fun u => esub (f u) (g u)

/-- ORACLE: spectral-theory/CEisensteinCyc.v : cscale. -/
def cscale (c : Eis) (f : Cyc) : Cyc := fun u => emul c (f u)

/-- ORACLE: spectral-theory/CEisensteinCyc.v : cbar. -/
def cbar (f : Cyc) : Cyc := fun u => econj (f u)

/-- ORACLE: spectral-theory/CEisensteinCyc.v : cmul. Cyclic convolution. -/
def cmul (p : ℕ) (f g : Cyc) : Cyc :=
  fun n => Esum (fun i => emul (f i) (g (msub p n i))) (List.range' 0 p)

/-- ORACLE: spectral-theory/CEisensteinCyc.v : cpow. -/
def cpow (p : ℕ) (f : Cyc) : ℕ → Cyc
  | 0 => cone p
  | k + 1 => cmul p f (cpow p f k)

/-- ORACLE: spectral-theory/CEisensteinCyc.v : cemb. -/
def cemb (p : ℕ) (c : Eis) : Cyc := cscale c (cone p)

/-- ORACLE: spectral-theory/CEisensteinCyc.v : Csum. -/
def Csum (F : ℕ → Cyc) (l : List ℕ) : Cyc := fun u => Esum (fun k => F k u) l

/-- ORACLE: spectral-theory/CEisensteinCyc.v : beq. Equality on `[0, p)`. -/
def beq (p : ℕ) (f g : Cyc) : Prop := ∀ u, u < p → f u = g u

/-! ## C. `beq` is an equivalence and a congruence -/

/-- ORACLE: spectral-theory/CEisensteinCyc.v : beq_refl. -/
theorem beq_refl (f : Cyc) : beq p f f := fun _ _ => rfl

/-- ORACLE: spectral-theory/CEisensteinCyc.v : beq_sym. -/
theorem beq_sym (f g : Cyc) (h : beq p f g) : beq p g f := fun u hu => (h u hu).symm

/-- ORACLE: spectral-theory/CEisensteinCyc.v : beq_trans. -/
theorem beq_trans (f g h : Cyc) (h1 : beq p f g) (h2 : beq p g h) : beq p f h :=
  fun u hu => (h1 u hu).trans (h2 u hu)

/-- ORACLE: spectral-theory/CEisensteinCyc.v : beq_cadd. -/
theorem beq_cadd (f f' g g' : Cyc) (h1 : beq p f f') (h2 : beq p g g') :
    beq p (cadd f g) (cadd f' g') := fun u hu => by simp only [cadd, h1 u hu, h2 u hu]

/-- ORACLE: spectral-theory/CEisensteinCyc.v : beq_copp. -/
theorem beq_copp (f f' : Cyc) (h : beq p f f') : beq p (copp f) (copp f') :=
  fun u hu => by simp only [copp, h u hu]

/-- ORACLE: spectral-theory/CEisensteinCyc.v : beq_cscale. -/
theorem beq_cscale (c : Eis) (f f' : Cyc) (h : beq p f f') : beq p (cscale c f) (cscale c f') :=
  fun u hu => by simp only [cscale, h u hu]

/-- ORACLE: spectral-theory/CEisensteinCyc.v : beq_cbar. -/
theorem beq_cbar (f f' : Cyc) (h : beq p f f') : beq p (cbar f) (cbar f') :=
  fun u hu => by simp only [cbar, h u hu]

/-- ORACLE: spectral-theory/CEisensteinCyc.v : beq_cmul. `cmul` reads its arguments below `p`. -/
theorem beq_cmul (hp1 : 1 ≤ p) (f f' g g' : Cyc) (h1 : beq p f f') (h2 : beq p g g') :
    beq p (cmul p f g) (cmul p f' g') := by
  intro n _
  refine Esum_ext _ _ _ fun i hi => ?_
  rw [List.mem_range'_1] at hi
  rw [h1 i (by omega), h2 _ (msub_lt p hp1 n i)]

/-- ORACLE: spectral-theory/CEisensteinCyc.v : beq_cpow. -/
theorem beq_cpow (hp1 : 1 ≤ p) (f f' : Cyc) (k : ℕ) (h : beq p f f') :
    beq p (cpow p f k) (cpow p f' k) := by
  induction k with
  | zero => exact beq_refl _
  | succ k ih => exact beq_cmul hp1 _ _ _ _ h ih

/-- ORACLE: spectral-theory/CEisensteinCyc.v : beq_Csum. -/
theorem beq_Csum (F G : ℕ → Cyc) (l : List ℕ) (h : ∀ k ∈ l, beq p (F k) (G k)) :
    beq p (Csum F l) (Csum G l) :=
  fun u hu => Esum_ext _ _ _ fun k hk => h k hk u hu

/-! ## D. the additive group -/

/-- ORACLE: spectral-theory/CEisensteinCyc.v : cadd_comm. -/
theorem cadd_comm (f g : Cyc) : beq p (cadd f g) (cadd g f) := fun _ _ => eadd_comm _ _

/-- ORACLE: spectral-theory/CEisensteinCyc.v : cadd_assoc. -/
theorem cadd_assoc (f g h : Cyc) : beq p (cadd (cadd f g) h) (cadd f (cadd g h)) :=
  fun _ _ => eadd_assoc _ _ _

/-- ORACLE: spectral-theory/CEisensteinCyc.v : cadd_0_l. -/
theorem cadd_0_l (f : Cyc) : beq p (cadd czero f) f := fun _ _ => eadd_0 _

/-- ORACLE: spectral-theory/CEisensteinCyc.v : cadd_opp. -/
theorem cadd_opp (f : Cyc) : beq p (cadd f (copp f)) czero := fun _ _ => eadd_opp _

/-- ORACLE: spectral-theory/CEisensteinCyc.v : csub_spec. -/
theorem csub_spec (f g : Cyc) : beq p (csub f g) (cadd f (copp g)) := fun _ _ => rfl

/-- ORACLE: spectral-theory/CEisensteinCyc.v : cmul_per. (At every index, not only `< p`.) -/
theorem cmul_per (hp1 : 1 ≤ p) (f g : Cyc) (n : ℕ) : cmul p f g n = cmul p f g (n % p) := by
  refine Esum_ext _ _ _ fun i hi => ?_
  rw [List.mem_range'_1] at hi
  rw [msub_per p hp1 n i (by omega)]

/-! ## mathlib: `Cyc / beq` is the group ring `ℤ[ω][ZMod p]` -/

/-- A list sum over `seq 0 p` is a sum over `ZMod p`. -/
theorem sum_range'_eq [NeZero p] (F : ℕ → EisQA) :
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

/-- The element of mathlib's group ring `ℤ[ω][ZMod p]` with coefficients `f 0, …, f (p−1)`. -/
noncomputable def toAMA (p : ℕ) [NeZero p] (f : Cyc) : AddMonoidAlgebra EisQA (ZMod p) :=
  Finsupp.equivFunOnFinite.symm fun x => toQA (f x.val)

theorem toAMA_apply [NeZero p] (f : Cyc) (x : ZMod p) : toAMA p f x = toQA (f x.val) := rfl

/-- **`beq` is equality in the group ring.** -/
theorem beq_iff_toAMA [NeZero p] (f g : Cyc) : beq p f g ↔ toAMA p f = toAMA p g := by
  constructor
  · intro h
    refine AddMonoidAlgebra.ext fun x => ?_
    rw [toAMA_apply, toAMA_apply, h _ (ZMod.val_lt x)]
  · intro h u hu
    have := congrArg (fun F : AddMonoidAlgebra EisQA (ZMod p) => F (u : ZMod p)) h
    change toQA (f (u : ZMod p).val) = toQA (g (u : ZMod p).val) at this
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hu] at this
    exact toQA_injective this

/-- Every element of `ℤ[ω][ZMod p]` comes from some `Cyc`. -/
theorem toAMA_surjective [NeZero p] : Function.Surjective (toAMA p) := by
  intro x
  refine ⟨fun u => toQA.symm (x (u : ZMod p)), ?_⟩
  refine AddMonoidAlgebra.ext fun y => ?_
  rw [toAMA_apply, RingEquiv.apply_symm_apply, ZMod.natCast_zmod_val]

theorem toAMA_cadd [NeZero p] (f g : Cyc) : toAMA p (cadd f g) = toAMA p f + toAMA p g := by
  refine AddMonoidAlgebra.ext fun x => ?_
  rw [toAMA_apply, cadd, toQA_eadd]; rfl

theorem toAMA_czero [NeZero p] : toAMA p czero = 0 := by
  refine AddMonoidAlgebra.ext fun x => ?_
  rw [toAMA_apply, czero, toQA_ezero]; rfl

theorem toAMA_copp [NeZero p] (f : Cyc) : toAMA p (copp f) = -toAMA p f := by
  refine AddMonoidAlgebra.ext fun x => ?_
  rw [toAMA_apply, copp, CEisensteinNormJ.toQA_eopp]; rfl

/-- **The cyclic convolution is the group-ring product.** -/
theorem toAMA_cmul [NeZero p] (f g : Cyc) : toAMA p (cmul p f g) = toAMA p f * toAMA p g := by
  refine AddMonoidAlgebra.ext fun n => ?_
  rw [AddMonoidAlgebra.mul_apply_left, Finsupp.sum_fintype _ _ (fun _ => zero_mul _),
    toAMA_apply, cmul, toQA_Esum, sum_range'_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [toQA_emul, toAMA_apply, toAMA_apply, msub_eq_val p _ _ (ZMod.val_lt i).le,
    ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, neg_add_eq_sub]

theorem toAMA_cdelta [NeZero p] (a : ℕ) :
    toAMA p (cdelta p a) = AddMonoidAlgebra.single (a : ZMod p) 1 := by
  refine AddMonoidAlgebra.ext fun x => ?_
  rw [toAMA_apply, cdelta, AddMonoidAlgebra.single, Finsupp.single_apply]
  have hx : x.val % p = x.val := Nat.mod_eq_of_lt (ZMod.val_lt x)
  by_cases h : (a : ZMod p) = x
  · rw [if_pos h, if_pos (by rw [hx, ← h, ZMod.val_natCast])]; rfl
  · rw [if_neg h, if_neg (fun h' => h (ZMod.val_injective p (by
      rw [ZMod.val_natCast, ← h', hx])))]; rfl

theorem toAMA_cone [NeZero p] : toAMA p (cone p) = 1 := by
  rw [cone, toAMA_cdelta, Nat.cast_zero, AddMonoidAlgebra.one_def]

theorem toAMA_czeta [NeZero p] : toAMA p (czeta p) = AddMonoidAlgebra.single 1 1 := by
  rw [czeta, toAMA_cdelta, Nat.cast_one]

theorem toAMA_cpow [NeZero p] (f : Cyc) (k : ℕ) : toAMA p (cpow p f k) = toAMA p f ^ k := by
  induction k with
  | zero => rw [pow_zero]; exact toAMA_cone
  | succ k ih => rw [cpow, toAMA_cmul, ih, pow_succ']

theorem toAMA_cscale [NeZero p] (c : Eis) (f : Cyc) :
    toAMA p (cscale c f) = AddMonoidAlgebra.single 0 (toQA c) * toAMA p f := by
  refine AddMonoidAlgebra.ext fun x => ?_
  rw [AddMonoidAlgebra.single_mul_apply, neg_zero, zero_add, toAMA_apply, toAMA_apply, cscale,
    toQA_emul]

theorem toAMA_cemb [NeZero p] (c : Eis) :
    toAMA p (cemb p c) = AddMonoidAlgebra.single 0 (toQA c) := by
  rw [cemb, toAMA_cscale, toAMA_cone, mul_one]

/-! ## E. the multiplication -/

/-- ORACLE: spectral-theory/CEisensteinCyc.v : cmul_0_l. -/
theorem cmul_0_l (hp1 : 1 ≤ p) (f : Cyc) : beq p (cmul p czero f) czero := by
  haveI : NeZero p := ⟨by omega⟩
  rw [beq_iff_toAMA, toAMA_cmul, toAMA_czero, zero_mul]

/-- ORACLE: spectral-theory/CEisensteinCyc.v : cmul_comm. -/
theorem cmul_comm (hp1 : 1 ≤ p) (f g : Cyc) : beq p (cmul p f g) (cmul p g f) := by
  haveI : NeZero p := ⟨by omega⟩
  rw [beq_iff_toAMA, toAMA_cmul, toAMA_cmul, mul_comm]

/-- ORACLE: spectral-theory/CEisensteinCyc.v : cmul_distr_l. -/
theorem cmul_distr_l (hp1 : 1 ≤ p) (f g h : Cyc) :
    beq p (cmul p f (cadd g h)) (cadd (cmul p f g) (cmul p f h)) := by
  haveI : NeZero p := ⟨by omega⟩
  rw [beq_iff_toAMA, toAMA_cmul, toAMA_cadd, toAMA_cadd, toAMA_cmul, toAMA_cmul, mul_add]

/-- ORACLE: spectral-theory/CEisensteinCyc.v : cmul_assoc. -/
theorem cmul_assoc (hp1 : 1 ≤ p) (f g h : Cyc) :
    beq p (cmul p (cmul p f g) h) (cmul p f (cmul p g h)) := by
  haveI : NeZero p := ⟨by omega⟩
  rw [beq_iff_toAMA, toAMA_cmul, toAMA_cmul, toAMA_cmul, toAMA_cmul, mul_assoc]

/-! ## F. deltas, the unit, and `ζ` -/

/-- ORACLE: spectral-theory/CEisensteinCyc.v : cdelta_hit. -/
theorem cdelta_hit (a : ℕ) : cdelta p a a = eone := by simp [cdelta]

/-- ORACLE: spectral-theory/CEisensteinCyc.v : cdelta_miss. -/
theorem cdelta_miss (a x : ℕ) (ha : a < p) (hx : x < p) (hne : x ≠ a) : cdelta p a x = ezero := by
  rw [cdelta, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hx, if_neg hne]

/-- ORACLE: spectral-theory/CEisensteinCyc.v : cmul_delta_l. -/
theorem cmul_delta_l (hp1 : 1 ≤ p) (a : ℕ) (f : Cyc) (ha : a < p) :
    beq p (cmul p (cdelta p a) f) (fun n => f (msub p n a)) := by
  haveI : NeZero p := ⟨by omega⟩
  rw [beq_iff_toAMA, toAMA_cmul, toAMA_cdelta]
  refine AddMonoidAlgebra.ext fun x => ?_
  rw [AddMonoidAlgebra.single_mul_apply, one_mul]
  dsimp only [toAMA_apply]
  rw [msub_eq_val p _ _ ha.le, ZMod.natCast_zmod_val, neg_add_eq_sub]

/-- ORACLE: spectral-theory/CEisensteinCyc.v : cmul_1_l. -/
theorem cmul_1_l (hp1 : 1 ≤ p) (f : Cyc) : beq p (cmul p (cone p) f) f := by
  haveI : NeZero p := ⟨by omega⟩
  rw [beq_iff_toAMA, toAMA_cmul, toAMA_cone, one_mul]

/-- ORACLE: spectral-theory/CEisensteinCyc.v : cmul_1_r. -/
theorem cmul_1_r (hp1 : 1 ≤ p) (f : Cyc) : beq p (cmul p f (cone p)) f :=
  beq_trans _ _ _ (cmul_comm hp1 f (cone p)) (cmul_1_l hp1 f)

/-- `msub1_iff` without the hypothesis `2 ≤ p`. -/
theorem msub1_iff' (hp1 : 1 ≤ p) (n k : ℕ) (hn : n < p) :
    msub p n 1 = k % p ↔ n = (k + 1) % p := by
  haveI : NeZero p := ⟨by omega⟩
  have e1 : k % p = (k : ZMod p).val := (ZMod.val_natCast p _).symm
  have e2 : (k + 1) % p = ((k + 1 : ℕ) : ZMod p).val := (ZMod.val_natCast p _).symm
  have hval : ∀ y : ZMod p, n = y.val ↔ (n : ZMod p) = y := fun y =>
    ⟨fun h => by rw [h, ZMod.natCast_zmod_val],
     fun h => by rw [← h, ZMod.val_natCast, Nat.mod_eq_of_lt hn]⟩
  rw [msub_eq_val p n 1 hp1, e1, e2, (ZMod.val_injective p).eq_iff, hval]
  push_cast
  exact sub_eq_iff_eq_add

/-- ORACLE: spectral-theory/CEisensteinCyc.v : msub1_iff. (`2 ≤ p` is not needed: `msub1_iff'`.) -/
theorem msub1_iff (hp1 : 1 ≤ p) (_hp2 : 2 ≤ p) (n k : ℕ) (hn : n < p) :
    msub p n 1 = k % p ↔ n = (k + 1) % p :=
  msub1_iff' hp1 n k hn

/-- `cpow_czeta` without `2 ≤ p`: `ζᵏ = δ_{k mod p}` from mathlib's `single_pow`. -/
theorem cpow_czeta' (hp1 : 1 ≤ p) (k : ℕ) : beq p (cpow p (czeta p) k) (cdelta p (k % p)) := by
  haveI : NeZero p := ⟨by omega⟩
  rw [beq_iff_toAMA, toAMA_cpow, toAMA_czeta, toAMA_cdelta, AddMonoidAlgebra.single_pow,
    one_pow, nsmul_one, ZMod.natCast_mod]

/-- ORACLE: spectral-theory/CEisensteinCyc.v : cpow_czeta. `ζ` is a `p`-th root of unity. -/
theorem cpow_czeta (hp1 : 1 ≤ p) (_hp2 : 2 ≤ p) (k : ℕ) :
    beq p (cpow p (czeta p) k) (cdelta p (k % p)) :=
  cpow_czeta' hp1 k

/-! ## G. scalars -/

/-- ORACLE: spectral-theory/CEisensteinCyc.v : cscale_cmul. -/
theorem cscale_cmul (hp1 : 1 ≤ p) (c : Eis) (f : Cyc) :
    beq p (cscale c f) (cmul p (cemb p c) f) := by
  haveI : NeZero p := ⟨by omega⟩
  rw [beq_iff_toAMA, toAMA_cmul, toAMA_cscale, toAMA_cemb]

/-- ORACLE: spectral-theory/CEisensteinCyc.v : cscale_cmul_assoc. -/
theorem cscale_cmul_assoc (hp1 : 1 ≤ p) (c : Eis) (f g : Cyc) :
    beq p (cscale c (cmul p f g)) (cmul p (cscale c f) g) := by
  haveI : NeZero p := ⟨by omega⟩
  rw [beq_iff_toAMA, toAMA_cmul, toAMA_cscale, toAMA_cscale, toAMA_cmul, mul_assoc]

/-- ORACLE: spectral-theory/CEisensteinCyc.v : cemb_add. -/
theorem cemb_add (a b : Eis) : beq p (cemb p (eadd a b)) (cadd (cemb p a) (cemb p b)) :=
  fun _ _ => emul_distr_l _ _ _

/-! ## H. coefficientwise conjugation is a ring map -/

/-- ORACLE: spectral-theory/CEisensteinCyc.v : cbar_add. -/
theorem cbar_add (f g : Cyc) : beq p (cbar (cadd f g)) (cadd (cbar f) (cbar g)) :=
  fun _ _ => econj_add _ _

/-- ORACLE: spectral-theory/CEisensteinCyc.v : cbar_invol. -/
theorem cbar_invol (f : Cyc) : beq p (cbar (cbar f)) f := fun _ _ => econj_invol _

/-- ORACLE: spectral-theory/CEisensteinCyc.v : cbar_mul. (At every index.) -/
theorem cbar_mul (f g : Cyc) : beq p (cbar (cmul p f g)) (cmul p (cbar f) (cbar g)) := by
  intro n _
  simp only [cbar, cmul]
  rw [econj_Esum]
  exact Esum_ext _ _ _ fun i _ => econj_mul _ _

end TDLean.Spectral.CEisensteinCyc

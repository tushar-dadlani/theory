/-
  TDLean.Spectral.PolyRootsFp

  ORACLE: spectral-theory/PolyRootsFp.v

  WHAT IS PROVED. Polynomials over `ℤ` as little-endian coefficient lists, evaluated by Horner
  (`peval`); synthetic division `sdiv` with `peval P x = peval P r + (x - r) * peval (sdiv P r) x`
  (`sdiv_spec`), its length and leading coefficient (`sdiv_len`, `sdiv_lead`); the factor
  theorem mod `p` (`factor_mod`); the Lagrange bound `roots_le`: for `p` prime, a list `P` of
  length `≤ n+1` whose last coefficient is nonzero mod `p` has at most `n` roots mod `p` among
  any duplicate-free list of candidates in `[0, p)`; and `dth_roots_bound`:
  `#{a ∈ [1, p-1] : a^d % p = 1} ≤ d` for `p` prime, `d ≥ 1`. All 15 Rocq results are ported.

  MATHLIB IDENTIFICATIONS.
  * `ofList : List ℤ → ℤ[X]`, `peval_eq_eval : peval P x = (ofList P).eval x`,
    `coeff_ofList : (ofList P).coeff i = P.getD i 0`.
  * Synthetic division is mathlib's division by a monic linear factor:
    `ofList_sdiv : ofList (sdiv P r) = ofList P /ₘ (X - C r)` (Ruffini = `divByMonic`).
  * `roots_le` is proved through `Polynomial (ZMod p)`: the mod-`p` reduction
    `(ofList P).map (Int.castRingHom (ZMod p))` is nonzero of `natDegree ≤ n`, and the
    candidates inject into its `roots` (`Polynomial.card_roots'`). This is an independent
    route from the Rocq strong induction on the degree.
  * `dth_roots_count_eq`: the count in `dth_roots_bound` equals
    `(Polynomial.nthRootsFinset d (1 : ZMod p)).card`, the number of `d`-th roots of unity in
    `𝔽_p`; `dth_roots_bound'` re-derives the bound from mathlib's `Polynomial.card_nthRoots`.

  FINDINGS. All results are true as stated and none is vacuous. The Rocq hypothesis
  `prime (Z.of_nat p)` (Znumtheory) is rendered `p.Prime`. Rocq `Z.modulo` and Lean `Int.emod`
  agree for the positive moduli used. `NoDup_map_inj` is `List.Nodup.map_on` and
  `length_filter_map` is `List.filter_map` + `List.length_map`; `filter_none` is a
  generic list fact. Rocq: "Closed under the global context"; here tier L1 (`ZMod p`, roots).
-/
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.List.GetD

namespace TDLean.Spectral.PolyRootsFp

open Polynomial

/-- ORACLE: spectral-theory/PolyRootsFp.v : peval. Horner evaluation, little-endian. -/
def peval : List ℤ → ℤ → ℤ
  | [], _ => 0
  | a :: P, x => a + x * peval P x

/-- ORACLE: spectral-theory/PolyRootsFp.v : sdiv. Synthetic division by `x - r`. -/
def sdiv : List ℤ → ℤ → List ℤ
  | [], _ => []
  | [_], _ => []
  | _ :: b :: P, r => peval (b :: P) r :: sdiv (b :: P) r

/-- The polynomial with coefficient list `P` (little-endian). -/
noncomputable def ofList : List ℤ → ℤ[X]
  | [] => 0
  | a :: P => C a + X * ofList P

theorem peval_eq_eval (P : List ℤ) (x : ℤ) : peval P x = (ofList P).eval x := by
  induction P with
  | nil => simp [peval, ofList]
  | cons a P ih => simp [peval, ofList, ih]

theorem coeff_ofList (P : List ℤ) (i : ℕ) : (ofList P).coeff i = P.getD i 0 := by
  induction P generalizing i with
  | nil => simp [ofList]
  | cons a P ih =>
    cases i with
    | zero => rw [ofList, coeff_add, coeff_C, coeff_X_mul_zero]; simp
    | succ i => rw [ofList, coeff_add, coeff_C, coeff_X_mul, ih]; simp

/-- ORACLE: spectral-theory/PolyRootsFp.v : sdiv_spec. -/
theorem sdiv_spec (P : List ℤ) (r x : ℤ) :
    peval P x = peval P r + (x - r) * peval (sdiv P r) x := by
  induction P with
  | nil => simp [peval, sdiv]
  | cons a P ih =>
    cases P with
    | nil => simp [peval, sdiv]
    | cons b P =>
      simp only [sdiv, peval] at ih ⊢
      rw [ih]; ring

/-- The polynomial form of `sdiv_spec`. -/
theorem ofList_sdiv_spec (P : List ℤ) (r : ℤ) :
    ofList P = C (peval P r) + (X - C r) * ofList (sdiv P r) := by
  induction P with
  | nil => simp [peval, sdiv, ofList]
  | cons a P ih =>
    cases P with
    | nil => simp [peval, sdiv, ofList]
    | cons b P =>
      simp only [sdiv, peval, ofList] at ih ⊢
      rw [ih]; simp only [C_add, C_mul]; ring

/-- Synthetic division is mathlib's division by the monic factor `X - C r`. -/
theorem ofList_sdiv (P : List ℤ) (r : ℤ) : ofList (sdiv P r) = ofList P /ₘ (X - C r) := by
  have h := (div_modByMonic_unique (ofList (sdiv P r)) (C (peval P r)) (monic_X_sub_C r)
    ⟨(ofList_sdiv_spec P r).symm, by
      rw [degree_X_sub_C]; exact lt_of_le_of_lt degree_C_le (by decide)⟩)
  exact h.1.symm

/-- ORACLE: spectral-theory/PolyRootsFp.v : sdiv_len. -/
theorem sdiv_len (P : List ℤ) (r : ℤ) : (sdiv P r).length = P.length - 1 := by
  induction P with
  | nil => simp [sdiv]
  | cons a P ih =>
    cases P with
    | nil => simp [sdiv]
    | cons b P => simp only [sdiv, List.length_cons] at ih ⊢; omega

/-- ORACLE: spectral-theory/PolyRootsFp.v : last_cons. -/
theorem last_cons (a : ℤ) (l : List ℤ) (d : ℤ) (hl : l ≠ []) :
    (a :: l).getLastD d = l.getLastD d := by
  cases l with
  | nil => exact absurd rfl hl
  | cons b l => simp [List.getLastD]

/-- ORACLE: spectral-theory/PolyRootsFp.v : sdiv_lead. -/
theorem sdiv_lead (P : List ℤ) (r : ℤ) (hlen : 2 ≤ P.length) :
    (sdiv P r).getLastD 0 = P.getLastD 0 := by
  induction P with
  | nil => simp at hlen
  | cons a P ih =>
    cases P with
    | nil => simp at hlen
    | cons b P =>
      cases P with
      | nil => simp [sdiv, List.getLastD, peval]
      | cons c P =>
        have hne : sdiv (b :: c :: P) r ≠ [] := by simp [sdiv]
        change (peval (b :: c :: P) r :: sdiv (b :: c :: P) r).getLastD 0 = _
        rw [last_cons _ _ _ hne, ih (by simp)]
        exact (last_cons a _ 0 (by simp)).symm

/-- ORACLE: spectral-theory/PolyRootsFp.v : factor_mod. -/
theorem factor_mod (p : ℤ) (P : List ℤ) (r : ℤ) (_hp : p ≠ 0) (hr : peval P r % p = 0)
    (x : ℤ) : peval P x % p = ((x - r) * peval (sdiv P r) x) % p := by
  rw [sdiv_spec P r x, Int.add_emod, hr, zero_add, Int.emod_emod]

/-- ORACLE: spectral-theory/PolyRootsFp.v : filter_none. -/
theorem filter_none (P : ℤ → Bool) (l : List ℤ) (h : ∀ x, P x = false) : l.filter P = [] := by
  simp [List.filter_eq_nil_iff, h]

theorem getLastD_eq_getD (P : List ℤ) (hP : P ≠ []) : P.getLastD 0 = P.getD (P.length - 1) 0 := by
  induction P with
  | nil => exact absurd rfl hP
  | cons a P ih =>
    cases P with
    | nil => simp [List.getLastD]
    | cons b P =>
      rw [last_cons _ _ _ (by simp), ih (by simp)]
      simp [List.getD_eq_getElem?_getD]
      rfl

/-! ### The roots bound, via `Polynomial (ZMod p)` -/

/-- The mod-`p` reduction of a coefficient list whose last entry is nonzero mod `p` is a
nonzero polynomial of `natDegree ≤ length - 1`. -/
theorem map_ofList_ne_zero_natDegree (p : ℕ) (P : List ℤ) (hlast : P.getLastD 0 % p ≠ 0) :
    (ofList P).map (Int.castRingHom (ZMod p)) ≠ 0 ∧
      ((ofList P).map (Int.castRingHom (ZMod p))).natDegree ≤ P.length - 1 := by
  have hP : P ≠ [] := by rintro rfl; simp [List.getLastD] at hlast
  have hc : ((ofList P).map (Int.castRingHom (ZMod p))).coeff (P.length - 1) ≠ 0 := by
    rw [coeff_map, coeff_ofList, ← getLastD_eq_getD P hP, eq_intCast,
      Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    intro hd; exact hlast (Int.emod_eq_zero_of_dvd hd)
  refine ⟨fun h => hc (by rw [h, coeff_zero]), ?_⟩
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [coeff_map, coeff_ofList, List.getD_eq_default _ _ (by
    have : P.length - 1 < i := by exact_mod_cast hi
    omega)]
  simp

/-- ORACLE: spectral-theory/PolyRootsFp.v : roots_le. Lagrange's bound: for `p` prime, a
coefficient list of length `≤ n+1` with last coefficient nonzero mod `p` has at most `n`
roots mod `p` among duplicate-free candidates in `[0, p)`. -/
theorem roots_le (p : ℕ) (hp : p.Prime) (n : ℕ) (P cand : List ℤ) (hnd : cand.Nodup)
    (hcand : ∀ x ∈ cand, 0 ≤ x ∧ x < p) (hlen : P.length ≤ n + 1)
    (hlast : P.getLastD 0 % p ≠ 0) :
    (cand.filter fun x => peval P x % p == 0).length ≤ n := by
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨hQ, hdeg⟩ := map_ofList_ne_zero_natDegree p P hlast
  set Q := (ofList P).map (Int.castRingHom (ZMod p)) with hQdef
  set L := cand.filter fun x => peval P x % p == 0
  have hLnd : L.Nodup := hnd.filter _
  have hinj : ∀ x ∈ L, ∀ y ∈ L, (x : ZMod p) = (y : ZMod p) → x = y := by
    intro x hx y hy hxy
    rw [ZMod.intCast_eq_intCast_iff'] at hxy
    have hx' := hcand x (List.mem_of_mem_filter hx)
    have hy' := hcand y (List.mem_of_mem_filter hy)
    rwa [Int.emod_eq_of_lt hx'.1 hx'.2, Int.emod_eq_of_lt hy'.1 hy'.2] at hxy
  have hmapnd : (L.map (fun x : ℤ => (x : ZMod p))).Nodup := hLnd.map_on hinj
  have hsub : (L.map (fun x : ℤ => (x : ZMod p))).toFinset ⊆ Q.roots.toFinset := by
    intro z hz
    simp only [List.mem_toFinset, List.mem_map] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    have hroot : peval P x % p = 0 := by
      simpa using (List.mem_filter.mp hx).2
    rw [Multiset.mem_toFinset, mem_roots hQ, IsRoot, hQdef, eval_intCast_map, ← peval_eq_eval,
      eq_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact Int.dvd_of_emod_eq_zero hroot
  calc L.length = (L.map (fun x : ℤ => (x : ZMod p))).length := (List.length_map _).symm
    _ = (L.map (fun x : ℤ => (x : ZMod p))).toFinset.card :=
        (List.toFinset_card_of_nodup hmapnd).symm
    _ ≤ Q.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ Multiset.card Q.roots := Multiset.toFinset_card_le _
    _ ≤ Q.natDegree := card_roots' Q
    _ ≤ n := by omega

/-! ### The polynomial `X^d - 1` -/

/-- ORACLE: spectral-theory/PolyRootsFp.v : peval_monomial. -/
theorem peval_monomial (k : ℕ) (x : ℤ) : peval (List.replicate k 0 ++ [1]) x = x ^ k := by
  induction k with
  | zero => simp [peval]
  | succ k ih => simp [List.replicate_succ, peval, ih, pow_succ]; ring

/-- ORACLE: spectral-theory/PolyRootsFp.v : xdm1. -/
def xdm1 (d : ℕ) : List ℤ := (-1) :: (List.replicate (d - 1) 0 ++ [1])

/-- ORACLE: spectral-theory/PolyRootsFp.v : peval_xdm1. -/
theorem peval_xdm1 (d : ℕ) (x : ℤ) (hd : 1 ≤ d) : peval (xdm1 d) x = x ^ d - 1 := by
  rw [xdm1, peval, peval_monomial]
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hd
  simp [pow_succ]; ring

/-- ORACLE: spectral-theory/PolyRootsFp.v : len_xdm1. -/
theorem len_xdm1 (d : ℕ) (hd : 1 ≤ d) : (xdm1 d).length = d + 1 := by
  simp [xdm1]; omega

/-- ORACLE: spectral-theory/PolyRootsFp.v : last_xdm1. -/
theorem last_xdm1 (d : ℕ) : (xdm1 d).getLastD 0 = 1 := by
  rw [xdm1, last_cons _ _ _ (by simp)]
  simp [List.getLastD_eq_getLast?]

theorem ofList_xdm1 (d : ℕ) (hd : 1 ≤ d) : ofList (xdm1 d) = X ^ d - 1 := by
  apply Polynomial.funext
  intro x
  rw [← peval_eq_eval, peval_xdm1 d x hd]
  simp

/-! ### `nat ↔ Z` bridge -/

/-- ORACLE: spectral-theory/PolyRootsFp.v : NoDup_map_inj. This is `List.Nodup.map_on`. -/
theorem NoDup_map_inj {A B : Type*} (f : A → B) (l : List A)
    (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) (hnd : l.Nodup) : (l.map f).Nodup :=
  hnd.map_on hinj

/-- ORACLE: spectral-theory/PolyRootsFp.v : length_filter_map. -/
theorem length_filter_map (f : ℕ → ℤ) (g : ℤ → Bool) (l : List ℕ) :
    ((l.map f).filter g).length = (l.filter fun a => g (f a)).length := by
  rw [List.filter_map, List.length_map]; rfl

/-- ORACLE: spectral-theory/PolyRootsFp.v : mod_pred_nat. -/
theorem mod_pred_nat (X p : ℕ) (hX : 1 ≤ X) (hp : 2 ≤ p) : (X - 1) % p = 0 ↔ X % p = 1 := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h
    have : X = 1 + p * k := by omega
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  · intro h
    apply Nat.mod_eq_zero_of_dvd
    refine ⟨X / p, ?_⟩
    have := Nat.div_add_mod X p
    omega

/-- ORACLE: spectral-theory/PolyRootsFp.v : dth_roots_bound. For `p` prime and `d ≥ 1`,
`#{a ∈ [1, p-1] : a^d % p = 1} ≤ d` (`List.range' 1 (p-1)` is Rocq's `seq 1 (p-1)`). -/
theorem dth_roots_bound (p d : ℕ) (hp : p.Prime) (hd : 1 ≤ d) :
    ((List.range' 1 (p - 1)).filter fun a => a ^ d % p == 1).length ≤ d := by
  have hp2 := hp.two_le
  have key : ((List.range' 1 (p - 1)).filter fun a => a ^ d % p == 1).length =
      (((List.range' 1 (p - 1)).map (fun a : ℕ => (a : ℤ))).filter
        fun x => peval (xdm1 d) x % p == 0).length := by
    rw [length_filter_map]
    congr 1
    apply List.filter_congr
    intro a ha
    rw [List.mem_range'_1] at ha
    have ha1 : 1 ≤ a ^ d := Nat.one_le_pow _ _ (by omega)
    rw [peval_xdm1 d _ hd]
    have : ((a : ℤ) ^ d - 1) % (p : ℤ) = (((a ^ d - 1) % p : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub ha1]; rfl
    rw [this, Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, Int.natCast_eq_zero]
    exact (mod_pred_nat _ _ ha1 hp2).symm
  rw [key]
  apply roots_le p hp d (xdm1 d)
  · exact (List.nodup_range' (s := 1) (n := p - 1)).map_on fun x _ y _ h => by exact_mod_cast h
  · intro x hx
    simp only [List.mem_map, List.mem_range'_1] at hx
    obtain ⟨a, ha, rfl⟩ := hx
    constructor <;> omega
  · rw [len_xdm1 d hd]
  · rw [last_xdm1]
    rw [Int.emod_eq_of_lt (by norm_num) (by exact_mod_cast hp2)]
    norm_num

/-- The count in `dth_roots_bound` is the number of `d`-th roots of unity in `ZMod p`. -/
theorem dth_roots_count_eq (p d : ℕ) [Fact p.Prime] (hd : 1 ≤ d) :
    ((List.range' 1 (p - 1)).filter fun a => a ^ d % p == 1).length =
      (nthRootsFinset d (1 : ZMod p)).card := by
  set L := (List.range' 1 (p - 1)).filter fun a => a ^ d % p == 1
  have hLnd : L.Nodup := (List.nodup_range' (s := 1) (n := p - 1)).filter _
  have hinj : ∀ x ∈ L, ∀ y ∈ L, (x : ZMod p) = (y : ZMod p) → x = y := by
    intro x hx y hy hxy
    rw [ZMod.natCast_eq_natCast_iff'] at hxy
    have hx' := List.mem_range'_1.mp (List.mem_of_mem_filter hx)
    have hy' := List.mem_range'_1.mp (List.mem_of_mem_filter hy)
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hxy
  have hset : (L.map (fun x : ℕ => (x : ZMod p))).toFinset = nthRootsFinset d (1 : ZMod p) := by
    ext z
    rw [mem_nthRootsFinset (by omega), List.mem_toFinset, List.mem_map]
    constructor
    · rintro ⟨a, ha, rfl⟩
      have h1 : a ^ d % p = 1 := by simpa using (List.mem_filter.mp ha).2
      rw [← Nat.cast_pow, ← ZMod.natCast_mod, h1, Nat.cast_one]
    · intro hz
      have hz0 : z ≠ 0 := by
        rintro rfl; rw [zero_pow (by omega)] at hz; exact zero_ne_one hz
      refine ⟨z.val, ?_, ZMod.natCast_zmod_val z⟩
      have hv1 : z.val ≠ 0 := (ZMod.val_ne_zero z).mpr hz0
      have hvp := ZMod.val_lt z
      apply List.mem_filter.mpr
      refine ⟨List.mem_range'_1.mpr ⟨by omega, by omega⟩, ?_⟩
      have : (z.val ^ d) % p = 1 := by
        rw [← ZMod.val_natCast, Nat.cast_pow, ZMod.natCast_zmod_val, hz, ZMod.val_one]
      simpa using this
  rw [← hset, List.toFinset_card_of_nodup (hLnd.map_on hinj), List.length_map]

/-- `dth_roots_bound` again, now discharged by mathlib (`Polynomial.card_nthRoots`) through
`dth_roots_count_eq`: an independent second proof. -/
theorem dth_roots_bound' (p d : ℕ) [Fact p.Prime] (hd : 1 ≤ d) :
    ((List.range' 1 (p - 1)).filter fun a => a ^ d % p == 1).length ≤ d := by
  rw [dth_roots_count_eq p d hd, nthRootsFinset_def]
  exact (Multiset.toFinset_card_le _).trans (card_nthRoots d 1)

end TDLean.Spectral.PolyRootsFp

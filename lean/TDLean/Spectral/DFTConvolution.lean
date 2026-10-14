/-
  TDLean.Spectral.DFTConvolution

  ORACLE: spectral-theory/DFTConvolution.v

  WHAT IS PROVED. All twenty-four Rocq results and both definitions: the convolution theorem
  for the DFT, twice.
  * Over `ℂ`: with cyclic convolution `Cconv N f g n = Σ_{k<N} f k · g((n + N − k) mod N)`,
    `DFT N (Cconv N f g) m = DFT N f m · DFT N g m` (`conv_theorem`). Route (as in Rocq): the
    cyclic shift `n ↦ (n + c) mod N` permutes `{0, …, N−1}` (`rotation_perm`, from `NoDup_map_inj`,
    `mod_wrap`, `mod_add_r_inj`, `shift_mod_inj`), so sums over `range N` are invariant under it
    (`Csum_reindex`, via `fold_snoc`, `Csum_fold`, `fold_Cadd_perm`); with root periodicity
    (`Cpow_wc_mod`) and the exponent congruence `exp_cong` this gives the shift theorem
    `dft_shift`, and the convolution theorem follows by finite Fubini.
  * Over the cyclotomic quotient `ℚ[x]/(Φ_N)` (setoid `req N`) with the inverse root
    `wcz = ζ^{N−1}`: `conv_theorem_R`, with the analogues `rpow_add_r`, `rpow_mul_r`,
    `rpow_base_periodic`, `wcz_pow_N`, `rpow_wcz_mod`, `fold_qadd_snoc`, `rsum_fold`,
    `fold_qadd_perm`, `rsum_reindex`, `dft_shift_R`.
  Both are instances of one ring lemma (`conv_gen`): in a commutative ring, for any `ζ` with
  `ζ^N = 1`, `Σ_n (f ⊛ g)(n) ζ^{mn} = (Σ_k f k ζ^{mk})(Σ_j g j ζ^{mj})`.

  MATHLIB IDENTIFICATIONS. Rocq's `seq 0 N` is `List.range N`, `fold_right Cadd C0` is
  `List.sum`, `Permutation` is `List.Perm`. For `N ≠ 0`, `Cconv N f g n` is the convolution on
  `ZMod N`, `Σ_{j : ZMod N} f j · g (n − j)` (read through `ZMod.val`, `Cconv_eq_zmod`), and
  mathlib's `ZMod.dft` (= Rocq `DFT`, wave 14 `DFTInversion.DFT_eq_dft`) turns it into the
  pointwise product (`dft_conv`, proved here: mathlib has no convolution theorem for
  `ZMod.dft`). `conv_theorem_mathlib` is `conv_theorem` again through these identifications.
  `req N` is equality in `AdjoinRoot (cyclotomic N ℚ)` (`QPolyQuot.req_iff_mk_eq`), and
  `conv_theorem_adjoinRoot` is `conv_theorem_R` there.

  FINDINGS. All true as stated, none vacuous. The section hypothesis `1 ≤ Nn` is not needed
  by any result of the `ℚ[x]/(Φ_N)` part (for `Nn = 0` every sum is empty and `rpow b 0 = [1]`),
  so it is dropped there; `Cpow_wc_mod`, `exp_cong`, `shift_mod_inj`, `dft_shift`,
  `conv_theorem` keep Rocq's `0 < N`. Rocq's "closed under the global context" for
  `conv_theorem_R` has no Lean counterpart (the standard three axioms, LEDGER §2).
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.DFTInversion

namespace TDLean.Spectral.DFTConvolution

open Complex Finset Polynomial
open TDLean.Spectral.RootsOfUnity (w)
open TDLean.Spectral.DFTInversion (wc wc_pow_N DFT)

/-! ## The common ring lemmas -/

section General

/-- In a monoid, `ζ^N = 1` makes `ζ^a` depend only on `a mod N`. -/
theorem pow_mod_of_pow_eq_one {K : Type*} [Monoid K] {ζ : K} {N : ℕ} (h : ζ ^ N = 1) (a : ℕ) :
    ζ ^ a = ζ ^ (a % N) := by
  conv_lhs => rw [← Nat.div_add_mod a N, pow_add, pow_mul, h, one_pow, one_mul]

/-- ORACLE: spectral-theory/DFTConvolution.v : exp_cong. -/
theorem exp_cong (N m n k : ℕ) (_hN : 0 < N) (hk : k ≤ N) :
    (m * k + m * ((n + N - k) % N)) % N = (m * n) % N := by
  have h1 : m * k + m * ((n + N - k) % N) ≡ m * k + m * (n + N - k) [MOD N] :=
    ((Nat.mod_modEq _ _).mul_left m).add_left (m * k)
  have h2 : m * k + m * (n + N - k) = m * n + N * m := by
    rw [← mul_add, show k + (n + N - k) = n + N by omega, mul_add, mul_comm m N]
  rw [h2] at h1
  exact h1.trans (by simp [Nat.ModEq, Nat.add_mul_mod_self_left])

/-- ORACLE: spectral-theory/DFTConvolution.v : NoDup_map_inj. -/
theorem NoDup_map_inj {α β : Type*} (f : α → β) (l : List α)
    (h : ∀ x y, x ∈ l → y ∈ l → f x = f y → x = y) (hl : l.Nodup) : (l.map f).Nodup :=
  hl.map_on fun x hx y hy => h x y hx hy

/-- ORACLE: spectral-theory/DFTConvolution.v : mod_wrap. -/
theorem mod_wrap (N x : ℕ) (h1 : N ≤ x) (h2 : x < 2 * N) : x % N = x - N := by
  rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)]

/-- ORACLE: spectral-theory/DFTConvolution.v : mod_add_r_inj. -/
theorem mod_add_r_inj (N a b r : ℕ) (ha : a < N) (hb : b < N) (hr : r < N)
    (h : (a + r) % N = (b + r) % N) : a = b := by
  rcases Nat.lt_or_ge (a + r) N with haN | haN <;>
  rcases Nat.lt_or_ge (b + r) N with hbN | hbN
  · rw [Nat.mod_eq_of_lt haN, Nat.mod_eq_of_lt hbN] at h; omega
  · rw [Nat.mod_eq_of_lt haN, mod_wrap N _ hbN (by omega)] at h; omega
  · rw [mod_wrap N _ haN (by omega), Nat.mod_eq_of_lt hbN] at h; omega
  · rw [mod_wrap N _ haN (by omega), mod_wrap N _ hbN (by omega)] at h; omega

/-- ORACLE: spectral-theory/DFTConvolution.v : shift_mod_inj. -/
theorem shift_mod_inj (N c a b : ℕ) (hN : 0 < N) (ha : a < N) (hb : b < N)
    (h : (a + c) % N = (b + c) % N) : a = b := by
  refine mod_add_r_inj N a b (c % N) ha hb (Nat.mod_lt _ hN) ?_
  rwa [Nat.add_mod_mod, Nat.add_mod_mod]

/-- ORACLE: spectral-theory/DFTConvolution.v : rotation_perm.
A cyclic shift permutes `{0, …, N−1}` (Rocq `seq 0 N` is `List.range N`). -/
theorem rotation_perm (N c : ℕ) :
    ((List.range N).map fun n => (n + c) % N).Perm (List.range N) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hnd : ((List.range N).map fun n => (n + c) % N).Nodup :=
    NoDup_map_inj _ _ (fun a b ha hb hab => shift_mod_inj N c a b hN (List.mem_range.1 ha)
      (List.mem_range.1 hb) hab) List.nodup_range
  have hsub : ((List.range N).map fun n => (n + c) % N) ⊆ List.range N := by
    intro x hx
    obtain ⟨n, _, rfl⟩ := List.mem_map.1 hx
    exact List.mem_range.2 (Nat.mod_lt _ hN)
  exact (hnd.subperm hsub).perm_of_length_le (by simp)

/-- A `range` sum is the list sum over `List.range`. -/
theorem sum_range_eq_list_sum {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∑ k ∈ range N, f k = ((List.range N).map f).sum := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, ih, List.range_succ, List.map_append, List.sum_append]; simp

/-- Sums over `range N` are invariant under the cyclic shift `n ↦ (n + c) mod N`. -/
theorem sum_range_reindex {M : Type*} [AddCommMonoid M] (φ : ℕ → M) (N c : ℕ) :
    ∑ n ∈ range N, φ ((n + c) % N) = ∑ n ∈ range N, φ n := by
  rw [sum_range_eq_list_sum, sum_range_eq_list_sum]
  have h := ((rotation_perm N c).map φ).sum_eq
  rwa [List.map_map] at h

variable {K : Type*} [CommRing K] {ζ : K} {N : ℕ}

/-- The shift theorem in a commutative ring, for `ζ^N = 1`. -/
theorem dft_shift_gen (hz : ζ ^ N = 1) (hN : 0 < N) (m k : ℕ) (hk : k ≤ N) (g : ℕ → K) :
    ∑ n ∈ range N, g ((n + N - k) % N) * ζ ^ (m * n)
      = ζ ^ (m * k) * ∑ j ∈ range N, g j * ζ ^ (m * j) := by
  have e : ∀ n, g ((n + N - k) % N) * ζ ^ (m * n)
      = ζ ^ (m * k) * (fun j => g j * ζ ^ (m * j)) ((n + (N - k)) % N) := by
    intro n
    simp only
    rw [show n + (N - k) = n + N - k by omega, pow_mod_of_pow_eq_one hz (m * n),
      ← exp_cong N m n k hN hk, ← pow_mod_of_pow_eq_one hz, pow_add]
    ring
  simp_rw [e]
  rw [← mul_sum, sum_range_reindex (fun j => g j * ζ ^ (m * j)) N (N - k)]

/-- The convolution theorem in a commutative ring, for `ζ^N = 1`. -/
theorem conv_gen (hz : ζ ^ N = 1) (hN : 0 < N) (f g : ℕ → K) (m : ℕ) :
    ∑ n ∈ range N, (∑ k ∈ range N, f k * g ((n + N - k) % N)) * ζ ^ (m * n)
      = (∑ k ∈ range N, f k * ζ ^ (m * k)) * ∑ j ∈ range N, g j * ζ ^ (m * j) := by
  simp_rw [sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  have h := dft_shift_gen hz hN m k (mem_range.1 hk).le g
  calc ∑ n ∈ range N, f k * g ((n + N - k) % N) * ζ ^ (m * n)
      = f k * ∑ n ∈ range N, g ((n + N - k) % N) * ζ ^ (m * n) := by
        rw [mul_sum]; exact sum_congr rfl fun _ _ => mul_assoc _ _ _
    _ = _ := by rw [h]; ring

/-- `conv_gen` for every `N` (for `N = 0` both sides are `0`). -/
theorem conv_gen' (hz : ζ ^ N = 1) (f g : ℕ → K) (m : ℕ) :
    ∑ n ∈ range N, (∑ k ∈ range N, f k * g ((n + N - k) % N)) * ζ ^ (m * n)
      = (∑ k ∈ range N, f k * ζ ^ (m * k)) * ∑ j ∈ range N, g j * ζ ^ (m * j) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  · exact conv_gen hz hN f g m

end General

/-! ## Over `ℂ` -/

/-- ORACLE: spectral-theory/DFTConvolution.v : Cpow_wc_mod. `wc^a = wc^{a mod N}`. -/
theorem Cpow_wc_mod (N a : ℕ) (hN : 0 < N) : wc N ^ a = wc N ^ (a % N) :=
  pow_mod_of_pow_eq_one (wc_pow_N N hN) a

/-- ORACLE: spectral-theory/DFTConvolution.v : fold_snoc. -/
theorem fold_snoc (L : List ℂ) (x : ℂ) : (L ++ [x]).sum = L.sum + x := by simp

/-- ORACLE: spectral-theory/DFTConvolution.v : Csum_fold. -/
theorem Csum_fold (f : ℕ → ℂ) (N : ℕ) : ∑ k ∈ range N, f k = ((List.range N).map f).sum :=
  sum_range_eq_list_sum f N

/-- ORACLE: spectral-theory/DFTConvolution.v : fold_Cadd_perm. -/
theorem fold_Cadd_perm (l1 l2 : List ℂ) (h : l1.Perm l2) : l1.sum = l2.sum := h.sum_eq

/-- ORACLE: spectral-theory/DFTConvolution.v : Csum_reindex. -/
theorem Csum_reindex (φ : ℕ → ℂ) (N c : ℕ) :
    ∑ n ∈ range N, φ ((n + c) % N) = ∑ n ∈ range N, φ n :=
  sum_range_reindex φ N c

/-- ORACLE: spectral-theory/DFTConvolution.v : dft_shift.
`Σ_n g((n+N−k) mod N) wc^{mn} = wc^{mk} · Σ_j g j wc^{mj}`. -/
theorem dft_shift (N m k : ℕ) (g : ℕ → ℂ) (hN : 0 < N) (hk : k ≤ N) :
    ∑ n ∈ range N, g ((n + N - k) % N) * wc N ^ (m * n)
      = wc N ^ (m * k) * ∑ j ∈ range N, g j * wc N ^ (m * j) :=
  dft_shift_gen (wc_pow_N N hN) hN m k hk g

/-- ORACLE: spectral-theory/DFTConvolution.v : Cconv. Cyclic convolution. -/
noncomputable def Cconv (N : ℕ) (f g : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ range N, f k * g ((n + N - k) % N)

/-- ORACLE: spectral-theory/DFTConvolution.v : conv_theorem.
The DFT turns cyclic convolution into the pointwise product. -/
theorem conv_theorem (N : ℕ) (f g : ℕ → ℂ) (m : ℕ) (hN : 0 < N) :
    DFT N (Cconv N f g) m = DFT N f m * DFT N g m :=
  conv_gen (wc_pow_N N hN) hN f g m

/-! ## mathlib: convolution on `ZMod N` and `ZMod.dft` -/

section ZModConv

variable (N : ℕ) [NeZero N]

/-- `Cconv` is the convolution on `ZMod N`, read through `ZMod.val`. -/
theorem Cconv_eq_zmod (f g : ℕ → ℂ) (n : ℕ) :
    Cconv N f g n = ∑ j : ZMod N, f j.val * g ((n : ZMod N) - j).val := by
  rw [Cconv, DFTInversion.sum_range_eq_sum_zmod N]
  refine sum_congr rfl fun j _ => ?_
  congr 2
  have hj : j.val ≤ n + N := by have := ZMod.val_lt j; omega
  rw [← ZMod.val_natCast, Nat.cast_sub hj]
  simp

/-- The convolution theorem for mathlib's `ZMod.dft`. -/
theorem dft_conv (Φ Ψ : ZMod N → ℂ) (k : ZMod N) :
    ZMod.dft (fun x => ∑ j, Φ j * Ψ (x - j)) k = ZMod.dft Φ k * ZMod.dft Ψ k := by
  rw [ZMod.dft_apply, ZMod.dft_apply, ZMod.dft_apply, sum_mul_sum]
  simp only [smul_eq_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  refine (Fintype.sum_equiv (Equiv.addRight j) _ _ fun y => ?_).symm
  simp only [Equiv.coe_addRight, add_sub_cancel_right, add_mul, neg_add, AddChar.map_add_eq_mul]
  ring

/-- `conv_theorem` again, from `dft_conv` through `DFT_eq_dft` and `Cconv_eq_zmod`. -/
theorem conv_theorem_mathlib (f g : ℕ → ℂ) (m : ℕ) :
    DFT N (Cconv N f g) m = DFT N f m * DFT N g m := by
  rw [DFTInversion.DFT_eq_dft, DFTInversion.DFT_eq_dft, DFTInversion.DFT_eq_dft]
  have e : (fun x : ZMod N => Cconv N f g x.val)
      = fun x => ∑ j, (fun i : ZMod N => f i.val) j * (fun i : ZMod N => g i.val) (x - j) := by
    funext x; rw [Cconv_eq_zmod, ZMod.natCast_zmod_val]
  rw [e]
  exact dft_conv N (fun i => f i.val) (fun i => g i.val) m

end ZModConv

/-! ## Over `ℚ[x]/(Φ_N)` -/

section RConv

open TDLean.Spectral.QPoly (qpoly qadd qmul toPoly)
open TDLean.Spectral.QPolyQuot (req zeta rpow req_iff_mk_eq mk_rpow_zeta mk_one
  isPrimitiveRoot_root)
open TDLean.Spectral.CycloOrthogonality (rsum mk_rsum)
open TDLean.Spectral.DFTInversion (mk_qadd mk_qmul mk_rpow mk_nil mk_zeta wcz DFT_R)

variable (Nn : ℕ)

local notation "μ" => AdjoinRoot.mk (cyclotomic Nn ℚ)

/-- ORACLE: spectral-theory/DFTConvolution.v : rpow_add_r. -/
theorem rpow_add_r (b : qpoly) (i j : ℕ) :
    req Nn (rpow b (i + j)) (qmul (rpow b i) (rpow b j)) := by
  rw [req_iff_mk_eq, mk_qmul, mk_rpow, mk_rpow, mk_rpow, pow_add]

/-- ORACLE: spectral-theory/DFTConvolution.v : rpow_mul_r. -/
theorem rpow_mul_r (b : qpoly) (i j : ℕ) : req Nn (rpow b (i * j)) (rpow (rpow b i) j) := by
  rw [req_iff_mk_eq, mk_rpow, mk_rpow, mk_rpow, pow_mul]

/-- ORACLE: spectral-theory/DFTConvolution.v : rpow_base_periodic. -/
theorem rpow_base_periodic (b : qpoly) (hb : req Nn (rpow b Nn) [1]) (a : ℕ) :
    req Nn (rpow b a) (rpow b (a % Nn)) := by
  rw [req_iff_mk_eq, mk_rpow, mk_one] at hb
  rw [req_iff_mk_eq, mk_rpow, mk_rpow]
  exact pow_mod_of_pow_eq_one hb a

/-- `wcz = ζ^{N−1}` in `AdjoinRoot`. -/
theorem mk_wcz : μ (toPoly (wcz Nn)) = AdjoinRoot.root (cyclotomic Nn ℚ) ^ (Nn - 1) := by
  rw [wcz, mk_rpow_zeta]

/-- ORACLE: spectral-theory/DFTConvolution.v : wcz_pow_N.
(Rocq assumes `1 ≤ N`; it holds for every `N`.) -/
theorem wcz_pow_N : req Nn (rpow (wcz Nn) Nn) [1] := by
  rw [req_iff_mk_eq, mk_rpow, mk_wcz, mk_one]
  rcases Nat.eq_zero_or_pos Nn with h | h
  · rw [h, pow_zero]
  · rw [← pow_mul, mul_comm, pow_mul, (isPrimitiveRoot_root Nn h).pow_eq_one, one_pow]

/-- `wcz^N = 1` in `AdjoinRoot`. -/
theorem mk_wcz_pow_N : (AdjoinRoot.root (cyclotomic Nn ℚ) ^ (Nn - 1)) ^ Nn = 1 := by
  have h := (req_iff_mk_eq _ _ _).1 (wcz_pow_N Nn)
  rwa [mk_rpow, mk_wcz, mk_one] at h

/-- ORACLE: spectral-theory/DFTConvolution.v : rpow_wcz_mod. -/
theorem rpow_wcz_mod (a : ℕ) : req Nn (rpow (wcz Nn) a) (rpow (wcz Nn) (a % Nn)) :=
  rpow_base_periodic Nn _ (wcz_pow_N Nn) a

/-- `μ` of a `qadd`-fold is the list sum. -/
theorem mk_foldr (l : List qpoly) :
    μ (toPoly (l.foldr qadd [])) = (l.map fun a => μ (toPoly a)).sum := by
  induction l with
  | nil => simp [mk_nil]
  | cons a l ih => rw [List.foldr_cons, mk_qadd, ih, List.map_cons, List.sum_cons]

/-- ORACLE: spectral-theory/DFTConvolution.v : fold_qadd_snoc. -/
theorem fold_qadd_snoc (L : List qpoly) (x : qpoly) :
    req Nn ((L ++ [x]).foldr qadd []) (qadd (L.foldr qadd []) x) := by
  rw [req_iff_mk_eq, mk_foldr, mk_qadd, mk_foldr]; simp

/-- ORACLE: spectral-theory/DFTConvolution.v : rsum_fold. -/
theorem rsum_fold (f : ℕ → qpoly) (n : ℕ) :
    req Nn (rsum f n) (((List.range n).map f).foldr qadd []) := by
  rw [req_iff_mk_eq, mk_rsum, mk_foldr, List.map_map, sum_range_eq_list_sum]; rfl

/-- ORACLE: spectral-theory/DFTConvolution.v : fold_qadd_perm. -/
theorem fold_qadd_perm (l1 l2 : List qpoly) (h : l1.Perm l2) :
    req Nn (l1.foldr qadd []) (l2.foldr qadd []) := by
  rw [req_iff_mk_eq, mk_foldr, mk_foldr]; exact (h.map _).sum_eq

/-- ORACLE: spectral-theory/DFTConvolution.v : rsum_reindex. -/
theorem rsum_reindex (φ : ℕ → qpoly) (c : ℕ) :
    req Nn (rsum (fun n => φ ((n + c) % Nn)) Nn) (rsum φ Nn) := by
  rw [req_iff_mk_eq, mk_rsum, mk_rsum]
  exact sum_range_reindex (fun n => μ (toPoly (φ n))) Nn c

/-- ORACLE: spectral-theory/DFTConvolution.v : dft_shift_R.
(Rocq's section hypothesis `1 ≤ N` is not needed.) -/
theorem dft_shift_R (m k : ℕ) (g : ℕ → qpoly) (hk : k ≤ Nn) :
    req Nn (rsum (fun n => qmul (g ((n + Nn - k) % Nn)) (rpow (wcz Nn) (m * n))) Nn)
      (qmul (rpow (wcz Nn) (m * k)) (rsum (fun j => qmul (g j) (rpow (wcz Nn) (m * j))) Nn)) := by
  rw [req_iff_mk_eq, mk_rsum, mk_qmul, mk_rsum, mk_rpow]
  simp only [mk_qmul, mk_rpow, mk_wcz]
  rcases Nat.eq_zero_or_pos Nn with h | h
  · subst h; simp
  · exact dft_shift_gen (mk_wcz_pow_N Nn) h m k hk (fun j => μ (toPoly (g j)))

/-- ORACLE: spectral-theory/DFTConvolution.v : Cconv_R. Cyclic convolution over `ℚ[x]/(Φ_N)`. -/
def Cconv_R (f g : ℕ → qpoly) (n : ℕ) : qpoly :=
  rsum (fun k => qmul (f k) (g ((n + Nn - k) % Nn))) Nn

/-- ORACLE: spectral-theory/DFTConvolution.v : conv_theorem_R.
`DFT_R (f ⊛ g) ≡ DFT_R f · DFT_R g` (Rocq's section hypothesis `1 ≤ N` is not needed). -/
theorem conv_theorem_R (f g : ℕ → qpoly) (m : ℕ) :
    req Nn (DFT_R Nn (Cconv_R Nn f g) m) (qmul (DFT_R Nn f m) (DFT_R Nn g m)) := by
  rw [req_iff_mk_eq, mk_qmul]
  simp only [DFT_R, Cconv_R, mk_rsum, mk_qmul, mk_rpow, mk_wcz]
  exact conv_gen' (mk_wcz_pow_N Nn) (fun j => μ (toPoly (f j))) (fun j => μ (toPoly (g j))) m

/-- `conv_theorem_R` in `AdjoinRoot (cyclotomic N ℚ)`, with `ζ̄ = root^{N−1}`. -/
theorem conv_theorem_adjoinRoot (f g : ℕ → AdjoinRoot (cyclotomic Nn ℚ)) (m : ℕ) :
    ∑ n ∈ range Nn, (∑ k ∈ range Nn, f k * g ((n + Nn - k) % Nn))
        * (AdjoinRoot.root (cyclotomic Nn ℚ) ^ (Nn - 1)) ^ (m * n)
      = (∑ k ∈ range Nn, f k * (AdjoinRoot.root (cyclotomic Nn ℚ) ^ (Nn - 1)) ^ (m * k))
        * ∑ j ∈ range Nn, g j * (AdjoinRoot.root (cyclotomic Nn ℚ) ^ (Nn - 1)) ^ (m * j) :=
  conv_gen' (mk_wcz_pow_N Nn) f g m

end RConv

end TDLean.Spectral.DFTConvolution

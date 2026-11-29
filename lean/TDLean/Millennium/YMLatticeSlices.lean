import TDLean.Millennium.YMLatticeTransfer

/-!
# YM-1: the transfer-matrix formula for every time period

Continues `YMLatticeTransfer.lean`. For the lattice `ℤ/2N × Σ` (any `N ≥ 1`, any spatial
complex `Σ`), and an observable `F` of the two fixed slices `t = 0`, `t = N` (`DependsPlane`):

**`expNum_plane`**:
`Σ_U w(U) F(U) = Σ_{s, s'} D(s) D(s') F(s, s') P(s, s')²`, where `P = path (N − 1)` is the
transfer-matrix product `K D K ⋯ D K` (`N` factors `K`, the `N − 1` intermediate slices summed),
`K = tK`, `D = dD`. `Z_slices` is the case `F = 1`: `Z = Σ_{s,s'} D(s) D(s') P(s,s')²`, which is
`Tr((DK)^{2N})` (`P` is symmetric because `K` is). This is the transfer-matrix formalism in
general, and it exhibits reflection positivity again (a sum of squares with weights `D ≥ 0`).

Proof: the reflection-adapted numbering of `YMLattice.lean` splits a configuration into the two
fixed slices `z`, the positive half `x` and the negative half `y`; `w = w₀ · w₊(x) · w₊(y)`;
the positive half splits into the `N − 1` spatial slices and the `N` temporal slices
(`bsum_blocks`: a sum over independent blocks of a product is the product of the sums), and
the sum over the spatial slices is the matrix product (`chain_sum`).
-/

namespace TDLean.Millennium.YangMills.Lattice

/-! ## Blocks of variables -/

/-- Block `t` (of size `n`) of the variables `x`: `(x (t n), …, x (t n + n − 1))`. -/
def blk (n t : ℕ) (x : Bits) : Bits := fun i => if i < n then x (t * n + i) else false

theorem blk_app_lo {k n t : ℕ} (ht : t < k) (x y : Bits) :
    blk n t (app (k * n) x y) = blk n t x := by
  funext i
  unfold blk app
  by_cases hi : i < n
  · rw [if_pos hi, if_pos hi, if_pos (mul_add_lt ht hi)]
  · rw [if_neg hi, if_neg hi]

theorem blk_app_last (k n : ℕ) (x y : Bits) : blk n k (app (k * n) x y) = trunc n y := by
  funext i
  unfold blk app trunc
  by_cases hi : i < n
  · rw [if_pos hi, if_pos hi, if_neg (by omega), Nat.add_sub_cancel_left]
  · rw [if_neg hi, if_neg hi]

theorem blk_app_succ (m t : ℕ) (r X : Bits) : blk m (t + 1) (app m r X) = blk m t X := by
  funext i
  unfold blk app
  by_cases hi : i < m
  · rw [if_pos hi, if_pos hi, Nat.succ_mul, if_neg (by omega)]
    congr 1
    omega
  · rw [if_neg hi, if_neg hi]

theorem blk_app_zero (m : ℕ) (r X : Bits) (i : ℕ) (hi : i < m) : blk m 0 (app m r X) i = r i := by
  unfold blk app
  rw [if_pos hi, Nat.zero_mul, Nat.zero_add, if_pos hi]

theorem blk_app_one (m : ℕ) (r X : Bits) (i : ℕ) (hi : i < m) : blk m 1 (app m r X) i = X i := by
  unfold blk app
  rw [if_pos hi, Nat.one_mul, if_neg (by omega), Nat.add_sub_cancel_left]

theorem bsum_swap (a b : ℕ) (F : Bits → Bits → ℤ) :
    bsum a (fun x => bsum b (fun y => F x y)) = bsum b (fun y => bsum a (fun x => F x y)) := by
  induction a generalizing F with
  | zero => rfl
  | succ a ih =>
    rw [bsum_succ, ih, ih, ← bsum_add]
    rfl

theorem bsum_prod_sep (a b : ℕ) (A B : Bits → ℤ) :
    bsum a (fun x => bsum b (fun y => A x * B y)) = bsum a A * bsum b B := by
  rw [bsum_congr fun x => bsum_mul_left b (A x) B, bsum_mul_right]

/-- **Independent blocks**: the sum over `k` blocks of a product of functions of single blocks is
the product of the sums. -/
theorem bsum_blocks (k n : ℕ) (f : ℕ → Bits → ℤ) :
    bsum (k * n) (fun x => prodN (fun t => f t (blk n t x)) k)
      = prodN (fun t => bsum n (f t)) k := by
  induction k with
  | zero => rw [Nat.zero_mul]; rfl
  | succ k ih =>
    rw [Nat.succ_mul, bsum_app]
    have h : ∀ x y, prodN (fun t => f t (blk n t (app (k * n) x y))) (k + 1)
        = prodN (fun t => f t (blk n t x)) k * f k (trunc n y) := by
      intro x y
      change prodN _ k * f k (blk n k (app (k * n) x y)) = _
      rw [blk_app_last, prodN_congr fun t ht => by rw [blk_app_lo ht]]
    rw [bsum_congr fun x => bsum_congr fun y => h x y, bsum_prod_sep, ih, ← bsum_trunc]
    rfl

/-! ## Chains of slices and matrix products -/

section Path

variable (m : ℕ) (D : Bits → ℤ) (K : Bits → Bits → ℤ)

/-- The matrix product `K D K ⋯ D K` with `k + 1` factors `K`, as a function of the two end
slices. -/
def path : ℕ → Bits → Bits → ℤ
  | 0, s, s' => K s s'
  | k + 1, s, s' => bsum m (fun r => K s r * D r * path k r s')

/-- The slices of a chain of length `k + 1`: `s` at time `0`, block `t − 1` of `X` at time `t`,
`s'` at time `k + 1`. -/
def st (k : ℕ) (s s' X : Bits) (t : ℕ) : Bits :=
  if t = 0 then s else if t = k + 1 then s' else blk m (t - 1) X

/-- The weight of a chain with intermediate slices `X`. -/
def chain (k : ℕ) (s s' X : Bits) : ℤ :=
  prodN (fun t => D (blk m t X)) k
    * prodN (fun t => K (st m k s s' X t) (st m k s s' X (t + 1))) (k + 1)

/-- `K` depends only on the first `m` variables of both slices. -/
def Dep2 (K : Bits → Bits → ℤ) : Prop :=
  ∀ s1 s2 r1 r2 : Bits, (∀ i, i < m → s1 i = s2 i) → (∀ i, i < m → r1 i = r2 i) →
    K s1 r1 = K s2 r2

theorem st_shift (k : ℕ) (s s' r X : Bits) (t i : ℕ) (hi : i < m) :
    st m (k + 1) s s' (app m r X) (t + 1) i = st m k r s' X t i := by
  unfold st
  rw [if_neg (Nat.succ_ne_zero t)]
  by_cases h0 : t = 0
  · subst h0
    rw [if_neg (by omega), if_pos rfl]
    exact blk_app_zero m r X i hi
  · rw [if_neg h0]
    by_cases h1 : t = k + 1
    · rw [if_pos (by omega), if_pos h1]
    · rw [if_neg (by omega), if_neg h1, Nat.add_sub_cancel,
        show t = (t - 1) + 1 by omega, blk_app_succ, Nat.add_sub_cancel]

theorem path_dep (hK : Dep2 m K) (k : ℕ) : Dep2 m (path m D K k) := by
  induction k with
  | zero => exact hK
  | succ k ih =>
    intro s1 s2 r1 r2 hs hr
    change bsum m _ = bsum m _
    exact bsum_congr fun r => by
      rw [hK s1 s2 r r hs (fun _ _ => rfl), ih r r r1 r2 (fun _ _ => rfl) hr]

/-- **The sum over the intermediate slices of a chain is the matrix product.** -/
theorem chain_sum (hD : Dep m D) (hK : Dep2 m K) (k : ℕ) (s s' : Bits) :
    bsum (k * m) (chain m D K k s s') = path m D K k s s' := by
  induction k generalizing s with
  | zero =>
    rw [Nat.zero_mul]
    change 1 * (1 * K (st m 0 s s' _ 0) (st m 0 s s' _ 1)) = K s s'
    unfold st
    rw [if_pos rfl, if_neg (by decide), if_pos rfl, Int.one_mul, Int.one_mul]
  | succ k ih =>
    rw [Nat.succ_mul, Nat.add_comm, bsum_app]
    change _ = bsum m (fun r => K s r * D r * path m D K k r s')
    refine bsum_congr fun r => ?_
    have hc : ∀ X, chain m D K (k + 1) s s' (app m r X) = K s r * D r * chain m D K k r s' X := by
      intro X
      unfold chain
      rw [prodN_succ', prodN_succ']
      have e1 : D (blk m 0 (app m r X)) = D r :=
        hD _ _ fun i hi => blk_app_zero m r X i hi
      have e2 : prodN (fun t => D (blk m (t + 1) (app m r X))) k
          = prodN (fun t => D (blk m t X)) k :=
        prodN_congr fun t _ => by rw [blk_app_succ]
      have e3 : K (st m (k + 1) s s' (app m r X) 0) (st m (k + 1) s s' (app m r X) (0 + 1))
          = K s r := by
        apply hK
        · intro i _; unfold st; rw [if_pos rfl]
        · intro i hi; rw [st_shift m k s s' r X 0 i hi]; unfold st; rw [if_pos rfl]
      have e4 : prodN (fun t => K (st m (k + 1) s s' (app m r X) (t + 1))
            (st m (k + 1) s s' (app m r X) (t + 1 + 1))) (k + 1)
          = prodN (fun t => K (st m k r s' X t) (st m k r s' X (t + 1))) (k + 1) :=
        prodN_congr fun t _ => hK _ _ _ _ (fun i hi => st_shift m k s s' r X t i hi)
          (fun i hi => st_shift m k s s' r X (t + 1) i hi)
      rw [e1, e2, e3, e4]
      ring
    rw [bsum_congr hc, bsum_mul_left, ih r]

end Path

/-! ## The lattice: slices of a configuration -/

section Lattice

variable (C : SpComplex) (N : ℕ) (z xs xτ y : Bits)

/-- A configuration in the reflection-adapted form: fixed slices `z`, positive half made of the
spatial slices `xs` and the temporal slices `xτ`, negative half `y`. -/
abbrev Uc : Cfg := cfg C N (glue3 (2 * C.nL) (nH C N) z (app ((N - 1) * C.nL) xs xτ) y)

theorem Uc_sp0 (l : ℕ) (hl : l < C.nL) : Uc C N z xs xτ y (.sp 0 l) = z l := by
  change glue3 _ _ _ _ _ (idx C N (.sp 0 l)) = _
  rw [idx_sp, if_pos rfl]
  unfold glue3
  rw [if_pos (by omega)]

theorem Uc_spN (hN : 0 < N) (l : ℕ) (hl : l < C.nL) :
    Uc C N z xs xτ y (.sp N l) = z (C.nL + l) := by
  change glue3 _ _ _ _ _ (idx C N (.sp N l)) = _
  rw [idx_sp, if_neg (by omega), if_pos rfl]
  unfold glue3
  rw [if_pos (by omega)]

theorem Uc_spt (t : ℕ) (h0 : 0 < t) (ht : t < N) (l : ℕ) (hl : l < C.nL) :
    Uc C N z xs xτ y (.sp t l) = blk C.nL (t - 1) xs l := by
  change glue3 _ _ _ _ _ (idx C N (.sp t l)) = _
  have hb := mul_add_lt (t := t - 1) (N := N - 1) (by omega) hl
  have hH : nH C N = (N - 1) * C.nL + N * C.nS := rfl
  rw [idx_sp, if_neg (by omega), if_neg (by omega), if_pos ht]
  unfold glue3 app blk
  rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, if_pos hb, if_pos hl]

theorem Uc_tm (t : ℕ) (ht : t < N) (i : ℕ) (hi : i < C.nS) :
    Uc C N z xs xτ y (.tm t i) = blk C.nS t xτ i := by
  change glue3 _ _ _ _ _ (idx C N (.tm t i)) = _
  have hb := mul_add_lt ht hi
  have hH : nH C N = (N - 1) * C.nL + N * C.nS := rfl
  rw [idx_tm, if_pos ht]
  unfold glue3 app blk
  rw [if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left, if_neg (by omega),
    Nat.add_sub_cancel_left, if_pos hi]

/-- The spatial slice of `Uc` at time `t ≤ N`. -/
theorem Uc_st (hN : 0 < N) (t : ℕ) (ht : t ≤ N) (l : ℕ) (hl : l < C.nL) :
    Uc C N z xs xτ y (.sp t l)
      = st C.nL (N - 1) (blk C.nL 0 z) (blk C.nL 1 z) xs t l := by
  unfold st
  by_cases h0 : t = 0
  · subst h0
    rw [if_pos rfl, Uc_sp0 C N z xs xτ y l hl]
    unfold blk; rw [if_pos hl, Nat.zero_mul, Nat.zero_add]
  · rw [if_neg h0]
    by_cases h1 : t = N
    · subst h1
      rw [if_pos (by omega), Uc_spN C t z xs xτ y hN l hl]
      unfold blk; rw [if_pos hl, Nat.one_mul]
    · rw [if_neg (by omega), Uc_spt C N z xs xτ y t (by omega) (by omega) l hl]

theorem posW_Uc (hN : 0 < N) (a b : ℤ) :
    posW C N a b (Uc C N z xs xτ y)
      = prodN (fun t => dD C a b (blk C.nL t xs)) (N - 1)
        * prodN (fun t => kT C a b (st C.nL (N - 1) (blk C.nL 0 z) (blk C.nL 1 z) xs t)
            (st C.nL (N - 1) (blk C.nL 0 z) (blk C.nL 1 z) xs (t + 1)) (blk C.nS t xτ)) N := by
  unfold posW
  congr 1
  · refine prodN_congr fun t ht => ?_
    unfold wS dD plqS
    refine prodN_congr fun p hp => ?_
    rw [Uc_spt C N z xs xτ y (t + 1) (by omega) (by omega) _ (C.p0_lt p hp),
      Uc_spt C N z xs xτ y (t + 1) (by omega) (by omega) _ (C.p1_lt p hp),
      Uc_spt C N z xs xτ y (t + 1) (by omega) (by omega) _ (C.p2_lt p hp),
      Uc_spt C N z xs xτ y (t + 1) (by omega) (by omega) _ (C.p3_lt p hp), Nat.add_sub_cancel]
  · refine prodN_congr fun t ht => ?_
    unfold wT kT plqT
    refine prodN_congr fun l hl => ?_
    have hn : tnext N t = t + 1 := by unfold tnext; exact Nat.mod_eq_of_lt (by omega)
    rw [hn, Uc_st C N z xs xτ y hN t (by omega) l hl,
      Uc_st C N z xs xτ y hN (t + 1) (by omega) l hl,
      Uc_tm C N z xs xτ y t ht _ (C.tgt_lt l hl), Uc_tm C N z xs xτ y t ht _ (C.src_lt l hl)]

theorem planeW_Uc (hN : 0 < N) (a b : ℤ) :
    planeW C N a b (Uc C N z xs xτ y) = dD C a b (blk C.nL 0 z) * dD C a b (blk C.nL 1 z) := by
  unfold planeW wS dD plqS
  congr 1
  · refine prodN_congr fun p hp => ?_
    rw [Uc_st C N z xs xτ y hN 0 (Nat.zero_le _) _ (C.p0_lt p hp),
      Uc_st C N z xs xτ y hN 0 (Nat.zero_le _) _ (C.p1_lt p hp),
      Uc_st C N z xs xτ y hN 0 (Nat.zero_le _) _ (C.p2_lt p hp),
      Uc_st C N z xs xτ y hN 0 (Nat.zero_le _) _ (C.p3_lt p hp)]
    unfold st; rw [if_pos rfl]
  · refine prodN_congr fun p hp => ?_
    rw [Uc_st C N z xs xτ y hN N (Nat.le_refl _) _ (C.p0_lt p hp),
      Uc_st C N z xs xτ y hN N (Nat.le_refl _) _ (C.p1_lt p hp),
      Uc_st C N z xs xτ y hN N (Nat.le_refl _) _ (C.p2_lt p hp),
      Uc_st C N z xs xτ y hN N (Nat.le_refl _) _ (C.p3_lt p hp)]
    unfold st; rw [if_neg (by omega), if_pos (by omega)]

end Lattice

theorem dD_dep (C : SpComplex) (a b : ℤ) : Dep C.nL (dD C a b) := by
  intro u v h
  unfold dD
  refine prodN_congr fun p hp => ?_
  rw [h _ (C.p0_lt p hp), h _ (C.p1_lt p hp), h _ (C.p2_lt p hp), h _ (C.p3_lt p hp)]

theorem tK_dep (C : SpComplex) (a b : ℤ) : Dep2 C.nL (tK C a b) := by
  intro s1 s2 r1 r2 hs hr
  unfold tK kT
  refine bsum_congr fun τ => prodN_congr fun l hl => ?_
  rw [hs l hl, hr l hl]

/-- The transfer-matrix product `K D K ⋯ D K` (`N` factors `K`) of the lattice. -/
def tPath (C : SpComplex) (N : ℕ) (a b : ℤ) : Bits → Bits → ℤ :=
  path C.nL (dD C a b) (tK C a b) (N - 1)

/-- **The amplitude of the positive half is the transfer-matrix product.** -/
theorem amp_eq (C : SpComplex) (N : ℕ) (hN : 0 < N) (a b : ℤ) (z y : Bits) :
    bsum (nH C N) (fun x => posW C N a b (cfg C N (glue3 (2 * C.nL) (nH C N) z x y)))
      = tPath C N a b (blk C.nL 0 z) (blk C.nL 1 z) := by
  have hH : nH C N = (N - 1) * C.nL + N * C.nS := rfl
  rw [hH, bsum_app]
  rw [← hH]
  have h1 : ∀ xs, bsum (N * C.nS) (fun xτ => posW C N a b (Uc C N z xs xτ y))
      = chain C.nL (dD C a b) (tK C a b) (N - 1) (blk C.nL 0 z) (blk C.nL 1 z) xs := by
    intro xs
    rw [bsum_congr fun xτ => posW_Uc C N z xs xτ y hN a b, bsum_mul_left, bsum_blocks]
    unfold chain
    rw [Nat.sub_add_cancel hN]
    rfl
  rw [bsum_congr h1]
  exact chain_sum C.nL (dD C a b) (tK C a b) (dD_dep C a b) (tK_dep C a b) (N - 1) _ _

/-- `F` depends only on the links of the two fixed slices `t = 0`, `t = N`. -/
def DependsPlane (C : SpComplex) (N : ℕ) (F : Cfg → ℤ) : Prop :=
  ∀ U V : Cfg, (∀ l, Plane C N l → U l = V l) → F U = F V

/-- **The transfer-matrix formula** for observables of the two fixed slices, every period `2N`:
`Σ_U w(U) F(U) = Σ_{s,s'} D(s) D(s') F(s, s') P(s,s')²` with `P = K D ⋯ D K`. -/
theorem expNum_plane (C : SpComplex) (N : ℕ) (hN : 0 < N) (a b : ℤ) (F : Cfg → ℤ)
    (hF : DependsPlane C N F) :
    expNum C N a b F = bsum C.nL (fun s => bsum C.nL (fun s' =>
      dD C a b s * dD C a b s'
        * F (cfg C N (glue3 (2 * C.nL) (nH C N) (app C.nL s s') (fun _ => false)
            (fun _ => false)))
        * (tPath C N a b s s' * tPath C N a b s s'))) := by
  have hval : ∀ l, PosHalf C N l → Valid C N l := by
    intro l hl
    cases l with
    | sp t l => exact ⟨by have := hl.1; omega, hl.2⟩
    | tm t i => exact ⟨by have := hl.1; omega, hl.2⟩
  have hplane : ∀ z x y, ∀ l, Plane C N l →
      cfg C N (glue3 (2 * C.nL) (nH C N) z x y) l
        = cfg C N (glue3 (2 * C.nL) (nH C N) z (fun _ => false) (fun _ => false)) l := by
    intro z x y l hl
    unfold cfg glue3
    rw [if_pos (idx_plane C N hN l hl), if_pos (idx_plane C N hN l hl)]
  unfold expNum cfgSum nLinks
  rw [bsum_split3]
  have hβ : ∀ z x y, posW C N a b (cfg C N (glue3 (2 * C.nL) (nH C N) z x y))
      = posW C N a b (cfg C N (glue3 (2 * C.nL) (nH C N) z x (fun _ => false))) := by
    intro z x y
    exact posW_congr C N a b fun l hl => by
      unfold cfg glue3
      have hp := idx_pos C N l hl
      by_cases h1 : idx C N l < 2 * C.nL
      · rw [if_pos h1, if_pos h1]
      · rw [if_neg h1, if_neg h1, if_pos hp, if_pos hp]
  have hterm : ∀ z x y,
      weight C N a b (cfg C N (glue3 (2 * C.nL) (nH C N) z x y))
          * F (cfg C N (glue3 (2 * C.nL) (nH C N) z x y))
        = dD C a b (blk C.nL 0 z) * dD C a b (blk C.nL 1 z)
          * F (cfg C N (glue3 (2 * C.nL) (nH C N) z (fun _ => false) (fun _ => false)))
          * (posW C N a b (cfg C N (glue3 (2 * C.nL) (nH C N) z x (fun _ => false)))
            * posW C N a b (cfg C N (glue3 (2 * C.nL) (nH C N) z y (fun _ => false)))) := by
    intro z x y
    rw [weight_factor C N hN]
    have e1 : posW C N a b (theta N (cfg C N (glue3 (2 * C.nL) (nH C N) z x y)))
        = posW C N a b (cfg C N (glue3 (2 * C.nL) (nH C N) z y (fun _ => false))) := by
      rw [← hβ z y x, ← sw_glue3 (2 * C.nL) (nH C N) z x y]
      exact posW_congr C N a b fun l hl => (cfg_sw C N hN _ l (hval l hl)).symm
    have e2 : planeW C N a b (cfg C N (glue3 (2 * C.nL) (nH C N) z x y))
        = dD C a b (blk C.nL 0 z) * dD C a b (blk C.nL 1 z) := by
      have h := planeW_Uc C N z (fun _ => false) (fun _ => false) (fun _ => false) hN a b
      rw [← h]
      exact planeW_congr C N a b fun l hl => by
        exact (hplane z x y l hl).trans (hplane z _ _ l hl).symm
    rw [e1, e2, hβ z x y, hF _ _ (hplane z x y)]
    ring
  rw [bsum_congr fun z => bsum_congr fun x => bsum_congr fun y => hterm z x y]
  rw [Nat.two_mul, bsum_app, ← Nat.two_mul]
  refine bsum_congr fun s => bsum_congr fun s' => ?_
  have hs : ∀ (c : ℤ) (β : Bits → ℤ), bsum (nH C N) (fun x => bsum (nH C N) (fun y =>
      c * (β x * β y))) = c * (bsum (nH C N) β * bsum (nH C N) β) := by
    intro c β
    rw [← bsum_prod_sep, ← bsum_mul_left]
    exact bsum_congr fun x => by rw [← bsum_mul_left]
  rw [hs, amp_eq C N hN a b _ (fun _ => false)]
  have d0 : dD C a b (blk C.nL 0 (app C.nL s s')) = dD C a b s :=
    dD_dep C a b _ _ fun i hi => blk_app_zero C.nL s s' i hi
  have d1 : dD C a b (blk C.nL 1 (app C.nL s s')) = dD C a b s' :=
    dD_dep C a b _ _ fun i hi => blk_app_one C.nL s s' i hi
  have p0 : tPath C N a b (blk C.nL 0 (app C.nL s s')) (blk C.nL 1 (app C.nL s s'))
      = tPath C N a b s s' :=
    path_dep C.nL (dD C a b) (tK C a b) (tK_dep C a b) (N - 1) _ _ _ _
      (fun i hi => blk_app_zero C.nL s s' i hi) (fun i hi => blk_app_one C.nL s s' i hi)
  rw [d0, d1, p0]

/-- **`Z = Σ_{s,s'} D(s) D(s') P(s,s')²`**, `P = K D ⋯ D K` (`N` factors): the partition
function on `ℤ/2N × Σ` through the transfer matrix, for every `N ≥ 1`. -/
theorem Z_slices (C : SpComplex) (N : ℕ) (hN : 0 < N) (a b : ℤ) :
    Z C N a b = bsum C.nL (fun s => bsum C.nL (fun s' =>
      dD C a b s * dD C a b s' * (tPath C N a b s s' * tPath C N a b s s'))) := by
  have h := expNum_plane C N hN a b (fun _ => 1) (fun _ _ _ => rfl)
  unfold expNum at h
  have e : Z C N a b = cfgSum C N (fun U => weight C N a b U * 1) := by
    unfold Z cfgSum
    exact bsum_congr fun u => (Int.mul_one _).symm
  rw [e, h]
  exact bsum_congr fun s => bsum_congr fun s' => by rw [Int.mul_one]

end TDLean.Millennium.YangMills.Lattice

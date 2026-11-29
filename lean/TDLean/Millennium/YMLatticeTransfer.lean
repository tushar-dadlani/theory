import TDLean.Millennium.YMLattice

/-!
# YM-1: transfer matrix, the lattices in dimension 2 and 3, and an exact gap

Continues `YMLattice.lean` (ℤ/2 lattice gauge theory on `ℤ/2N × Σ`).

* **Instances.** `ring L`: the spatial circle `ℤ/L` (spacetime dimension `d = 2`, no spatial
  plaquettes). `torus2 L₁ L₂`: the spatial torus `ℤ/L₁ × ℤ/L₂` (`d = 3`), with `torus2_closed`:
  every plaquette is a closed loop, so `weight_gauge` applies. `reflection_positivity` holds on
  both for all sizes (`rp_ring`, `rp_torus2`).
* **Transfer matrix.** On spatial link configurations `s, s'` of one time slice,
  `tK C a b s s' = Σ_τ Π_ℓ (b + a σ_ℓ(s, τ, s'))` (sum over the temporal links `τ`, product
  over the temporal plaquettes between the slices) and the diagonal `dD C a b s` (spatial
  plaquettes of the slice). `tK_symm`: `tK` is symmetric; `tK_nonneg`, `dD_nonneg`: the entries
  are nonnegative for `t = a / b ∈ [-1, 1]`.
* **`Z_two`**: for time period `2` (`N = 1`), `Z = Σ_{s, s'} D(s) K(s, s') D(s') K(s', s)`,
  i.e. `Z = Tr((DK)²)`, for every spatial complex.
* **Exact spectrum on the ring `L = 2`, symbolic in `a, b`** (`ring2_spectrum`): the four Walsh
  characters `1, W, χ₀, χ₁` of the two spatial links are eigenvectors of `tK`, with eigenvalues
  `16 b²` (vacuum), `16 a²` (the Wilson loop `W` around the circle), `0`, `0` (gauge-variant
  states). They are an orthogonal basis (`ring2_walsh_orth`), so this is the whole spectrum.
  **`ring2_gap`**: for `0 ≤ a < b` (`0 ≤ t < 1`), `0 ≤ 16a² < 16b²`, i.e. a spectral gap; the
  ratio is `λ₁/λ₀ = t²`, so correlations of the Wilson loop decay like `t^{2|Δt|}`: this is
  the `d = 2` area law and the lattice mass gap `−2 log t > 0`, at every coupling `t < 1`.
  The same computation on the three-site ring is `ring3_spectrum` (`64 b³`, `64 a³`, `0`).

The general Walsh-character argument (`λ_S = 2^L (2a)^{|S|} (2b)^{L−|S|} · [S closed]`) is not
formalised; the spectrum is proved for `L = 2, 3` only. The transfer-matrix formula for every
period `2N` is `Z_slices` / `expNum_plane` (`YMLatticeSlices.lean`), and the exact solution on
`ℤ/2N × ℤ/2` with exponential decay of Wilson-loop correlations is `YMLatticeExact.lean`.
Nothing here concerns the continuum limit.
-/

namespace TDLean.Millennium.YangMills.Lattice

/-! ## The spatial lattices -/

/-- The spatial circle `ℤ/L`: sites `i`, links `i → i + 1`, no plaquettes (`d = 2`). -/
def ring (L : ℕ) : SpComplex where
  nS := L
  nL := L
  src := fun l => l
  tgt := fun l => (l + 1) % L
  nP := 0
  p0 := fun p => p
  p1 := fun p => p
  p2 := fun p => p
  p3 := fun p => p
  src_lt := fun _ h => h
  tgt_lt := fun _ h => Nat.mod_lt _ (by omega)
  p0_lt := fun _ h => absurd h (Nat.not_lt_zero _)
  p1_lt := fun _ h => absurd h (Nat.not_lt_zero _)
  p2_lt := fun _ h => absurd h (Nat.not_lt_zero _)
  p3_lt := fun _ h => absurd h (Nat.not_lt_zero _)

theorem ring_closed (L : ℕ) : (ring L).Closed := fun _ h => absurd h (Nat.not_lt_zero _)

/-- The site `(x + 1, y)` of `ℤ/L₁ × ℤ/L₂`, sites numbered `x + L₁ y`. -/
def east (L1 : ℕ) (s : ℕ) : ℕ := (s % L1 + 1) % L1 + L1 * (s / L1)

/-- The site `(x, y + 1)`. -/
def north (L1 L2 : ℕ) (s : ℕ) : ℕ := s % L1 + L1 * ((s / L1 + 1) % L2)

/-- The neighbour of site `s` in direction `0` (east) or `1` (north). -/
def step (L1 L2 : ℕ) (s dir : ℕ) : ℕ := if dir = 0 then east L1 s else north L1 L2 s

theorem site_lt {L1 L2 x y : ℕ} (hx : x < L1) (hy : y < L2) : x + L1 * y < L1 * L2 := by
  have h := mul_add_lt (n := L1) hy hx
  rw [Nat.mul_comm L1 y, Nat.add_comm, Nat.mul_comm L1 L2]
  exact h

theorem div_lt_L2 {L1 L2 s : ℕ} (hs : s < L1 * L2) : s / L1 < L2 := by
  have h1 : 0 < L1 := by
    rcases Nat.eq_zero_or_pos L1 with h | h
    · rw [h, Nat.zero_mul] at hs; omega
    · exact h
  exact (Nat.div_lt_iff_lt_mul h1).2 (by rw [Nat.mul_comm]; exact hs)

theorem east_lt {L1 L2 s : ℕ} (hs : s < L1 * L2) : east L1 s < L1 * L2 := by
  have h1 : 0 < L1 := by
    rcases Nat.eq_zero_or_pos L1 with h | h
    · rw [h, Nat.zero_mul] at hs; omega
    · exact h
  exact site_lt (Nat.mod_lt _ h1) (div_lt_L2 hs)

theorem north_lt {L1 L2 s : ℕ} (hs : s < L1 * L2) : north L1 L2 s < L1 * L2 := by
  have h1 : 0 < L1 := by
    rcases Nat.eq_zero_or_pos L1 with h | h
    · rw [h, Nat.zero_mul] at hs; omega
    · exact h
  have h2 : 0 < L2 := by
    rcases Nat.eq_zero_or_pos L2 with h | h
    · rw [h, Nat.mul_zero] at hs; omega
    · exact h
  exact site_lt (Nat.mod_lt _ h1) (Nat.mod_lt _ h2)

theorem site_mod {L1 x y : ℕ} (hx : x < L1) : (x + L1 * y) % L1 = x := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx]

theorem site_div {L1 x y : ℕ} (hx : x < L1) : (x + L1 * y) / L1 = y := by
  rw [Nat.mul_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hx, Nat.zero_add]

/-- East and north steps commute: the plaquettes of the torus close. -/
theorem east_north (L1 L2 s : ℕ) (h1 : 0 < L1) :
    east L1 (north L1 L2 s) = north L1 L2 (east L1 s) := by
  unfold east north
  have hx : s % L1 < L1 := Nat.mod_lt _ h1
  have hx' : (s % L1 + 1) % L1 < L1 := Nat.mod_lt _ h1
  rw [site_mod hx, site_div hx, site_mod hx', site_div hx']

theorem dir_lt (l : ℕ) : l % 2 < 2 := Nat.mod_lt _ (by decide)

theorem link_site_lt {L1 L2 l : ℕ} (hl : l < 2 * (L1 * L2)) : l / 2 < L1 * L2 :=
  (Nat.div_lt_iff_lt_mul (by decide)).2 (by rw [Nat.mul_comm]; exact hl)

theorem step_lt {L1 L2 s d : ℕ} (hs : s < L1 * L2) : step L1 L2 s d < L1 * L2 := by
  unfold step
  by_cases h : d = 0
  · rw [if_pos h]; exact east_lt hs
  · rw [if_neg h]; exact north_lt hs

/-- The spatial torus `ℤ/L₁ × ℤ/L₂` (`d = 3`): site `s = x + L₁ y`; link `2s + dir` from `s`
to its neighbour in direction `dir`; plaquette `s` with links `(s, E)`, `(s + E, N)`,
`(s + N, E)`, `(s, N)`. -/
def torus2 (L1 L2 : ℕ) : SpComplex where
  nS := L1 * L2
  nL := 2 * (L1 * L2)
  src := fun l => l / 2
  tgt := fun l => step L1 L2 (l / 2) (l % 2)
  nP := L1 * L2
  p0 := fun p => 2 * p
  p1 := fun p => 2 * east L1 p + 1
  p2 := fun p => 2 * north L1 L2 p
  p3 := fun p => 2 * p + 1
  src_lt := fun _ h => link_site_lt h
  tgt_lt := fun _ h => step_lt (link_site_lt h)
  p0_lt := fun _ h => by omega
  p1_lt := fun _ h => by have := east_lt h; omega
  p2_lt := fun _ h => by have := north_lt h; omega
  p3_lt := fun _ h => by omega

theorem div2_a (s : ℕ) : 2 * s / 2 = s := by omega
theorem div2_b (s : ℕ) : (2 * s + 1) / 2 = s := by omega
theorem mod2_a (s : ℕ) : 2 * s % 2 = 0 := by omega
theorem mod2_b (s : ℕ) : (2 * s + 1) % 2 = 1 := by omega

/-- **Every plaquette of the torus is a closed loop**, so the weight is gauge invariant. -/
theorem torus2_closed (L1 L2 : ℕ) : (torus2 L1 L2).Closed := by
  intro p hp g
  have h1 : 0 < L1 := by
    rcases Nat.eq_zero_or_pos L1 with h | h
    · exact absurd hp (by change ¬p < L1 * L2; rw [h, Nat.zero_mul]; omega)
    · exact h
  change xor (xor (xor (g (2 * p / 2)) (g (step L1 L2 (2 * p / 2) (2 * p % 2))))
             (xor (g ((2 * east L1 p + 1) / 2))
                  (g (step L1 L2 ((2 * east L1 p + 1) / 2) ((2 * east L1 p + 1) % 2)))))
        (xor (xor (g (2 * north L1 L2 p / 2))
                  (g (step L1 L2 (2 * north L1 L2 p / 2) (2 * north L1 L2 p % 2))))
             (xor (g ((2 * p + 1) / 2)) (g (step L1 L2 ((2 * p + 1) / 2) ((2 * p + 1) % 2)))))
      = false
  rw [div2_a, div2_b, div2_a, div2_b, mod2_a, mod2_b, mod2_a, mod2_b]
  unfold step
  rw [if_pos rfl, if_neg (by decide), if_pos rfl, if_neg (by decide), east_north L1 L2 p h1]
  generalize g p = A
  generalize g (east L1 p) = B
  generalize g (north L1 L2 p) = C
  generalize g (north L1 L2 (east L1 p)) = D
  revert A B C D; decide

/-- Reflection positivity on `ℤ/2N × ℤ/L` (`d = 2`), every size. -/
theorem rp_ring (L N : ℕ) (hN : 0 < N) (a b : ℤ) (h1 : -b ≤ a) (h2 : a ≤ b) (F : Cfg → ℤ)
    (hF : DependsPos (ring L) N F) :
    0 ≤ cfgSum (ring L) N (fun U => weight (ring L) N a b U * (F U * F (theta N U))) :=
  reflection_positivity (ring L) N hN a b h1 h2 F hF

/-- Reflection positivity on `ℤ/2N × ℤ/L₁ × ℤ/L₂` (`d = 3`), every size. -/
theorem rp_torus2 (L1 L2 N : ℕ) (hN : 0 < N) (a b : ℤ) (h1 : -b ≤ a) (h2 : a ≤ b)
    (F : Cfg → ℤ) (hF : DependsPos (torus2 L1 L2) N F) :
    0 ≤ cfgSum (torus2 L1 L2) N
      (fun U => weight (torus2 L1 L2) N a b U * (F U * F (theta N U))) :=
  reflection_positivity (torus2 L1 L2) N hN a b h1 h2 F hF

/-- Gauge invariance of the weight on the `d = 3` torus. -/
theorem weight_gauge_torus2 (L1 L2 N : ℕ) (a b : ℤ) (g : ℕ → ℕ → Bool) (U : Cfg) :
    weight (torus2 L1 L2) N a b (gauge (torus2 L1 L2) N g U) = weight (torus2 L1 L2) N a b U :=
  weight_gauge _ (torus2_closed L1 L2) N a b g U

/-! ## The transfer matrix -/

/-- The integrand of the transfer matrix: the temporal plaquettes between a slice with spatial
links `s` and the next one with `s'`, the temporal links being `τ`. -/
def kT (C : SpComplex) (a b : ℤ) (s s' τ : Bits) : ℤ :=
  prodN (fun l => fac a b (xor (xor (s l) (τ (C.tgt l))) (xor (s' l) (τ (C.src l))))) C.nL

/-- **The transfer matrix** `K(s, s') = Σ_τ Π_ℓ (b + a σ_ℓ)` between consecutive slices. -/
def tK (C : SpComplex) (a b : ℤ) (s s' : Bits) : ℤ := bsum C.nS (kT C a b s s')

/-- The spatial plaquettes of one slice, a diagonal matrix. -/
def dD (C : SpComplex) (a b : ℤ) (s : Bits) : ℤ :=
  prodN (fun p => fac a b (xor (xor (s (C.p0 p)) (s (C.p1 p))) (xor (s (C.p2 p)) (s (C.p3 p)))))
    C.nP

/-- **The transfer matrix is symmetric.** -/
theorem tK_symm (C : SpComplex) (a b : ℤ) (s s' : Bits) : tK C a b s s' = tK C a b s' s := by
  unfold tK kT
  refine bsum_congr fun τ => prodN_congr fun l _ => ?_
  congr 1
  generalize s l = x
  generalize s' l = y
  generalize τ (C.tgt l) = z
  generalize τ (C.src l) = w
  revert x y z w; decide

/-- **The transfer matrix has nonnegative entries** for `t = a / b ∈ [-1, 1]`. -/
theorem tK_nonneg (C : SpComplex) {a b : ℤ} (h1 : -b ≤ a) (h2 : a ≤ b) (s s' : Bits) :
    0 ≤ tK C a b s s' :=
  bsum_nonneg fun _ => prodN_nonneg fun _ _ => fac_nonneg h1 h2 _

theorem dD_nonneg (C : SpComplex) {a b : ℤ} (h1 : -b ≤ a) (h2 : a ≤ b) (s : Bits) :
    0 ≤ dD C a b s :=
  prodN_nonneg fun _ _ => fac_nonneg h1 h2 _

/-! ## `Z = Tr((DK)²)` for time period 2 -/

theorem nH_one (C : SpComplex) : nH C 1 = C.nS := by
  unfold nH
  rw [Nat.sub_self, Nat.zero_mul, Nat.one_mul, Nat.zero_add]

section ZTwo

variable (C : SpComplex) (s s' x y : Bits)

/-- The configuration of period `2` with slices `s`, `s'` and temporal links `x`, `y`. -/
abbrev U2 : Cfg := cfg C 1 (glue3 (2 * C.nL) (nH C 1) (app C.nL s s') x y)

theorem U2_sp0 (l : ℕ) (hl : l < C.nL) : U2 C s s' x y (.sp 0 l) = s l := by
  change glue3 _ _ _ _ _ (idx C 1 (.sp 0 l)) = _
  rw [idx_sp, if_pos rfl]
  unfold glue3 app
  rw [if_pos (by omega), if_pos hl]

theorem U2_sp1 (l : ℕ) (hl : l < C.nL) : U2 C s s' x y (.sp 1 l) = s' l := by
  change glue3 _ _ _ _ _ (idx C 1 (.sp 1 l)) = _
  rw [idx_sp, if_neg (by decide), if_pos rfl]
  unfold glue3 app
  rw [if_pos (by omega), if_neg (by omega), Nat.add_sub_cancel_left]

theorem U2_tm0 (i : ℕ) (hi : i < C.nS) : U2 C s s' x y (.tm 0 i) = x i := by
  change glue3 _ _ _ _ _ (idx C 1 (.tm 0 i)) = _
  rw [idx_tm, if_pos (by decide), Nat.sub_self, Nat.zero_mul, Nat.zero_mul, Nat.zero_add,
    Nat.zero_add]
  unfold glue3
  rw [nH_one, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]

theorem U2_tm1 (i : ℕ) (hi : i < C.nS) : U2 C s s' x y (.tm 1 i) = y i := by
  change glue3 _ _ _ _ _ (idx C 1 (.tm 1 i)) = _
  rw [idx_tm, if_neg (by decide), nH_one,
    show 2 * 1 - 1 - 1 = 0 by rfl, Nat.zero_mul, Nat.zero_mul,
    Nat.zero_add, Nat.zero_add]
  unfold glue3
  rw [if_neg (by omega), if_neg (by omega), if_pos (by omega),
    show 2 * C.nL + C.nS + i - 2 * C.nL - C.nS = i by omega]

theorem weight_U2 (a b : ℤ) :
    weight C 1 a b (U2 C s s' x y)
      = (dD C a b s * kT C a b s s' x) * (dD C a b s' * kT C a b s' s y) := by
  change 1 * (wS C a b (U2 C s s' x y) 0 * wT C 1 a b (U2 C s s' x y) 0)
      * (wS C a b (U2 C s s' x y) 1 * wT C 1 a b (U2 C s s' x y) 1) = _
  rw [Int.one_mul]
  unfold wS wT dD kT plqS plqT
  have t0 : tnext 1 0 = 1 := rfl
  have t1 : tnext 1 1 = 0 := rfl
  rw [t0, t1]
  congr 2
  · refine prodN_congr fun p hp => ?_
    rw [U2_sp0 C s s' x y _ (C.p0_lt p hp), U2_sp0 C s s' x y _ (C.p1_lt p hp),
      U2_sp0 C s s' x y _ (C.p2_lt p hp), U2_sp0 C s s' x y _ (C.p3_lt p hp)]
  · refine prodN_congr fun l hl => ?_
    rw [U2_sp0 C s s' x y _ hl, U2_sp1 C s s' x y _ hl, U2_tm0 C s s' x y _ (C.tgt_lt l hl),
      U2_tm0 C s s' x y _ (C.src_lt l hl)]
  · refine prodN_congr fun p hp => ?_
    rw [U2_sp1 C s s' x y _ (C.p0_lt p hp), U2_sp1 C s s' x y _ (C.p1_lt p hp),
      U2_sp1 C s s' x y _ (C.p2_lt p hp), U2_sp1 C s s' x y _ (C.p3_lt p hp)]
  · refine prodN_congr fun l hl => ?_
    rw [U2_sp0 C s s' x y _ hl, U2_sp1 C s s' x y _ hl, U2_tm1 C s s' x y _ (C.tgt_lt l hl),
      U2_tm1 C s s' x y _ (C.src_lt l hl)]

end ZTwo

/-- **`Z = Tr((DK)²)`** for time period `2`, on every spatial complex. -/
theorem Z_two (C : SpComplex) (a b : ℤ) :
    Z C 1 a b = bsum C.nL (fun s => bsum C.nL (fun s' =>
      dD C a b s * tK C a b s s' * dD C a b s' * tK C a b s' s)) := by
  unfold Z cfgSum nLinks
  rw [bsum_split3, Nat.two_mul, bsum_app]
  refine bsum_congr fun s => bsum_congr fun s' => ?_
  rw [← Nat.two_mul]
  have h : ∀ x y : Bits, weight C 1 a b (cfg C 1 (glue3 (2 * C.nL) (nH C 1) (app C.nL s s') x y))
      = (dD C a b s * kT C a b s s' x) * (dD C a b s' * kT C a b s' s y) :=
    fun x y => weight_U2 C s s' x y a b
  rw [bsum_congr fun x => bsum_congr fun y => h x y]
  unfold tK
  rw [nH_one]
  rw [bsum_congr fun x => bsum_mul_left C.nS (dD C a b s * kT C a b s s' x)
      (fun y => dD C a b s' * kT C a b s' s y), bsum_mul_right, bsum_mul_left, bsum_mul_left]
  generalize dD C a b s = A
  generalize dD C a b s' = B
  generalize bsum C.nS (kT C a b s s') = P
  generalize bsum C.nS (kT C a b s' s) = Q
  ring

/-! ## The exact spectrum on the rings `L = 2, 3` -/

/-- The sign `(-1)^b ∈ ℤ`. -/
def sgn (x : Bool) : ℤ := if x then -1 else 1

/-- The transfer matrix applied to a vector `v` (a function of the slice configuration). -/
def applyK (C : SpComplex) (a b : ℤ) (v : Bits → ℤ) (s : Bits) : ℤ :=
  bsum C.nL (fun s' => tK C a b s s' * v s')

/-- Evaluate a transfer-matrix entry on a concrete small ring, symbolically in `a, b`. -/
macro "ym_eval" h:ident* : tactic =>
  `(tactic| (simp only [applyK, tK, kT, bsum, prodN, fac, cons, ring, sgn, $[$h:ident],*,
    Bool.xor_true, Bool.xor_false, Bool.not_true, Bool.not_false, Bool.false_eq_true,
    ↓reduceIte] <;> ring))

set_option linter.unusedSimpArgs false

/-- **The spectrum of the transfer matrix on the ring `ℤ/2`** (spacetime `ℤ/2N × ℤ/2`),
symbolically in `a, b`: the vacuum `1` has eigenvalue `16 b²`, the Wilson loop
`W = σ₀ σ₁` has `16 a²`, the two gauge-variant characters have `0`. -/
theorem ring2_spectrum (a b : ℤ) :
    (∀ s, applyK (ring 2) a b (fun _ => 1) s = 16 * b ^ 2) ∧
    (∀ s, applyK (ring 2) a b (fun s => sgn (xor (s 0) (s 1))) s
      = 16 * a ^ 2 * sgn (xor (s 0) (s 1))) ∧
    (∀ s, applyK (ring 2) a b (fun s => sgn (s 0)) s = 0) ∧
    (∀ s, applyK (ring 2) a b (fun s => sgn (s 1)) s = 0) := by
  refine ⟨fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_⟩ <;>
  cases h0 : s 0 <;> cases h1 : s 1 <;> ym_eval h0 h1

/-- The four Walsh characters of the ring `ℤ/2` are orthogonal: a basis of the `4`-dimensional
state space, so `ring2_spectrum` is the whole spectrum. -/
theorem ring2_walsh_orth :
    let v : ℕ → Bits → ℤ := fun i s =>
      if i = 0 then 1 else if i = 1 then sgn (xor (s 0) (s 1))
      else if i = 2 then sgn (s 0) else sgn (s 1)
    ∀ i j, i < 4 → j < 4 → bsum 2 (fun s => v i s * v j s) = if i = j then 4 else 0 := by
  intro v i j hi hj
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
  rcases hi' with rfl | rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl | rfl <;> decide

theorem sq_eq (x : ℤ) : x ^ 2 = x * x := by ring

theorem sq_lt_sq_of {a b : ℤ} (h0 : 0 ≤ a) (h : a < b) : a ^ 2 < b ^ 2 := by
  have h1 : a * a ≤ a * b := Int.mul_le_mul_of_nonneg_left (Int.le_of_lt h) h0
  have h2 : a * b < b * b := Int.mul_lt_mul_of_pos_right h (by omega)
  rw [sq_eq a, sq_eq b]
  omega

/-- **Spectral gap at every coupling `0 ≤ t < 1`** on `ℤ/2N × ℤ/2`: the vacuum eigenvalue
`16 b²` strictly dominates the Wilson-loop eigenvalue `16 a²`, which dominates the rest (`0`).
The ratio is `t²`: the lattice mass gap is `−2 log t`. -/
theorem ring2_gap {a b : ℤ} (h0 : 0 ≤ a) (h : a < b) :
    0 ≤ 16 * a ^ 2 ∧ 16 * a ^ 2 < 16 * b ^ 2 := by
  have := sq_lt_sq_of h0 h
  have h2 : 0 ≤ a ^ 2 := by
    rw [sq_eq a]; exact Int.mul_nonneg h0 h0
  constructor <;> omega

/-- **The spectrum on the ring `ℤ/3`**: vacuum `64 b³`, Wilson loop `σ₀σ₁σ₂` with `64 a³`,
the six other Walsh characters `0`. -/
theorem ring3_spectrum (a b : ℤ) :
    (∀ s, applyK (ring 3) a b (fun _ => 1) s = 64 * b ^ 3) ∧
    (∀ s, applyK (ring 3) a b (fun s => sgn (xor (xor (s 0) (s 1)) (s 2))) s
      = 64 * a ^ 3 * sgn (xor (xor (s 0) (s 1)) (s 2))) ∧
    (∀ s, applyK (ring 3) a b (fun s => sgn (s 0)) s = 0) ∧
    (∀ s, applyK (ring 3) a b (fun s => sgn (s 1)) s = 0) ∧
    (∀ s, applyK (ring 3) a b (fun s => sgn (s 2)) s = 0) ∧
    (∀ s, applyK (ring 3) a b (fun s => sgn (xor (s 0) (s 1))) s = 0) ∧
    (∀ s, applyK (ring 3) a b (fun s => sgn (xor (s 1) (s 2))) s = 0) ∧
    (∀ s, applyK (ring 3) a b (fun s => sgn (xor (s 0) (s 2))) s = 0) := by
  refine ⟨fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_, fun s => ?_,
    fun s => ?_, fun s => ?_⟩ <;>
  cases h0 : s 0 <;> cases h1 : s 1 <;> cases h2 : s 2 <;> ym_eval h0 h1 h2

end TDLean.Millennium.YangMills.Lattice

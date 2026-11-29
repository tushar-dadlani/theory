import TDLean.Millennium.YMLatticeSlices

/-!
# YM-1: exact solution on `ℤ/2N × ℤ/2`, and exponential decay of Wilson-loop correlations

On the two-dimensional lattice `ℤ/2N × ℤ/2` (spatial ring of two sites, `ring 2`), every
`N ≥ 1`, symbolically in the coupling `t = a / b`:

* `tK_ring2`: the transfer matrix is `K(s, s') = 4b² + 4a² W(s) W(s')`, `W = σ₀σ₁` the Wilson
  loop around the spatial circle (eigenvalues `16b²`, `16a²`, `0`, `0`: `ring2_spectrum`);
* `path_ring2`: `Kᴺ(s, s') = 4^{2N−1} (b^{2N} + a^{2N} W(s) W(s'))`;
* **`Z_ring2`**: `Z = 4^{4N} (a^{4N} + b^{4N})`;
* **`wilson_ring2`**: `Σ_U w(U) W₀(U) W_N(U) = 2 · 4^{4N} a^{2N} b^{2N}`, for the Wilson loops
  `W₀`, `W_N` on the time slices `0` and `N`; so
  `⟨W₀ W_N⟩ = 2 t^{2N} / (1 + t^{4N})`;
* **`wilson_decay`**: `⟨W₀ W_N⟩ ≤ 2 t^{2N}`, i.e.
  `(Σ w W₀ W_N) · b^{2N} ≤ 2 a^{2N} · Z`: exponential decay in the time separation `N`, with rate
  `−2 log |t|` (the lattice mass gap), for every `|t| < 1`; `wilson_lower`: `t^{2N} ≤ ⟨W₀ W_N⟩`
  for `0 ≤ t ≤ 1`, so the rate is exact; `wilson_pos`: the correlation is positive.
  In `d = 2` the gauge field has no propagating degrees of freedom and this is exact at all
  couplings; it is the simplest instance of a lattice mass gap. Nothing here concerns `d = 4`
  or the continuum limit.

All proofs go through the general transfer-matrix formula `expNum_plane`
(`YMLatticeSlices.lean`); the closed forms are polynomial identities in `a, b` checked by `ring`
after evaluating the `2²` slice configurations.
-/

namespace TDLean.Millennium.YangMills.Lattice

/-- The Wilson loop of a slice of the ring `ℤ/2`: the product of its two link variables. -/
def wl (s : Bits) : ℤ := sgn (xor (s 0) (s 1))

set_option linter.unusedSimpArgs false

theorem tK_ring2 (a b : ℤ) (s s' : Bits) :
    tK (ring 2) a b s s' = 4 * b ^ 2 + 4 * a ^ 2 * (wl s * wl s') := by
  unfold wl
  cases h0 : s 0 <;> cases h1 : s 1 <;> cases h2 : s' 0 <;> cases h3 : s' 1 <;>
    ym_eval h0 h1 h2 h3

theorem dD_ring2 (a b : ℤ) (s : Bits) : dD (ring 2) a b s = 1 := rfl

/-- Sum over the four slice configurations of the ring `ℤ/2`. -/
theorem bsum2 (f : Bits → ℤ) : bsum 2 f = f (cons false (cons false fun _ => false))
    + f (cons false (cons true fun _ => false)) + (f (cons true (cons false fun _ => false))
    + f (cons true (cons true fun _ => false))) := rfl

theorem wl_ff : wl (cons false (cons false fun _ => false)) = 1 := rfl
theorem wl_tf : wl (cons true (cons false fun _ => false)) = -1 := rfl
theorem wl_ft : wl (cons false (cons true fun _ => false)) = -1 := rfl
theorem wl_tt : wl (cons true (cons true fun _ => false)) = 1 := rfl

/-- **`Kᵏ⁺¹(s, s') = 4^{2k+1} (b^{2k+2} + a^{2k+2} W(s) W(s'))`.** -/
theorem path_ring2 (a b : ℤ) (k : ℕ) (s s' : Bits) :
    path (ring 2).nL (dD (ring 2) a b) (tK (ring 2) a b) k s s'
      = 4 ^ (2 * k + 1) * (b ^ (2 * k + 2) + a ^ (2 * k + 2) * (wl s * wl s')) := by
  induction k generalizing s with
  | zero => change tK (ring 2) a b s s' = _; rw [tK_ring2]; ring
  | succ k ih =>
    change bsum 2 (fun r => tK (ring 2) a b s r * dD (ring 2) a b r
      * path (ring 2).nL (dD (ring 2) a b) (tK (ring 2) a b) k r s') = _
    rw [bsum_congr fun r => by rw [tK_ring2, dD_ring2, ih r], bsum2]
    simp only [wl_ff, wl_tf, wl_ft, wl_tt]
    ring

/-- The configuration built from two slices reads them back on the slices `0` and `N`. -/
theorem cfg_slice0 (C : SpComplex) (N : ℕ) (s s' x y : Bits) (l : ℕ) (hl : l < C.nL) :
    cfg C N (glue3 (2 * C.nL) (nH C N) (app C.nL s s') x y) (.sp 0 l) = s l := by
  unfold cfg
  rw [idx_sp, if_pos rfl]
  unfold glue3 app
  rw [if_pos (by omega), if_pos hl]

theorem cfg_sliceN (C : SpComplex) (N : ℕ) (hN : 0 < N) (s s' x y : Bits) (l : ℕ)
    (hl : l < C.nL) :
    cfg C N (glue3 (2 * C.nL) (nH C N) (app C.nL s s') x y) (.sp N l) = s' l := by
  unfold cfg
  rw [idx_sp, if_neg (by omega), if_pos rfl]
  unfold glue3 app
  rw [if_pos (by omega), if_neg (by omega), Nat.add_sub_cancel_left]

/-- **The partition function of `ℤ/2N × ℤ/2`**: `Z = 4^{4N} (a^{4N} + b^{4N})`. -/
theorem Z_ring2 (N : ℕ) (hN : 0 < N) (a b : ℤ) :
    Z (ring 2) N a b = 4 ^ (4 * N) * (a ^ (4 * N) + b ^ (4 * N)) := by
  rw [Z_slices (ring 2) N hN a b]
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  unfold tPath
  rw [Nat.add_sub_cancel]
  change bsum 2 (fun s => bsum 2 (fun s' => _)) = _
  rw [bsum_congr fun s => bsum_congr fun s' => by rw [path_ring2, dD_ring2, dD_ring2], bsum2]
  simp only [bsum2, wl_ff, wl_tf, wl_ft, wl_tt]
  ring

/-- The product `W₀ W_N` of the Wilson loops on the slices `0` and `N`. -/
def wilson2 (N : ℕ) (U : Cfg) : ℤ :=
  sgn (xor (U (.sp 0 0)) (U (.sp 0 1))) * sgn (xor (U (.sp N 0)) (U (.sp N 1)))

/-- **The Wilson-loop correlation**: `Σ_U w(U) W₀(U) W_N(U) = 2 · 4^{4N} a^{2N} b^{2N}`. -/
theorem wilson_ring2 (N : ℕ) (hN : 0 < N) (a b : ℤ) :
    expNum (ring 2) N a b (wilson2 N) = 2 * 4 ^ (4 * N) * (a ^ (2 * N) * b ^ (2 * N)) := by
  have hF : DependsPlane (ring 2) N (wilson2 N) := by
    intro U V h
    unfold wilson2
    rw [h (.sp 0 0) ⟨Or.inl rfl, by decide⟩, h (.sp 0 1) ⟨Or.inl rfl, by decide⟩,
      h (.sp N 0) ⟨Or.inr rfl, by decide⟩, h (.sp N 1) ⟨Or.inr rfl, by decide⟩]
  rw [expNum_plane (ring 2) N hN a b _ hF]
  have hw : ∀ s s', wilson2 N (cfg (ring 2) N (glue3 (2 * (ring 2).nL) (nH (ring 2) N)
      (app (ring 2).nL s s') (fun _ => false) (fun _ => false))) = wl s * wl s' := by
    intro s s'
    unfold wilson2 wl
    rw [cfg_slice0 _ N s s' _ _ 0 (by decide), cfg_slice0 _ N s s' _ _ 1 (by decide),
      cfg_sliceN _ N hN s s' _ _ 0 (by decide), cfg_sliceN _ N hN s s' _ _ 1 (by decide)]
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  unfold tPath
  rw [Nat.add_sub_cancel]
  change bsum 2 (fun s => bsum 2 (fun s' => _)) = _
  rw [bsum_congr fun s => bsum_congr fun s' => by rw [hw, path_ring2, dD_ring2, dD_ring2], bsum2]
  simp only [bsum2, wl_ff, wl_tf, wl_ft, wl_tt]
  ring

/-- **Exponential decay of the Wilson-loop correlation** on `ℤ/2N × ℤ/2`:
`⟨W₀ W_N⟩ ≤ 2 t^{2N}` (`t = a / b`), stated without division as
`(Σ w W₀ W_N) · b^{2N} ≤ 2 a^{2N} · Z`. -/
theorem wilson_decay (N : ℕ) (hN : 0 < N) (a b : ℤ) :
    expNum (ring 2) N a b (wilson2 N) * b ^ (2 * N) ≤ 2 * a ^ (2 * N) * Z (ring 2) N a b := by
  rw [wilson_ring2 N hN, Z_ring2 N hN]
  have e : 2 * a ^ (2 * N) * (4 ^ (4 * N) * (a ^ (4 * N) + b ^ (4 * N)))
      - 2 * 4 ^ (4 * N) * (a ^ (2 * N) * b ^ (2 * N)) * b ^ (2 * N)
      = 2 * ((4 ^ (2 * N) * a ^ (3 * N)) * (4 ^ (2 * N) * a ^ (3 * N))) := by ring
  have h := int_mul_self_nonneg (4 ^ (2 * N) * a ^ (3 * N))
  have h2 : 0 ≤ 2 * a ^ (2 * N) * (4 ^ (4 * N) * (a ^ (4 * N) + b ^ (4 * N)))
      - 2 * 4 ^ (4 * N) * (a ^ (2 * N) * b ^ (2 * N)) * b ^ (2 * N) := by
    rw [e]; exact Int.mul_nonneg (by decide) h
  exact Int.sub_nonneg.mp h2

/-- The Wilson-loop correlation is strictly positive for `a, b > 0`. -/
theorem wilson_pos (N : ℕ) (hN : 0 < N) {a b : ℤ} (ha : 0 < a) (hb : 0 < b) :
    0 < expNum (ring 2) N a b (wilson2 N) := by
  rw [wilson_ring2 N hN]
  exact Int.mul_pos (Int.mul_pos (by decide) (Int.pow_pos (by decide)))
    (Int.mul_pos (Int.pow_pos ha) (Int.pow_pos hb))

theorem pow_le_pow_of {a b : ℤ} (h0 : 0 ≤ a) (h : a ≤ b) (k : ℕ) : a ^ k ≤ b ^ k := by
  induction k with
  | zero => exact Int.le_of_eq (by rw [Int.pow_zero, Int.pow_zero])
  | succ k ih =>
    rw [Int.pow_succ, Int.pow_succ]
    exact Int.mul_le_mul ih h h0 (Int.le_trans (Int.pow_nonneg h0) ih)

/-- **The decay rate is exact**: `t^{2N} ≤ ⟨W₀ W_N⟩` for `0 ≤ t ≤ 1`, stated as
`a^{2N} · Z ≤ (Σ w W₀ W_N) · b^{2N}`. With `wilson_decay`: `t^{2N} ≤ ⟨W₀ W_N⟩ ≤ 2 t^{2N}`. -/
theorem wilson_lower (N : ℕ) (hN : 0 < N) {a b : ℤ} (h0 : 0 ≤ a) (h : a ≤ b) :
    a ^ (2 * N) * Z (ring 2) N a b ≤ expNum (ring 2) N a b (wilson2 N) * b ^ (2 * N) := by
  rw [wilson_ring2 N hN, Z_ring2 N hN]
  have e : 2 * 4 ^ (4 * N) * (a ^ (2 * N) * b ^ (2 * N)) * b ^ (2 * N)
      - a ^ (2 * N) * (4 ^ (4 * N) * (a ^ (4 * N) + b ^ (4 * N)))
      = ((4 ^ (2 * N) * a ^ N) * (4 ^ (2 * N) * a ^ N)) * (b ^ (4 * N) - a ^ (4 * N)) := by ring
  have h1 := int_mul_self_nonneg (4 ^ (2 * N) * a ^ N)
  have h2 : 0 ≤ b ^ (4 * N) - a ^ (4 * N) := Int.sub_nonneg.mpr (pow_le_pow_of h0 h _)
  have h3 : 0 ≤ 2 * 4 ^ (4 * N) * (a ^ (2 * N) * b ^ (2 * N)) * b ^ (2 * N)
      - a ^ (2 * N) * (4 ^ (4 * N) * (a ^ (4 * N) + b ^ (4 * N))) := by
    rw [e]; exact Int.mul_nonneg h1 h2
  exact Int.sub_nonneg.mp h3

end TDLean.Millennium.YangMills.Lattice

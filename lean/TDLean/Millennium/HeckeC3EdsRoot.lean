import TDLean.Millennium.HeckeC3TorsorApart

/-!
# Route C+ (L2.2): the EDS root statement `ψ_p(x₀) = 0` at route C's `p`-torsion values

`docs/paircong_consolidation.md` §5, §8 row L2.2; `docs/paircong_edsroot_probe.md`.

The `x`-only division polynomial of `E : y² = x³ − x` is the elliptic divisibility sequence `edsW`
(§1), defined over **any** commutative ring by the doubling recursion (no division), with
`B = ψ₂² = 4x³ − 4x`, `f₃ = 3x⁴ − 6x² − 1`, `f₄ = ψ₄/ψ₂ = 2(x⁶ − 5x⁴ − 5x² + 1)`:
* `f_{2m+1} = B²f_{m+2}f_m³ − f_{m−1}f_{m+1}³` (`m` even), `f_{m+2}f_m³ − B²f_{m−1}f_{m+1}³` (`m` odd);
* `f_{2m} = f_m(f_{m+2}f_{m−1}² − f_{m−2}f_{m+1}²)`.
(`ψ_n = f_n` for odd `n`, `ψ_n = ψ₂f_n` for even `n`.)

**The route is analytic, and needs no new analytic input.** For `α = πz` put `g_n = θ₁(nα)`.
* §3 `gth_sig` (T1, unsquared): `θ₃(0)²·θ₁(a+b)θ₁(a−b) = XD(a)XN(b) − XN(a)XD(b)`.
* §3 `g3term`: three instances of it give the **EDS relation of `g`**
  `g₁²·g_{M+N}g_{M−N} = g_{M+1}g_{M−1}g_N² − g_{N+1}g_{N−1}g_M²` (pure ring algebra).
* §2 `h3term`: `H_n = c·w^{n²}·g_n` with `c·w·g₁ = 1` satisfies the normalised EDS relation.
* §2 `eq_edsS` (generic): a sequence with the doubling recurrences and `H₁ = 1`, `H₂² = B`, `H₃ = f₃`,
  `H₄ = H₂f₄`, `H₂` cancellable, **is** `edsW` (times `H₂` at even `n`), by strong induction.
* §4 the initial values, with `c = θ₃(0)⁻¹`, `w = θ₃(0)/θ₁(α)`: from DUP (`ellX_dupN/D`), T1 at `(2α, α)`,
  `(3α, α)` and the addition law `xadd_N` at `(2z, z)`.
* §5 **vanishing**: T1 at `((P+1)α, Pα)` and `X(Pz) = X((P+1)z)` (lattice + evenness, as in `xroot_tors`)
  give `g_{2P+1} = 0`, so `ψ_p(X(z)) = 0` (`edsW_root_of`, `edsW_root_apz`).
* §6 `EdsRoot P` (the statement `rootPoly_of_vanish` consumes, with `ψ_p` in place of `F`) is a
  **theorem**: `edsRoot`. `rootPoly_of_edsRoot` is the glue to `RootPoly`.

Nothing here uses `Classical.choice`.
-/

set_option linter.style.longLine false

namespace TDLean.Millennium.HeckeC3EdsRoot

/-! ## 1. The x-only EDS (generic commutative ring) -/

section generic

variable {S : Type*} [CommRing S]

/-- **The x-only EDS** with parameters `B = ψ₂²`, `f₃ = ψ₃`, `f₄ = ψ₄/ψ₂` (doubling recursion, no
division). For `E : y² = x³ − x` see `psiE`. -/
def edsW (B f3 f4 : S) : ℕ → S
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => f3
  | 4 => f4
  | n + 5 =>
    if n % 2 = 0 then
      if (n / 2) % 2 = 0 then
        B ^ 2 * edsW B f3 f4 (n / 2 + 4) * edsW B f3 f4 (n / 2 + 2) ^ 3
          - edsW B f3 f4 (n / 2 + 1) * edsW B f3 f4 (n / 2 + 3) ^ 3
      else
        edsW B f3 f4 (n / 2 + 4) * edsW B f3 f4 (n / 2 + 2) ^ 3
          - B ^ 2 * edsW B f3 f4 (n / 2 + 1) * edsW B f3 f4 (n / 2 + 3) ^ 3
    else
      edsW B f3 f4 (n / 2 + 3) * (edsW B f3 f4 (n / 2 + 5) * edsW B f3 f4 (n / 2 + 2) ^ 2
        - edsW B f3 f4 (n / 2 + 1) * edsW B f3 f4 (n / 2 + 4) ^ 2)
termination_by n => n
decreasing_by all_goals omega

theorem edsW_one (B f3 f4 : S) : edsW B f3 f4 1 = 1 := by rw [edsW]
theorem edsW_two (B f3 f4 : S) : edsW B f3 f4 2 = 1 := by rw [edsW]
theorem edsW_three (B f3 f4 : S) : edsW B f3 f4 3 = f3 := by rw [edsW]
theorem edsW_four (B f3 f4 : S) : edsW B f3 f4 4 = f4 := by rw [edsW]

/-- Odd step `2k + 5 = 2m + 1`, `m = k + 2`. -/
theorem edsW_odd (B f3 f4 : S) (k : ℕ) :
    edsW B f3 f4 (2 * k + 5) =
      if k % 2 = 0 then
        B ^ 2 * edsW B f3 f4 (k + 4) * edsW B f3 f4 (k + 2) ^ 3
          - edsW B f3 f4 (k + 1) * edsW B f3 f4 (k + 3) ^ 3
      else
        edsW B f3 f4 (k + 4) * edsW B f3 f4 (k + 2) ^ 3
          - B ^ 2 * edsW B f3 f4 (k + 1) * edsW B f3 f4 (k + 3) ^ 3 := by
  have h1 : 2 * k % 2 = 0 := by omega
  have h2 : 2 * k / 2 = k := by omega
  rw [edsW, if_pos h1, h2]

/-- Even step `2k + 6 = 2m`, `m = k + 3`. -/
theorem edsW_even (B f3 f4 : S) (k : ℕ) :
    edsW B f3 f4 (2 * k + 6) =
      edsW B f3 f4 (k + 3) * (edsW B f3 f4 (k + 5) * edsW B f3 f4 (k + 2) ^ 2
        - edsW B f3 f4 (k + 1) * edsW B f3 f4 (k + 4) ^ 2) := by
  have h1 : ¬ ((2 * k + 1) % 2 = 0) := fun h => by
    have e : (2 * k + 1) % 2 = 1 := by omega
    rw [e] at h
    exact Nat.one_ne_zero h
  have h2 : (2 * k + 1) / 2 = k := by omega
  rw [show 2 * k + 6 = (2 * k + 1) + 5 from rfl, edsW, if_neg h1, h2]

/-- `ψ_n` from `edsW`: `s·f_n` at even `n` (`s = ψ₂`), `f_n` at odd `n`. -/
def edsS (B f3 f4 s : S) (n : ℕ) : S := if n % 2 = 0 then s * edsW B f3 f4 n else edsW B f3 f4 n

theorem edsS_ev {B f3 f4 s : S} {n : ℕ} (h : n % 2 = 0) : edsS B f3 f4 s n = s * edsW B f3 f4 n := by
  unfold edsS; rw [if_pos h]

theorem edsS_od {B f3 f4 s : S} {n : ℕ} (h : n % 2 = 1) : edsS B f3 f4 s n = edsW B f3 f4 n := by
  unfold edsS
  rw [if_neg (fun h' => Nat.zero_ne_one (h'.symm.trans h))]

/-- **A sequence with the doubling recurrences and the right initial values is the EDS.** -/
theorem eq_edsS {B f3 f4 : S} (H : ℕ → S) (h1 : H 1 = 1) (h2 : H 2 ^ 2 = B)
    (h2c : ∀ b, H 2 * b = 0 → b = 0) (h3 : H 3 = f3) (h4 : H 4 = H 2 * f4)
    (hodd : ∀ k, H (2 * k + 5) = H (k + 4) * H (k + 2) ^ 3 - H (k + 1) * H (k + 3) ^ 3)
    (heven : ∀ k, H (2 * k + 6) * H 2 = H (k + 3) * (H (k + 5) * H (k + 2) ^ 2 - H (k + 1) * H (k + 4) ^ 2)) :
    ∀ n, 1 ≤ n → H n = edsS B f3 f4 (H 2) n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    match n, ih, hn with
    | 0, _, hn => exact absurd hn (Nat.not_succ_le_zero 0)
    | 1, _, _ => rw [edsS_od (by rfl), edsW_one, h1]
    | 2, _, _ => rw [edsS_ev (by rfl), edsW_two, mul_one]
    | 3, _, _ => rw [edsS_od (by rfl), edsW_three, h3]
    | 4, _, _ => rw [edsS_ev (by rfl), edsW_four, h4]
    | n + 5, ih, _ =>
      have I : ∀ m, m < n + 5 → 1 ≤ m → H m = edsS B f3 f4 (H 2) m := fun m hm h1m => ih m hm h1m
      rcases Nat.mod_two_eq_zero_or_one n with hn2 | hn2
      · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
        rw [edsS_od (by omega), edsW_odd, hodd k, I (k + 4) (by omega) (by omega),
          I (k + 2) (by omega) (by omega), I (k + 1) (by omega) (by omega), I (k + 3) (by omega) (by omega)]
        rcases Nat.mod_two_eq_zero_or_one k with hk | hk
        · rw [if_pos hk, edsS_ev (by omega), edsS_ev (by omega), edsS_od (by omega), edsS_od (by omega)]
          linear_combination (edsW B f3 f4 (k + 4) * edsW B f3 f4 (k + 2) ^ 3 * (H 2 ^ 2 + B)) * h2
        · rw [if_neg (fun h' => Nat.zero_ne_one (h'.symm.trans hk)), edsS_od (by omega), edsS_od (by omega),
            edsS_ev (by omega), edsS_ev (by omega)]
          linear_combination (-(edsW B f3 f4 (k + 1) * edsW B f3 f4 (k + 3) ^ 3 * (H 2 ^ 2 + B))) * h2
      · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
        rw [show 2 * k + 1 + 5 = 2 * k + 6 from rfl] at I ⊢
        rw [edsS_ev (by omega), edsW_even]
        have he := heven k
        rw [I (k + 3) (by omega) (by omega), I (k + 5) (by omega) (by omega),
          I (k + 2) (by omega) (by omega), I (k + 1) (by omega) (by omega), I (k + 4) (by omega) (by omega)] at he
        apply sub_eq_zero.mp
        apply h2c
        rcases Nat.mod_two_eq_zero_or_one k with hk | hk
        · rw [edsS_od (by omega), edsS_od (by omega), edsS_ev (by omega), edsS_od (by omega),
            edsS_ev (by omega)] at he
          linear_combination he
        · rw [edsS_ev (by omega), edsS_ev (by omega), edsS_od (by omega), edsS_ev (by omega),
            edsS_od (by omega)] at he
          linear_combination he

/-- **Scaling**: if `g` satisfies the EDS relation with `g₁²` and `c·w·g₁ = 1`, then
`H_n = c·w^{n²}·g_n` satisfies the normalised EDS relation. -/
theorem h3term (g : ℕ → S) {c w : S}
    (hg : ∀ n d, g 1 ^ 2 * (g (2 * n + 2 + d) * g d)
      = g (n + d + 2) * g (n + d) * g (n + 1) ^ 2 - g (n + 2) * g n * g (n + d + 1) ^ 2)
    (hc : c * w * g 1 = 1) (n d : ℕ) :
    (c * w ^ ((2 * n + 2 + d) * (2 * n + 2 + d)) * g (2 * n + 2 + d)) * (c * w ^ (d * d) * g d)
      = (c * w ^ ((n + d + 2) * (n + d + 2)) * g (n + d + 2)) * (c * w ^ ((n + d) * (n + d)) * g (n + d))
          * (c * w ^ ((n + 1) * (n + 1)) * g (n + 1)) ^ 2
        - (c * w ^ ((n + 2) * (n + 2)) * g (n + 2)) * (c * w ^ (n * n) * g n)
          * (c * w ^ ((n + d + 1) * (n + d + 1)) * g (n + d + 1)) ^ 2 := by
  linear_combination (c ^ 4 * w ^ ((2 * n + 2 + d) * (2 * n + 2 + d)) * w ^ (d * d) * w ^ 2) * hg n d
    - (c ^ 2 * w ^ ((2 * n + 2 + d) * (2 * n + 2 + d)) * w ^ (d * d) * g (2 * n + 2 + d) * g d
      * (c * w * g 1 + 1)) * hc

/-- `h3term` for a named sequence `H_n = c·w^{n²}·g_n`. -/
theorem h3term_H (H g : ℕ → S) {c w : S} (hH : ∀ k, H k = c * w ^ (k * k) * g k)
    (hg : ∀ n d, g 1 ^ 2 * (g (2 * n + 2 + d) * g d)
      = g (n + d + 2) * g (n + d) * g (n + 1) ^ 2 - g (n + 2) * g n * g (n + d + 1) ^ 2)
    (hc : c * w * g 1 = 1) (n d : ℕ) :
    H (2 * n + 2 + d) * H d = H (n + d + 2) * H (n + d) * H (n + 1) ^ 2 - H (n + 2) * H n * H (n + d + 1) ^ 2 := by
  simp only [hH]
  exact h3term g hg hc n d

/-- Cancel a unit. -/
theorem cancel_unit {a b c u : S} (hu : c * u = 1) (h : a * c = b * c) : a = b := by
  linear_combination u * h - (a - b) * hu

end generic

/-! ## 2. `ψ_n` of `E : y² = x³ − x` and the statement -/

/-- `ψ_n(x)` of `y² = x³ − x` in the `edsW` normalisation (`f_n`; `ψ_n = f_n` at odd `n`). -/
def psiE {S : Type*} [CommRing S] (x : S) (n : ℕ) : S :=
  edsW (4 * x ^ 3 - 4 * x) (3 * x ^ 4 - 6 * x ^ 2 - 1) (2 * (x ^ 6 - 5 * x ^ 4 - 5 * x ^ 2 + 1)) n

/-! ## 3. The EDS relation of `θ₁(n·πz)` (route C, `CxQ`) -/

section analytic

open TDLean.Constructive
open TDLean.Millennium.HeckeC3Cx
open TDLean.Millennium.HeckeC3CxMul

/-- `θ₁(πz)` in `CxQ`. -/
def gth (z : Cx) : CxQ := CxQ.mk (Cx.ellTh1 (Cx.ofR R.pi * z))

theorem xd_gth (z : Cx) : xd z = gth z ^ 2 := by
  show CxQ.mk (Cx.ellTh1 (Cx.ofR R.pi * z) * Cx.ellTh1 (Cx.ofR R.pi * z)) = _
  rw [← CxQ.mk_mul]; unfold gth; ring

theorem gth_congr {z w : Cx} (h : Cx.Eqv z w) : gth z = gth w :=
  CxQ.mk_eq_mk (Cx.ellTh1_congr (Cx.mul_respects (Cx.eqv_refl _) h))

/-- **T1, unsquared**: `θ₃(0)²·θ₁(π(z+w))θ₁(π(z−w)) = XD(z)XN(w) − XN(z)XD(w)`. -/
theorem gth_sig (z w : Cx) :
    t0 ^ 2 * (gth (z + w) * gth (z + -w)) = xd z * xn w - xn z * xd w := by
  have h := CxQ.mk_eq_mk (Cx.ell_T1 (Cx.ofR R.pi * z) (Cx.ofR R.pi * w))
  have e1 := CxQ.mk_eq_mk (Cx.ellTh1_congr (pi_add z w))
  have e2 := CxQ.mk_eq_mk (Cx.ellTh1_congr (pi_sub z w))
  unfold xn xd gth Cx.ellXN Cx.ellXD
  simp only [← CxQ.mk_mul, ← CxQ.mk_add, ← CxQ.mk_neg] at h ⊢
  rw [e1, e2]
  unfold t0
  linear_combination h

theorem bz_add3 (z : Cx) {a b c : ℕ} (h : c = a + b) : Cx.Eqv (bz a 0 z + bz b 0 z) (bz c 0 z) :=
  bz_eqv (by rw [← CxQ.mk_add, mk_bz, mk_bz, mk_bz, h]; push_cast; ring)

theorem bz_sub3 (z : Cx) {a b c : ℕ} (h : a = b + c) : Cx.Eqv (bz a 0 z + -bz b 0 z) (bz c 0 z) :=
  bz_eqv (by rw [← CxQ.mk_add, ← CxQ.mk_neg, mk_bz, mk_bz, mk_bz, h]; push_cast; ring)

/-- `g_n = θ₁(n·πz)`. -/
def gn (z : Cx) (n : ℕ) : CxQ := gth (bz n 0 z)

/-- **T1 at `(Mα, Nα)`**: `θ₃(0)²g_{M+N}g_{M−N} = XD(Mz)XN(Nz) − XN(Mz)XD(Nz)`. -/
theorem sigN (z : Cx) {M N T D : ℕ} (hT : T = M + N) (hD : M = N + D) :
    t0 ^ 2 * (gn z T * gn z D) = xd (bz M 0 z) * xn (bz N 0 z) - xn (bz M 0 z) * xd (bz N 0 z) := by
  have h := gth_sig (bz M 0 z) (bz N 0 z)
  rw [gth_congr (bz_add3 z hT), gth_congr (bz_sub3 z hD)] at h
  exact h

/-- **The EDS relation of `g`** (`N = n + 1`, `M = n + 1 + d`). -/
theorem g3term (z : Cx) (n d : ℕ) :
    gn z 1 ^ 2 * (gn z (2 * n + 2 + d) * gn z d)
      = gn z (n + d + 2) * gn z (n + d) * gn z (n + 1) ^ 2 - gn z (n + 2) * gn z n * gn z (n + d + 1) ^ 2 := by
  have s1 := sigN z (M := n + d + 1) (N := n + 1) (T := 2 * n + 2 + d) (D := d) (by omega) (by omega)
  have s2 := sigN z (M := n + d + 1) (N := 1) (T := n + d + 2) (D := n + d) (by omega) (by omega)
  have s3 := sigN z (M := n + 1) (N := 1) (T := n + 2) (D := n) (by omega) (by omega)
  rw [xd_gth, xd_gth] at s1 s2 s3
  have ht := t0_inv
  unfold gn at *
  generalize CxQ.mk Cx.dT' = tI at ht
  linear_combination tI ^ 2 * (gth (bz 1 0 z) ^ 2 * s1 - gth (bz (n + 1) 0 z) ^ 2 * s2
      + gth (bz (n + d + 1) 0 z) ^ 2 * s3)
    - (t0 * tI + 1) * (gth (bz 1 0 z) ^ 2 * (gth (bz (2 * n + 2 + d) 0 z) * gth (bz d 0 z))
      - (gth (bz (n + d + 2) 0 z) * gth (bz (n + d) 0 z) * gth (bz (n + 1) 0 z) ^ 2
        - gth (bz (n + 2) 0 z) * gth (bz n 0 z) * gth (bz (n + d + 1) 0 z) ^ 2)) * ht

theorem xd_gn (z : Cx) (k : ℕ) : xd (bz k 0 z) = gn z k ^ 2 := xd_gth _

/-! ## 4. The initial values -/

/-- DUP, denominator, at `z₁ = 1·z`: `θ₃(0)⁶·XD(2z) = 4XN(z)XD(z)(XN(z)² − XD(z)²)`. -/
theorem dupD2 (z : Cx) :
    t0 ^ 6 * xd (bz 2 0 z) = 4 * (xn (bz 1 0 z) * xd (bz 1 0 z)) * (xn (bz 1 0 z) ^ 2 - xd (bz 1 0 z) ^ 2) := by
  have qD := CxQ.mk_eq_mk (Cx.ellX_dupD (bz 1 0 z))
  simp only [Cx.ellF, Cx.elK, ← CxQ.mk_mul, ← CxQ.mk_neg, ← CxQ.mk_add, mk_four] at qD
  have qD' : t0 ^ 6 * xd (bz 1 0 z + bz 1 0 z)
      = 4 * (xn (bz 1 0 z) * xd (bz 1 0 z)) * (xn (bz 1 0 z) ^ 2 - xd (bz 1 0 z) ^ 2) := by
    unfold t0; linear_combination qD
  have e : xd (bz 1 0 z + bz 1 0 z) = xd (bz 2 0 z) := CxQ.mk_eq_mk (Cx.ellXD_congr (bz_add3 z rfl))
  rw [e] at qD'
  exact qD'

/-- DUP, numerator: `θ₃(0)⁶·XN(2z) = (XN(z)² + XD(z)²)²`. -/
theorem dupN2 (z : Cx) :
    t0 ^ 6 * xn (bz 2 0 z) = (xn (bz 1 0 z) ^ 2 + xd (bz 1 0 z) ^ 2) ^ 2 := by
  have qN := CxQ.mk_eq_mk (Cx.ellX_dupN (bz 1 0 z))
  simp only [Cx.ellG, Cx.elK, ← CxQ.mk_mul, ← CxQ.mk_add] at qN
  have qN' : t0 ^ 6 * xn (bz 1 0 z + bz 1 0 z) = (xn (bz 1 0 z) ^ 2 + xd (bz 1 0 z) ^ 2) ^ 2 := by
    unfold t0; linear_combination qN
  have e : xn (bz 1 0 z + bz 1 0 z) = xn (bz 2 0 z) := CxQ.mk_eq_mk (Cx.ellXN_congr (bz_add3 z rfl))
  rw [e] at qN'
  exact qN'

/-- The addition law at `(2z, z)`: `θ₃(0)⁴·XN(3z)XN(z) = (XN(2z)XN(z) + XD(2z)XD(z))²`. -/
theorem xadd3 (z : Cx) :
    t0 ^ 4 * (xn (bz 3 0 z) * xn (bz 1 0 z))
      = (xn (bz 2 0 z) * xn (bz 1 0 z) + xd (bz 2 0 z) * xd (bz 1 0 z)) ^ 2 := by
  have h := xadd_N (bz 2 0 z) (bz 1 0 z)
  have e1 : xn (bz 2 0 z + bz 1 0 z) = xn (bz 3 0 z) := CxQ.mk_eq_mk (Cx.ellXN_congr (bz_add3 z rfl))
  have e2 : xn (bz 2 0 z + -bz 1 0 z) = xn (bz 1 0 z) := CxQ.mk_eq_mk (Cx.ellXN_congr (bz_sub3 z rfl))
  rw [e1, e2] at h
  exact h

/-- The normalised sequence `H_n = θ₃(0)⁻¹·(θ₃(0)u)^{n²}·g_n`, `u = g₁⁻¹`. -/
def Hn (z : Cx) (u : CxQ) (n : ℕ) : CxQ := CxQ.mk Cx.dT' * (t0 * u) ^ (n * n) * gn z n

/-- **Initial values**: `H₂² = B(x)`, `H₃ = f₃(x)`, `H₄H₂ = B(x)f₄(x)` at `x = X(z)`. -/
theorem init_vals (z : Cx) {x u : CxQ} (hx : xn (bz 1 0 z) = x * xd (bz 1 0 z)) (hu : gn z 1 * u = 1)
    (hn1 : QUnit (xn (bz 1 0 z))) :
    Hn z u 2 ^ 2 = 4 * x ^ 3 - 4 * x ∧ Hn z u 3 = 3 * x ^ 4 - 6 * x ^ 2 - 1 ∧
      Hn z u 4 * Hn z u 2 = (4 * x ^ 3 - 4 * x) * (2 * (x ^ 6 - 5 * x ^ 4 - 5 * x ^ 2 + 1)) := by
  have hD := dupD2 z
  have hN := dupN2 z
  have s3 := sigN z (M := 2) (N := 1) (T := 3) (D := 1) rfl rfl
  have s4 := sigN z (M := 3) (N := 1) (T := 4) (D := 2) rfl rfl
  have hA := xadd3 z
  obtain ⟨v, hv⟩ := hn1
  simp only [xd_gn] at hx hD hN s3 s4 hA
  rw [hx] at hD hN s3 s4 hA hv
  have ht := t0_inv
  unfold Hn
  generalize CxQ.mk Cx.dT' = tI at ht ⊢
  generalize gn z 1 = G1 at *
  generalize gn z 2 = G2 at *
  generalize gn z 3 = G3 at *
  generalize gn z 4 = G4 at *
  generalize xn (bz 2 0 z) = N2 at *
  generalize xn (bz 3 0 z) = N3 at *
  have k8 : t0 ^ 8 * (G3 * G1) = G1 ^ 10 * (3 * x ^ 4 - 6 * x ^ 2 - 1) := by
    linear_combination t0 ^ 6 * s3 + (x * G1 ^ 2) * hD - G1 ^ 2 * hN
  have k16 : t0 ^ 16 * G3 ^ 2 = G1 ^ 18 * (3 * x ^ 4 - 6 * x ^ 2 - 1) ^ 2 :=
    cancel_unit (c := G1 ^ 2) (u := u ^ 2) (by linear_combination (G1 * u + 1) * hu)
      (by linear_combination (t0 ^ 8 * G3 * G1 + G1 ^ 10 * (3 * x ^ 4 - 6 * x ^ 2 - 1)) * k8)
  have kN3 : t0 ^ 16 * N3 = G1 ^ 18 * x * ((x ^ 2 + 1) ^ 2 + 4 * (x ^ 2 - 1)) ^ 2 :=
    cancel_unit (c := x * G1 ^ 2) (u := v) hv
      (by linear_combination t0 ^ 12 * hA
        + (t0 ^ 6 * (N2 * (x * G1 ^ 2) + G2 ^ 2 * G1 ^ 2) + G1 ^ 10 * x * ((x ^ 2 + 1) ^ 2 + 4 * (x ^ 2 - 1)))
          * ((x * G1 ^ 2) * hN + G1 ^ 2 * hD))
  refine ⟨?_, ?_, ?_⟩
  · calc (tI * (t0 * u) ^ (2 * 2) * G2) ^ 2 = (t0 * tI) ^ 2 * (G1 * u) ^ 8 * (4 * x ^ 3 - 4 * x) := by
          linear_combination (tI ^ 2 * t0 ^ 2 * u ^ 8) * hD
      _ = 4 * x ^ 3 - 4 * x := by rw [ht, hu]; ring
  · apply cancel_unit (c := G1) (u := u) hu
    calc tI * (t0 * u) ^ (3 * 3) * G3 * G1 = (t0 * tI) * (G1 * u) ^ 9 * ((3 * x ^ 4 - 6 * x ^ 2 - 1) * G1) := by
          linear_combination (tI * t0 * u ^ 9) * k8
      _ = (3 * x ^ 4 - 6 * x ^ 2 - 1) * G1 := by rw [ht, hu]; ring
  · calc tI * (t0 * u) ^ (4 * 4) * G4 * (tI * (t0 * u) ^ (2 * 2) * G2)
        = (t0 * tI) ^ 2 * (G1 * u) ^ 20
          * (x * ((3 * x ^ 4 - 6 * x ^ 2 - 1) ^ 2 - ((x ^ 2 + 1) ^ 2 + 4 * (x ^ 2 - 1)) ^ 2)) := by
          linear_combination (tI ^ 2 * t0 ^ 18 * u ^ 20) * s4 + (tI ^ 2 * t0 ^ 2 * u ^ 20 * x * G1 ^ 2) * k16
            - (tI ^ 2 * t0 ^ 2 * u ^ 20 * G1 ^ 2) * kN3
      _ = (4 * x ^ 3 - 4 * x) * (2 * (x ^ 6 - 5 * x ^ 4 - 5 * x ^ 2 + 1)) := by rw [ht, hu]; ring

/-- `H₂` is cancellable when `XD(2z)` is invertible. -/
theorem h2_can (z : Cx) {u : CxQ} (hu : gn z 1 * u = 1) (h2 : QUnit (xd (bz 2 0 z))) :
    ∀ b, Hn z u 2 * b = 0 → b = 0 := by
  obtain ⟨v2, hv2⟩ := h2
  rw [xd_gn] at hv2
  have ht := t0_inv
  intro b hb
  unfold Hn at hb
  generalize CxQ.mk Cx.dT' = tI at ht hb
  have hinv : tI * (t0 * u) ^ (2 * 2) * gn z 2 * (t0 * (tI * gn z 1) ^ 4 * gn z 2 * v2) = 1 := by
    calc tI * (t0 * u) ^ (2 * 2) * gn z 2 * (t0 * (tI * gn z 1) ^ 4 * gn z 2 * v2)
        = (t0 * tI) ^ 5 * (gn z 1 * u) ^ 4 * (gn z 2 ^ 2 * v2) := by ring
      _ = 1 := by rw [ht, hu, hv2]; ring
  linear_combination (t0 * (tI * gn z 1) ^ 4 * gn z 2 * v2) * hb - b * hinv

/-! ## 5. Vanishing at `p = 2P + 1` -/

/-- **`ψ_p(X(z)) = 0`** for any `z` with `XN(z), XD(z), XD(2z)` invertible and `X(Pz) = X((P+1)z)`. -/
theorem edsW_root_of (z : Cx) (P : ℕ) {x : CxQ} (hx : xn (bz 1 0 z) = x * xd (bz 1 0 z))
    (h1 : UU (bz 1 0 z)) (h2 : QUnit (xd (bz 2 0 z))) (hE : Cx.ellXEq (bz P 0 z) (bz (P + 1) 0 z)) :
    psiE x (2 * P + 1) = 0 := by
  obtain ⟨hn1, ⟨vd, hvd⟩⟩ := h1
  rw [xd_gn] at hvd
  have hu : gn z 1 * (gn z 1 * vd) = 1 := by linear_combination hvd
  have ht := t0_inv
  have hc : CxQ.mk Cx.dT' * (t0 * (gn z 1 * vd)) * gn z 1 = 1 := by
    linear_combination (gn z 1 * vd * gn z 1) * ht + hu
  have hrec := h3term_H (Hn z (gn z 1 * vd)) (gn z) (fun k => rfl) (g3term z) hc
  have I := init_vals z hx hu hn1
  have hc2 := h2_can z hu h2
  have hH1 : Hn z (gn z 1 * vd) 1 = 1 := by unfold Hn; linear_combination hc
  have hH4 : Hn z (gn z 1 * vd) 4 = Hn z (gn z 1 * vd) 2 * (2 * (x ^ 6 - 5 * x ^ 4 - 5 * x ^ 2 + 1)) := by
    apply sub_eq_zero.mp
    apply hc2
    linear_combination I.2.2 - (2 * (x ^ 6 - 5 * x ^ 4 - 5 * x ^ 2 + 1)) * I.1
  have hodd : ∀ k, Hn z (gn z 1 * vd) (2 * k + 5) = Hn z (gn z 1 * vd) (k + 4) * Hn z (gn z 1 * vd) (k + 2) ^ 3
      - Hn z (gn z 1 * vd) (k + 1) * Hn z (gn z 1 * vd) (k + 3) ^ 3 := by
    intro k
    have h := hrec (k + 1) 1
    rw [show 2 * (k + 1) + 2 + 1 = 2 * k + 5 by omega, show k + 1 + 1 + 2 = k + 4 by omega,
      show k + 1 + 1 + 1 = k + 3 by omega, show k + 1 + 2 = k + 3 by omega, show k + 1 + 1 = k + 2 by omega,
      hH1] at h
    linear_combination h
  have heven : ∀ k, Hn z (gn z 1 * vd) (2 * k + 6) * Hn z (gn z 1 * vd) 2 = Hn z (gn z 1 * vd) (k + 3)
      * (Hn z (gn z 1 * vd) (k + 5) * Hn z (gn z 1 * vd) (k + 2) ^ 2
        - Hn z (gn z 1 * vd) (k + 1) * Hn z (gn z 1 * vd) (k + 4) ^ 2) := by
    intro k
    have h := hrec (k + 1) 2
    rw [show 2 * (k + 1) + 2 + 2 = 2 * k + 6 by omega, show k + 1 + 2 + 2 = k + 5 by omega,
      show k + 1 + 2 + 1 = k + 4 by omega, show k + 1 + 2 = k + 3 by omega, show k + 1 + 1 = k + 2 by omega] at h
    linear_combination h
  have hall := eq_edsS (Hn z (gn z 1 * vd)) hH1 I.1 hc2 I.2.1 hH4 hodd heven (2 * P + 1) (by omega)
  rw [edsS_od (by omega)] at hall
  -- `g_{2P+1} = 0`
  have sv := sigN z (M := P + 1) (N := P) (T := 2 * P + 1) (D := 1) (by omega) (by omega)
  obtain ⟨μ, _, _, hN, hD⟩ := hE
  have qN : xn (bz P 0 z) = CxQ.mk μ * xn (bz (P + 1) 0 z) := CxQ.mk_eq_mk hN
  have qD : xd (bz P 0 z) = CxQ.mk μ * xd (bz (P + 1) 0 z) := CxQ.mk_eq_mk hD
  rw [qN, qD] at sv
  have hGp : gn z (2 * P + 1) = 0 := by
    generalize CxQ.mk Cx.dT' = tI at ht
    linear_combination tI ^ 2 * (gn z 1 * vd) * sv
      - gn z (2 * P + 1) * (gn z 1 * (gn z 1 * vd)) * (t0 * tI + 1) * ht - gn z (2 * P + 1) * hu
  unfold psiE
  rw [← hall]
  unfold Hn
  rw [hGp, mul_zero]

end analytic

/-! ## 6. Route C's torsion values and the statement `EdsRoot` -/

section label

open TDLean.Constructive
open TDLean.Millennium.HeckeC3Cx
open TDLean.Millennium.HeckeC3CxMul
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.HeckeC3Digit (obB tP)
open TDLean.Millennium.HeckeC3TorsorRoots
open TDLean.Millennium.HeckeC3TorsorApart (lab_lin rootPoly_of_vanish)
open TDLean.Millennium.HeckeC3LocalPC (RootPoly)
open TDLean.TorsorAlg (Fev)

/-- **`ψ_p(x₀) = 0` at every nonzero `p`-torsion point** `z = (A + Bi)/p`, `x₀ = X(z)`. -/
theorem edsW_root_apz {P : ℕ} (hp : IsPrime (2 * P + 1)) (hP : 1 ≤ P) {A B : ℤ}
    (hAB : ¬ ((((2 * P : ℕ) : ℤ) + 1) ∣ A ∧ (((2 * P : ℕ) : ℤ) + 1) ∣ B)) {x : CxQ}
    (hx : xn (Cx.apz A B (2 * P)) = x * xd (Cx.apz A B (2 * P))) :
    psiE x (2 * P + 1) = 0 := by
  have hU : ∀ m, 1 ≤ m → m < 2 * P + 1 → UU (bz m 0 (Cx.apz A B (2 * P))) :=
    fun m h1 h2 => uu_apz (int_ndvd hp hAB h1 h2) (bz_apz m 0 A B P)
  have e1 : Cx.Eqv (bz 1 0 (Cx.apz A B (2 * P))) (Cx.apz A B (2 * P)) :=
    bz_eqv (by rw [mk_bz]; push_cast; ring)
  have eN : xn (bz 1 0 (Cx.apz A B (2 * P))) = xn (Cx.apz A B (2 * P)) := CxQ.mk_eq_mk (Cx.ellXN_congr e1)
  have eD : xd (bz 1 0 (Cx.apz A B (2 * P))) = xd (Cx.apz A B (2 * P)) := CxQ.mk_eq_mk (Cx.ellXD_congr e1)
  have hx1 : xn (bz 1 0 (Cx.apz A B (2 * P))) = x * xd (bz 1 0 (Cx.apz A B (2 * P))) := by
    rw [eN, eD]; exact hx
  have hxe : Cx.ellXEq (bz P 0 (Cx.apz A B (2 * P))) (bz (P + 1) 0 (Cx.apz A B (2 * P))) :=
    Cx.ellXEq_symm (Cx.ellXEq_trans (Cx.ellXEq_of_eqv (bz_half P A B))
      (Cx.ellXEq_trans (Cx.ellXEq_lat _ A B) (Cx.ellXEq_neg _)))
  exact edsW_root_of _ P hx1 (hU 1 (Nat.le_refl 1) (by omega)) (hU 2 (by omega) (by omega)).2 hxe

/-- **`EdsRoot P`**: `ψ_p` of `y² = x³ − x` vanishes at every transversal value `x₀ = x(g₁, g₂)`
(`1 ≤ g₁ ≤ P`, `1 ≤ g₂ ≤ 2P`), for every normalisation. Same binders as the hypothesis of
`HeckeC3TorsorApart.rootPoly_of_vanish`. -/
def EdsRoot (P : ℕ) : Prop :=
  ∀ (r : ℕ) (hP : 1 ≤ P) (hm : ((2 * P + 1 : ℕ) : ℤ) = 4 * ((P / 2 : ℕ) : ℤ) + 1)
    (hr' : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1) (h2k : Per2 P P (tP P)), r < 2 * P + 1 →
    ∀ g1 g2 : ℕ, 1 ≤ g1 → g1 ≤ P → 1 ≤ g2 → g2 ≤ 2 * P →
      psiE (xv P r hP hm hr' h2k (g1, g2)) (2 * P + 1) = 0

/-- **`EdsRoot P` holds** for every prime `p = 2P + 1`. -/
theorem edsRoot {P : ℕ} (hp : IsPrime (2 * P + 1)) : EdsRoot P := by
  intro r hP hm hr' h2k _ g1 g2 hg1 hg1P hg2 hg2P
  have hT := torDataB P r hP ((P / 2 : ℕ) : ℤ) hm hr' P hP (tP P) h2k
  have hS := hT g1 g2 (by omega) (by omega) (Or.inl (Nat.pos_iff_ne_zero.mp hg1))
  have hz : xn (wB (2 * P + 1) r g1 g2) = xv P r hP hm hr' h2k (g1, g2) * xd (wB (2 * P + 1) r g1 g2) :=
    CxQ.mk_eq_mk hS.1
  have ew := wB_apz P r g1 g2
  have eN : xn (wB (2 * P + 1) r g1 g2)
      = xn (Cx.apz (wbA (2 * P + 1) r g1 g2) (wbB (2 * P + 1) r g1 g2) (2 * P)) := CxQ.mk_eq_mk (Cx.ellXN_congr ew)
  have eD : xd (wB (2 * P + 1) r g1 g2)
      = xd (Cx.apz (wbA (2 * P + 1) r g1 g2) (wbB (2 * P + 1) r g1 g2) (2 * P)) := CxQ.mk_eq_mk (Cx.ellXD_congr ew)
  rw [eN, eD] at hz
  have hAB : ¬ ((((2 * P : ℕ) : ℤ) + 1) ∣ wbA (2 * P + 1) r g1 g2 ∧
      (((2 * P : ℕ) : ℤ) + 1) ∣ wbB (2 * P + 1) r g1 g2) := by
    rintro ⟨h1, h2⟩
    rw [ep_cast] at h1 h2
    have k := lab_lin (x' := g1) (y' := g2) 0 hp hP hm hr' (by rw [zero_mul, add_zero]; exact h1)
      (by rw [zero_mul, add_zero]; exact h2)
    rw [zero_mul, add_zero] at k
    have hle := Int.le_of_dvd (by omega) k.1
    omega
  exact edsW_root_apz hp hP hAB hz

/-- **Glue to `RootPoly`**: if `F` vanishes at every transversal value where `ψ_p` does (the L2.3
factorisation `ψ_p ∼ F_ax·F` with `F_ax` invertible at off-axis labels), then `RootPoly`. -/
theorem rootPoly_of_edsRoot {P : ℕ} (hp : IsPrime (2 * P + 1)) {f : ℕ → GaussianInt} {lc : GaussianInt}
    {m : ℕ} (hmP : m + 1 = 2 * P * P)
    (hF : ∀ (r : ℕ) (hP : 1 ≤ P) (hm : ((2 * P + 1 : ℕ) : ℤ) = 4 * ((P / 2 : ℕ) : ℤ) + 1)
      (hr' : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1) (h2k : Per2 P P (tP P)), r < 2 * P + 1 →
      ∀ g1 g2 : ℕ, 1 ≤ g1 → g1 ≤ P → 1 ≤ g2 → g2 ≤ 2 * P →
        psiE (xv P r hP hm hr' h2k (g1, g2)) (2 * P + 1) = 0 →
        Fev (gi CxQ.i CxQ.i_sq) f lc (m + 1) (xv P r hP hm hr' h2k (g1, g2)) = 0) :
    RootPoly P f lc m :=
  rootPoly_of_vanish hp hmP (fun r hP hm hr' h2k hr g1 g2 a b c d =>
    hF r hP hm hr' h2k hr g1 g2 a b c d (edsRoot hp r hP hm hr' h2k hr g1 g2 a b c d))

end label

end TDLean.Millennium.HeckeC3EdsRoot

/-! ## Axiom guards -/

/-- info: 'TDLean.Millennium.HeckeC3EdsRoot.edsW_odd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3EdsRoot.edsW_odd

/-- info: 'TDLean.Millennium.HeckeC3EdsRoot.eq_edsS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3EdsRoot.eq_edsS

/-- info: 'TDLean.Millennium.HeckeC3EdsRoot.h3term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3EdsRoot.h3term

/-- info: 'TDLean.Millennium.HeckeC3EdsRoot.g3term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3EdsRoot.g3term

/-- info: 'TDLean.Millennium.HeckeC3EdsRoot.init_vals' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3EdsRoot.init_vals

/-- info: 'TDLean.Millennium.HeckeC3EdsRoot.edsW_root_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3EdsRoot.edsW_root_of

/-- info: 'TDLean.Millennium.HeckeC3EdsRoot.edsW_root_apz' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3EdsRoot.edsW_root_apz

/-- info: 'TDLean.Millennium.HeckeC3EdsRoot.edsRoot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3EdsRoot.edsRoot

/-- info: 'TDLean.Millennium.HeckeC3EdsRoot.rootPoly_of_edsRoot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3EdsRoot.rootPoly_of_edsRoot

/-- info: 'TDLean.Millennium.HeckeC3EdsRoot.edsW_even' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3EdsRoot.edsW_even

/-- info: 'TDLean.Millennium.HeckeC3EdsRoot.h3term_H' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3EdsRoot.h3term_H

/-- info: 'TDLean.Millennium.HeckeC3EdsRoot.gth_sig' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3EdsRoot.gth_sig

/-- info: 'TDLean.Millennium.HeckeC3EdsRoot.sigN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3EdsRoot.sigN

/-- info: 'TDLean.Millennium.HeckeC3EdsRoot.h2_can' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3EdsRoot.h2_can

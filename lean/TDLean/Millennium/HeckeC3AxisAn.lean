import TDLean.Millennium.HeckeC3AxisZ

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

/-!
# PairCong consolidation L2.3 (analytic remainder): `AxisAn P a b` is a theorem

`HeckeC3AxisZ.AxisAn P a b` (for `p = 2P + 1 = a² + b²`) asks for (a) `P` pairwise apart common roots of
`Z_u` and `ψ_p(u)` and (b) `Z_u(u_O)` invertible at every route C transversal label. Both are proved here
(**`axisAn`**), so `rootPoly_of_an` gives `RootPoly` for route C (**`rootPoly_ab`**;
`HeckeC3AxisRoute.rootPoly_route` removes `a, b` via Fermat's two-squares theorem).

The route follows `HeckeC3EdsRoot` (θ-function EDS, T1, `eq_edsS`); no new analytic input.

* §1 `ZW k x B f a b = φ_aψ_b² + φ_bψ_a² − kψ_a²ψ_b²` for any `x`-only EDS (`ZG = ZW i`), its scaling
  `ZW_scale` (one `linear_combination` with symbolic exponents), the twist `ZE_twist` (`x_D² = Dx²`:
  `Z^{E_D}(x_D) = D^P·Z^E(x)`, no square root of `D`), the good model `ZG_good`
  (`Z^{E_D}(2iX + 1) = (−4)^P·Z^{good}(X)`), and **`ZU_ZE`**: `4u = 1 − Dx²` ⟹ `(−4)^P·Z_u(u) = D^P·Z^E(x)`
  (computed in `Q2 i u`).
* §2 **the multiplication formula** (`ps_phi`): at `z` with `XN(z), XD(z), XD(2z)` invertible,
  `ψ_n(x)² = K_n·XD(nz)` and `φ_n(x) = K_n·XN(nz)` (`x = X(z)`, `K_n` a unit, `n ≥ 1`): `H_n = ψ_n(x)`
  (`hn_eds`, as in `edsW_root_of`) and T1 at `(nz, z)`. Hence `Z^E(x) = K_aK_b·Y(z)`,
  `Y(z) = XN(az)XD(bz) + XN(bz)XD(az)` (`ZE_val`).
* §3 CM by `i` (`ellX_ID2_uncond`): `X(ibz) = −X(bz)`, so `G·Y = XD(az)XN(ibz) − XN(az)XD(ibz)`.
  **On the axis** (`(a ± bi)z ∈ Λ`, so `X(az) = X(ibz)` by periodicity and evenness) `Y = 0` (`Y_zero`);
  **off the axis** T1 gives `θ₃(0)⁴XD((a+bi)z)XD((a−bi)z) = (G·Y)²`, so `Y` is a unit (`Y_unit`).
  `x_apart`, `cm_val`: values of `p`-torsion points with `z ≢ ±w` (resp. `±iw`) are apart.
* §4 arithmetic: `lab_off` (route C's labels `(x, y)`, `1 ≤ x ≤ P`, `1 ≤ y ≤ 2P`, satisfy
  `4(A ± rB) ≡ (1 ∓ r)·(y, x) ≢ 0`, and `a ≡ ±rb`, so `(a ± bi)wB ∉ Λ`); `r_exists` (`r = a·b⁻¹`,
  `r² ≡ −1`); the partner map `sig` (`±rg` reduced to `[1, P]`) and `sig_pair`.
* §5 the axis values `rhoA j` (`g = j + 1`): `u(X(g(a − bi)/p))` (a point of `E[a + bi]`) if `g < σ(g)`,
  else `u(X(g(a + bi)/p))` (a point of `E[a − bi]`). No counting is needed: two points of the same family
  with `X = ±X'` (`u = u'`) would be partners `g' = σ(g)`, `g = σ(g')`, contradicting the selection rule;
  the two families never meet (`zw_meet`).
  **`axisAn`**, **`rootPoly_ab`**.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.HeckeC3AxisAn

open TDLean.Millennium.HeckeC3EdsRoot (edsW psiE)
open TDLean.Millennium.HeckeC3EDS
open TDLean.Millennium.HeckeC3EDS.Q2
open TDLean.Millennium.HeckeC3AxisZ
open TDLean.Constructive.EllGoodModel (Dt)

/-! ## 1. `Z` for an arbitrary `x`-only EDS, and its scaling -/

section gen

variable {S : Type} [CommRing S]

/-- `ψ_n²` from `B = ψ₂²` and the `x`-only sequence `f` -/
def ps2W (B : S) (f : ℕ → S) (n : ℕ) : S := if n % 2 = 0 then B * f n ^ 2 else f n ^ 2

/-- `ψ_{n+1}ψ_{n−1}` -/
def ppW (B : S) (f : ℕ → S) (n : ℕ) : S :=
  if n % 2 = 0 then f (n + 1) * f (n - 1) else B * f (n + 1) * f (n - 1)

/-- `φ_n = xψ_n² − ψ_{n+1}ψ_{n−1}` -/
def phiW (x B : S) (f : ℕ → S) (n : ℕ) : S := x * ps2W B f n - ppW B f n

/-- `φ_aψ_b² + φ_bψ_a² − kψ_a²ψ_b²` -/
def ZW (k x B : S) (f : ℕ → S) (a b : ℕ) : S :=
  phiW x B f a * ps2W B f b + phiW x B f b * ps2W B f a - k * ps2W B f a * ps2W B f b

theorem ZG_eq_ZW (i X : S) (a b : ℕ) : ZG i X a b = ZW i X (BG i X) (psiG i X) a b := rfl

theorem ZW_symm (k x B : S) (f : ℕ → S) (a b : ℕ) : ZW k x B f a b = ZW k x B f b a := by
  unfold ZW; ring

theorem ZW_k (k x B : S) (f : ℕ → S) (a b : ℕ) :
    ZW k x B f a b = ZW 0 x B f a b - k * (ps2W B f a * ps2W B f b) := by
  unfold ZW; ring

theorem ps2W_map {T : Type} [CommRing T] (φ : S →+* T) (B : S) (f : ℕ → S) (n : ℕ) :
    φ (ps2W B f n) = ps2W (φ B) (fun m => φ (f m)) n := by
  by_cases h : n % 2 = 0
  · simp only [ps2W, h, ↓reduceIte, φ.map_mul, φ.map_pow]
  · simp only [ps2W, h, ↓reduceIte, φ.map_pow]

theorem ppW_map {T : Type} [CommRing T] (φ : S →+* T) (B : S) (f : ℕ → S) (n : ℕ) :
    φ (ppW B f n) = ppW (φ B) (fun m => φ (f m)) n := by
  by_cases h : n % 2 = 0
  · simp only [ppW, h, ↓reduceIte, φ.map_mul]
  · simp only [ppW, h, ↓reduceIte, φ.map_mul]

theorem ZW_map {T : Type} [CommRing T] (φ : S →+* T) (k x B : S) (f : ℕ → S) (a b : ℕ) :
    φ (ZW k x B f a b) = ZW (φ k) (φ x) (φ B) (fun m => φ (f m)) a b := by
  simp only [ZW, phiW, TDLean.TorsorAlg.rh_sub, φ.map_add, φ.map_mul, ps2W_map, ppW_map]

/-- **the scaling of `Z`** (`a = 2h + 1` odd, `b = 2k + 2` even): if `f'_n = L^{wt n} f_n`,
`B'² = L³B²` and `x'B' = L²xB + eB`, then `Z' = L^{Q+2}Z + 2eL^Q·ψ_a²ψ_b²`. -/
theorem ZW_scale_oe {x x' B B' L e : S} {f f' : ℕ → S} (hf : ∀ n, f' n = L ^ wt n * f n) (hf0 : f 0 = 0)
    (hB : B' ^ 2 = L ^ 3 * B ^ 2) (hxB : x' * B' = L ^ 2 * (x * B) + e * B) (h k : ℕ) :
    ZW 0 x' B' f' (2 * h + 1) (2 * k + 2)
      = L ^ (2 * (h * (h + 1)) + 2 * (k * (k + 2)) + 2) * ZW 0 x B f (2 * h + 1) (2 * k + 2)
        + 2 * e * L ^ (2 * (h * (h + 1)) + 2 * (k * (k + 2))) * (ps2W B f (2 * h + 1) * ps2W B f (2 * k + 2)) := by
  have ea : ¬ ((2 * h + 1) % 2 = 0) := odd_ne h
  have eb : (2 * k + 2) % 2 = 0 := by omega
  unfold ZW phiW ps2W ppW
  simp only [ea, eb, ↓reduceIte]
  rw [show 2 * h + 1 + 1 = 2 * h + 2 from rfl, show 2 * h + 1 - 1 = 2 * h from rfl,
    show 2 * k + 2 + 1 = 2 * (k + 1) + 1 by ring, show 2 * k + 2 - 1 = 2 * k + 1 from rfl]
  simp only [hf]
  rw [wt_odd, wt_even, wt_odd, wt_odd, wt_even]
  rcases Nat.eq_zero_or_pos h with h0 | hpos
  · subst h0
    rw [show 2 * 0 = 0 from rfl, hf0]
    linear_combination (2 * (L ^ (0 * (0 + 1))) ^ 2 * (L ^ (k * (k + 2))) ^ 2 * f (2 * 0 + 1) ^ 2 * f (2 * k + 2) ^ 2) * hxB
  · obtain ⟨j, rfl⟩ : ∃ j, h = j + 1 := ⟨h - 1, by omega⟩
    rw [show 2 * (j + 1) = 2 * j + 2 by ring, wt_even]
    linear_combination (2 * (L ^ ((j + 1) * (j + 1 + 1))) ^ 2 * (L ^ (k * (k + 2))) ^ 2 * f (2 * (j + 1) + 1) ^ 2
        * f (2 * k + 2) ^ 2) * hxB
      - (L ^ ((j + 1) * (j + 1 + 2)) * L ^ (j * (j + 2)) * (L ^ (k * (k + 2))) ^ 2 * f (2 * (j + 1) + 2)
        * f (2 * j + 2) * f (2 * k + 2) ^ 2) * hB

theorem P_of_oe {h k P : ℕ} (hp : (2 * h + 1) * (2 * h + 1) + (2 * k + 2) * (2 * k + 2) = 2 * P + 1) :
    P = 2 * (h * (h + 1)) + 2 * (k * (k + 2)) + 2 := by
  have e : (2 * h + 1) * (2 * h + 1) + (2 * k + 2) * (2 * k + 2)
      = 2 * (2 * (h * (h + 1)) + 2 * (k * (k + 2)) + 2) + 1 := by ring
  rw [e] at hp
  generalize h * (h + 1) = U at hp ⊢
  generalize k * (k + 2) = V at hp ⊢
  omega

/-- **the scaling of `Z`**, any `a, b ≥ 1` of different parity with `a² + b² = 2P + 1` -/
theorem ZW_scale {x x' B B' L e : S} {f f' : ℕ → S} (hf : ∀ n, f' n = L ^ wt n * f n) (hf0 : f 0 = 0)
    (hB : B' ^ 2 = L ^ 3 * B ^ 2) (hxB : x' * B' = L ^ 2 * (x * B) + e * B) {a b P : ℕ} (ha : 1 ≤ a)
    (hb : 1 ≤ b) (hp : a * a + b * b = 2 * P + 1) (hab : a % 2 ≠ b % 2) :
    ∃ Q, P = Q + 2 ∧ ZW 0 x' B' f' a b = L ^ P * ZW 0 x B f a b + 2 * e * L ^ Q * (ps2W B f a * ps2W B f b) := by
  rcases Nat.mod_two_eq_zero_or_one a with h2 | h2
  · obtain ⟨k, rfl⟩ : ∃ k, a = 2 * k + 2 := ⟨a / 2 - 1, by omega⟩
    obtain ⟨h, rfl⟩ : ∃ h, b = 2 * h + 1 := ⟨b / 2, by omega⟩
    have hP := P_of_oe (h := h) (k := k) (P := P) (by rw [← hp]; ring)
    refine ⟨2 * (h * (h + 1)) + 2 * (k * (k + 2)), hP, ?_⟩
    rw [ZW_symm, ZW_scale_oe hf hf0 hB hxB h k, ZW_symm 0 x B f, hP]
    ring
  · obtain ⟨h, rfl⟩ : ∃ h, a = 2 * h + 1 := ⟨a / 2, by omega⟩
    obtain ⟨k, rfl⟩ : ∃ k, b = 2 * k + 2 := ⟨b / 2 - 1, by omega⟩
    have hP := P_of_oe (h := h) (k := k) (P := P) hp
    refine ⟨2 * (h * (h + 1)) + 2 * (k * (k + 2)), hP, ?_⟩
    rw [ZW_scale_oe hf hf0 hB hxB h k, hP]

theorem psiE_zero (x : S) : psiE x 0 = 0 := by unfold psiE; rw [edsW]

theorem psiG_zero (i X : S) : psiG i X 0 = 0 := by unfold psiG psiB; rw [edsW]

/-- `Z` of `E : y² = x³ − x` (`ψ` = `psiE`, `B = 4x³ − 4x`) -/
def ZE (x : S) (a b : ℕ) : S := ZW 0 x (4 * x ^ 3 - 4 * x) (psiE x) a b

/-- **the twist** `x_D² = D·x²`: `Z^{E_D}(x_D) = D^P·Z^E(x)` -/
theorem ZE_twist {D x xD : S} (h : xD ^ 2 = D * x ^ 2) {a b P : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hp : a * a + b * b = 2 * P + 1) (hab : a % 2 ≠ b % 2) :
    ZW 0 xD (Bb 0 (-2 * D) 0 xD) (psiD D xD) a b = D ^ P * ZE x a b := by
  have hB : Bb 0 (-2 * D) 0 xD ^ 2 = D ^ 3 * (4 * x ^ 3 - 4 * x) ^ 2 := by
    unfold Bb
    linear_combination (16 * ((xD ^ 2) ^ 2 + xD ^ 2 * (D * x ^ 2) + (D * x ^ 2) ^ 2)
      - 32 * D * (xD ^ 2 + D * x ^ 2) + 16 * D ^ 2) * h
  have hxB : xD * Bb 0 (-2 * D) 0 xD = D ^ 2 * (x * (4 * x ^ 3 - 4 * x)) + 0 * (4 * x ^ 3 - 4 * x) := by
    unfold Bb
    linear_combination (4 * (xD ^ 2 + D * x ^ 2) - 4 * D) * h
  obtain ⟨Q, _, e⟩ := ZW_scale (psiD_twist h) (psiE_zero x) hB hxB ha hb hp hab
  rw [e]; unfold ZE; ring

/-- **the good model**: `Z^{E_D}(2iX + 1) = (−4)^P·Z^{good}(X)` -/
theorem ZG_good {i : S} (hi : i * i = -1) (X : S) {a b P : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hp : a * a + b * b = 2 * P + 1) (hab : a % 2 ≠ b % 2) :
    ZW 0 (2 * i * X + 1) (Bb 0 (-2 * Dt i) 0 (2 * i * X + 1)) (psiD (Dt i) (2 * i * X + 1)) a b
      = (-4) ^ P * ZG i X a b := by
  have hB' : Bb 0 (-2 * Dt i) 0 (2 * i * X + 1) = -8 * i * BG i X := by
    unfold Bb BG Dt Bb; linear_combination (32 * i * X ^ 3) * hi
  have hB : Bb 0 (-2 * Dt i) 0 (2 * i * X + 1) ^ 2 = (-4) ^ 3 * BG i X ^ 2 := by
    linear_combination (Bb 0 (-2 * Dt i) 0 (2 * i * X + 1) - 8 * i * BG i X) * hB' + 64 * BG i X ^ 2 * hi
  have hxB : (2 * i * X + 1) * Bb 0 (-2 * Dt i) 0 (2 * i * X + 1)
      = (-4) ^ 2 * (X * BG i X) + (-8 * i) * BG i X := by
    linear_combination (2 * i * X + 1) * hB' - 16 * X * BG i X * hi
  obtain ⟨Q, hQ, e⟩ := ZW_scale (psiD_good hi X) (psiG_zero i X) hB hxB ha hb hp hab
  rw [e, ZG_eq_ZW, ZW_k i X, hQ, pow_add]
  ring

/-- **`Z_u` from `Z^E`**: `4u = 1 − D x²` ⟹ `(−4)^P·Z_u(u) = D^P·Z^E(x)` -/
theorem ZU_ZE {i u x : S} (hi : i * i = -1) (hu : 4 * u = 1 - Dt i * x ^ 2) {a b P : ℕ} (ha : 1 ≤ a)
    (hb : 1 ≤ b) (hp : a * a + b * b = 2 * P + 1) (hab : a % 2 ≠ b % 2) :
    (-4) ^ P * ZU i u a b = Dt i ^ P * ZE x a b := by
  have hI : (ofS i : Q2 i u) * ofS i = -1 := by
    rw [← map_mul, hi, map_neg, map_one]
  have hX := Xh_rel (i := i) (u := u)
  have hu' : (4 : Q2 i u) * ofS u = 1 - Dt (ofS i : Q2 i u) * ofS x ^ 2 := by
    have e := congrArg (ofS (i := i) (u := u)) hu
    unfold Dt at e ⊢
    rw [map_mul, TDLean.TorsorAlg.rh_sub, map_mul, map_add, map_mul, map_one, map_pow, map_ofNat,
      map_ofNat] at e
    exact e
  have hxD : (2 * ofS i * Xh + 1 : Q2 i u) ^ 2 = Dt (ofS i : Q2 i u) * ofS x ^ 2 := by
    rw [TDLean.Millennium.HeckeC3GoodU.xD_sq hI]
    unfold TDLean.Millennium.HeckeC3GoodU.uX
    rw [hX]
    linear_combination -hu'
  have g := ZG_good hI (Xh : Q2 i u) ha hb hp hab
  rw [ZE_twist hxD ha hb hp hab] at g
  have hm : (ofS (ZE x a b) : Q2 i u) = ZE (ofS x) a b := by
    unfold ZE
    have e1 : (fun m => (ofS (psiE x m) : Q2 i u)) = psiE (ofS x) := funext fun m => psiE_map _ x m
    rw [ZW_map, e1, (ofS (i := i) (u := u)).map_zero, TDLean.TorsorAlg.rh_sub, map_mul, map_mul, map_pow,
      map_ofNat]
  have hD : (Dt (ofS i : Q2 i u)) = ofS (Dt i) := by
    unfold Dt; rw [map_add, map_mul, map_one, map_ofNat]
  have h4 : ((-4 : Q2 i u) ^ P) = ofS ((-4) ^ P) := by rw [map_pow, map_neg, map_ofNat]
  rw [← hm, hD, h4, ← map_pow, ← map_mul] at g
  have ga := congrArg Q2.a g
  rw [ofS_mul_a, ofS_a] at ga
  unfold ZU
  exact ga.symm

end gen

/-! ## 2. The multiplication formula `φ_n(x) = K_n·XN(nz)`, `ψ_n(x)² = K_n·XD(nz)` -/

section analytic

open TDLean.Constructive
open TDLean.Millennium.HeckeC3Cx
open TDLean.Millennium.HeckeC3CxMul
open TDLean.Millennium.HeckeC3EdsRoot

/-- **`H_n = ψ_n(x)`** for every `n ≥ 1` (the identification inside `edsW_root_of`) -/
theorem hn_eds (z : Cx) {x vd : CxQ} (hx : xn (bz 1 0 z) = x * xd (bz 1 0 z)) (hvd : xd (bz 1 0 z) * vd = 1)
    (hn1 : QUnit (xn (bz 1 0 z))) (h2 : QUnit (xd (bz 2 0 z))) :
    Hn z (gn z 1 * vd) 2 ^ 2 = 4 * x ^ 3 - 4 * x ∧
      ∀ n, 1 ≤ n → Hn z (gn z 1 * vd) n = edsS (4 * x ^ 3 - 4 * x) (3 * x ^ 4 - 6 * x ^ 2 - 1)
        (2 * (x ^ 6 - 5 * x ^ 4 - 5 * x ^ 2 + 1)) (Hn z (gn z 1 * vd) 2) n := by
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
  exact ⟨I.1, eq_edsS (Hn z (gn z 1 * vd)) hH1 I.1 hc2 I.2.1 hH4 hodd heven⟩

/-- the normalising factor `K_n = (θ₃(0)⁻¹(θ₃(0)u)^{n²})²` -/
def Kn (u : CxQ) (n : ℕ) : CxQ := (CxQ.mk Cx.dT' * (t0 * u) ^ (n * n)) ^ 2

theorem Kn_unit {z : Cx} {vd : CxQ} (hvd : xd (bz 1 0 z) * vd = 1) (n : ℕ) : QUnit (Kn (gn z 1 * vd) n) := by
  rw [xd_gn] at hvd
  have ht := t0_inv
  refine ⟨(t0 * (CxQ.mk Cx.dT' * gn z 1) ^ (n * n)) ^ 2, ?_⟩
  calc Kn (gn z 1 * vd) n * (t0 * (CxQ.mk Cx.dT' * gn z 1) ^ (n * n)) ^ 2
      = ((t0 * CxQ.mk Cx.dT') * ((t0 * CxQ.mk Cx.dT') * (gn z 1 ^ 2 * vd)) ^ (n * n)) ^ 2 := by unfold Kn; ring
    _ = 1 := by rw [ht, hvd]; ring

/-- **the multiplication formula** at a point with `XN(z), XD(z), XD(2z)` invertible:
`ψ_n(x)² = K_n·XD(nz)` and `φ_n(x) = K_n·XN(nz)` (`n ≥ 1`, `x = X(z)`) -/
theorem ps_phi (z : Cx) {x vd : CxQ} (hx : xn (bz 1 0 z) = x * xd (bz 1 0 z)) (hvd : xd (bz 1 0 z) * vd = 1)
    (hn1 : QUnit (xn (bz 1 0 z))) (h2 : QUnit (xd (bz 2 0 z))) (n : ℕ) (hn : 1 ≤ n) :
    ps2W (4 * x ^ 3 - 4 * x) (psiE x) n = Kn (gn z 1 * vd) n * xd (bz n 0 z) ∧
      phiW x (4 * x ^ 3 - 4 * x) (psiE x) n = Kn (gn z 1 * vd) n * xn (bz n 0 z) := by
  obtain ⟨hB2, hall⟩ := hn_eds z hx hvd hn1 h2
  have hps : ∀ m, 1 ≤ m → ps2W (4 * x ^ 3 - 4 * x) (psiE x) m = Hn z (gn z 1 * vd) m ^ 2 := by
    intro m hm
    have e := hall m hm
    unfold ps2W psiE
    by_cases h : m % 2 = 0
    · rw [if_pos h]; rw [edsS_ev h] at e; rw [e, ← hB2]; ring
    · rw [if_neg h]; rw [edsS_od (by omega)] at e; rw [e]
  have hpp : ∀ m, ppW (4 * x ^ 3 - 4 * x) (psiE x) (m + 2)
      = Hn z (gn z 1 * vd) (m + 3) * Hn z (gn z 1 * vd) (m + 1) := by
    intro m
    have e3 := hall (m + 3) (by omega)
    have e1 := hall (m + 1) (by omega)
    unfold ppW psiE
    rw [show m + 2 + 1 = m + 3 from rfl, show m + 2 - 1 = m + 1 from rfl]
    by_cases h : (m + 2) % 2 = 0
    · rw [if_pos h]
      rw [edsS_od (by omega)] at e3 e1
      rw [e3, e1]
    · rw [if_neg h]
      rw [edsS_ev (by omega)] at e3 e1
      rw [e3, e1, ← hB2]; ring
  have hsq : ∀ m, Hn z (gn z 1 * vd) m ^ 2 = Kn (gn z 1 * vd) m * xd (bz m 0 z) := by
    intro m; unfold Hn Kn; rw [xd_gn]; ring
  have hvd' := hvd
  rw [xd_gn] at hvd'
  have ht := t0_inv
  refine ⟨by rw [hps n hn, hsq], ?_⟩
  unfold phiW
  rw [hps n hn, hsq]
  obtain ⟨m, rfl⟩ | hn1' : (∃ m, n = m + 2) ∨ n = 1 := by
    rcases Nat.lt_or_ge n 2 with h | h
    · exact Or.inr (by omega)
    · exact Or.inl ⟨n - 2, by omega⟩
  · rw [hpp m]
    have s := sigN z (M := m + 2) (N := 1) (T := m + 3) (D := m + 1) rfl (by omega)
    rw [hx] at s
    simp only [xd_gn] at s
    unfold Hn Kn
    rw [xd_gn]
    generalize CxQ.mk Cx.dT' = tI at ht ⊢
    have e : (m + 3) * (m + 3) + (m + 1) * (m + 1) = 2 * ((m + 2) * (m + 2)) + 2 := by ring
    have hpw : (t0 * (gn z 1 * vd)) ^ ((m + 3) * (m + 3)) * (t0 * (gn z 1 * vd)) ^ ((m + 1) * (m + 1))
        = ((t0 * (gn z 1 * vd)) ^ ((m + 2) * (m + 2))) ^ 2 * (t0 * (gn z 1 * vd)) ^ 2 := by
      rw [← pow_add, e, pow_add, pow_mul]; ring
    linear_combination (-(tI ^ 2 * ((t0 * (gn z 1 * vd)) ^ ((m + 2) * (m + 2))) ^ 2 * (gn z 1 * vd) ^ 2)) * s
      - (tI ^ 2 * gn z (m + 3) * gn z (m + 1)) * hpw
      - (tI ^ 2 * ((t0 * (gn z 1 * vd)) ^ ((m + 2) * (m + 2))) ^ 2 * (x * gn z (m + 2) ^ 2 - xn (bz (m + 2) 0 z))
        * (gn z 1 ^ 2 * vd + 1)) * hvd'
  · subst hn1'
    have e0 : ppW (4 * x ^ 3 - 4 * x) (psiE x) 1 = 0 := by
      unfold ppW psiE; rw [if_neg (by decide), show 1 - 1 = 0 from rfl, edsW]; ring
    rw [e0, hx]
    ring

/-- **`Z^E` at `X(z)`**: `Z^E(x) = K_aK_b·(XN(az)XD(bz) + XN(bz)XD(az))` -/
theorem ZE_val (z : Cx) {x vd : CxQ} (hx : xn (bz 1 0 z) = x * xd (bz 1 0 z)) (hvd : xd (bz 1 0 z) * vd = 1)
    (hn1 : QUnit (xn (bz 1 0 z))) (h2 : QUnit (xd (bz 2 0 z))) {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ZE x a b = Kn (gn z 1 * vd) a * Kn (gn z 1 * vd) b
      * (xn (bz a 0 z) * xd (bz b 0 z) + xn (bz b 0 z) * xd (bz a 0 z)) := by
  obtain ⟨pa, fa⟩ := ps_phi z hx hvd hn1 h2 a ha
  obtain ⟨pb, fb⟩ := ps_phi z hx hvd hn1 h2 b hb
  unfold ZE ZW
  rw [pa, pb, fa, fb]
  ring

end analytic

/-! ## 3. CM by `i`, the axis vanishing, the off-axis unit, apartness -/

section cm

open TDLean.Constructive
open TDLean.Millennium.HeckeC3Cx
open TDLean.Millennium.HeckeC3CxMul

/-- `Y(z) = XN(az)XD(bz) + XN(bz)XD(az)` (so `Z^E(X(z)) = K_aK_b·Y(z)`) -/
def Yab (a b : ℕ) (z : Cx) : CxQ := xn (bz a 0 z) * xd (bz b 0 z) + xn (bz b 0 z) * xd (bz a 0 z)

theorem mk_cI : CxQ.mk Cx.cI = CxQ.i := rfl

theorem ibz_eqv (b : ℕ) (z : Cx) : Cx.Eqv (bz 0 b z) (Cx.cI * bz b 0 z) := by
  apply eqv_of_eq
  rw [← CxQ.mk_mul, mk_bz, mk_bz, mk_cI]
  push_cast; ring

/-- **CM by `i`**: `X(ibz) = −X(bz)` projectively -/
theorem cm_N (b : ℕ) (z : Cx) :
    ∃ G : CxQ, xn (bz 0 b z) = G * xn (bz b 0 z) ∧ xd (bz 0 b z) = -(G * xd (bz b 0 z)) := by
  obtain ⟨G, hN, hD⟩ := Cx.ellX_ID2_uncond (bz b 0 z)
  have e := ibz_eqv b z
  exact ⟨CxQ.mk G, CxQ.mk_eq_mk (Cx.eqv_trans (Cx.ellXN_congr e) hN),
    CxQ.mk_eq_mk (Cx.eqv_trans (Cx.ellXD_congr e) hD)⟩

/-- **on the axis** (`X(az) = X(ibz)`): `Y = 0` -/
theorem Y_zero {a b : ℕ} {z : Cx} (hE : Cx.ellXEq (bz a 0 z) (bz 0 b z)) : Yab a b z = 0 := by
  obtain ⟨G, hN, hD⟩ := cm_N b z
  obtain ⟨μ, ν, _, eN, eD⟩ := hE
  have qN : xn (bz a 0 z) = CxQ.mk μ * xn (bz 0 b z) := CxQ.mk_eq_mk eN
  have qD : xd (bz a 0 z) = CxQ.mk μ * xd (bz 0 b z) := CxQ.mk_eq_mk eD
  unfold Yab
  rw [qN, qD, hN, hD]; ring

/-- **off the axis** (`XD((a ± bi)z)` invertible): `Y` is a unit (T1 at `(az, ibz)`) -/
theorem Y_unit {a b : ℕ} {z : Cx} (hp : QUnit (xd (bz a 0 z + bz 0 b z))) (hm : QUnit (xd (bz a 0 z + -bz 0 b z))) :
    QUnit (Yab a b z) := by
  obtain ⟨G, hN, hD⟩ := cm_N b z
  have hadd := xadd_D (bz a 0 z) (bz 0 b z)
  obtain ⟨ip, hip⟩ := hp
  obtain ⟨im, him⟩ := hm
  have hit := t0_inv
  rw [hN, hD] at hadd
  generalize xd (bz a 0 z + bz 0 b z) = Xp at hadd hip
  generalize xd (bz a 0 z + -bz 0 b z) = Xm at hadd him
  generalize CxQ.mk Cx.dT' = it at hit
  unfold Yab
  generalize xn (bz a 0 z) = na at hadd ⊢
  generalize xd (bz a 0 z) = da at hadd ⊢
  generalize xn (bz b 0 z) = nb at hadd ⊢
  generalize xd (bz b 0 z) = db at hadd ⊢
  have h1 : (G * (na * db + nb * da)) ^ 2 * (it ^ 4 * ip * im) = 1 := by
    linear_combination (-(it ^ 4 * ip * im)) * hadd + (Xp * ip) * him + hip
      + ((t0 * it) ^ 3 + (t0 * it) ^ 2 + t0 * it + 1) * (Xp * ip) * (Xm * im) * hit
  exact ⟨G ^ 2 * (na * db + nb * da) * (it ^ 4 * ip * im), by linear_combination h1⟩

/-- `p⁻¹` in `CxQ` -/
abbrev ipP (P : ℕ) : CxQ := CxQ.mk (CxQ.cq (CxQ.qinv (((2 * P : ℕ) : ℤ) + 1)))

theorem mk_apz (A B : ℤ) (P : ℕ) : CxQ.mk (Cx.apz A B (2 * P)) = ((A : CxQ) + CxQ.i * (B : CxQ)) * ipP P := by
  change CxQ.mk (CxQ.cq (Cx.apq A (2 * P))) + CxQ.i * CxQ.mk (CxQ.cq (Cx.apq B (2 * P))) = _
  rw [mk_apq, mk_apq]; ring

theorem ipP_spec (P : ℕ) : ((((2 * P : ℕ) : ℤ) + 1 : ℤ) : CxQ) * ipP P = 1 := mk_qinv (by omega)

/-- `(a ± bi)·(A + Bi)/p` -/
theorem apz_pm {A B : ℤ} {P a b : ℕ} {z : Cx} (hz : Cx.Eqv z (Cx.apz A B (2 * P))) :
    Cx.Eqv (bz a 0 z + bz 0 b z) (Cx.apz ((a : ℤ) * A - (b : ℤ) * B) ((a : ℤ) * B + (b : ℤ) * A) (2 * P)) ∧
      Cx.Eqv (bz a 0 z + -bz 0 b z) (Cx.apz ((a : ℤ) * A + (b : ℤ) * B) ((a : ℤ) * B - (b : ℤ) * A) (2 * P)) := by
  have hz' := CxQ.mk_eq_mk hz
  have hi := CxQ.i_sq
  constructor
  · apply eqv_of_eq
    rw [← CxQ.mk_add, mk_bz, mk_bz, hz', mk_apz, mk_apz]
    generalize ipP P = ip
    push_cast
    linear_combination ((b : CxQ) * (B : CxQ) * ip) * hi
  · apply eqv_of_eq
    rw [← CxQ.mk_add, ← CxQ.mk_neg, mk_bz, mk_bz, hz', mk_apz, mk_apz]
    generalize ipP P = ip
    push_cast
    linear_combination (-((b : CxQ) * (B : CxQ) * ip)) * hi

/-- `(a + bi)z ∈ Λ` ⟹ `X(az) = X(ibz)` -/
theorem axis_E1 {A B G1 G2 : ℤ} {P a b : ℕ} {z : Cx} (hz : Cx.Eqv z (Cx.apz A B (2 * P)))
    (h1 : (a : ℤ) * A - (b : ℤ) * B = (((2 * P : ℕ) : ℤ) + 1) * G1)
    (h2 : (a : ℤ) * B + (b : ℤ) * A = (((2 * P : ℕ) : ℤ) + 1) * G2) :
    Cx.ellXEq (bz a 0 z) (bz 0 b z) := by
  have e : Cx.Eqv (bz a 0 z) (-(bz 0 b z) + (Cx.ofZ G1 + Cx.cI * Cx.ofZ G2)) := by
    apply eqv_of_eq
    have hz' := CxQ.mk_eq_mk hz
    have hi := CxQ.i_sq
    have hq := ipP_spec P
    have c1 := congrArg (fun t : ℤ => (t : CxQ)) h1
    have c2 := congrArg (fun t : ℤ => (t : CxQ)) h2
    simp only at c1 c2
    rw [← CxQ.mk_add, ← CxQ.mk_neg, mk_bz, mk_bz, hz', mk_apz]
    change _ = _ + (((G1 : ℤ) : CxQ) + CxQ.i * ((G2 : ℤ) : CxQ))
    generalize ipP P = ip at hq ⊢
    push_cast at c1 c2 hq ⊢
    linear_combination ip * c1 + CxQ.i * ip * c2 + ((G1 : CxQ) + CxQ.i * (G2 : CxQ)) * hq
      + ((b : CxQ) * (B : CxQ) * ip) * hi
  exact Cx.ellXEq_trans (Cx.ellXEq_of_eqv e) (Cx.ellXEq_trans (Cx.ellXEq_lat _ G1 G2) (Cx.ellXEq_neg _))

/-- `(a − bi)z ∈ Λ` ⟹ `X(az) = X(ibz)` -/
theorem axis_E2 {A B G1 G2 : ℤ} {P a b : ℕ} {z : Cx} (hz : Cx.Eqv z (Cx.apz A B (2 * P)))
    (h1 : (a : ℤ) * A + (b : ℤ) * B = (((2 * P : ℕ) : ℤ) + 1) * G1)
    (h2 : (a : ℤ) * B - (b : ℤ) * A = (((2 * P : ℕ) : ℤ) + 1) * G2) :
    Cx.ellXEq (bz a 0 z) (bz 0 b z) := by
  have e : Cx.Eqv (bz a 0 z) (bz 0 b z + (Cx.ofZ G1 + Cx.cI * Cx.ofZ G2)) := by
    apply eqv_of_eq
    have hz' := CxQ.mk_eq_mk hz
    have hi := CxQ.i_sq
    have hq := ipP_spec P
    have c1 := congrArg (fun t : ℤ => (t : CxQ)) h1
    have c2 := congrArg (fun t : ℤ => (t : CxQ)) h2
    simp only at c1 c2
    rw [← CxQ.mk_add, mk_bz, mk_bz, hz', mk_apz]
    change _ = _ + (((G1 : ℤ) : CxQ) + CxQ.i * ((G2 : ℤ) : CxQ))
    generalize ipP P = ip at hq ⊢
    push_cast at c1 c2 hq ⊢
    linear_combination ip * c1 + CxQ.i * ip * c2 + ((G1 : CxQ) + CxQ.i * (G2 : CxQ)) * hq
      - ((b : CxQ) * (B : CxQ) * ip) * hi
  exact Cx.ellXEq_trans (Cx.ellXEq_of_eqv e) (Cx.ellXEq_lat _ G1 G2)

theorem apz_add (A B A' B' : ℤ) (P : ℕ) :
    Cx.Eqv (Cx.apz A B (2 * P) + Cx.apz A' B' (2 * P)) (Cx.apz (A + A') (B + B') (2 * P)) := by
  apply eqv_of_eq
  rw [← CxQ.mk_add, mk_apz, mk_apz, mk_apz]
  push_cast; ring

theorem apz_sub (A B A' B' : ℤ) (P : ℕ) :
    Cx.Eqv (Cx.apz A B (2 * P) + -Cx.apz A' B' (2 * P)) (Cx.apz (A - A') (B - B') (2 * P)) := by
  apply eqv_of_eq
  rw [← CxQ.mk_add, ← CxQ.mk_neg, mk_apz, mk_apz, mk_apz]
  push_cast; ring

/-- **apart values** of two `p`-torsion points with `z ± w ∉ Λ` -/
theorem x_apart {P : ℕ} {A B A' B' : ℤ} {x y : CxQ}
    (hx : xn (Cx.apz A B (2 * P)) = x * xd (Cx.apz A B (2 * P)))
    (hy : xn (Cx.apz A' B' (2 * P)) = y * xd (Cx.apz A' B' (2 * P)))
    (hnp : ¬ ((((2 * P : ℕ) : ℤ) + 1) ∣ A + A' ∧ (((2 * P : ℕ) : ℤ) + 1) ∣ B + B'))
    (hnm : ¬ ((((2 * P : ℕ) : ℤ) + 1) ∣ A - A' ∧ (((2 * P : ℕ) : ℤ) + 1) ∣ B - B')) :
    ∃ v, (x - y) * v = 1 := by
  have hadd := xadd_D (Cx.apz A B (2 * P)) (Cx.apz A' B' (2 * P))
  obtain ⟨ip, hip⟩ := (uu_apz hnp (apz_add A B A' B' P)).2
  obtain ⟨im, him⟩ := (uu_apz hnm (apz_sub A B A' B' P)).2
  have hit := t0_inv
  generalize xd (Cx.apz A B (2 * P) + Cx.apz A' B' (2 * P)) = Xp at hadd hip
  generalize xd (Cx.apz A B (2 * P) + -Cx.apz A' B' (2 * P)) = Xm at hadd him
  generalize CxQ.mk Cx.dT' = it at hit
  rw [hx, hy] at hadd
  generalize xd (Cx.apz A B (2 * P)) = dz at hadd ⊢
  generalize xd (Cx.apz A' B' (2 * P)) = dw at hadd ⊢
  have h1 : (dz * (y * dw) - x * dz * dw) ^ 2 * (it ^ 4 * ip * im) = 1 := by
    linear_combination (-(it ^ 4 * ip * im)) * hadd + (Xp * ip) * him + hip
      + ((t0 * it) ^ 3 + (t0 * it) ^ 2 + t0 * it + 1) * (Xp * ip) * (Xm * im) * hit
  exact ⟨-(dz * dw * (dz * dw * (y - x)) * (it ^ 4 * ip * im)), by linear_combination h1⟩

/-- **CM in value form**: `X(i·(A' + B'i)/p) = −X((A' + B'i)/p)` -/
theorem cm_val {P : ℕ} {A' B' : ℤ} {y : CxQ} (hy : xn (Cx.apz A' B' (2 * P)) = y * xd (Cx.apz A' B' (2 * P))) :
    xn (Cx.apz (-B') A' (2 * P)) = (-y) * xd (Cx.apz (-B') A' (2 * P)) := by
  obtain ⟨G, hN, hD⟩ := Cx.ellX_ID2_uncond (Cx.apz A' B' (2 * P))
  have e : Cx.Eqv (Cx.apz (-B') A' (2 * P)) (Cx.cI * Cx.apz A' B' (2 * P)) := by
    apply eqv_of_eq
    rw [← CxQ.mk_mul, mk_apz, mk_apz, mk_cI]
    have hi := CxQ.i_sq
    generalize ipP P = ip
    push_cast
    linear_combination (-((B' : CxQ) * ip)) * hi
  have qN : xn (Cx.apz (-B') A' (2 * P)) = CxQ.mk G * xn (Cx.apz A' B' (2 * P)) :=
    CxQ.mk_eq_mk (Cx.eqv_trans (Cx.ellXN_congr e) hN)
  have qD : xd (Cx.apz (-B') A' (2 * P)) = -(CxQ.mk G * xd (Cx.apz A' B' (2 * P))) :=
    CxQ.mk_eq_mk (Cx.eqv_trans (Cx.ellXD_congr e) hD)
  rw [qN, qD, hy]; ring

end cm

/-! ## 4. Arithmetic: the labels are off the axis; a transversal of the axis -/

section arith

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Constructive
open TDLean.Millennium
open TDLean.Millennium.HeckeC3CxMul (zdvd_mulP)

theorem nd_pos {P : ℕ} {c : ℤ} (h1 : 0 < c) (h2 : c < ((2 * P + 1 : ℕ) : ℤ)) : ¬ ((2 * P + 1 : ℕ) : ℤ) ∣ c :=
  fun h => by have := Int.le_of_dvd h1 h; omega

theorem dvd_cancel {P : ℕ} (hp : IsPrime (2 * P + 1)) {b X : ℤ} (hb : ¬ ((2 * P + 1 : ℕ) : ℤ) ∣ b)
    (h : ((2 * P + 1 : ℕ) : ℤ) ∣ b * X) : ((2 * P + 1 : ℕ) : ℤ) ∣ X := by
  rcases zdvd_mulP hp _ _ h with h' | h'
  · exact (hb h').elim
  · exact h'

theorem ab_lt {a b P : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hp : a * a + b * b = 2 * P + 1) :
    a < 2 * P + 1 ∧ b < 2 * P + 1 ∧ 1 ≤ P := by
  have h1 : a ≤ a * a := Nat.le_mul_self a
  have h2 : b ≤ b * b := Nat.le_mul_self b
  have h3 : 1 * 1 ≤ a * a := Nat.mul_le_mul ha ha
  have h4 : 1 * 1 ≤ b * b := Nat.mul_le_mul hb hb
  generalize a * a = A at *
  generalize b * b = B at *
  have e1 : a < 2 * P + 1 := by omega
  have e2 : b < 2 * P + 1 := by omega
  have e3 : 1 ≤ P := by omega
  exact ⟨e1, e2, e3⟩

theorem ab_nd {a b P : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hp : a * a + b * b = 2 * P + 1) :
    ¬ ((2 * P + 1 : ℕ) : ℤ) ∣ (a : ℤ) ∧ ¬ ((2 * P + 1 : ℕ) : ℤ) ∣ (b : ℤ) := by
  obtain ⟨h1, h2, _⟩ := ab_lt ha hb hp
  exact ⟨nd_pos (by omega) (by omega), nd_pos (by omega) (by omega)⟩

theorem ab_int {a b P : ℕ} (hp : a * a + b * b = 2 * P + 1) :
    (a : ℤ) * a + (b : ℤ) * b = ((2 * P + 1 : ℕ) : ℤ) := by
  have e := congrArg (fun n : ℕ => (n : ℤ)) hp
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] at e ⊢
  exact e

/-- `X ≡ ±Y (mod p)` -/
def Rel (P : ℕ) (X Y : ℤ) : Prop := ((2 * P + 1 : ℕ) : ℤ) ∣ X - Y ∨ ((2 * P + 1 : ℕ) : ℤ) ∣ X + Y

theorem rel_symm {P : ℕ} {X Y : ℤ} (h : Rel P X Y) : Rel P Y X := by
  rcases h with h | h
  · exact Or.inl (Cx.dvd_of_eq_lin _ (Int.dvd_neg.mpr h) (by ring))
  · exact Or.inr (Cx.dvd_of_eq_lin _ h (by ring))

theorem rel_trans {P : ℕ} {X Y Z : ℤ} (h1 : Rel P X Y) (h2 : Rel P Y Z) : Rel P X Z := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · exact Or.inl (Cx.dvd_of_eq_lin _ (Int.dvd_add h1 h2) (by ring))
  · exact Or.inr (Cx.dvd_of_eq_lin _ (Int.dvd_add h1 h2) (by ring))
  · exact Or.inr (Cx.dvd_of_eq_lin _ (Int.dvd_sub h1 h2) (by ring))
  · exact Or.inl (Cx.dvd_of_eq_lin _ (Int.dvd_sub h1 h2) (by ring))

theorem rel_eq {P : ℕ} {X Y : ℤ} (hX1 : 1 ≤ X) (hXP : X ≤ P) (hY1 : 1 ≤ Y) (hYP : Y ≤ P) (h : Rel P X Y) :
    X = Y := by
  rcases h with h | h
  · rcases Int.lt_or_le 0 (X - Y) with h' | h'
    · exact absurd h (nd_pos h' (by omega))
    · rcases Int.lt_or_le (X - Y) 0 with h'' | h''
      · exact absurd (Int.dvd_neg.mpr h) (nd_pos (by omega) (by omega))
      · omega
  · exact absurd h (nd_pos (by omega) (by omega))

/-- `rX ≡ ±Y ⟹ rY ≡ ±X` (`r² ≡ −1`) -/
theorem rel_rot {P : ℕ} {r X Y : ℤ} (hr : ((2 * P + 1 : ℕ) : ℤ) ∣ r * r + 1) (h : Rel P (r * X) Y) :
    Rel P (r * Y) X := by
  rcases h with h | h
  · exact Or.inr (Cx.dvd_of_eq_lin _ (Int.dvd_sub (Dvd.dvd.mul_right hr X) (Dvd.dvd.mul_left h r)) (by ring))
  · exact Or.inl (Cx.dvd_of_eq_lin _ (Int.dvd_sub (Dvd.dvd.mul_left h r) (Dvd.dvd.mul_right hr X)) (by ring))

theorem r_nd {P : ℕ} (hP : 1 ≤ P) {r : ℤ} (hr : ((2 * P + 1 : ℕ) : ℤ) ∣ r * r + 1) : ¬ ((2 * P + 1 : ℕ) : ℤ) ∣ r :=
  fun h => nd_pos (P := P) (c := 1) (by decide) (by omega)
    (Cx.dvd_of_eq_lin _ (Int.dvd_sub hr (Dvd.dvd.mul_left h r)) (by ring))

/-- the `[i]`-partner of `g ∈ [1, P]` in `[1, P]`: `±rg mod p` -/
def sig (P : ℕ) (r g : ℤ) : ℤ :=
  if (r * g) % ((2 * P + 1 : ℕ) : ℤ) ≤ (P : ℤ) then (r * g) % ((2 * P + 1 : ℕ) : ℤ)
  else ((2 * P + 1 : ℕ) : ℤ) - (r * g) % ((2 * P + 1 : ℕ) : ℤ)

theorem sig_spec {P : ℕ} (hp : IsPrime (2 * P + 1)) (hP : 1 ≤ P) {r : ℤ}
    (hr : ((2 * P + 1 : ℕ) : ℤ) ∣ r * r + 1) {g : ℤ} (hg1 : 1 ≤ g) (hgP : g ≤ P) :
    1 ≤ sig P r g ∧ sig P r g ≤ P ∧ Rel P (sig P r g) (r * g) := by
  have h0 : 0 ≤ (r * g) % ((2 * P + 1 : ℕ) : ℤ) := Int.emod_nonneg _ (by omega)
  have hlt : (r * g) % ((2 * P + 1 : ℕ) : ℤ) < ((2 * P + 1 : ℕ) : ℤ) := Int.emod_lt_of_pos _ (by omega)
  have hd : ((2 * P + 1 : ℕ) : ℤ) ∣ (r * g) % ((2 * P + 1 : ℕ) : ℤ) - r * g := Cx.emod_dvd_sub _ _
  have hne : (r * g) % ((2 * P + 1 : ℕ) : ℤ) ≠ 0 := by
    intro e
    rw [e] at hd
    have h2 : ((2 * P + 1 : ℕ) : ℤ) ∣ r * g := Cx.dvd_of_eq_lin _ (Int.dvd_neg.mpr hd) (by ring)
    rcases zdvd_mulP hp _ _ h2 with h3 | h3
    · exact r_nd hP hr h3
    · exact nd_pos hg1 (by omega) h3
  unfold sig
  rcases Int.lt_or_le (P : ℤ) ((r * g) % ((2 * P + 1 : ℕ) : ℤ)) with h | h
  · rw [if_neg (by omega)]
    refine ⟨by omega, by omega, Or.inr (Cx.dvd_of_eq_lin _ (Int.dvd_sub (Int.dvd_refl _) hd) (by ring))⟩
  · rw [if_pos h]
    exact ⟨by omega, h, Or.inl hd⟩

/-- **partners**: `rg ≡ ±g'` ⟹ `σ(g) = g'` and `σ(g') = g` -/
theorem sig_pair {P : ℕ} (hp : IsPrime (2 * P + 1)) (hP : 1 ≤ P) {r : ℤ}
    (hr : ((2 * P + 1 : ℕ) : ℤ) ∣ r * r + 1) {g g' : ℤ} (hg1 : 1 ≤ g) (hgP : g ≤ P) (hg1' : 1 ≤ g')
    (hgP' : g' ≤ P) (h : Rel P (r * g) g') : sig P r g = g' ∧ sig P r g' = g := by
  obtain ⟨s1, s2, s3⟩ := sig_spec hp hP hr hg1 hgP
  obtain ⟨t1, t2, t3⟩ := sig_spec hp hP hr hg1' hgP'
  exact ⟨rel_eq s1 s2 hg1' hgP' (rel_trans s3 h), rel_eq t1 t2 hg1 hgP (rel_trans t3 (rel_rot hr h))⟩

/-- `a ≡ ±rb (mod p)` for `p = a² + b²`, `r² ≡ −1` -/
theorem r_ab {P a b : ℕ} (hp : IsPrime (2 * P + 1)) {r : ℤ} (hr : ((2 * P + 1 : ℕ) : ℤ) ∣ r * r + 1)
    (hab : a * a + b * b = 2 * P + 1) :
    ((2 * P + 1 : ℕ) : ℤ) ∣ (a : ℤ) - r * b ∨ ((2 * P + 1 : ℕ) : ℤ) ∣ (a : ℤ) + r * b := by
  have e := ab_int hab
  have h : ((2 * P + 1 : ℕ) : ℤ) ∣ ((a : ℤ) - r * b) * ((a : ℤ) + r * b) :=
    Cx.dvd_of_eq_lin _ (Int.dvd_sub (Int.dvd_refl _) (Dvd.dvd.mul_left hr ((b : ℤ) * b)))
      (by rw [← e]; ring)
  exact zdvd_mulP hp _ _ h

/-- **a transversal relation**: `p ∣ ga ± g'b` ⟹ `rg ≡ ±g'` -/
theorem rel_lin {P a b : ℕ} (hp : IsPrime (2 * P + 1)) {r : ℤ} (hr : ((2 * P + 1 : ℕ) : ℤ) ∣ r * r + 1)
    (hab : a * a + b * b = 2 * P + 1) (hb : ¬ ((2 * P + 1 : ℕ) : ℤ) ∣ (b : ℤ)) {g g' : ℤ}
    (h : ((2 * P + 1 : ℕ) : ℤ) ∣ g * a + g' * b ∨ ((2 * P + 1 : ℕ) : ℤ) ∣ g * a - g' * b) : Rel P (r * g) g' := by
  rcases r_ab hp hr hab with e | e <;> rcases h with h | h
  · exact Or.inr (dvd_cancel hp hb (Cx.dvd_of_eq_lin _ (Int.dvd_sub h (Dvd.dvd.mul_left e g)) (by ring)))
  · exact Or.inl (dvd_cancel hp hb (Cx.dvd_of_eq_lin _ (Int.dvd_sub h (Dvd.dvd.mul_left e g)) (by ring)))
  · exact Or.inl (dvd_cancel hp hb (Cx.dvd_of_eq_lin _ (Int.dvd_neg.mpr (Int.dvd_sub h (Dvd.dvd.mul_left e g)))
      (by ring)))
  · exact Or.inr (dvd_cancel hp hb (Cx.dvd_of_eq_lin _ (Int.dvd_neg.mpr (Int.dvd_sub h (Dvd.dvd.mul_left e g)))
      (by ring)))

/-- the two `p`-torsion families on the axis cannot meet (`p ∣ ga ∓ g'b`, `p ∣ g'a ∓ gb` ⟹ `p ∣ 2g`) -/
theorem zw_meet {P a b : ℕ} (hp : IsPrime (2 * P + 1)) {r : ℤ}
    (hr : ((2 * P + 1 : ℕ) : ℤ) ∣ r * r + 1) (hab : a * a + b * b = 2 * P + 1)
    (hb : ¬ ((2 * P + 1 : ℕ) : ℤ) ∣ (b : ℤ)) {g g' : ℤ} (hg1 : 1 ≤ g) (hgP : g ≤ P)
    (h : (((2 * P + 1 : ℕ) : ℤ) ∣ g * a - g' * b ∧ ((2 * P + 1 : ℕ) : ℤ) ∣ g' * a - g * b) ∨
      (((2 * P + 1 : ℕ) : ℤ) ∣ g * a + g' * b ∧ ((2 * P + 1 : ℕ) : ℤ) ∣ g * b + g' * a)) : False := by
  have h2 : ¬ ((2 * P + 1 : ℕ) : ℤ) ∣ 2 * g := nd_pos (by omega) (by omega)
  rcases r_ab hp hr hab with e | e <;> rcases h with ⟨h1, h3⟩ | ⟨h1, h3⟩
  · have d1 := dvd_cancel hp hb (Cx.dvd_of_eq_lin _ (Int.dvd_sub h1 (Dvd.dvd.mul_left e g)) (by ring) :
      ((2 * P + 1 : ℕ) : ℤ) ∣ (b : ℤ) * (r * g - g'))
    have d2 := dvd_cancel hp hb (Cx.dvd_of_eq_lin _ (Int.dvd_sub h3 (Dvd.dvd.mul_left e g')) (by ring) :
      ((2 * P + 1 : ℕ) : ℤ) ∣ (b : ℤ) * (r * g' - g))
    exact h2 (Cx.dvd_of_eq_lin _ (Int.dvd_sub (Int.dvd_sub (Dvd.dvd.mul_right hr g) (Dvd.dvd.mul_left d1 r)) d2)
      (by ring))
  · have d1 := dvd_cancel hp hb (Cx.dvd_of_eq_lin _ (Int.dvd_sub h1 (Dvd.dvd.mul_left e g)) (by ring) :
      ((2 * P + 1 : ℕ) : ℤ) ∣ (b : ℤ) * (r * g + g'))
    have d2 := dvd_cancel hp hb (Cx.dvd_of_eq_lin _ (Int.dvd_sub h3 (Dvd.dvd.mul_left e g')) (by ring) :
      ((2 * P + 1 : ℕ) : ℤ) ∣ (b : ℤ) * (r * g' + g))
    exact h2 (Cx.dvd_of_eq_lin _ (Int.dvd_add (Int.dvd_sub (Dvd.dvd.mul_right hr g) (Dvd.dvd.mul_left d1 r)) d2)
      (by ring))
  · have d1 := dvd_cancel hp hb (Cx.dvd_of_eq_lin _ (Int.dvd_sub (Dvd.dvd.mul_left e g) h1) (by ring) :
      ((2 * P + 1 : ℕ) : ℤ) ∣ (b : ℤ) * (r * g + g'))
    have d2 := dvd_cancel hp hb (Cx.dvd_of_eq_lin _ (Int.dvd_sub (Dvd.dvd.mul_left e g') h3) (by ring) :
      ((2 * P + 1 : ℕ) : ℤ) ∣ (b : ℤ) * (r * g' + g))
    exact h2 (Cx.dvd_of_eq_lin _ (Int.dvd_add (Int.dvd_sub (Dvd.dvd.mul_right hr g) (Dvd.dvd.mul_left d1 r)) d2)
      (by ring))
  · have d1 := dvd_cancel hp hb (Cx.dvd_of_eq_lin _ (Int.dvd_sub h1 (Dvd.dvd.mul_left e g)) (by ring) :
      ((2 * P + 1 : ℕ) : ℤ) ∣ (b : ℤ) * (g' - r * g))
    have d2 := dvd_cancel hp hb (Cx.dvd_of_eq_lin _ (Int.dvd_sub h3 (Dvd.dvd.mul_left e g')) (by ring) :
      ((2 * P + 1 : ℕ) : ℤ) ∣ (b : ℤ) * (g - r * g'))
    exact h2 (Cx.dvd_of_eq_lin _ (Int.dvd_add (Int.dvd_add (Dvd.dvd.mul_left d1 r) d2) (Dvd.dvd.mul_right hr g))
      (by ring))

/-- **the labels are off the axis**: `p ∤ A ± rB` for `wB(x, y) = (A + Bi)/p`, `1 ≤ x ≤ P`, `1 ≤ y ≤ 2P` -/
theorem lab_key {P r x y : ℕ} (hp : IsPrime (2 * P + 1)) (hP : 1 ≤ P)
    (hm : ((2 * P + 1 : ℕ) : ℤ) = 4 * ((P / 2 : ℕ) : ℤ) + 1) (hr' : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1)
    (hx1 : 1 ≤ x) (hxP : x ≤ P) (hy1 : 1 ≤ y) (hyP : y ≤ 2 * P) :
    ¬ ((2 * P + 1 : ℕ) : ℤ) ∣ HeckeC3Cx.wbA (2 * P + 1) r x y + (r : ℤ) * HeckeC3Cx.wbB (2 * P + 1) r x y ∧
      ¬ ((2 * P + 1 : ℕ) : ℤ) ∣ HeckeC3Cx.wbA (2 * P + 1) r x y - (r : ℤ) * HeckeC3Cx.wbB (2 * P + 1) r x y := by
  have mA := HeckeC3Cx.wbA_mod hm r x y
  have mB := HeckeC3Cx.wbB_mod hm r x y
  have hu : ((2 * P + 1 : ℕ) : ℤ) ∣ Cx.dlU (2 * P + 1) x y - ((x : ℤ) + y) * (((2 * P + 1 + 1) / 2 : ℕ) : ℤ) :=
    Cx.emod_dvd_sub _ _
  have hv : ((2 * P + 1 : ℕ) : ℤ) ∣ Cx.dlV (2 * P + 1) r x y - ((y : ℤ) - x) * r * (((2 * P + 1 + 1) / 2 : ℕ) : ℤ) :=
    Cx.emod_dvd_sub _ _
  have hH : ¬ ((2 * P + 1 : ℕ) : ℤ) ∣ (((2 * P + 1 + 1) / 2 : ℕ) : ℤ) := fun h => HeckeC3TorsorRoots.p_ndvd_half hP h
  have h2 : ¬ ((2 * P + 1 : ℕ) : ℤ) ∣ 2 := fun h => HeckeC3TorsorRoots.p_ndvd_two hP h
  have hr2 : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1 := hr'
  have hxn : ¬ ((2 * P + 1 : ℕ) : ℤ) ∣ (x : ℤ) := nd_pos (by omega) (by omega)
  have hyn : ¬ ((2 * P + 1 : ℕ) : ℤ) ∣ (y : ℤ) := nd_pos (by omega) (by omega)
  have h1m : ¬ ((2 * P + 1 : ℕ) : ℤ) ∣ 1 - (r : ℤ) := fun h =>
    h2 (Cx.dvd_of_eq_lin _ (Int.dvd_add hr2 (Dvd.dvd.mul_left h ((r : ℤ) + 1))) (by ring))
  have h1p : ¬ ((2 * P + 1 : ℕ) : ℤ) ∣ 1 + (r : ℤ) := fun h =>
    h2 (Cx.dvd_of_eq_lin _ (Int.dvd_sub hr2 (Dvd.dvd.mul_left h ((r : ℤ) - 1))) (by ring))
  generalize HeckeC3Cx.wbA (2 * P + 1) r x y = A at *
  generalize HeckeC3Cx.wbB (2 * P + 1) r x y = B at *
  generalize Cx.dlU (2 * P + 1) x y = U at *
  generalize Cx.dlV (2 * P + 1) r x y = V at *
  generalize (((2 * P + 1 + 1) / 2 : ℕ) : ℤ) = H at *
  have k4 : ∀ c : ℤ, ¬ ((2 * P + 1 : ℕ) : ℤ) ∣ c → ((2 * P + 1 : ℕ) : ℤ) ∣ 2 * 2 * H * c → False := by
    intro c hc h
    rcases zdvd_mulP hp _ _ h with h' | h'
    · rcases zdvd_mulP hp _ _ h' with h'' | h''
      · rcases zdvd_mulP hp _ _ h'' with h3 | h3
        · exact h2 h3
        · exact h2 h3
      · exact hH h''
    · exact hc h'
  constructor
  · intro h
    have e : ((2 * P + 1 : ℕ) : ℤ) ∣ 2 * 2 * H * ((1 - (r : ℤ)) * y) :=
      Cx.dvd_of_eq_lin _ (Int.dvd_add (Int.dvd_add (Int.dvd_sub (Int.dvd_sub (Int.dvd_sub
        (Dvd.dvd.mul_left h 8) (Dvd.dvd.mul_left mA 2)) (Dvd.dvd.mul_left mB (2 * (r : ℤ))))
        (Dvd.dvd.mul_left hu (2 * (1 - (r : ℤ))))) (Dvd.dvd.mul_left hv (2 * (1 + (r : ℤ)))))
        (Dvd.dvd.mul_left hr2 (2 * H * ((y : ℤ) - x)))) (by ring)
    exact k4 _ (fun h' => by
      rcases zdvd_mulP hp _ _ h' with h'' | h''
      · exact h1m h''
      · exact hyn h'') e
  · intro h
    have e : ((2 * P + 1 : ℕ) : ℤ) ∣ 2 * 2 * H * ((1 + (r : ℤ)) * x) :=
      Cx.dvd_of_eq_lin _ (Int.dvd_sub (Int.dvd_add (Int.dvd_sub (Int.dvd_add (Int.dvd_sub
        (Dvd.dvd.mul_left h 8) (Dvd.dvd.mul_left mA 2)) (Dvd.dvd.mul_left mB (2 * (r : ℤ))))
        (Dvd.dvd.mul_left hu (2 * (1 + (r : ℤ))))) (Dvd.dvd.mul_left hv (2 * (1 - (r : ℤ)))))
        (Dvd.dvd.mul_left hr2 (2 * H * ((y : ℤ) - x)))) (by ring)
    exact k4 _ (fun h' => by
      rcases zdvd_mulP hp _ _ h' with h'' | h''
      · exact h1p h''
      · exact hxn h'') e

/-- **`(a ± bi)·wB(x, y) ∉ Λ`** -/
theorem lab_off {P r x y a b : ℕ} (hp : IsPrime (2 * P + 1)) (hP : 1 ≤ P)
    (hm : ((2 * P + 1 : ℕ) : ℤ) = 4 * ((P / 2 : ℕ) : ℤ) + 1) (hr' : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1)
    (hx1 : 1 ≤ x) (hxP : x ≤ P) (hy1 : 1 ≤ y) (hyP : y ≤ 2 * P) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : a * a + b * b = 2 * P + 1) :
    ¬ ((((2 * P : ℕ) : ℤ) + 1) ∣ (a : ℤ) * HeckeC3Cx.wbA (2 * P + 1) r x y - (b : ℤ) * HeckeC3Cx.wbB (2 * P + 1) r x y ∧
      (((2 * P : ℕ) : ℤ) + 1) ∣ (a : ℤ) * HeckeC3Cx.wbB (2 * P + 1) r x y + (b : ℤ) * HeckeC3Cx.wbA (2 * P + 1) r x y) ∧
    ¬ ((((2 * P : ℕ) : ℤ) + 1) ∣ (a : ℤ) * HeckeC3Cx.wbA (2 * P + 1) r x y + (b : ℤ) * HeckeC3Cx.wbB (2 * P + 1) r x y ∧
      (((2 * P : ℕ) : ℤ) + 1) ∣ (a : ℤ) * HeckeC3Cx.wbB (2 * P + 1) r x y - (b : ℤ) * HeckeC3Cx.wbA (2 * P + 1) r x y) := by
  obtain ⟨k1, k2⟩ := lab_key hp hP hm hr' hx1 hxP hy1 hyP
  have hb' := (ab_nd ha hb hab).2
  have e := r_ab hp (r := (r : ℤ)) hr' hab
  rw [HeckeC3CxMul.ep_cast]
  generalize HeckeC3Cx.wbA (2 * P + 1) r x y = A at *
  generalize HeckeC3Cx.wbB (2 * P + 1) r x y = B at *
  constructor
  · rintro ⟨_, h⟩
    rcases e with e | e
    · exact k1 (dvd_cancel hp hb' (Cx.dvd_of_eq_lin _ (Int.dvd_sub h (Dvd.dvd.mul_left e B)) (by ring)))
    · exact k2 (dvd_cancel hp hb' (Cx.dvd_of_eq_lin _ (Int.dvd_sub h (Dvd.dvd.mul_left e B)) (by ring)))
  · rintro ⟨_, h⟩
    rcases e with e | e
    · exact k2 (dvd_cancel hp hb' (Cx.dvd_of_eq_lin _ (Int.dvd_sub (Dvd.dvd.mul_left e B) h) (by ring)))
    · exact k1 (dvd_cancel hp hb' (Cx.dvd_of_eq_lin _ (Int.dvd_sub (Dvd.dvd.mul_left e B) h) (by ring)))

/-- **a square root of `−1` mod `p`** from `p = a² + b²` -/
theorem r_exists {P a b : ℕ} (hp : IsPrime (2 * P + 1)) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : a * a + b * b = 2 * P + 1) : ∃ r : ℤ, ((2 * P + 1 : ℕ) : ℤ) ∣ r * r + 1 := by
  obtain ⟨_, hblt, _⟩ := ab_lt ha hb hab
  have hg : Nat.gcd b (2 * P + 1) = 1 := by
    rcases hp.2 _ (Nat.gcd_dvd_right b (2 * P + 1)) with h | h
    · exact h
    · have hd := Nat.gcd_dvd_left b (2 * P + 1)
      rw [h] at hd
      have := Nat.le_of_dvd (by omega) hd
      omega
  have hz := Nat.gcd_eq_gcd_ab b (2 * P + 1)
  rw [hg] at hz
  have e := ab_int hab
  refine ⟨(a : ℤ) * Nat.gcdA b (2 * P + 1), ?_⟩
  have hb' := (ab_nd ha hb hab).2
  apply dvd_cancel hp hb'
  apply dvd_cancel hp hb'
  generalize Nat.gcdA b (2 * P + 1) = gA at *
  generalize Nat.gcdB b (2 * P + 1) = gB at *
  refine ⟨1 - 2 * (a : ℤ) * a * gB + (a : ℤ) * a * ((2 * P + 1 : ℕ) : ℤ) * gB * gB, ?_⟩
  have hz' : (b : ℤ) * gA = 1 - ((2 * P + 1 : ℕ) : ℤ) * gB := by push_cast at hz ⊢; linear_combination -hz
  linear_combination (a : ℤ) * a * ((b : ℤ) * gA + 1 - ((2 * P + 1 : ℕ) : ℤ) * gB) * hz' + e

end arith

/-! ## 5. Assembly: `AxisAn P a b` -/

section main

open TDLean.Constructive
open TDLean.Millennium
open TDLean.Millennium.HeckeC3Cx
open TDLean.Millennium.HeckeC3CxMul
open TDLean.Millennium.HeckeC3EdsRoot (edsW_root_apz)
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.HeckeC3Digit (tP)
open TDLean.Millennium.HeckeC3TorsorRoots

theorem qunit_mul {u v : CxQ} (hu : QUnit u) (hv : QUnit v) : QUnit (u * v) := by
  obtain ⟨u', hu'⟩ := hu
  obtain ⟨v', hv'⟩ := hv
  exact ⟨u' * v', by linear_combination (v * v') * hu' + hv'⟩

theorem qunit_pow {u : CxQ} (hu : QUnit u) : ∀ n : ℕ, QUnit (u ^ n)
  | 0 => ⟨1, by ring⟩
  | n + 1 => by rw [pow_succ]; exact qunit_mul (qunit_pow hu n) hu

theorem Dt_unit : QUnit (Dt CxQ.i) := by
  have h5 := CxQ.intCast_mul_invInt (d := 5) (by decide)
  rw [Int.cast_ofNat] at h5
  have hi := CxQ.i_sq
  refine ⟨(1 - 2 * CxQ.i) * CxQ.invInt 5, ?_⟩
  unfold Dt
  linear_combination h5 - 4 * CxQ.invInt 5 * hi

/-- the value `X((A + Bi)/p)` (`0` on the lattice) -/
def xax (P : ℕ) (A B : ℤ) : CxQ :=
  if h : 1 ≤ (Cx.apRed A (2 * P)).natAbs + (Cx.apRed B (2 * P)).natAbs then CxQ.mk (Cx.apXv A B P h) else 0

theorem xax_spec {P : ℕ} {A B : ℤ} (hnd : ¬ ((((2 * P : ℕ) : ℤ) + 1) ∣ A ∧ (((2 * P : ℕ) : ℤ) + 1) ∣ B)) :
    xn (Cx.apz A B (2 * P)) = xax P A B * xd (Cx.apz A B (2 * P)) := by
  unfold xax
  rw [dif_pos (Cx.ap_pos_of hnd)]
  exact CxQ.mk_eq_mk (Cx.apXv_spec A B P _)

/-- **`Z_u(u_O)` at a nonzero `p`-torsion point**: `(−4)^P·Z_u(u(X(z))) = K·Y(z)`, `K` a unit -/
theorem ZU_apz {P a b : ℕ} (hp : IsPrime (2 * P + 1)) (hP : 1 ≤ P) {A B : ℤ}
    (hAB : ¬ ((((2 * P : ℕ) : ℤ) + 1) ∣ A ∧ (((2 * P : ℕ) : ℤ) + 1) ∣ B)) {x : CxQ}
    (hx : xn (Cx.apz A B (2 * P)) = x * xd (Cx.apz A B (2 * P))) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : a * a + b * b = 2 * P + 1) (hpar : a % 2 ≠ b % 2) :
    ∃ K : CxQ, QUnit K ∧ (-4) ^ P * ZU CxQ.i (uO x) a b = K * Yab a b (Cx.apz A B (2 * P)) := by
  have hU : ∀ m, 1 ≤ m → m < 2 * P + 1 → UU (bz m 0 (Cx.apz A B (2 * P))) :=
    fun m h1 h2 => uu_apz (int_ndvd hp hAB h1 h2) (bz_apz m 0 A B P)
  have e1 : Cx.Eqv (bz 1 0 (Cx.apz A B (2 * P))) (Cx.apz A B (2 * P)) :=
    bz_eqv (by rw [mk_bz]; push_cast; ring)
  have eN : xn (bz 1 0 (Cx.apz A B (2 * P))) = xn (Cx.apz A B (2 * P)) := CxQ.mk_eq_mk (Cx.ellXN_congr e1)
  have eD : xd (bz 1 0 (Cx.apz A B (2 * P))) = xd (Cx.apz A B (2 * P)) := CxQ.mk_eq_mk (Cx.ellXD_congr e1)
  have hx1 : xn (bz 1 0 (Cx.apz A B (2 * P))) = x * xd (bz 1 0 (Cx.apz A B (2 * P))) := by
    rw [eN, eD]; exact hx
  obtain ⟨hn1, vd, hvd⟩ := hU 1 (Nat.le_refl 1) (by omega)
  have h2 := (hU 2 (by omega) (by omega)).2
  have hz := ZE_val _ hx1 hvd hn1 h2 ha hb
  refine ⟨Dt CxQ.i ^ P * (Kn (HeckeC3EdsRoot.gn (Cx.apz A B (2 * P)) 1 * vd) a
    * Kn (HeckeC3EdsRoot.gn (Cx.apz A B (2 * P)) 1 * vd) b),
    qunit_mul (qunit_pow Dt_unit P) (qunit_mul (Kn_unit hvd a) (Kn_unit hvd b)), ?_⟩
  rw [ZU_ZE CxQ.i_sq (four_uO x) ha hb hab hpar, hz]
  unfold Yab
  ring

/-- **two `u`-values are apart** when `z ≢ ±w, ±iw` -/
theorem u_apart {P : ℕ} {A B A' B' : ℤ} {x y : CxQ}
    (hx : xn (Cx.apz A B (2 * P)) = x * xd (Cx.apz A B (2 * P)))
    (hy : xn (Cx.apz A' B' (2 * P)) = y * xd (Cx.apz A' B' (2 * P)))
    (n1 : ¬ ((((2 * P : ℕ) : ℤ) + 1) ∣ A + A' ∧ (((2 * P : ℕ) : ℤ) + 1) ∣ B + B'))
    (n2 : ¬ ((((2 * P : ℕ) : ℤ) + 1) ∣ A - A' ∧ (((2 * P : ℕ) : ℤ) + 1) ∣ B - B'))
    (n3 : ¬ ((((2 * P : ℕ) : ℤ) + 1) ∣ A + -B' ∧ (((2 * P : ℕ) : ℤ) + 1) ∣ B + A'))
    (n4 : ¬ ((((2 * P : ℕ) : ℤ) + 1) ∣ A - -B' ∧ (((2 * P : ℕ) : ℤ) + 1) ∣ B - A')) :
    ∃ v, (uO x - uO y) * v = 1 := by
  obtain ⟨v1, h1⟩ := x_apart hx hy n1 n2
  obtain ⟨v2, h2⟩ := x_apart hx (cm_val hy) n3 n4
  obtain ⟨dI, hdI⟩ := Dt_unit
  have h4 := four_inv
  refine ⟨-4 * dI * v1 * v2, ?_⟩
  unfold uO
  linear_combination (Dt CxQ.i * dI * ((x - y) * v1) * ((x - -y) * v2)) * h4
    + ((x - y) * v1 * ((x - -y) * v2)) * hdI + ((x - -y) * v2) * h1 + h2

/-! ### the axis points `g(a ∓ bi)/p` and the transversal -/

theorem pt_nd {P a b : ℕ} (hp : IsPrime (2 * P + 1)) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a * a + b * b = 2 * P + 1)
    {g B : ℤ} (hg1 : 1 ≤ g) (hgP : g ≤ P) :
    ¬ ((((2 * P : ℕ) : ℤ) + 1) ∣ g * a ∧ (((2 * P : ℕ) : ℤ) + 1) ∣ B) := by
  rw [ep_cast]
  rintro ⟨h, _⟩
  rcases zdvd_mulP hp _ _ h with h' | h'
  · exact nd_pos hg1 (by omega) h'
  · exact (ab_nd ha hb hab).1 h'

/-- conditions `N1, N2` (`z ≢ ±w`) from the first coordinates `ga ± g'a` -/
theorem n12 {P a b : ℕ} (hp : IsPrime (2 * P + 1)) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a * a + b * b = 2 * P + 1)
    {g g' : ℤ} (hg1 : 1 ≤ g) (hgP : g ≤ P) (hg1' : 1 ≤ g') (hgP' : g' ≤ P) (hne : g ≠ g') (B B' : ℤ) :
    ¬ ((((2 * P : ℕ) : ℤ) + 1) ∣ g * a + g' * a ∧ (((2 * P : ℕ) : ℤ) + 1) ∣ B) ∧
      ¬ ((((2 * P : ℕ) : ℤ) + 1) ∣ g * a - g' * a ∧ (((2 * P : ℕ) : ℤ) + 1) ∣ B') := by
  have han := (ab_nd ha hb hab).1
  rw [ep_cast]
  constructor
  · rintro ⟨h, _⟩
    have h' := dvd_cancel hp han (Cx.dvd_of_eq_lin _ h (by ring) : ((2 * P + 1 : ℕ) : ℤ) ∣ (a : ℤ) * (g + g'))
    exact nd_pos (by omega) (by omega) h'
  · rintro ⟨h, _⟩
    have h' := dvd_cancel hp han (Cx.dvd_of_eq_lin _ h (by ring) : ((2 * P + 1 : ℕ) : ℤ) ∣ (a : ℤ) * (g - g'))
    exact hne (rel_eq hg1 hgP hg1' hgP' (Or.inl h'))

/-- `ZU = 0` and `ψ_p = 0` at an axis point -/
theorem axis_val {P a b : ℕ} (hp : IsPrime (2 * P + 1)) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a * a + b * b = 2 * P + 1)
    (hpar : a % 2 ≠ b % 2) {A B : ℤ} (hAB : ¬ ((((2 * P : ℕ) : ℤ) + 1) ∣ A ∧ (((2 * P : ℕ) : ℤ) + 1) ∣ B))
    (hE : Cx.ellXEq (bz a 0 (Cx.apz A B (2 * P))) (bz 0 b (Cx.apz A B (2 * P)))) :
    ZU CxQ.i (uO (xax P A B)) a b = 0 ∧ psiU CxQ.i (uO (xax P A B)) (2 * P + 1) = 0 := by
  have hP := (ab_lt ha hb hab).2.2
  have hx := xax_spec hAB
  obtain ⟨K, _, hK⟩ := ZU_apz hp hP hAB hx ha hb hab hpar
  rw [Y_zero hE, mul_zero] at hK
  exact ⟨cxq_can4 P _ hK, psiU_root_of CxQ.i_sq (four_uO _) (edsW_root_apz hp hP hAB hx) (cxq_can4 _)⟩

theorem z_axis {P a b : ℕ} (hab : a * a + b * b = 2 * P + 1) (g : ℤ) :
    Cx.ellXEq (bz a 0 (Cx.apz (g * a) (-(g * b)) (2 * P))) (bz 0 b (Cx.apz (g * a) (-(g * b)) (2 * P))) := by
  have e := ab_int hab
  refine axis_E1 (G1 := g) (G2 := 0) (Cx.eqv_refl _) ?_ ?_
  · rw [ep_cast]; linear_combination g * e
  · ring

theorem w_axis {P a b : ℕ} (hab : a * a + b * b = 2 * P + 1) (g : ℤ) :
    Cx.ellXEq (bz a 0 (Cx.apz (g * a) (g * b) (2 * P))) (bz 0 b (Cx.apz (g * a) (g * b) (2 * P))) := by
  have e := ab_int hab
  refine axis_E2 (G1 := g) (G2 := 0) (Cx.eqv_refl _) ?_ ?_
  · rw [ep_cast]; linear_combination g * e
  · ring

/-- `zz`: two points of `E[a + bi]` -/
theorem ap_zz {P a b : ℕ} (hp : IsPrime (2 * P + 1)) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a * a + b * b = 2 * P + 1)
    {r : ℤ} (hr : ((2 * P + 1 : ℕ) : ℤ) ∣ r * r + 1) {g g' : ℤ} (hg1 : 1 ≤ g) (hgP : g ≤ P) (hg1' : 1 ≤ g')
    (hgP' : g' ≤ P) (hne : g ≠ g') (hsel : Rel P (r * g) g' → False) :
    ∃ v, (uO (xax P (g * a) (-(g * b))) - uO (xax P (g' * a) (-(g' * b)))) * v = 1 := by
  have hb' := (ab_nd ha hb hab).2
  obtain ⟨n1, n2⟩ := n12 hp ha hb hab hg1 hgP hg1' hgP' hne (-(g * b) + -(g' * b)) (-(g * b) - -(g' * b))
  refine u_apart (xax_spec (pt_nd hp ha hb hab hg1 hgP)) (xax_spec (pt_nd hp ha hb hab hg1' hgP')) n1 n2 ?_ ?_
  · rw [ep_cast]; rintro ⟨h, _⟩
    exact hsel (rel_lin hp hr hab hb' (Or.inl (Cx.dvd_of_eq_lin _ h (by ring))))
  · rw [ep_cast]; rintro ⟨h, _⟩
    exact hsel (rel_lin hp hr hab hb' (Or.inr (Cx.dvd_of_eq_lin _ h (by ring))))

/-- `ww`: two points of `E[a − bi]` -/
theorem ap_ww {P a b : ℕ} (hp : IsPrime (2 * P + 1)) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a * a + b * b = 2 * P + 1)
    {r : ℤ} (hr : ((2 * P + 1 : ℕ) : ℤ) ∣ r * r + 1) {g g' : ℤ} (hg1 : 1 ≤ g) (hgP : g ≤ P) (hg1' : 1 ≤ g')
    (hgP' : g' ≤ P) (hne : g ≠ g') (hsel : Rel P (r * g) g' → False) :
    ∃ v, (uO (xax P (g * a) (g * b)) - uO (xax P (g' * a) (g' * b))) * v = 1 := by
  have hb' := (ab_nd ha hb hab).2
  obtain ⟨n1, n2⟩ := n12 hp ha hb hab hg1 hgP hg1' hgP' hne (g * b + g' * b) (g * b - g' * b)
  refine u_apart (xax_spec (pt_nd hp ha hb hab hg1 hgP)) (xax_spec (pt_nd hp ha hb hab hg1' hgP')) n1 n2 ?_ ?_
  · rw [ep_cast]; rintro ⟨h, _⟩
    exact hsel (rel_lin hp hr hab hb' (Or.inr (Cx.dvd_of_eq_lin _ h (by ring))))
  · rw [ep_cast]; rintro ⟨h, _⟩
    exact hsel (rel_lin hp hr hab hb' (Or.inl (Cx.dvd_of_eq_lin _ h (by ring))))

/-- `zw`: a point of `E[a + bi]` and one of `E[a − bi]` -/
theorem ap_zw {P a b : ℕ} (hp : IsPrime (2 * P + 1)) (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a * a + b * b = 2 * P + 1)
    {r : ℤ} (hr : ((2 * P + 1 : ℕ) : ℤ) ∣ r * r + 1) {g g' : ℤ} (hg1 : 1 ≤ g) (hgP : g ≤ P) (hg1' : 1 ≤ g')
    (hgP' : g' ≤ P) :
    ∃ v, (uO (xax P (g * a) (-(g * b))) - uO (xax P (g' * a) (g' * b))) * v = 1 := by
  have hP := (ab_lt ha hb hab).2.2
  have hb' := (ab_nd ha hb hab).2
  have han := (ab_nd ha hb hab).1
  refine u_apart (xax_spec (pt_nd hp ha hb hab hg1 hgP)) (xax_spec (pt_nd hp ha hb hab hg1' hgP')) ?_ ?_ ?_ ?_
  · rw [ep_cast]; rintro ⟨h, _⟩
    have h' := dvd_cancel hp han (Cx.dvd_of_eq_lin _ h (by ring) : ((2 * P + 1 : ℕ) : ℤ) ∣ (a : ℤ) * (g + g'))
    exact nd_pos (by omega) (by omega) h'
  · rw [ep_cast]; rintro ⟨_, h⟩
    have h' := dvd_cancel hp hb' (Cx.dvd_of_eq_lin _ (Int.dvd_neg.mpr h) (by ring) :
      ((2 * P + 1 : ℕ) : ℤ) ∣ (b : ℤ) * (g + g'))
    exact nd_pos (by omega) (by omega) h'
  · rw [ep_cast]; rintro ⟨h1, h2⟩
    exact zw_meet (g' := g') hp hr hab hb' hg1 hgP
      (Or.inl ⟨Cx.dvd_of_eq_lin _ h1 (by ring), Cx.dvd_of_eq_lin _ h2 (by ring)⟩)
  · rw [ep_cast]; rintro ⟨h1, h2⟩
    exact zw_meet (g' := g') hp hr hab hb' hg1 hgP
      (Or.inr ⟨Cx.dvd_of_eq_lin _ h1 (by ring), Cx.dvd_of_eq_lin _ (Int.dvd_neg.mpr h2) (by ring)⟩)

/-- the axis `u`-values: `j ↦ u(X(g(a − bi)/p))` if `g < σ(g)`, else `u(X(g(a + bi)/p))`, `g = j + 1` -/
def rhoA (P a b : ℕ) (r : ℤ) (j : ℕ) : CxQ :=
  if ((j : ℤ) + 1) < sig P r ((j : ℤ) + 1) then uO (xax P (((j : ℤ) + 1) * a) (-(((j : ℤ) + 1) * b)))
  else uO (xax P (((j : ℤ) + 1) * a) (((j : ℤ) + 1) * b))

theorem rhoA_apart {P a b : ℕ} (hp : IsPrime (2 * P + 1)) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : a * a + b * b = 2 * P + 1) {r : ℤ} (hr : ((2 * P + 1 : ℕ) : ℤ) ∣ r * r + 1) {j k : ℕ} (hj : j < P)
    (hk : k < P) (hjk : j ≠ k) : ∃ u, (rhoA P a b r j - rhoA P a b r k) * u = 1 := by
  have hP := (ab_lt ha hb hab).2.2
  have hg1 : (1 : ℤ) ≤ (j : ℤ) + 1 := by omega
  have hgP : (j : ℤ) + 1 ≤ P := by omega
  have hg1' : (1 : ℤ) ≤ (k : ℤ) + 1 := by omega
  have hgP' : (k : ℤ) + 1 ≤ P := by omega
  have hne : (j : ℤ) + 1 ≠ (k : ℤ) + 1 := fun e => hjk (by omega)
  have pair := fun h => sig_pair hp hP hr hg1 hgP hg1' hgP' h
  unfold rhoA
  rcases Int.lt_or_le ((j : ℤ) + 1) (sig P r ((j : ℤ) + 1)) with s1 | s1 <;>
    rcases Int.lt_or_le ((k : ℤ) + 1) (sig P r ((k : ℤ) + 1)) with s2 | s2
  · rw [if_pos s1, if_pos s2]
    exact ap_zz hp ha hb hab hr hg1 hgP hg1' hgP' hne (fun h => by
      obtain ⟨e1, e2⟩ := pair h
      omega)
  · rw [if_pos s1, if_neg (by omega)]
    exact ap_zw hp ha hb hab hr hg1 hgP hg1' hgP'
  · rw [if_neg (by omega), if_pos s2]
    obtain ⟨v, hv⟩ := ap_zw hp ha hb hab hr hg1' hgP' hg1 hgP
    exact ⟨-v, by linear_combination hv⟩
  · rw [if_neg (by omega), if_neg (by omega)]
    exact ap_ww hp ha hb hab hr hg1 hgP hg1' hgP' hne (fun h => by
      obtain ⟨e1, e2⟩ := pair h
      omega)

theorem rhoA_root {P a b : ℕ} (hp : IsPrime (2 * P + 1)) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : a * a + b * b = 2 * P + 1) (hpar : a % 2 ≠ b % 2) (r : ℤ) {j : ℕ} (hj : j < P) :
    ZU CxQ.i (rhoA P a b r j) a b = 0 ∧ psiU CxQ.i (rhoA P a b r j) (2 * P + 1) = 0 := by
  have hg1 : (1 : ℤ) ≤ (j : ℤ) + 1 := by omega
  have hgP : (j : ℤ) + 1 ≤ P := by omega
  unfold rhoA
  rcases Int.lt_or_le ((j : ℤ) + 1) (sig P r ((j : ℤ) + 1)) with s1 | s1
  · rw [if_pos s1]
    exact axis_val hp ha hb hab hpar (pt_nd hp ha hb hab hg1 hgP) (z_axis hab _)
  · rw [if_neg (by omega)]
    exact axis_val hp ha hb hab hpar (pt_nd hp ha hb hab hg1 hgP) (w_axis hab _)

theorem par_ne {a b P : ℕ} (hab : a * a + b * b = 2 * P + 1) : a % 2 ≠ b % 2 := by
  intro e
  have ea := (Nat.div_add_mod a 2).symm
  have eb := (Nat.div_add_mod b 2).symm
  rw [e] at ea
  generalize a / 2 = k at ea
  generalize b / 2 = l at eb
  generalize b % 2 = s at ea eb
  subst ea eb
  have e2 : (2 * k + s) * (2 * k + s) + (2 * l + s) * (2 * l + s)
      = 2 * (2 * (k * k) + 2 * (k * s) + 2 * (l * l) + 2 * (l * s) + s * s) := by ring
  rw [e2] at hab
  generalize 2 * (k * k) + 2 * (k * s) + 2 * (l * l) + 2 * (l * s) + s * s = M at hab
  omega

/-- **`AxisAn P a b` holds** for every prime `p = 2P + 1 = a² + b²` (`a, b ≥ 1`). -/
theorem axisAn {P a b : ℕ} (hp : IsPrime (2 * P + 1)) (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hab : a * a + b * b = 2 * P + 1) : AxisAn P a b := by
  have hpar := par_ne hab
  obtain ⟨r, hr⟩ := r_exists hp ha hb hab
  refine ⟨ha, hb, hab, hpar, ⟨rhoA P a b r, fun j k hj hk hjk => rhoA_apart hp ha hb hab hr hj hk hjk,
    fun j hj => rhoA_root hp ha hb hab hpar r hj⟩, ?_⟩
  intro r' hP hm hr' h2k _ g1 g2 hg1 hg1P hg2 hg2P
  have hT := torDataB P r' hP ((P / 2 : ℕ) : ℤ) hm hr' P hP (tP P) h2k
  have hS := hT g1 g2 (by omega) (by omega) (Or.inl (Nat.pos_iff_ne_zero.mp hg1))
  have hz : xn (wB (2 * P + 1) r' g1 g2) = xv P r' hP hm hr' h2k (g1, g2) * xd (wB (2 * P + 1) r' g1 g2) :=
    CxQ.mk_eq_mk hS.1
  have ew := wB_apz P r' g1 g2
  have eN : xn (wB (2 * P + 1) r' g1 g2)
      = xn (Cx.apz (wbA (2 * P + 1) r' g1 g2) (wbB (2 * P + 1) r' g1 g2) (2 * P)) := CxQ.mk_eq_mk (Cx.ellXN_congr ew)
  have eD : xd (wB (2 * P + 1) r' g1 g2)
      = xd (Cx.apz (wbA (2 * P + 1) r' g1 g2) (wbB (2 * P + 1) r' g1 g2) (2 * P)) := CxQ.mk_eq_mk (Cx.ellXD_congr ew)
  rw [eN, eD] at hz
  have hAB : ¬ ((((2 * P : ℕ) : ℤ) + 1) ∣ wbA (2 * P + 1) r' g1 g2 ∧
      (((2 * P : ℕ) : ℤ) + 1) ∣ wbB (2 * P + 1) r' g1 g2) := by
    rintro ⟨h1, h2⟩
    rw [ep_cast] at h1 h2
    have k := HeckeC3TorsorApart.lab_lin (x' := g1) (y' := g2) 0 hp hP hm hr'
      (by rw [zero_mul, add_zero]; exact h1) (by rw [zero_mul, add_zero]; exact h2)
    rw [zero_mul, add_zero] at k
    have hle := Int.le_of_dvd (by omega) k.1
    omega
  obtain ⟨K, ⟨k', hk'⟩, hK⟩ := ZU_apz hp hP hAB hz ha hb hab hpar
  obtain ⟨o1, o2⟩ := lab_off hp hP hm hr' hg1 hg1P hg2 hg2P ha hb hab
  obtain ⟨pm1, pm2⟩ := apz_pm (a := a) (b := b) (Cx.eqv_refl
    (Cx.apz (wbA (2 * P + 1) r' g1 g2) (wbB (2 * P + 1) r' g1 g2) (2 * P)))
  obtain ⟨y, hy⟩ := Y_unit (uu_apz o1 pm1).2 (uu_apz o2 pm2).2
  refine ⟨(-4) ^ P * (k' * y), ?_⟩
  linear_combination (k' * y) * hK + (Yab a b (Cx.apz (wbA (2 * P + 1) r' g1 g2) (wbB (2 * P + 1) r' g1 g2) (2 * P)) * y) * hk' + hy

/-- **`RootPoly` for route C, unconditional given `p = a² + b²`** (via `rootPoly_of_an`) -/
theorem rootPoly_ab {P a b : ℕ} (hp : IsPrime (2 * P + 1)) (hP : 1 ≤ P) {m : ℕ} (hmP : m + 1 = 2 * P * P)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a * a + b * b = 2 * P + 1) :
    ∃ D : HeckeC3FOff.FOffData P, HeckeC3LocalPC.RootPoly P (HeckeC3FOff.fx D) (HeckeC3FOff.lcx D) m :=
  rootPoly_of_an hp hP hmP (axisAn hp ha hb hab)

end main

end TDLean.Millennium.HeckeC3AxisAn

/-! ## Axiom guards -/

/-- info: 'TDLean.Millennium.HeckeC3AxisAn.ZW_scale' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3AxisAn.ZW_scale

/-- info: 'TDLean.Millennium.HeckeC3AxisAn.ZE_twist' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3AxisAn.ZE_twist

/-- info: 'TDLean.Millennium.HeckeC3AxisAn.ZG_good' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3AxisAn.ZG_good

/-- info: 'TDLean.Millennium.HeckeC3AxisAn.ZU_ZE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3AxisAn.ZU_ZE

/-- info: 'TDLean.Millennium.HeckeC3AxisAn.hn_eds' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3AxisAn.hn_eds

/-- info: 'TDLean.Millennium.HeckeC3AxisAn.ps_phi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3AxisAn.ps_phi

/-- info: 'TDLean.Millennium.HeckeC3AxisAn.ZE_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3AxisAn.ZE_val

/-- info: 'TDLean.Millennium.HeckeC3AxisAn.Y_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3AxisAn.Y_zero

/-- info: 'TDLean.Millennium.HeckeC3AxisAn.Y_unit' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3AxisAn.Y_unit

/-- info: 'TDLean.Millennium.HeckeC3AxisAn.x_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3AxisAn.x_apart

/-- info: 'TDLean.Millennium.HeckeC3AxisAn.cm_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3AxisAn.cm_val

/-- info: 'TDLean.Millennium.HeckeC3AxisAn.lab_off' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3AxisAn.lab_off

/-- info: 'TDLean.Millennium.HeckeC3AxisAn.r_exists' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3AxisAn.r_exists

/-- info: 'TDLean.Millennium.HeckeC3AxisAn.sig_pair' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3AxisAn.sig_pair

/-- info: 'TDLean.Millennium.HeckeC3AxisAn.zw_meet' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3AxisAn.zw_meet

/-- info: 'TDLean.Millennium.HeckeC3AxisAn.ZU_apz' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3AxisAn.ZU_apz

/-- info: 'TDLean.Millennium.HeckeC3AxisAn.u_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3AxisAn.u_apart

/-- info: 'TDLean.Millennium.HeckeC3AxisAn.rhoA_apart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3AxisAn.rhoA_apart

/-- info: 'TDLean.Millennium.HeckeC3AxisAn.rhoA_root' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3AxisAn.rhoA_root

/-- info: 'TDLean.Millennium.HeckeC3AxisAn.axisAn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3AxisAn.axisAn

/-- info: 'TDLean.Millennium.HeckeC3AxisAn.rootPoly_ab' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3AxisAn.rootPoly_ab

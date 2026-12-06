import TDLean.Millennium.HeckeC3CxBFinal
import TDLean.Constructive.EllMulAlg

/-!
# Route C+ (R): route C's `X` under CM multiplication by every `β ∈ ℤ[i]` (M2, M4 of the `R_β` plan)

`docs/placeat2_scoping.md` §5.4 (R). Route C's lemniscatic function `X = XN/XD = (θ₃/θ₁)²(π·)` is the
x-coordinate of `y² = x³ − x` (`ℓ℘ = ϖ²X`, `CxEllWp`). This file proves that it is compatible with the
x-only ladder `EllMul.emMul` of `Constructive/EllMulAlg.lean`, in `CxQ`.

## Results

* §1 **T3** (`ell_T3q`): `θ₃(0)²θ₃(a+b)θ₃(a−b) = θ₃(a)²θ₃(b)² + θ₁(a)²θ₁(b)²` (ring algebra on `P3`, as
  `T1` in `CxEllProd`; no `ε`, no CM). With `T1` this gives the **x-only addition law of `X`**
  (`xadd_N`, `xadd_D`), with every denominator cleared:
    `θ₃(0)⁴·XN(z+w)XN(z−w) = (XN(z)XN(w) + XD(z)XD(w))²`,
    `θ₃(0)⁴·XD(z+w)XD(z−w) = (XD(z)XN(w) − XN(z)XD(w))²`,
  i.e. `X(z+w)X(z−w) = (X(z)X(w) + 1)²/(X(z) − X(w))²`.
* §2 The relation **`Mult F z`**: `(XN z, XD z) = λ·F` in `CxQ` for some `λ`. It is carried by
  `[i]` (`mult_I`, ID2), `[1+i]` (`mult_1i`, ID3), `[2]` (`mult_dbl`, DUP, uses `θ₃(0)⁻¹`) and differential
  addition (`mult_DA`, the addition law; uses inverses of `XN`, `XD` at the difference point).
* §3 **`mult_emMul`** (M2, generic): for `z : Cx` and `a, b : ℕ`, `(a, b) ≠ (0, 0)`, if `XN` and `XD` are
  invertible at every ladder point `(a' + b'i)z` (`a' ≤ a`, `b' ≤ b`, `(a', b') ≠ (0, 0)`), then
  `Mult (emMul i (XN z, XD z) a b) ((a + bi)z)`.
* §4 **Value form** (`xmul_val`): if `x`, `y` represent `X(z)`, `X((a+bi)z)` (with `XD` invertible there)
  then, with `(Φ, Ψ) = emMul i (x, 1) a b`, **`Ψ` is invertible and `y·Ψ = Φ`**: `X(βz) = Φ_β(X z)/Ψ_β(X z)`.
* §5 **Torsion points** (`xmul_tors`): for a prime `p = 2P + 1` and `z = (A + Bi)/p` with `p ∤ A² + B²`
  (a unit of `𝒪/p`, e.g. an off-axis label), every `a, b < p`, `(a, b) ≠ (0, 0)`: all ladder hypotheses
  hold unconditionally (`XN` invertible at every `p`-torsion point, `XD` off the lattice, and no ladder point
  is a lattice point because `p ∤ a'+b'i`). So `X((a+bi)z)·Ψ_β(X z) = Φ_β(X z)`, `Ψ_β(X z)` invertible.
  The target may be any `w` with `X(w) = X((a+bi)z)` projectively (`mult_xeq`: lattice translates, `±`).
  **Consistency / multiplicativity at values** (`mult_same`): two ladders landing at the same point give
  the same value, `Φ_β Ψ_γ = Φ_γ Ψ_β` at `X z`; so `R_β ∘ R_γ = R_{βγ}` and `R_β = R_{β'}` for `β ≡ β' (p)` at
  every torsion value (the only form the torsor transport uses).
* §6 **Root statement** (M4, `xroot_tors`): for every nonzero `p`-torsion point `z = (A + Bi)/p`, `x = X(z)`
  is a root of the explicit polynomial `Φ_{P+1}(x)Ψ_P(x) − Φ_P(x)Ψ_{P+1}(x)` (from `X((P+1)z) = X(Pz)`).

Nothing here uses `Classical.choice`.
-/

set_option linter.style.longLine false

namespace TDLean.Millennium.HeckeC3CxMul

open TDLean.Constructive
open TDLean.Millennium.HeckeC3Cx
open TDLean.EllMul
open TDLean.Factor.EuclidLoop (IsPrime)

/-! ## 1. T3 and the addition law of `X` -/

/-- `θ₃(0)` in `CxQ`. -/
def t0 : CxQ := CxQ.mk (Cx.ellTh3 (Cx.ofR (R.ofQ 0)))

theorem t0_inv : t0 * CxQ.mk Cx.dT' = 1 := mk_inv Cx.dT_inv

/-- **T3**: `θ₃(0)²·θ₃(a+b)θ₃(a−b) = θ₃(a)²θ₃(b)² + θ₁(a)²θ₁(b)²`. -/
theorem ell_T3q (a b : Cx) :
    t0 ^ 2 * (CxQ.mk (Cx.ellTh3 (a + b)) * CxQ.mk (Cx.ellTh3 (a + -b)))
      = CxQ.mk (Cx.ellTh3 a) ^ 2 * CxQ.mk (Cx.ellTh3 b) ^ 2
        + CxQ.mk (Cx.ellTh1 a) ^ 2 * CxQ.mk (Cx.ellTh1 b) ^ 2 := by
  have h1 := CxQ.mk_eq_mk (Cx.ell_P3 (a + b) (a + -b))
  have c1 := CxQ.mk_eq_mk (Cx.ellTq3_congr (Cx.ell_pm1 a b))
  have c2 := CxQ.mk_eq_mk (Cx.ellTq3_congr (Cx.ell_pm2 a b))
  have c3 := CxQ.mk_eq_mk (Cx.ellTq2_congr (Cx.ell_pm1 a b))
  have c4 := CxQ.mk_eq_mk (Cx.ellTq2_congr (Cx.ell_pm2 a b))
  have h2 := CxQ.mk_eq_mk (Cx.ell_sq3 a)
  have h3 := CxQ.mk_eq_mk (Cx.ell_sq3 b)
  have h4 := CxQ.mk_eq_mk (Cx.ell_sq1 a)
  have h5 := CxQ.mk_eq_mk (Cx.ell_sq1 b)
  have h6 := CxQ.mk_eq_mk (Cx.ell_sq3 (Cx.ofR (R.ofQ 0)))
  have z0 := CxQ.mk_eq_mk (Cx.ellTq3_congr (Cx.zero_add' (Cx.ofR (R.ofQ 0))))
  have z1 := CxQ.mk_eq_mk (Cx.ellTq2_congr (Cx.zero_add' (Cx.ofR (R.ofQ 0))))
  simp only [← CxQ.mk_mul, ← CxQ.mk_add, ← CxQ.mk_neg] at h1 h2 h3 h4 h5 h6
  rw [c1, c2, c3, c4] at h1
  rw [z0, z1] at h6
  unfold t0
  generalize CxQ.mk (Cx.ellTq3 (a + a)) = Aa at *
  generalize CxQ.mk (Cx.ellTq3 (b + b)) = Ab at *
  generalize CxQ.mk (Cx.ellTq2 (a + a)) = Ba at *
  generalize CxQ.mk (Cx.ellTq2 (b + b)) = Bb at *
  generalize CxQ.mk (Cx.ellTq3 (Cx.ofR (R.ofQ 0))) = α at *
  generalize CxQ.mk (Cx.ellTq2 (Cx.ofR (R.ofQ 0))) = β at *
  linear_combination (CxQ.mk (Cx.ellTh3 (a + b)) * CxQ.mk (Cx.ellTh3 (a + -b))) * h6
    + (α * α + β * β) * h1 - (CxQ.mk (Cx.ellTh3 b) * CxQ.mk (Cx.ellTh3 b)) * h2
    - (Aa * α + Ba * β) * h3 - (CxQ.mk (Cx.ellTh1 b) * CxQ.mk (Cx.ellTh1 b)) * h4
    - (Aa * β - Ba * α) * h5

/-- `XN z` in `CxQ`. -/
abbrev xn (z : Cx) : CxQ := CxQ.mk (Cx.ellXN z)

/-- `XD z` in `CxQ`. -/
abbrev xd (z : Cx) : CxQ := CxQ.mk (Cx.ellXD z)

theorem pi_add (z w : Cx) : Cx.Eqv (Cx.ofR R.pi * (z + w)) (Cx.ofR R.pi * z + Cx.ofR R.pi * w) := by
  apply eqv_of_eq
  simp only [← CxQ.mk_mul, ← CxQ.mk_add]
  ring

theorem pi_sub (z w : Cx) : Cx.Eqv (Cx.ofR R.pi * (z + -w)) (Cx.ofR R.pi * z + -(Cx.ofR R.pi * w)) := by
  apply eqv_of_eq
  simp only [← CxQ.mk_mul, ← CxQ.mk_add, ← CxQ.mk_neg]
  ring

/-- **Addition law, numerators**: `θ₃(0)⁴·XN(z+w)XN(z−w) = (XN(z)XN(w) + XD(z)XD(w))²`. -/
theorem xadd_N (z w : Cx) :
    t0 ^ 4 * (xn (z + w) * xn (z + -w)) = (xn z * xn w + xd z * xd w) ^ 2 := by
  have h := ell_T3q (Cx.ofR R.pi * z) (Cx.ofR R.pi * w)
  have e1 := CxQ.mk_eq_mk (Cx.ellTh3_congr (pi_add z w))
  have e2 := CxQ.mk_eq_mk (Cx.ellTh3_congr (pi_sub z w))
  unfold xn xd Cx.ellXN Cx.ellXD
  simp only [← CxQ.mk_mul]
  rw [e1, e2]
  linear_combination (t0 ^ 2 * (CxQ.mk (Cx.ellTh3 (Cx.ofR R.pi * z + Cx.ofR R.pi * w))
      * CxQ.mk (Cx.ellTh3 (Cx.ofR R.pi * z + -(Cx.ofR R.pi * w))))
    + (CxQ.mk (Cx.ellTh3 (Cx.ofR R.pi * z)) ^ 2 * CxQ.mk (Cx.ellTh3 (Cx.ofR R.pi * w)) ^ 2
        + CxQ.mk (Cx.ellTh1 (Cx.ofR R.pi * z)) ^ 2 * CxQ.mk (Cx.ellTh1 (Cx.ofR R.pi * w)) ^ 2)) * h

/-- **Addition law, denominators**: `θ₃(0)⁴·XD(z+w)XD(z−w) = (XD(z)XN(w) − XN(z)XD(w))²`. -/
theorem xadd_D (z w : Cx) :
    t0 ^ 4 * (xd (z + w) * xd (z + -w)) = (xd z * xn w - xn z * xd w) ^ 2 := by
  have h := CxQ.mk_eq_mk (Cx.ell_T1 (Cx.ofR R.pi * z) (Cx.ofR R.pi * w))
  have e1 := CxQ.mk_eq_mk (Cx.ellTh1_congr (pi_add z w))
  have e2 := CxQ.mk_eq_mk (Cx.ellTh1_congr (pi_sub z w))
  unfold xn xd Cx.ellXN Cx.ellXD
  simp only [← CxQ.mk_mul, ← CxQ.mk_add, ← CxQ.mk_neg] at h ⊢
  rw [e1, e2]
  unfold t0
  linear_combination (CxQ.mk (Cx.ellTh3 (Cx.ofR (R.ofQ 0))) * CxQ.mk (Cx.ellTh3 (Cx.ofR (R.ofQ 0)))
      * (CxQ.mk (Cx.ellTh1 (Cx.ofR R.pi * z + Cx.ofR R.pi * w))
        * CxQ.mk (Cx.ellTh1 (Cx.ofR R.pi * z + -(Cx.ofR R.pi * w))))
    + (CxQ.mk (Cx.ellTh1 (Cx.ofR R.pi * z)) * CxQ.mk (Cx.ellTh1 (Cx.ofR R.pi * z))
        * (CxQ.mk (Cx.ellTh3 (Cx.ofR R.pi * w)) * CxQ.mk (Cx.ellTh3 (Cx.ofR R.pi * w)))
      + -(CxQ.mk (Cx.ellTh3 (Cx.ofR R.pi * z)) * CxQ.mk (Cx.ellTh3 (Cx.ofR R.pi * z))
        * (CxQ.mk (Cx.ellTh1 (Cx.ofR R.pi * w)) * CxQ.mk (Cx.ellTh1 (Cx.ofR R.pi * w)))))) * h

/-! ## 2. The relation `Mult` and its four steps -/

/-- `(XN z, XD z)` in `CxQ`. -/
def pq (z : Cx) : CxQ × CxQ := (xn z, xd z)

/-- **`Mult F z`**: `(XN z, XD z) = λ·F` for some `λ ∈ CxQ`. -/
def Mult (F : CxQ × CxQ) (z : Cx) : Prop := ∃ l : CxQ, pq z = emSc l F

/-- Invertibility in `CxQ`, as a proposition. -/
def QUnit (x : CxQ) : Prop := ∃ u : CxQ, x * u = 1

theorem mult_self (z : Cx) : Mult (pq z) z := ⟨1, (emSc_one _).symm⟩

theorem mult_congr {F : CxQ × CxQ} {z z' : Cx} (h : Cx.Eqv z z') (hm : Mult F z) : Mult F z' := by
  obtain ⟨l, hl⟩ := hm
  refine ⟨l, ?_⟩
  rw [← hl]
  unfold pq xn xd
  rw [CxQ.mk_eq_mk (Cx.ellXN_congr h), CxQ.mk_eq_mk (Cx.ellXD_congr h)]

theorem mult_fst {F : CxQ × CxQ} {z : Cx} {l : CxQ} (h : pq z = emSc l F) : xn z = l * F.1 :=
  congrArg Prod.fst h

theorem mult_snd {F : CxQ × CxQ} {z : Cx} {l : CxQ} (h : pq z = emSc l F) : xd z = l * F.2 :=
  congrArg Prod.snd h

theorem pair_ext {a b c d : CxQ} (h1 : a = c) (h2 : b = d) : ((a, b) : CxQ × CxQ) = (c, d) := by
  rw [h1, h2]

/-- **`[i]`** (ID2). -/
theorem mult_I {F : CxQ × CxQ} {z : Cx} (hm : Mult F z) : Mult (emI F) (Cx.cI * z) := by
  obtain ⟨l, hl⟩ := hm
  obtain ⟨G, hN, hD⟩ := Cx.ellX_ID2_uncond z
  have h1 := mult_fst hl
  have h2 := mult_snd hl
  have qN := CxQ.mk_eq_mk hN
  have qD := CxQ.mk_eq_mk hD
  simp only [← CxQ.mk_mul, ← CxQ.mk_neg] at qN qD
  unfold emI
  refine ⟨-(CxQ.mk G * l), pair_ext ?_ ?_⟩
  · linear_combination qN + CxQ.mk G * h1
  · linear_combination qD - CxQ.mk G * h2

/-- **`[1+i]`** (ID3). -/
theorem mult_1i {F : CxQ × CxQ} {z : Cx} (hm : Mult F z) :
    Mult (em1i CxQ.i F) ((Cx.ofR (R.ofQ 1) + Cx.cI) * z) := by
  obtain ⟨l, hl⟩ := hm
  obtain ⟨G, hN, hD⟩ := Cx.ellX_ID3_uncond z
  have h1 := mult_fst hl
  have h2 := mult_snd hl
  have qN := CxQ.mk_eq_mk hN
  have qD := CxQ.mk_eq_mk hD
  simp only [← CxQ.mk_mul, ← CxQ.mk_neg, ← CxQ.mk_add, mk_two, mk_cI] at qN qD
  unfold em1i
  refine ⟨CxQ.mk G * l ^ 2, pair_ext ?_ ?_⟩
  · linear_combination qN + CxQ.mk G * (xn z + l * F.1) * h1 - CxQ.mk G * (xd z + l * F.2) * h2
  · linear_combination qD + CxQ.mk G * 2 * CxQ.i * (xn z * h2 + l * F.2 * h1)

theorem cancel_pow {t u X Y : CxQ} (htu : t * u = 1) (n : ℕ) (h : t ^ n * X = Y) : X = u ^ n * Y := by
  rw [← h, ← mul_assoc, ← mul_pow, mul_comm u t, htu, one_pow, one_mul]

theorem mk_four : CxQ.mk (Cx.ofZ 4) = 4 := by
  change ((4 : ℤ) : CxQ) = 4
  norm_num

/-- **`[2]`** (DUP; uses `θ₃(0)⁻¹`). -/
theorem mult_dbl {F : CxQ × CxQ} {z : Cx} (hm : Mult F z) : Mult (emDbl F) (z + z) := by
  obtain ⟨l, hl⟩ := hm
  have h1 := mult_fst hl
  have h2 := mult_snd hl
  have qN := CxQ.mk_eq_mk (Cx.ellX_dupN z)
  have qD := CxQ.mk_eq_mk (Cx.ellX_dupD z)
  simp only [Cx.ellG, Cx.ellF, Cx.elK, ← CxQ.mk_mul, ← CxQ.mk_neg, ← CxQ.mk_add, mk_four] at qN qD
  have qN' : t0 ^ 6 * xn (z + z) = (xn z ^ 2 + xd z ^ 2) ^ 2 := by unfold t0; linear_combination qN
  have qD' : t0 ^ 6 * xd (z + z) = 4 * (xn z * xd z) * (xn z ^ 2 - xd z ^ 2) := by
    unfold t0; linear_combination qD
  have cN := cancel_pow t0_inv 6 qN'
  have cD := cancel_pow t0_inv 6 qD'
  refine ⟨CxQ.mk Cx.dT' ^ 6 * l ^ 4, pair_ext ?_ ?_⟩
  · change xn (z + z) = _
    rw [cN, h1, h2]; unfold emDbl; ring
  · change xd (z + z) = _
    rw [cD, h1, h2]; unfold emDbl; ring

/-- The ring identity behind `mult_DA`. -/
theorem da_alg {t u X Y N3 D3 l3 F31 F32 uN uD L S0 S1 : CxQ} (htu : t * u = 1)
    (hN : N3 = l3 * F31) (hD : D3 = l3 * F32) (huN : N3 * uN = 1) (huD : D3 * uD = 1)
    (hX : t ^ 4 * (X * N3) = L * S0) (hY : t ^ 4 * (Y * D3) = L * S1) :
    X = (u ^ 4 * uN * uD * L * l3) * (S0 * F32) ∧ Y = (u ^ 4 * uN * uD * L * l3) * (S1 * F31) := by
  subst hN hD
  constructor
  · linear_combination (u ^ 4 * uN * l3 * F32 * uD) * hX
      - X * (1 + t * u + (t * u) ^ 2 + (t * u) ^ 3) * htu - X * (t * u) ^ 4 * huN
      - X * (t * u) ^ 4 * (l3 * F31 * uN) * huD
  · linear_combination (u ^ 4 * uD * l3 * F31 * uN) * hY
      - Y * (1 + t * u + (t * u) ^ 2 + (t * u) ^ 3) * htu - Y * (t * u) ^ 4 * huD
      - Y * (t * u) ^ 4 * (l3 * F32 * uD) * huN

/-- **Differential addition** (the addition law; uses inverses of `XN`, `XD` at `M = z₁ − z₂`). -/
theorem mult_DA {F1 F2 F3 : CxQ × CxQ} {z1 z2 zm : Cx} (hP : Mult F1 z1) (hQ : Mult F2 z2)
    (hM : Mult F3 zm) (hzm : Cx.Eqv (z1 + -z2) zm) (hUN : QUnit (xn zm)) (hUD : QUnit (xd zm)) :
    Mult (emDA F1 F2 F3) (z1 + z2) := by
  obtain ⟨l1, hl1⟩ := hP
  obtain ⟨l2, hl2⟩ := hQ
  obtain ⟨l3, hl3⟩ := hM
  obtain ⟨uN, huN⟩ := hUN
  obtain ⟨uD, huD⟩ := hUD
  have aN := xadd_N z1 z2
  have aD := xadd_D z1 z2
  have eN : xn (z1 + -z2) = xn zm := CxQ.mk_eq_mk (Cx.ellXN_congr hzm)
  have eD : xd (z1 + -z2) = xd zm := CxQ.mk_eq_mk (Cx.ellXD_congr hzm)
  rw [eN, mult_fst hl1, mult_fst hl2, mult_snd hl1, mult_snd hl2] at aN
  rw [eD, mult_fst hl1, mult_fst hl2, mult_snd hl1, mult_snd hl2] at aD
  have k := da_alg (X := xn (z1 + z2)) (Y := xd (z1 + z2)) (L := l1 ^ 2 * l2 ^ 2)
    (S0 := (F1.1 * F2.1 + F1.2 * F2.2) ^ 2) (S1 := (F1.2 * F2.1 - F1.1 * F2.2) ^ 2)
    t0_inv (mult_fst hl3) (mult_snd hl3) huN huD
    (by rw [aN]; ring) (by rw [aD]; ring)
  exact ⟨_, pair_ext k.1 k.2⟩

/-! ## 3. The ladder: `Mult (emMul i (XN z, XD z) a b) ((a + bi)z)` -/

/-- `(a + bi)·z`. -/
def bz (a b : ℕ) (z : Cx) : Cx := (Cx.ofZ (a : ℤ) + Cx.cI * Cx.ofZ (b : ℤ)) * z

theorem mk_bz (a b : ℕ) (z : Cx) : CxQ.mk (bz a b z) = ((a : CxQ) + CxQ.i * (b : CxQ)) * CxQ.mk z := by
  change ((((a : ℤ)) : CxQ) + CxQ.i * (((b : ℤ)) : CxQ)) * CxQ.mk z = _
  push_cast
  ring

/-- Ladder congruences are `CxQ` ring identities. -/
theorem bz_eqv {z w : Cx} (h : CxQ.mk z = CxQ.mk w) : Cx.Eqv z w := eqv_of_eq h

/-- Both `XN` and `XD` invertible at `w`. -/
def UU (w : Cx) : Prop := QUnit (xn w) ∧ QUnit (xd w)

theorem mult_N (z : Cx) :
    ∀ n, 1 ≤ n → (∀ m, 1 ≤ m → m < n → UU (bz m 0 z)) → Mult (emN (pq z) n) (bz n 0 z)
  | 0, h, _ => absurd h (by omega)
  | 1, _, _ => mult_congr (bz_eqv (by rw [mk_bz]; push_cast; ring)) (mult_self z)
  | 2, _, _ => mult_congr (bz_eqv (by rw [mk_bz, ← CxQ.mk_add]; push_cast; ring)) (mult_dbl (mult_self z))
  | n + 3, _, hU => by
    have hU1 := hU (n + 1) (by omega) (by omega)
    exact mult_congr (bz_eqv (by rw [mk_bz, ← CxQ.mk_add, mk_bz]; push_cast; ring))
      (mult_DA (mult_N z (n + 2) (by omega) (fun m h1 _ => hU m h1 (by omega))) (mult_self z)
        (mult_N z (n + 1) (by omega) (fun m h1 _ => hU m h1 (by omega)))
        (bz_eqv (by rw [← CxQ.mk_add, mk_bz, ← CxQ.mk_neg, mk_bz]; push_cast; ring)) hU1.1 hU1.2)

theorem mult_Ib (z : Cx) : Mult (emI (pq z)) (bz 0 1 z) :=
  mult_congr (bz_eqv (by rw [mk_bz, ← CxQ.mk_mul, mk_cI]; push_cast; ring)) (mult_I (mult_self z))

theorem mult_H (z : Cx) :
    ∀ k, (∀ m, m < k → UU (bz 1 m z)) → Mult (emH CxQ.i (pq z) k) (bz 1 k z)
  | 0, _ => mult_congr (bz_eqv (by rw [mk_bz]; push_cast; ring)) (mult_self z)
  | 1, _ => mult_congr (bz_eqv (by rw [mk_bz, ← CxQ.mk_mul, ← CxQ.mk_add, mk_cI, mk_one']; push_cast; ring))
      (mult_1i (mult_self z))
  | k + 2, hU => by
    have hU1 := hU k (by omega)
    exact mult_congr (bz_eqv (by rw [← CxQ.mk_add, mk_bz, mk_bz, mk_bz]; push_cast; ring))
      (mult_DA (mult_H z (k + 1) (fun m h => hU m (by omega))) (mult_Ib z)
        (mult_H z k (fun m h => hU m (by omega)))
        (bz_eqv (by rw [← CxQ.mk_add, ← CxQ.mk_neg, mk_bz, mk_bz, mk_bz]; push_cast; ring)) hU1.1 hU1.2)

theorem mult_C (z : Cx) (b : ℕ) (hb : 1 ≤ b) (hUN : ∀ m, 1 ≤ m → m < b → UU (bz m 0 z))
    (hUH : ∀ m, m < b → UU (bz 1 m z)) :
    ∀ a, (∀ m, m < a → UU (bz m b z)) → Mult (emC CxQ.i (pq z) b a) (bz a b z)
  | 0, _ => mult_congr (bz_eqv (by rw [← CxQ.mk_mul, mk_bz, mk_bz, mk_cI]; push_cast; ring))
      (mult_I (mult_N z b hb hUN))
  | 1, _ => mult_H z b hUH
  | a + 2, hU => by
    have hU1 := hU a (by omega)
    exact mult_congr (bz_eqv (by rw [← CxQ.mk_add, mk_bz, mk_bz]; push_cast; ring))
      (mult_DA (mult_C z b hb hUN hUH (a + 1) (fun m h => hU m (by omega))) (mult_self z)
        (mult_C z b hb hUN hUH a (fun m h => hU m (by omega)))
        (bz_eqv (by rw [← CxQ.mk_add, ← CxQ.mk_neg, mk_bz, mk_bz]; push_cast; ring)) hU1.1 hU1.2)

/-- **M2 (generic)**: route C's `X` follows the ladder, given inverses of `XN`, `XD` at the ladder points
(all `(a' + b'i)z` with `a', b' < N`, `(a', b') ≠ (0, 0)`). -/
theorem mult_emMul (z : Cx) (N a b : ℕ) (ha : a < N) (hb : b < N) (hab : a ≠ 0 ∨ b ≠ 0)
    (hU : ∀ a' b', a' < N → b' < N → (a' ≠ 0 ∨ b' ≠ 0) → UU (bz a' b' z)) :
    Mult (emMul CxQ.i (pq z) a b) (bz a b z) := by
  cases b with
  | zero =>
    have ha1 : 1 ≤ a := by
      rcases hab with h | h
      · exact Nat.pos_of_ne_zero h
      · exact absurd rfl h
    exact mult_N z a ha1 (fun m h1 h2 => hU m 0 (by omega) (by omega) (Or.inl (by omega)))
  | succ b =>
    exact mult_C z (b + 1) (by omega)
      (fun m h1 h2 => hU m 0 (by omega) (by omega) (Or.inl (by omega)))
      (fun m h => hU 1 m (by omega) (by omega) (Or.inl (by omega)))
      a (fun m h => hU m (b + 1) (by omega) hb (Or.inr (by omega)))

/-! ## 4. Value form -/

/-- **M2, value form**: if `XN z = x·XD z`, `XN w = y·XD w` with `XD w` invertible, and
`Mult (emMul i (XN z, XD z) a b) w`, then `Ψ = (emMul i (x, 1) a b).2` is invertible and `y·Ψ = Φ`. -/
theorem xmul_val_of_mult {z w : Cx} {a b : ℕ} (hab : a ≠ 0 ∨ b ≠ 0) {x y : CxQ}
    (hx : xn z = x * xd z) (hy : xn w = y * xd w) (hdw : QUnit (xd w))
    (hm : Mult (emMul CxQ.i (pq z) a b) w) :
    QUnit (emMul CxQ.i (x, 1) a b).2 ∧ y * (emMul CxQ.i (x, 1) a b).2 = (emMul CxQ.i (x, 1) a b).1 := by
  obtain ⟨l, hl⟩ := hm
  have e : pq z = (x * xd z, xd z) := by unfold pq; rw [hx]
  rw [e, emMul_dehom CxQ.i x (xd z) a b hab] at hl
  have h1 : xn w = l * (xd z ^ dMul a b * (emMul CxQ.i (x, 1) a b).1) := congrArg Prod.fst hl
  have h2 : xd w = l * (xd z ^ dMul a b * (emMul CxQ.i (x, 1) a b).2) := congrArg Prod.snd hl
  obtain ⟨v, hv⟩ := hdw
  generalize (emMul CxQ.i (x, 1) a b).1 = Φ at h1 ⊢
  generalize (emMul CxQ.i (x, 1) a b).2 = Ψ at h2 ⊢
  generalize xd z ^ dMul a b = c at h1 h2
  have hu : Ψ * (l * c * v) = 1 := by linear_combination hv - v * h2
  refine ⟨⟨l * c * v, hu⟩, ?_⟩
  linear_combination (-(y * Ψ - Φ)) * hu + Ψ * v * (-y * h2 + h1 - hy)

/-- **Projective equality transports `Mult`** (lattice shifts, evenness). -/
theorem mult_xeq {F : CxQ × CxQ} {z w : Cx} (h : Cx.ellXEq w z) (hm : Mult F z) : Mult F w := by
  obtain ⟨μ, _, _, hN, hD⟩ := h
  obtain ⟨l, hl⟩ := hm
  have qN := CxQ.mk_eq_mk hN
  have qD := CxQ.mk_eq_mk hD
  simp only [← CxQ.mk_mul] at qN qD
  refine ⟨CxQ.mk μ * l, pair_ext ?_ ?_⟩
  · linear_combination qN + CxQ.mk μ * mult_fst hl
  · linear_combination qD + CxQ.mk μ * mult_snd hl

theorem qunit_xeq {z w : Cx} (h : Cx.ellXEq w z) (hd : QUnit (xd z)) : QUnit (xd w) := by
  obtain ⟨μ, ν, hμ, _, hD⟩ := h
  obtain ⟨u, hu⟩ := hd
  have qD := CxQ.mk_eq_mk hD
  have qμ := mk_inv hμ
  simp only [← CxQ.mk_mul] at qD
  refine ⟨CxQ.mk ν * u, ?_⟩
  change CxQ.mk (Cx.ellXD w) * _ = 1
  rw [qD]
  linear_combination (CxQ.mk μ * CxQ.mk ν) * hu + qμ

/-- **Two ladders landing at the same point give the same value**: if both `emMul i (XN z, XD z) a b`
and `… a' b'` are multiples of `(XN w, XD w)` with `XD w` invertible, then `Φ·Ψ' = Φ'·Ψ` at `x = X(z)`. -/
theorem mult_same {z w : Cx} {a b a' b' : ℕ} (hab : a ≠ 0 ∨ b ≠ 0) (hab' : a' ≠ 0 ∨ b' ≠ 0) {x : CxQ}
    (hx : xn z = x * xd z) (hdw : QUnit (xd w))
    (hm : Mult (emMul CxQ.i (pq z) a b) w) (hm' : Mult (emMul CxQ.i (pq z) a' b') w) :
    (emMul CxQ.i (x, 1) a b).1 * (emMul CxQ.i (x, 1) a' b').2
      = (emMul CxQ.i (x, 1) a' b').1 * (emMul CxQ.i (x, 1) a b).2 := by
  obtain ⟨l, hl⟩ := hm
  obtain ⟨l', hl'⟩ := hm'
  have e : pq z = (x * xd z, xd z) := by unfold pq; rw [hx]
  rw [e, emMul_dehom CxQ.i x (xd z) a b hab] at hl
  rw [e, emMul_dehom CxQ.i x (xd z) a' b' hab'] at hl'
  have h1 : xn w = l * (xd z ^ dMul a b * (emMul CxQ.i (x, 1) a b).1) := congrArg Prod.fst hl
  have h2 : xd w = l * (xd z ^ dMul a b * (emMul CxQ.i (x, 1) a b).2) := congrArg Prod.snd hl
  have h1' : xn w = l' * (xd z ^ dMul a' b' * (emMul CxQ.i (x, 1) a' b').1) := congrArg Prod.fst hl'
  have h2' : xd w = l' * (xd z ^ dMul a' b' * (emMul CxQ.i (x, 1) a' b').2) := congrArg Prod.snd hl'
  obtain ⟨v, hv⟩ := hdw
  generalize (emMul CxQ.i (x, 1) a b).1 = Φ at h1 ⊢
  generalize (emMul CxQ.i (x, 1) a b).2 = Ψ at h2 ⊢
  generalize (emMul CxQ.i (x, 1) a' b').1 = Φ' at h1' ⊢
  generalize (emMul CxQ.i (x, 1) a' b').2 = Ψ' at h2' ⊢
  generalize xd z ^ dMul a b = c at h1 h2
  generalize xd z ^ dMul a' b' = c' at h1' h2'
  -- `(lc)(Ψv) = 1`, `(l'c')(Ψ'v) = 1`, and `(lc)(l'c')(ΦΨ' − Φ'Ψ) = xn w·xd w − xn w·xd w = 0`.
  have hu : (l * c) * (Ψ * v) = 1 := by linear_combination hv - v * h2
  have hu' : (l' * c') * (Ψ' * v) = 1 := by linear_combination hv - v * h2'
  have hz : (l * c) * (l' * c') * (Φ * Ψ' - Φ' * Ψ) = 0 := by
    linear_combination (-(l' * c' * Ψ')) * h1 - xn w * h2' + (l * c * Ψ) * h1' + xn w * h2
  linear_combination (-(Φ * Ψ' - Φ' * Ψ)) * hu - ((Ψ * v) * (Φ * Ψ' - Φ' * Ψ) * (l * c)) * hu'
    + ((Ψ * v) * (Ψ' * v)) * hz

/-! ## 5. Torsion points -/

/-- Euclid's lemma over `ℤ` (from the axiom-free `Factor.Pure.euclid_lemma`). -/
theorem zdvd_mulP {p : ℕ} (hp : IsPrime p) (a b : ℤ) (h : (p : ℤ) ∣ a * b) :
    (p : ℤ) ∣ a ∨ (p : ℤ) ∣ b := by
  have h' : p ∣ a.natAbs * b.natAbs := by
    rw [← Int.natAbs_mul]; exact Int.natAbs_dvd_natAbs.mpr h
  rcases TDLean.Factor.Pure.euclid_lemma hp _ _ h' with h1 | h1
  · exact Or.inl (Int.natAbs_dvd_natAbs.mp h1)
  · exact Or.inr (Int.natAbs_dvd_natAbs.mp h1)

theorem ep_cast (P : ℕ) : (((2 * P : ℕ) : ℤ) + 1) = ((2 * P + 1 : ℕ) : ℤ) := by push_cast; ring

/-- **No ladder point is a lattice point** when `z = (A + Bi)/p` is a unit mod `p` (`p ∤ A² + B²`):
for `0 ≤ a, b < p` not both `0`, `p ∤ (aA − bB, aB + bA)`. -/
theorem ladder_ndvd {P : ℕ} (hp : IsPrime (2 * P + 1)) {A B : ℤ}
    (hAB : ¬ (((2 * P : ℕ) : ℤ) + 1) ∣ A ^ 2 + B ^ 2) {a b : ℕ} (ha : a < 2 * P + 1) (hb : b < 2 * P + 1)
    (hab : a ≠ 0 ∨ b ≠ 0) :
    ¬ ((((2 * P : ℕ) : ℤ) + 1) ∣ (a : ℤ) * A - (b : ℤ) * B ∧
      (((2 * P : ℕ) : ℤ) + 1) ∣ (a : ℤ) * B + (b : ℤ) * A) := by
  intro ⟨h1, h2⟩
  rw [ep_cast] at h1 h2 hAB
  have d1 : ((2 * P + 1 : ℕ) : ℤ) ∣ (a : ℤ) * (A ^ 2 + B ^ 2) :=
    Cx.dvd_of_eq_lin _ (Int.dvd_add (Dvd.dvd.mul_left h1 A) (Dvd.dvd.mul_left h2 B)) (by ring)
  have d2 : ((2 * P + 1 : ℕ) : ℤ) ∣ (b : ℤ) * (A ^ 2 + B ^ 2) :=
    Cx.dvd_of_eq_lin _ (Int.dvd_sub (Dvd.dvd.mul_left h2 A) (Dvd.dvd.mul_left h1 B)) (by ring)
  have ha0 : a = 0 := by
    rcases zdvd_mulP hp _ _ d1 with h | h
    · exact Nat.eq_zero_of_dvd_of_lt (Int.ofNat_dvd.mp h) ha
    · exact absurd h hAB
  have hb0 : b = 0 := by
    rcases zdvd_mulP hp _ _ d2 with h | h
    · exact Nat.eq_zero_of_dvd_of_lt (Int.ofNat_dvd.mp h) hb
    · exact absurd h hAB
  rcases hab with h | h
  · exact h ha0
  · exact h hb0

/-- **Integer multiples of a nonzero `p`-torsion point stay off the lattice** (`1 ≤ m < p`). -/
theorem int_ndvd {P : ℕ} (hp : IsPrime (2 * P + 1)) {A B : ℤ}
    (hAB : ¬ ((((2 * P : ℕ) : ℤ) + 1) ∣ A ∧ (((2 * P : ℕ) : ℤ) + 1) ∣ B)) {m : ℕ} (h1 : 1 ≤ m)
    (hm : m < 2 * P + 1) :
    ¬ ((((2 * P : ℕ) : ℤ) + 1) ∣ (m : ℤ) * A - (0 : ℕ) * B ∧
      (((2 * P : ℕ) : ℤ) + 1) ∣ (m : ℤ) * B + ((0 : ℕ) : ℤ) * A) := by
  intro ⟨d1, d2⟩
  rw [ep_cast] at d1 d2 hAB
  have e1 : (m : ℤ) * A - ((0 : ℕ) : ℤ) * B = (m : ℤ) * A := by push_cast; ring
  have e2 : (m : ℤ) * B + ((0 : ℕ) : ℤ) * A = (m : ℤ) * B := by push_cast; ring
  rw [e1] at d1
  rw [e2] at d2
  have hm0 : ¬ ((2 * P + 1 : ℕ) : ℤ) ∣ (m : ℤ) := by
    intro h
    have := Nat.eq_zero_of_dvd_of_lt (Int.ofNat_dvd.mp h) hm
    omega
  rcases zdvd_mulP hp _ _ d1 with h | hA
  · exact hm0 h
  · rcases zdvd_mulP hp _ _ d2 with h | hB
    · exact hm0 h
    · exact hAB ⟨hA, hB⟩

/-- `(a + bi)·(A + Bi)/p = (aA − bB + (aB + bA)i)/p`. -/
theorem bz_apz (a b : ℕ) (A B : ℤ) (P : ℕ) :
    Cx.Eqv (bz a b (Cx.apz A B (2 * P)))
      (Cx.apz ((a : ℤ) * A - (b : ℤ) * B) ((a : ℤ) * B + (b : ℤ) * A) (2 * P)) := by
  apply eqv_of_eq
  rw [mk_bz]
  change _ * (CxQ.mk (CxQ.cq (Cx.apq A (2 * P))) + CxQ.i * CxQ.mk (CxQ.cq (Cx.apq B (2 * P))))
    = CxQ.mk (CxQ.cq (Cx.apq ((a : ℤ) * A - (b : ℤ) * B) (2 * P)))
      + CxQ.i * CxQ.mk (CxQ.cq (Cx.apq ((a : ℤ) * B + (b : ℤ) * A) (2 * P)))
  rw [mk_apq, mk_apq, mk_apq, mk_apq]
  have hi := CxQ.i_sq
  generalize CxQ.mk (CxQ.cq (CxQ.qinv (((2 * P : ℕ) : ℤ) + 1))) = ip
  push_cast
  linear_combination ((b : CxQ) * (B : CxQ) * ip) * hi

/-- `XN`, `XD` are invertible at a `p`-torsion point off the lattice. -/
theorem uu_apz {P : ℕ} {A B : ℤ} (hnd : ¬ ((((2 * P : ℕ) : ℤ) + 1) ∣ A ∧ (((2 * P : ℕ) : ℤ) + 1) ∣ B))
    {w : Cx} (hw : Cx.Eqv w (Cx.apz A B (2 * P))) : UU w := by
  have eN : xn w = xn (Cx.apz A B (2 * P)) := CxQ.mk_eq_mk (Cx.ellXN_congr hw)
  have eD : xd w = xd (Cx.apz A B (2 * P)) := CxQ.mk_eq_mk (Cx.ellXD_congr hw)
  refine ⟨⟨CxQ.mk (Cx.ap_XN_inv A B P).v, ?_⟩, ⟨CxQ.mk (Cx.ap_XD_inv A B (2 * P) (Cx.ap_pos_of hnd)).v, ?_⟩⟩
  · rw [eN]; exact mk_inv (Cx.ap_XN_inv A B P).spec
  · rw [eD]; exact mk_inv (Cx.ap_XD_inv A B (2 * P) (Cx.ap_pos_of hnd)).spec

/-- **All ladder hypotheses at a unit `p`-torsion point.** -/
theorem uu_ladder {P : ℕ} (hp : IsPrime (2 * P + 1)) {A B : ℤ}
    (hAB : ¬ (((2 * P : ℕ) : ℤ) + 1) ∣ A ^ 2 + B ^ 2) :
    ∀ a' b', a' < 2 * P + 1 → b' < 2 * P + 1 → (a' ≠ 0 ∨ b' ≠ 0) → UU (bz a' b' (Cx.apz A B (2 * P))) :=
  fun a' b' ha hb hab => uu_apz (ladder_ndvd hp hAB ha hb hab) (bz_apz a' b' A B P)

/-- **M2 at torsion points (value form).** `p = 2P + 1` prime, `z = (A + Bi)/p` with `p ∤ A² + B²`,
`a, b < p` not both `0`, `w` any point with `X(w) = X((a + bi)z)` projectively (e.g. a lattice translate
of `±(a + bi)z`). If `x = X(z)`, `y = X(w)` (value form), then with `(Φ, Ψ) = emMul i (x, 1) a b`:
**`Ψ` is invertible and `y·Ψ = Φ`**, i.e. `X((a + bi)z) = Φ_{a+bi}(X z)/Ψ_{a+bi}(X z)`. Unconditional. -/
theorem xmul_tors {P : ℕ} (hp : IsPrime (2 * P + 1)) {A B : ℤ}
    (hAB : ¬ (((2 * P : ℕ) : ℤ) + 1) ∣ A ^ 2 + B ^ 2) {a b : ℕ} (ha : a < 2 * P + 1) (hb : b < 2 * P + 1)
    (hab : a ≠ 0 ∨ b ≠ 0) {w : Cx} (hw : Cx.ellXEq w (bz a b (Cx.apz A B (2 * P)))) {x y : CxQ}
    (hx : xn (Cx.apz A B (2 * P)) = x * xd (Cx.apz A B (2 * P))) (hy : xn w = y * xd w) :
    QUnit (emMul CxQ.i (x, 1) a b).2 ∧ y * (emMul CxQ.i (x, 1) a b).2 = (emMul CxQ.i (x, 1) a b).1 := by
  have hU := uu_ladder hp hAB
  have hm := mult_xeq hw (mult_emMul (Cx.apz A B (2 * P)) (2 * P + 1) a b ha hb hab hU)
  exact xmul_val_of_mult hab hx hy (qunit_xeq hw (hU a b ha hb hab).2) hm

/-! ## 6. M4: every nonzero `p`-torsion value is a root of `Φ_{P+1}Ψ_P − Φ_PΨ_{P+1}` -/

/-- `(P+1)z = −(Pz) + (A + Bi)` for `z = (A + Bi)/(2P+1)`. -/
theorem bz_half (P : ℕ) (A B : ℤ) :
    Cx.Eqv (bz (P + 1) 0 (Cx.apz A B (2 * P)))
      (-(bz P 0 (Cx.apz A B (2 * P))) + (Cx.ofZ A + Cx.cI * Cx.ofZ B)) := by
  apply eqv_of_eq
  rw [← CxQ.mk_add, ← CxQ.mk_neg, mk_bz, mk_bz]
  change _ * (CxQ.mk (CxQ.cq (Cx.apq A (2 * P))) + CxQ.i * CxQ.mk (CxQ.cq (Cx.apq B (2 * P))))
    = -(_ * (CxQ.mk (CxQ.cq (Cx.apq A (2 * P))) + CxQ.i * CxQ.mk (CxQ.cq (Cx.apq B (2 * P)))))
      + ((A : CxQ) + CxQ.i * (B : CxQ))
  rw [mk_apq, mk_apq]
  have hq := mk_qinv (d := ((2 * P : ℕ) : ℤ) + 1) (by omega)
  generalize CxQ.mk (CxQ.cq (CxQ.qinv (((2 * P : ℕ) : ℤ) + 1))) = ip at hq ⊢
  push_cast at hq ⊢
  linear_combination ((A : CxQ) + CxQ.i * (B : CxQ)) * hq

/-- **M4 (root form).** For `p = 2P + 1` prime and every nonzero `p`-torsion point `z = (A + Bi)/p`
(`¬(p ∣ A ∧ p ∣ B)`), `x = X(z)` is a root of the explicit polynomial
`Φ_{P+1}(x)·Ψ_P(x) − Φ_P(x)·Ψ_{P+1}(x)` (`(Φ_n, Ψ_n) = emN (x, 1) n`, the `[n]` ladder over `ℤ`). -/
theorem xroot_tors {P : ℕ} (hp : IsPrime (2 * P + 1)) (hP : 1 ≤ P) {A B : ℤ}
    (hAB : ¬ ((((2 * P : ℕ) : ℤ) + 1) ∣ A ∧ (((2 * P : ℕ) : ℤ) + 1) ∣ B)) {x : CxQ}
    (hx : xn (Cx.apz A B (2 * P)) = x * xd (Cx.apz A B (2 * P))) :
    (emN (x, 1) (P + 1)).1 * (emN (x, 1) P).2 - (emN (x, 1) P).1 * (emN (x, 1) (P + 1)).2 = 0 := by
  have hU : ∀ m, 1 ≤ m → m < 2 * P + 1 → UU (bz m 0 (Cx.apz A B (2 * P))) :=
    fun m h1 h2 => uu_apz (int_ndvd hp hAB h1 h2) (bz_apz m 0 A B P)
  have m1 := mult_N (Cx.apz A B (2 * P)) (P + 1) (by omega) (fun m h1 h2 => hU m h1 (by omega))
  have m0 := mult_N (Cx.apz A B (2 * P)) P hP (fun m h1 h2 => hU m h1 (by omega))
  have hxe : Cx.ellXEq (bz P 0 (Cx.apz A B (2 * P))) (bz (P + 1) 0 (Cx.apz A B (2 * P))) :=
    Cx.ellXEq_symm (Cx.ellXEq_trans (Cx.ellXEq_of_eqv (bz_half P A B))
      (Cx.ellXEq_trans (Cx.ellXEq_lat _ A B) (Cx.ellXEq_neg _)))
  have m1' := mult_xeq hxe m1
  have h := mult_same (a := P + 1) (b := 0) (a' := P) (b' := 0) (Or.inl (by omega)) (Or.inl (by omega))
    hx (hU P hP (by omega)).2 m1' m0
  change (emN (x, 1) (P + 1)).1 * (emN (x, 1) P).2 = (emN (x, 1) P).1 * (emN (x, 1) (P + 1)).2 at h
  rw [h]; ring

/-! ## Axiom guards -/

/-- info: 'TDLean.Millennium.HeckeC3CxMul.ell_T3q' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ell_T3q

/-- info: 'TDLean.Millennium.HeckeC3CxMul.xadd_N' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xadd_N

/-- info: 'TDLean.Millennium.HeckeC3CxMul.xadd_D' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xadd_D

/-- info: 'TDLean.Millennium.HeckeC3CxMul.mult_DA' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mult_DA

/-- info: 'TDLean.Millennium.HeckeC3CxMul.mult_emMul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mult_emMul

/-- info: 'TDLean.Millennium.HeckeC3CxMul.xmul_val_of_mult' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xmul_val_of_mult

/-- info: 'TDLean.Millennium.HeckeC3CxMul.mult_same' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mult_same

/-- info: 'TDLean.Millennium.HeckeC3CxMul.xmul_tors' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xmul_tors

/-- info: 'TDLean.Millennium.HeckeC3CxMul.xroot_tors' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xroot_tors

end TDLean.Millennium.HeckeC3CxMul

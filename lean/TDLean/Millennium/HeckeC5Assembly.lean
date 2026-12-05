import TDLean.Millennium.HeckeC5Orbit
import TDLean.Millennium.HeckeC5CRT
import TDLean.Millennium.V5Assembly

/-!
# Hecke C5-6: assembly, `p·S_p = (1+i)⁷·τ_p·W`, and `16 ∣ S_p` from the analytic inputs

Piece **C5-6** of `docs/c5_scoping.md` (§1.5, §3, §4), the last step of C5: every non-analytic
step from (K′) to V5's hypothesis **(C5-out)** is proved here or in the files it imports
(`HeckeC5Split` C5-3, `HeckeC5Orbit` C5-1/C5-4, `HeckeC5CRT` C5-2, `HeckeC5NT` C5-5,
`V5Assembly`). The end result is **`sixteen_dvd_Sp`**: *analytic inputs ⇒ `16 ∣ S_p`*.

## The data

* `p` prime, `p ≡ 1 (mod 8)`, `p = a₀² + b₀²` with `π = a₀ + b₀ i` primary (`b₀` even,
  `a₀ + b₀ ≡ 1 (mod 4)`); `r < p` with `r² ≡ −1 (mod p)` (the CRT parameter, `r ≡ i mod π`);
  `c ≡ 2a₀ (mod p)` (so that `π̄ ↔ (c, 0)`, `π ↔ (0, c)` in CRT coordinates).
* In `CxQ` (V1): `ζ` with `ζ^p = 1`; `κ : ℕ → CxQ` (the modular-symbol values `κ(4a/p)`);
  `S : ℤ` (Birch's sum `S_p`); labels `e, E, Y : ℕ → ℕ → CxQ` on CRT coordinates `(x, y)`
  (`e(x, y) = E(u₂ + [β]P)`, `E(x,y) = E([β]P)`, `Y(x,y) = y([β]P)`); for each label an
  `InvOrbit` `Ob x y` (the doubling orbit of `X(x,y) = x([β]P)` with explicit inverses of
  `x_j` and `x_j² − 1`, `LemniscateIntegral.InvOrbit`), whose `xs 0` is `X(x, y)`.

## The analytic hypotheses (all that is not proved)

1. **(S)** `S = Σ_{a<p} (a/p)·κ(a)` in `CxQ` (Birch's sum in terms of `κ`).
2. **(K′)** `p·κ(a) = (1 − i)·Σ_{u,v<p} ζ^{a(u²+v²)}·e(φ(u,v))` for `a < p`, `φ` the CRT map
   `u + v i ↦ ((u + r v) mod p, (u + r' v) mod p)` (`HeckeC5CRT.φ1`, `φ2`).
3. **(Dist)** `Σ_{y<p} e(x, y) = π̄·e(c x mod p, 0)` and `Σ_{x<p} e(x, y) = π·e(0, c y mod p)`.
4. **E(u₂)** `2·e(0, 0) = 1 + i`.
5. **Cocycle at `u₂`** (nonzero labels): `(X(v) − i)·(e(v) − e(0,0) − E(v)) = Y(v) − (1 − i)`.
6. **`[i]`-action** (nonzero labels, `σ(x, y) = (r x mod p, r' y mod p)`):
   `E(σv) = −i·E(v)`, `X(σv) = −X(v)`, `Y(σv) = i·Y(v)`.
7. **Tower relations** of the generators: carried by the `InvOrbit` data `Ob x y` (doubling
   relation `x_{j+1}·4x_j(x_j² − 1) = (x_j² + 1)²`, periodicity `x_k = x_0`, inverses of `x_j`,
   `x_j² − 1`); from these `x_M = x((1+i)P)`, `1/x(2P)` and `w = (1+i)(X² − 1)/(X² + 1)` get
   monic relations (`InvOrbit.int_x` on `mapM`, `int_xinv` on `shift1`, `w_sq`).

Variant `sixteen_dvd_Sp_of_orb` replaces 5–6 by the orbit identity **(ORB)** itself
(`HeckeC5Orbit.OrbHyp`), which is what the proof actually consumes.

## Results

* `T_eq_eight_W` (§1.5 algebra): `T(χχ′) = 8·W`, `W = W_H − (N(π−1)/16)(1+i) − ((π̄−1)/4) W_π
  − ((π−1)/4) W_π̄`, from the split formula, the orbit sums and `4 ∣ π − 1`.
* `tower_gen` (§3): the generators `ζ; x_M, 1/x₂, w` for **every** label `(x, y) ∈ [0, p)²`
  (`3p² + 1` generators) form a `MonomialSpan.Tower` (via the V5 kit `Tower.succ_root_of_unity`,
  `succ_x`, `succ_xinv`, `succ_pure`); `InB_z`: `z = τ_p·W ∈ B_m`.
* **`c5_out`** (generic commutative ring `A` with `HalfI` and `GaussInvData` sharing `i`):
  the full (C5-out) package `Tower ∧ z ∈ B_m ∧ p·S = (1+i)⁷·z`.
* **`sixteen_dvd_Sp_of_orb`**, **`sixteen_dvd_Sp`** (in `CxQ`): `16 ∣ S` (V5,
  `sixteen_dvd_cxq`, with `N = p`).

Choice-free (`[propext, Quot.sound]`; guards at the end).
-/

namespace TDLean.Millennium.HeckeC5Assembly

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.HeckeC4 (rsum rsum_succ rsum_congr rsum_mul_left gaussTau)
open TDLean.Millennium.HeckeC5Split (chi nz qr T2 Upi Upib hecke_c5_split_leg)
open TDLean.Millennium.HeckeC5Orbit (sm ind OrbHyp WH Wpi Wpib sH_eq Upi_eq Upib_eq
  orb_of_cocycle)
open TDLean.Millennium.HeckeC5CRT (φ1 φ2 hecke_crt)
open TDLean.Millennium.HeckeC5NT
open TDLean.Millennium.LocalNakayama
open TDLean.Millennium.MonomialSpan
open TDLean.Millennium.LemniscateIntegral (HalfI InvOrbit)
open TDLean.Millennium.BSD.CF (leg)

/-! ## 1. `T(χχ′) = 8·W` -/

section algebra

variable {A : Type*} [CommRing A]

/-- **§1.5 algebra.** With `π − 1 = 4(q₁ + q₂ i)`, `2e₀₀ = 1 + i`, the split formula and
`s_H = 2W_H`, `U_π = 2W_π`, `U_π̄ = 2W_π̄`:
`T = 8·(W_H − (q₁² + q₂²)(1+i) − (q₁ − q₂ i)·W_π − (q₁ + q₂ i)·W_π̄)`. -/
theorem T_eq_eight_W {i e00 T sH U Ub wH wP wPb : A} {a₀ b₀ q₁ q₂ : ℤ}
    (hi : i ^ 2 = -1) (h2e : 2 * e00 = 1 + i)
    (ha : (a₀ : A) = 1 + 4 * q₁) (hb : (b₀ : A) = 4 * q₂)
    (hT : T = 4 * sH - ((a₀ + b₀ * i) - 1) * ((a₀ - b₀ * i) - 1) * e00
      - ((a₀ - b₀ * i) - 1) * U - ((a₀ + b₀ * i) - 1) * Ub)
    (hsH : sH = 2 * wH) (hU : U = 2 * wP) (hUb : Ub = 2 * wPb) :
    T = 8 * (wH - (((q₁ ^ 2 + q₂ ^ 2 : ℤ) : A)) * (1 + i) - ((q₁ : A) - q₂ * i) * wP
      - ((q₁ : A) + q₂ * i) * wPb) := by
  rw [ha, hb] at hT
  push_cast
  linear_combination hT + 4 * hsH - 4 * ((q₁ : A) - q₂ * i) * hU
    - 4 * ((q₁ : A) + q₂ * i) * hUb
    - 8 * ((q₁ : A) + q₂ * i) * ((q₁ : A) - q₂ * i) * h2e + 8 * (1 + i) * (q₂ : A) ^ 2 * hi

theorem one_add_i_pow_seven' {i : A} (hi : i ^ 2 = -1) : (1 + i) ^ 7 = (1 - i) * 8 := by
  have h2 : (1 + i) ^ 2 = 2 * i := by linear_combination hi
  rw [show (1 + i) ^ 7 = (1 + i) * ((1 + i) ^ 2) ^ 3 by ring, h2]
  linear_combination (8 * i + 8 * (i ^ 2 - 1)) * hi

end algebra

/-! ## 2. The generator tower -/

section tower

variable {A : Type*} [CommRing A] (H : HalfI A) (D : GaussInvData A)

/-- `x_M = x((1+i)P)` of orbit `k`. -/
def xM (Ob : ℕ → InvOrbit A) (k : ℕ) : A := ((Ob k).mapM H).xs 0
/-- `1/x(2P)` of orbit `k`. -/
def x2i (Ob : ℕ → InvOrbit A) (k : ℕ) : A := (Ob k).xinv 1
/-- The orbit unit `w = (1+i)(x² − 1)/(x² + 1)` of orbit `k`. -/
def wk (Ob : ℕ → InvOrbit A) (k : ℕ) : A :=
  (1 + H.i) * ((Ob k).xs 0 ^ 2 - 1) * (Ob k).pinv H 0

/-- Generators: `g₀ = ζ`, then `x_M, 1/x₂, w` for orbit `0, 1, 2, …`. -/
def gen (ζ : A) (Ob : ℕ → InvOrbit A) : ℕ → A
  | 0 => ζ
  | n + 1 => if n % 3 = 0 then xM H Ob (n / 3) else if n % 3 = 1 then x2i Ob (n / 3)
      else wk H Ob (n / 3)

/-- Degrees: `p`, then `4ᵏ, 4ᵏ, 2`. -/
def deg (p : ℕ) (Ob : ℕ → InvOrbit A) : ℕ → ℕ
  | 0 => p
  | n + 1 => if n % 3 = 0 then 4 ^ (Ob (n / 3)).k else if n % 3 = 1 then 4 ^ (Ob (n / 3)).k
      else 2

variable {H} {ζ : A} {Ob : ℕ → InvOrbit A} {p : ℕ}

theorem gen_1 (n : ℕ) : gen H ζ Ob (3 * n + 1) = xM H Ob n := by
  change (if 3 * n % 3 = 0 then _ else _) = _
  rw [if_pos (by omega), show 3 * n / 3 = n by omega]

theorem gen_2 (n : ℕ) : gen H ζ Ob (3 * n + 2) = x2i Ob n := by
  change (if (3 * n + 1) % 3 = 0 then _ else if (3 * n + 1) % 3 = 1 then _ else _) = _
  rw [if_neg (by omega), if_pos (by omega), show (3 * n + 1) / 3 = n by omega]

theorem gen_3 (n : ℕ) : gen H ζ Ob (3 * n + 3) = wk H Ob n := by
  change (if (3 * n + 2) % 3 = 0 then _ else if (3 * n + 2) % 3 = 1 then _ else _) = _
  rw [if_neg (by omega), if_neg (by omega), show (3 * n + 2) / 3 = n by omega]

theorem deg_1 (n : ℕ) : deg p Ob (3 * n + 1) = 4 ^ (Ob n).k := by
  change (if 3 * n % 3 = 0 then _ else _) = _
  rw [if_pos (by omega), show 3 * n / 3 = n by omega]

theorem deg_2 (n : ℕ) : deg p Ob (3 * n + 2) = 4 ^ (Ob n).k := by
  change (if (3 * n + 1) % 3 = 0 then _ else if (3 * n + 1) % 3 = 1 then _ else _) = _
  rw [if_neg (by omega), if_pos (by omega), show (3 * n + 1) / 3 = n by omega]

theorem deg_3 (n : ℕ) : deg p Ob (3 * n + 3) = 2 := by
  change (if (3 * n + 2) % 3 = 0 then _ else if (3 * n + 2) % 3 = 1 then _ else _) = _
  rw [if_neg (by omega), if_neg (by omega)]

/-- The monic relation of `w`: `w² = −x_M·(1/x₂)` (`LemniscateIntegral.w_sq`). -/
theorem wk_sq (k : ℕ) : wk H Ob k ^ (1 + 1) = -(xM H Ob k * x2i Ob k) := by
  have h := TDLean.Millennium.LemniscateIntegral.w_sq H ((Ob k).hp H 0) ((Ob k).ht H 0)
    ((Ob k).step 0) ((Ob k).hx 1)
  unfold wk xM x2i
  change _ = -((((Ob k).xs 0 ^ 2 - 1) * (Ob k).tinv H 0) * (Ob k).xinv 1)
  linear_combination h

/-- **The tower** `ζ; x_M,₀, 1/x₂,₀, w₀; x_M,₁, …` of `3n + 1` generators. -/
theorem tower_gen (hp0 : 0 < p) (hζ : ζ ^ p = 1) :
    ∀ n, Tower D (gen H ζ Ob) (deg p Ob) (3 * n + 1)
  | 0 => V5Assembly.Tower.succ_root_of_unity (n := p - 1) V5Assembly.Tower.zero
      (show p = p - 1 + 1 by omega) (by rw [show p - 1 + 1 = p by omega]; exact hζ)
  | n + 1 => by
    have T1 := tower_gen hp0 hζ n
    have T2 : Tower D (gen H ζ Ob) (deg p Ob) (3 * n + 1 + 1) :=
      V5Assembly.Tower.succ_x T1 H ((Ob n).mapM H) 0 (gen_1 n) (deg_1 n)
    have T3 : Tower D (gen H ζ Ob) (deg p Ob) (3 * n + 2 + 1) :=
      V5Assembly.Tower.succ_xinv T2 H (Ob n) 1 (gen_2 n) (deg_2 n)
    have hmul := InB_mul T3 (3 * n + 2 + 1) (Nat.le_refl _)
    have hxM : InB D (gen H ζ Ob) (deg p Ob) (3 * n + 2 + 1) (xM H Ob n) := by
      rw [← gen_1 n]; exact InB_gen T3 (by omega)
    have hx2 : InB D (gen H ζ Ob) (deg p Ob) (3 * n + 2 + 1) (x2i Ob n) := by
      rw [← gen_2 n]; exact InB_gen T3 (by omega)
    have T4 := V5Assembly.Tower.succ_pure (n := 1) T3 (deg_3 n)
      (V5Assembly.InB_neg (hmul _ _ hxM hx2)) (by rw [gen_3 n]; exact wk_sq n)
    rw [show 3 * (n + 1) + 1 = 3 * n + 2 + 1 + 1 by omega]
    exact T4

end tower

/-! ## 3. `z = τ_p·W ∈ B_m` -/

section span

variable {A : Type*} [CommRing A] {D : GaussInvData A} {g : ℕ → A} {d : ℕ → ℕ} {m : ℕ}
  (hT : Tower D g d m)
include hT

theorem InB_rsum (f : ℕ → A) : ∀ n, (∀ k, k < n → InB D g d m (f k)) → InB D g d m (rsum f n)
  | 0, _ => InB_zero m
  | n + 1, hf => InB_add (InB_rsum f n (fun k hk => hf k (by omega))) (hf n (by omega))

theorem InB_mul' {x y : A} (hx : InB D g d m x) (hy : InB D g d m y) : InB D g d m (x * y) :=
  InB_mul hT m (Nat.le_refl m) x y hx hy

theorem InB_int (q : ℤ) : InB D g d m (q : A) := V5Assembly.InB_intCast hT (Nat.le_refl m) q

theorem InB_i : InB D g d m D.i := by
  have := InB_ev hT (Nat.le_refl m) G2.I
  rwa [D.ev_I] at this

theorem InB_sub {x y : A} (hx : InB D g d m x) (hy : InB D g d m y) : InB D g d m (x - y) := by
  rw [sub_eq_add_neg]; exact InB_add hx (V5Assembly.InB_neg hy)

theorem InB_ite (P : Prop) [Decidable P] : InB D g d m (if P then (1 : A) else 0) := by
  by_cases h : P
  · rw [if_pos h]; exact InB_one hT (Nat.le_refl m)
  · rw [if_neg h]; exact InB_zero m

theorem InB_sm (p v : ℕ) : InB D g d m (sm p v : A) := by
  unfold sm
  by_cases h : v = 0
  · rw [if_pos h]; exact InB_zero m
  · rw [if_neg h]; exact InB_ite hT _

theorem InB_ind (p r x : ℕ) : InB D g d m (ind p r x : A) :=
  InB_mul' hT (InB_sm hT p x) (InB_sm hT p _)

theorem InB_qr (p x : ℕ) : InB D g d m (qr p x : A) := InB_ite hT _

theorem InB_chi (p x : ℕ) : InB D g d m (chi p x : A) := InB_int hT _

theorem InB_pow {x : A} (hx : InB D g d m x) : ∀ n, InB D g d m (x ^ n)
  | 0 => by rw [pow_zero]; exact InB_one hT (Nat.le_refl m)
  | n + 1 => by rw [pow_succ]; exact InB_mul' hT (InB_pow hx n) hx

/-- `W = W_H − (q₁² + q₂²)(1+i) − (q₁ − q₂ i)W_π − (q₁ + q₂ i)W_π̄`. -/
def Wtot (i : A) (p r : ℕ) (q₁ q₂ : ℤ) (w : ℕ → ℕ → A) : A :=
  WH p r w - (((q₁ ^ 2 + q₂ ^ 2 : ℤ) : A)) * (1 + i) - ((q₁ : A) - q₂ * i) * Wpi p r w
    - ((q₁ : A) + q₂ * i) * Wpib p r w

/-- **`z = τ_p·W ∈ B_m`** once `ζ` and every orbit unit `w(x, y)` are in `B_m`. -/
theorem InB_z {p r : ℕ} {q₁ q₂ : ℤ} {ζ : A} {w : ℕ → ℕ → A} (hζ : InB D g d m ζ)
    (hw : ∀ x y, x < p → y < p → InB D g d m (w x y)) :
    InB D g d m (gaussTau p ζ * Wtot D.i p r q₁ q₂ w) := by
  have mul : ∀ {x y : A}, InB D g d m x → InB D g d m y → InB D g d m (x * y) :=
    fun hx hy => InB_mul' hT hx hy
  refine mul (InB_rsum hT _ p fun a _ => mul (InB_int hT _) (InB_pow hT hζ a)) ?_
  unfold Wtot WH Wpi Wpib
  refine InB_sub hT (InB_sub hT (InB_sub hT ?_ (mul (InB_int hT _)
    (InB_add (InB_one hT (Nat.le_refl m)) (InB_i hT)))) ?_) ?_
  · exact InB_rsum hT _ p fun x hx => InB_rsum hT _ p fun y hy =>
      mul (InB_ind hT _ _ _) (mul (InB_qr hT _ _) (mul (InB_qr hT _ _) (hw x y hx hy)))
  · exact mul (InB_sub hT (InB_int hT _) (mul (InB_int hT _) (InB_i hT)))
      (InB_rsum hT _ p fun x hx => mul (InB_ind hT _ _ _) (mul (InB_chi hT _ _)
        (hw x 0 hx (by omega))))
  · exact mul (InB_add (InB_int hT _) (mul (InB_int hT _) (InB_i hT)))
      (InB_rsum hT _ p fun y hy => mul (InB_ind hT _ _ _) (mul (InB_chi hT _ _)
        (hw 0 y (by omega) hy)))

end span

/-! ## 4. The (C5-out) package over a general ring -/

section generic

variable {A : Type*} [CommRing A] (H : HalfI A) (D : GaussInvData A)

/-- Orbit data indexed by flattened labels `k = x·p + y`. -/
def obk (p : ℕ) (Ob : ℕ → ℕ → InvOrbit A) (k : ℕ) : InvOrbit A := Ob (k / p) (k % p)

/-- The orbit unit at label `(x, y)`: `w = (1+i)(X² − 1)·s`, `X = (Ob x y).xs 0`. -/
def wlab (Ob : ℕ → ℕ → InvOrbit A) (x y : ℕ) : A :=
  (1 + H.i) * ((Ob x y).xs 0 ^ 2 - 1) * (Ob x y).pinv H 0

theorem InB_wlab {p : ℕ} {ζ : A} {Ob : ℕ → ℕ → InvOrbit A} (hp0 : 0 < p) (hζ : ζ ^ p = 1)
    {x y : ℕ} (hx : x < p) (hy : y < p) :
    InB D (gen H ζ (obk p Ob)) (deg p (obk p Ob)) (3 * (p * p) + 1) (wlab H Ob x y) := by
  have hT := tower_gen D (H := H) (Ob := obk p Ob) hp0 hζ (p * p)
  have hl : 3 * (x * p + y) + 3 < 3 * (p * p) + 1 := by
    have := HeckeC5CRT.enc_lt hx hy; omega
  have := InB_gen hT hl
  rw [gen_3] at this
  unfold wk obk at this
  rwa [HeckeC5CRT.dblk hy, HeckeC5CRT.mblk hy] at this

/-- **The (C5-out) package from (ORB)** over a commutative ring `A` with `HalfI` and
`GaussInvData` sharing `i`. Hypotheses: (S), (K′), (Dist), `E(u₂)`, (ORB) (see the module
docstring); the tower relations are the `InvOrbit` data `Ob`. Conclusion, with
`m = 3p² + 1`, `z = τ_p·W`: `Tower D g d m`, `z ∈ B_m` and `p·S = (1+i)⁷·z`. -/
theorem c5_out (hHD : H.i = D.i) {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1)
    {a₀ b₀ : ℤ} (hsum : (p : ℤ) = a₀ ^ 2 + b₀ ^ 2) (hb2 : b₀ % 2 = 0)
    (hprim : (a₀ + b₀) % 4 = 1)
    {r c : ℕ} (hrp : r < p) (hr : (p : ℤ) ∣ (r : ℤ) ^ 2 + 1) (hc : (p : ℤ) ∣ (c : ℤ) - 2 * a₀)
    {ζ : A} (hζ : ζ ^ p = 1) (κ : ℕ → A) (S : ℤ) (e : ℕ → ℕ → A) (Ob : ℕ → ℕ → InvOrbit A)
    (hS : (S : A) = rsum (fun a => chi p a * κ a) p)
    (hK : ∀ a, a < p → (p : A) * κ a = (1 - D.i) * rsum (fun u => rsum (fun v =>
      ζ ^ (a * (u * u + v * v)) * e (φ1 p r u v) (φ2 p r u v)) p) p)
    (hDpb : ∀ x, x < p → rsum (fun y => e x y) p = ((a₀ : A) - b₀ * D.i) * e (c * x % p) 0)
    (hDp : ∀ y, y < p → rsum (fun x => e x y) p = ((a₀ : A) + b₀ * D.i) * e 0 (c * y % p))
    (h2e : 2 * e 0 0 = 1 + D.i)
    (hO : OrbHyp p r e (wlab H Ob)) :
    Tower D (gen H ζ (obk p Ob)) (deg p (obk p Ob)) (3 * (p * p) + 1)
      ∧ InB D (gen H ζ (obk p Ob)) (deg p (obk p Ob)) (3 * (p * p) + 1)
          (gaussTau p ζ * Wtot D.i p r ((a₀ - 1) / 4) (b₀ / 4) (wlab H Ob))
      ∧ (p : A) * (S : A)
          = (1 + D.i) ^ 7 * (gaussTau p ζ * Wtot D.i p r ((a₀ - 1) / 4) (b₀ / 4) (wlab H Ob)) := by
  have h3 := prime3 hp h8
  have hp0 : 0 < p := by omega
  have hT := tower_gen D (H := H) (Ob := obk p Ob) hp0 hζ (p * p)
  have hi : D.i ^ 2 = -1 := by rw [pow_two]; exact D.i_sq
  refine ⟨hT, InB_z hT (InB_gen hT (l := 0) (by omega))
    (fun x y hx hy => InB_wlab H D hp0 hζ hx hy), ?_⟩
  -- number theory
  have hleg : leg p (c : ℤ) = 1 := leg_c hp h8 hsum hb2 hprim hc
  have hcd := not_dvd_of_leg_one hp hleg
  have h4b := four_dvd_b h8 hsum hb2
  have h4a := a_mod_four h8 hsum hb2 hprim
  have ha : (a₀ : A) = 1 + 4 * (((a₀ - 1) / 4 : ℤ) : A) := by
    have e1 : a₀ = 1 + 4 * ((a₀ - 1) / 4) := by omega
    conv_lhs => rw [e1]
    push_cast; ring
  have hb : (b₀ : A) = 4 * ((b₀ / 4 : ℤ) : A) := by
    have e1 : b₀ = 4 * (b₀ / 4) := by omega
    conv_lhs => rw [e1]
    push_cast; ring
  -- (HF) in CRT coordinates
  have hHF := hecke_crt hp h3 hrp hr (h := (p + 1) / 2) (by omega) hζ (1 - D.i) e
    (fun a => (p : A) * κ a) hK
  -- split, orbit sums, `T = 8W`
  have hsplit := hecke_c5_split_leg hp h3 hcd hDpb hDp hleg
  have hW := T_eq_eight_W hi h2e ha hb hsplit (sH_eq hp h8 hrp hr hO) (Upi_eq hp h8 hrp hr hO)
    (Upib_eq hp h8 hrp hr hO)
  have hpS : (p : A) * (S : A) = rsum (fun a => chi p a * ((p : A) * κ a)) p := by
    rw [hS, ← rsum_mul_left]
    exact rsum_congr p fun a _ => by ring
  rw [hpS, hHF, hW, one_add_i_pow_seven' hi]
  unfold Wtot
  rw [← hHD]
  ring

end generic

/-! ## 5. In `CxQ`: analytic inputs ⇒ `16 ∣ S_p` -/

open TDLean.Constructive

/-- `HalfI` for `CxQ`: `i = CxQ.i`, `h = 1/2`. -/
def cxqHalfI : HalfI CxQ where
  i := CxQ.i
  hi := by rw [pow_two]; exact CxQ.i_sq
  h := CxQ.invInt 2
  hh := V5Assembly.cxq_two_mul_half

/-- **C5 ⇒ V5, from (ORB).** For `p ≡ 1 (mod 8)` prime, from the analytic inputs (S), (K′),
(Dist), `E(u₂)` and the orbit identity (ORB) (module docstring), with the tower relations carried
by the `InvOrbit` data `Ob`: **`16 ∣ S`**. -/
theorem sixteen_dvd_Sp_of_orb {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1)
    {a₀ b₀ : ℤ} (hsum : (p : ℤ) = a₀ ^ 2 + b₀ ^ 2) (hb2 : b₀ % 2 = 0)
    (hprim : (a₀ + b₀) % 4 = 1)
    {r c : ℕ} (hrp : r < p) (hr : (p : ℤ) ∣ (r : ℤ) ^ 2 + 1) (hc : (p : ℤ) ∣ (c : ℤ) - 2 * a₀)
    {ζ : CxQ} (hζ : ζ ^ p = 1) (κ : ℕ → CxQ) (S : ℤ) (e : ℕ → ℕ → CxQ)
    (Ob : ℕ → ℕ → InvOrbit CxQ)
    (hS : (S : CxQ) = rsum (fun a => chi p a * κ a) p)
    (hK : ∀ a, a < p → (p : CxQ) * κ a = (1 - CxQ.i) * rsum (fun u => rsum (fun v =>
      ζ ^ (a * (u * u + v * v)) * e (φ1 p r u v) (φ2 p r u v)) p) p)
    (hDpb : ∀ x, x < p → rsum (fun y => e x y) p = ((a₀ : CxQ) - b₀ * CxQ.i) * e (c * x % p) 0)
    (hDp : ∀ y, y < p → rsum (fun x => e x y) p = ((a₀ : CxQ) + b₀ * CxQ.i) * e 0 (c * y % p))
    (h2e : 2 * e 0 0 = 1 + CxQ.i)
    (hO : OrbHyp p r e (wlab cxqHalfI Ob)) :
    16 ∣ S := by
  obtain ⟨hT, hz, hid⟩ := c5_out cxqHalfI cxqGaussInv rfl hp h8 hsum hb2 hprim hrp hr hc hζ κ S
    e Ob hS hK hDpb hDp h2e hO
  refine V5Assembly.sixteen_dvd_cxq hT hz (N := (p : ℤ)) (by omega) ?_
  rw [Int.cast_natCast]
  exact hid

/-- **C5 ⇒ V5: analytic inputs ⇒ `16 ∣ S_p`.** For a prime `p ≡ 1 (mod 8)`, `p = a₀² + b₀²`
with `π = a₀ + b₀ i` primary, `r² ≡ −1 (mod p)`, `c ≡ 2a₀ (mod p)`, and, in `CxQ`:
(S) `S = Σ_a (a/p)κ(a)`; (K′) `p·κ(a) = (1 − i)·Σ_{u,v} ζ^{a(u²+v²)} e(φ(u,v))`;
(Dist) `Σ_y e(x,y) = π̄·e(cx, 0)`, `Σ_x e(x,y) = π·e(0, cy)`; `2e(0,0) = 1 + i`; at every
nonzero label `v` the cocycle `(X_v − i)(e(v) − e(0,0) − E(v)) = Y_v − (1 − i)` and the
`[i]`-action `E(σv) = −iE(v)`, `X(σv) = −X(v)`, `Y(σv) = iY(v)` (`X_v = (Ob v).xs 0`); the tower
relations are the `InvOrbit` data `Ob`. Then **`16 ∣ S`**. -/
theorem sixteen_dvd_Sp {p : ℕ} (hp : IsPrime p) (h8 : p % 8 = 1)
    {a₀ b₀ : ℤ} (hsum : (p : ℤ) = a₀ ^ 2 + b₀ ^ 2) (hb2 : b₀ % 2 = 0)
    (hprim : (a₀ + b₀) % 4 = 1)
    {r c : ℕ} (hrp : r < p) (hr : (p : ℤ) ∣ (r : ℤ) ^ 2 + 1) (hc : (p : ℤ) ∣ (c : ℤ) - 2 * a₀)
    {ζ : CxQ} (hζ : ζ ^ p = 1) (κ : ℕ → CxQ) (S : ℤ) (e Ev Y : ℕ → ℕ → CxQ)
    (Ob : ℕ → ℕ → InvOrbit CxQ)
    (hS : (S : CxQ) = rsum (fun a => chi p a * κ a) p)
    (hK : ∀ a, a < p → (p : CxQ) * κ a = (1 - CxQ.i) * rsum (fun u => rsum (fun v =>
      ζ ^ (a * (u * u + v * v)) * e (φ1 p r u v) (φ2 p r u v)) p) p)
    (hDpb : ∀ x, x < p → rsum (fun y => e x y) p = ((a₀ : CxQ) - b₀ * CxQ.i) * e (c * x % p) 0)
    (hDp : ∀ y, y < p → rsum (fun x => e x y) p = ((a₀ : CxQ) + b₀ * CxQ.i) * e 0 (c * y % p))
    (h2e : 2 * e 0 0 = 1 + CxQ.i)
    (hcoc : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) →
      ((Ob x y).xs 0 - CxQ.i) * (e x y - e 0 0 - Ev x y) = Y x y - (1 - CxQ.i))
    (hEσ : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) →
      Ev (r * x % p) ((p - r) * y % p) = -CxQ.i * Ev x y)
    (hXσ : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) →
      (Ob (r * x % p) ((p - r) * y % p)).xs 0 = -(Ob x y).xs 0)
    (hYσ : ∀ x y, x < p → y < p → (x ≠ 0 ∨ y ≠ 0) →
      Y (r * x % p) ((p - r) * y % p) = CxQ.i * Y x y) :
    16 ∣ S :=
  sixteen_dvd_Sp_of_orb hp h8 hsum hb2 hprim hrp hr hc hζ κ S e Ob hS hK hDpb hDp h2e
    (orb_of_cocycle (X := fun x y => (Ob x y).xs 0) (s := fun x y => (Ob x y).pinv cxqHalfI 0)
      hp h8 hrp hr cxqHalfI.hi h2e hcoc hEσ hXσ hYσ
      (fun x y _ _ _ => (Ob x y).hp cxqHalfI 0))

end TDLean.Millennium.HeckeC5Assembly

/-- info: 'TDLean.Millennium.HeckeC5Assembly.T_eq_eight_W' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC5Assembly.T_eq_eight_W
/-- info: 'TDLean.Millennium.HeckeC5Assembly.tower_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC5Assembly.tower_gen
/-- info: 'TDLean.Millennium.HeckeC5Assembly.InB_z' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC5Assembly.InB_z
/-- info: 'TDLean.Millennium.HeckeC5Assembly.c5_out' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC5Assembly.c5_out
/-- info: 'TDLean.Millennium.HeckeC5Assembly.sixteen_dvd_Sp_of_orb' depends on axioms:
[propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC5Assembly.sixteen_dvd_Sp_of_orb
/-- info: 'TDLean.Millennium.HeckeC5Assembly.sixteen_dvd_Sp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC5Assembly.sixteen_dvd_Sp

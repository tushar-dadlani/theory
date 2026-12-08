import TDLean.Millennium.BSDAdelCubeAll1

/-!
# Adelic-lite layer over `ℤ[ω]`, F3 part II: the root number of every cube sum, choice-free

`x³ + y³ = N` is `Y² = X³ − 432N²`. For a cube-free `N = 2^a 3^j m` (`a, j ≤ 2`, `m` prime to `6` and
cube-free) the sixth-power-free parameter is

* `a = 0`: `−432N² = 16 E`, **`E = ECS j m = −3^{v} m²`**, `v = 3, 5, 1` for `j = 0, 1, 2` (for `j = 2`
  divided by `3⁶`); `E ≡ 1 (mod 4)`, the class of `λ̃_E` (`thetaFE_X`, good at `2`);
* `a = 1, 2`: `−432N² = 2⁶ (3⁶) D`, **`D = DCS a j m = 2^{2(a−1)} E`**, with `e₂(D) = 1` (`e2_DCS`), the
  class of `thetaFE_Dfull`.

The class data at `3`: `b = v mod 3 = 0, 2, 1` (`bCS`), `c = e₉(4^a m²) mod 3` (`cCS`); the tame conductor
is `tcond m`. **The root number** (`epsX_CS`, `epsD_CS`): the local-data expression of `BSDAdelSextic4/5`
evaluates to

    ε(N) = s₃(c, b) · χ₋₃(2^{[a > 0]} · tcond m)                               (`rootCS a j m`)

with `s₃(c, 0) = 1` for `c = 0`, `−1` otherwise, `s₃(c, 1) = −1`, `s₃(c, 2) = +1`, because

* `λ_T(f₃) = 1` (`lamTm_sq`: all tame exponents of `|E|` are even, `f₃² ∈ {9^e, −3}`),
* `λ₃` (any of the nine classes) is `χ₋₃ = (·/3)` on rational integers (`lam3c_int`),
* `λ₂(f₃ t) = 1` (`lam2_odd_one`: `q₂ ≡ 1` in the class `cl3 = cl5 = 0`, and `f₃ t ≡ 1 mod 2`).

The conductor is `N_E = Q²` (`κ₃ = √−3`, class `(c, b) = (2, 0)`) or `3Q²`, `Q = 2^{[a>0]} 3^{e₃(b)} tcond m`
(`QCS`, `condCS`). E.g. primes: `ε(p) = +1` for `p ≡ 1, 2, 5 (mod 9)`, `−1` for `p ≡ 4, 7, 8`
(`rootCS_prime`). Numerically checked against the functional equation in
`scripts/explore/cubesum/root_numbers.py` (`.out`).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF
open ZW

set_option linter.unusedSectionVars false
set_option linter.style.show false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-! ## 1. The closed forms -/

/-- `v₃` of the sixth-power-free parameter for `N = 2^a 3^j m`: `3, 5, 1` for `j = 0, 1, 2`. -/
def v3E (j : ℕ) : ℕ := if j = 0 then 3 else if j = 1 then 5 else 1

/-- **`E = −3^{v₃} m²`**: `y² + y = x³ + (E − 1)/4` is `x³ + y³ = 3^j m` (`m` prime to `6`). -/
def ECS (j m : ℕ) : ℤ := -((3 ^ v3E j * (m * m) : ℕ) : ℤ)

/-- **`D = 2^{2(a−1)} E`**: `y² = x³ + D` is `x³ + y³ = 2^a 3^j m` (`a = 1, 2`). -/
def DCS (a j m : ℕ) : ℤ := 2 ^ (2 * (a - 1)) * ECS j m

/-- The place-3 class `b = v₃ mod 3`. -/
def bCS (j : ℕ) : ℕ := v3E j % 3

/-- The place-3 class `c = e₉(4^a m²) mod 3`. -/
def cCS (a m : ℕ) : ℕ := e9 ((4 ^ a * (m * m) : ℕ) : ℤ) % 3

/-- `s₃(c, b)` as an integer. -/
def s3Z (c b : ℕ) : ℤ := if b = 0 then (if c = 0 then 1 else -1) else if b = 1 then -1 else 1

/-- `χ₋₃(n) = (n/3)` as an integer. -/
def chi3Z (n : ℤ) : ℤ := if n % 3 = 1 then 1 else -1

/-- **The root number of `x³ + y³ = 2^a 3^j m`.** -/
def rootCS (a j m : ℕ) : ℤ := s3Z (cCS a m) (bCS j) * chi3Z (((if a = 0 then 1 else 2) * tcond m : ℕ) : ℤ)

/-- The box modulus `Q = 2^{[a>0]} 3^{e₃} tcond m`. -/
def QCS (a j m : ℕ) : ℕ := (if a = 0 then 1 else 2) * (3 ^ e3c (bCS j) * tcond m)

/-- **The conductor of `x³ + y³ = 2^a 3^j m`**: `Q²` in the class `(c, b) = (2, 0)`, else `3Q²`. -/
def condCS (a j m : ℕ) : ℕ := if k3cb (cCS a m) (bCS j) then QCS a j m ^ 2 else 3 * QCS a j m ^ 2

theorem s3Z_cast (c b : ℕ) : ((s3Z c b : ℤ) : ZW) = s3C c b := by
  unfold s3Z s3C; split_ifs <;> simp only [Int.cast_neg, Int.cast_one]

theorem chi3Z_cast (n : ℤ) : ((chi3Z n : ℤ) : ZW) = chi3W n := by
  unfold chi3Z chi3W; split_ifs <;> simp only [Int.cast_neg, Int.cast_one]

theorem rootCS_val (a j m : ℕ) : rootCS a j m = 1 ∨ rootCS a j m = -1 := by
  unfold rootCS s3Z chi3Z
  split_ifs <;> first | exact Or.inl rfl | exact Or.inr rfl

theorem bCS_lt (j : ℕ) : bCS j < 3 := Nat.mod_lt _ (by decide)
theorem cCS_lt (a m : ℕ) : cCS a m < 3 := Nat.mod_lt _ (by decide)

/-! ## 2. Arithmetic of `E` and `D` -/

section Arith

variable {m : ℕ} (hm : 0 < m) (h2 : m % 2 = 1) (h3 : m % 3 ≠ 0)

theorem v3E_mod4 (j : ℕ) : (3 ^ v3E j) % 4 = 3 := by
  unfold v3E; split_ifs <;> rfl

include h2 in
theorem sq_mod4CA : (m * m) % 4 = 1 := by
  rw [Nat.mul_mod]
  rcases Nat.lt_or_ge (m % 4) 2 with h | h
  · rw [show m % 4 = 1 by omega]
  · rw [show m % 4 = 3 by omega]

include h2 in
theorem ECS_mod4 (j : ℕ) : ECS j m % 4 = 1 := by
  have h : (3 ^ v3E j * (m * m)) % 4 = 3 := by rw [Nat.mul_mod, v3E_mod4, sq_mod4CA h2]
  unfold ECS
  generalize 3 ^ v3E j * (m * m) = X at h ⊢
  omega

include h2 in
theorem ECS_odd (j : ℕ) : ECS j m % 2 = 1 := by have := ECS_mod4 h2 j; omega

theorem ECS_natAbs (j m : ℕ) : (ECS j m).natAbs = 3 ^ v3E j * (m * m) := by
  unfold ECS; rw [Int.natAbs_neg, Int.natAbs_natCast]

include hm in
theorem ECS_ne (j : ℕ) : ECS j m ≠ 0 := fun h => by
  have := ECS_natAbs j m
  rw [h] at this
  have h0 : 0 < 3 ^ v3E j * (m * m) := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos hm hm)
  rw [← this] at h0
  exact absurd h0 (by decide)

include hm h3 in
theorem k3v_ECS (j : ℕ) : k3v (ECS j m) = bCS j := by
  unfold k3v bCS; rw [ECS_natAbs, v3N_eq (Nat.mul_pos hm hm) (mod3_mul h3 h3)]

include hm h3 in
theorem k3cX_ECS (j : ℕ) : k3cX (ECS j m) = cCS 0 m := by
  unfold k3cX cCS; rw [ECS_natAbs, r3N_eq (Nat.mul_pos hm hm) (mod3_mul h3 h3), pow_zero, Nat.one_mul]

include h2 in
theorem mm_odd : (m * m) % 2 = 1 := by rw [Nat.mul_mod, h2]

include hm h2 h3 in
theorem tcond_ECS (j : ℕ) : tcond (ECS j m).natAbs = tcond m := by
  have h := tcond_23 (m := m * m) (Nat.mul_pos hm hm) (mm_odd h2) (mod3_mul h3 h3) 0 (v3E j)
  rw [pow_zero, Nat.one_mul] at h
  rw [ECS_natAbs, h, tcond_sq m hm]

include hm in
theorem sf6_ECS (hcf : ∀ l, IsPrime l → ¬ l ^ 3 ∣ m) (j : ℕ) : SF6 (ECS j m).natAbs := by
  rw [ECS_natAbs]; exact sf6_sq hm (fun l hl hd => prime_lt5_of_dvd3 hl hd) hcf

end Arith

/-! ## 3. `λ_T(f₃) = 1` -/

theorem lt5_of_dvd23 {l i k : ℕ} (hl : IsPrime l) (h : l ∣ 2 ^ i * 3 ^ k) : l < 5 := by
  rcases prime_dvd_mulN hl h with h' | h'
  · rw [prime_dvd_ppow isPrime2 hl i h']; decide
  · exact prime_lt5_of_dvd3 hl h'

theorem natW_sq (k : ℕ) : ((k : ℕ) : ZW) * ((k : ℕ) : ZW) = ((((k * k : ℕ)) : ℤ) : ZW) :=
  ZW.ext (by simp only [re_mul, re_natCast, im_natCast, re_intCast]; push_cast; ring)
    (by simp only [im_mul, re_natCast, im_natCast, im_intCast]; ring)

/-- **`λ_T(f₃(c, b)) = 1`** when `|D| = u m²` with `u` a `{2, 3}`-number. -/
theorem lamTm_f3C {D : ℤ} {u m : ℕ} (hD : D.natAbs = u * (m * m)) (hu0 : 0 < u) (hm : 0 < m)
    (hu : ∀ l, IsPrime l → l ∣ u → l < 5) (c b : ℕ) : lamTm D (f3C c b) = 1 := by
  unfold f3C
  cases hk : k3cb c b
  · rw [if_neg (by decide)]
    refine lamTm_sq hD hu0 hm hu (natW_sq _) (fun l hl hl5 _ => ?_)
    rw [← pow_add]
    exact not_dvd_three_pow hl hl5
  · rw [if_pos rfl]
    exact lamTm_sq hD hu0 hm hu kap_neg_sq (fun l _ hl5 _ => not_dvd_neg3 hl5)

/-! ## 4. The root number, `a = 0` (the class `λ̃_E`) -/

section RouteX

variable {m : ℕ} (hm : 0 < m) (h2 : m % 2 = 1) (h3 : m % 3 ≠ 0)
include hm h2 h3

theorem cls_ECS (j : ℕ) : s3X (ECS j m) = s3C (cCS 0 m) (bCS j) ∧ f3X (ECS j m) = f3C (cCS 0 m) (bCS j) ∧
    k3X (ECS j m) = k3cb (cCS 0 m) (bCS j) ∧ e3X (ECS j m) = e3c (bCS j) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold s3X; rw [k3cX_ECS hm h3, k3v_ECS hm h3]
  · unfold f3X; rw [k3cX_ECS hm h3, k3v_ECS hm h3]
  · unfold k3X; rw [k3cX_ECS hm h3, k3v_ECS hm h3]
  · unfold e3X; rw [k3v_ECS hm h3]

theorem lam3X_ECS (j : ℕ) : lam3X (ECS j m) (tW (ECS j m)) = chi3W (tcond m : ℤ) := by
  rw [lam3X_eq (ECS_ne hm j), k3cX_ECS hm h3, k3v_ECS hm h3]
  show lam3c _ _ (((tcond (ECS j m).natAbs : ℕ)) : ZW) = _
  rw [tcond_ECS hm h2 h3, ← Int.cast_natCast]
  exact lam3c_int (cCS_lt 0 m) (bCS_lt j) (tcond_mod3 m)

theorem lamTm_ECS (j : ℕ) : lamTm (ECS j m) (f3X (ECS j m)) = 1 := by
  rw [(cls_ECS hm h2 h3 j).2.1]
  exact lamTm_f3C (ECS_natAbs j m) (Nat.pow_pos (by decide)) hm (fun l hl hd => prime_lt5_of_dvd3 hl hd) _ _

/-- **The root number of `x³ + y³ = 3^j m` from the local data**:
`s₃(E) λ̃₃(tcond|E|) λ_T(f₃(E)) = s₃(c, b) χ₋₃(tcond m) = rootCS 0 j m`. -/
theorem epsX_CS (j : ℕ) :
    s3X (ECS j m) * lam3X (ECS j m) (tW (ECS j m)) * lamTm (ECS j m) (f3X (ECS j m)) =
      ((rootCS 0 j m : ℤ) : ZW) := by
  rw [(cls_ECS hm h2 h3 j).1, lam3X_ECS hm h2 h3, lamTm_ECS hm h2 h3]
  unfold rootCS
  rw [if_pos rfl, Nat.one_mul, Int.cast_mul, s3Z_cast, chi3Z_cast, _root_.mul_one]

/-- **The box modulus**: `3^{e₃(E)} tcond|E| = QCS 0 j m`. -/
theorem QX_ECS (j : ℕ) : 3 ^ e3X (ECS j m) * tcond (ECS j m).natAbs = QCS 0 j m := by
  unfold QCS
  rw [(cls_ECS hm h2 h3 j).2.2.2, tcond_ECS hm h2 h3, if_pos rfl, Nat.one_mul]

end RouteX

/-! ## 5. The root number, `a = 1, 2` (the class `e₂ = 1`) -/

theorem lam2_odd_one {D : ℤ} (hD : D ≠ 0) (h3 : cl3 D = 0) (h5 : cl5 D = 0) {z : ZW} (hre : z.re % 2 = 1)
    (him : z.im % 2 = 0) : lam2 D z = 1 := by
  rw [lam2_cls hD]
  unfold lam2c tQ2 tP2
  rw [h3, h5, if_neg (fun h => absurd h.1 (by decide)), if_neg (fun h => absurd h.1 (by decide)),
    if_neg (fun h => absurd (hre.symm.trans h.1) (by decide)), if_pos him]
  decide

theorem f3C_par (c b : ℕ) {t : ℕ} (ht : t % 2 = 1) :
    (f3C c b * ((t : ℕ) : ZW)).re % 2 = 1 ∧ (f3C c b * ((t : ℕ) : ZW)).im % 2 = 0 := by
  have ht' : (t : ℤ) % 2 = 1 := by omega
  have hre : (f3C c b * ((t : ℕ) : ZW)).re = (f3C c b).re * t := by rw [re_mul, re_natCast, im_natCast]; ring
  have him : (f3C c b * ((t : ℕ) : ZW)).im = (f3C c b).im * t := by rw [im_mul, re_natCast, im_natCast]; ring
  rw [hre, him]
  unfold f3C
  cases k3cb c b
  · rw [if_neg (by decide), re_natCast, im_natCast]
    have h3 : ((3 ^ e3c b : ℕ) : ℤ) % 2 = 1 := by have := pow3_odd (e3c b); omega
    exact ⟨by rw [Int.mul_emod, h3, ht']; rfl, by rw [Int.zero_mul]; rfl⟩
  · rw [if_pos rfl]
    show (-1 * (t : ℤ)) % 2 = 1 ∧ (-2 * (t : ℤ)) % 2 = 0
    constructor <;> omega

section RouteD

variable {a m : ℕ} (ha : a = 1 ∨ a = 2) (hm : 0 < m) (h2 : m % 2 = 1) (h3 : m % 3 ≠ 0)

theorem DCS_natAbs (a j m : ℕ) : (DCS a j m).natAbs = 2 ^ (2 * (a - 1)) * (3 ^ v3E j * (m * m)) := by
  unfold DCS; rw [natAbs_two_powP2, ECS_natAbs]

include hm in
theorem DCS_ne (a j : ℕ) : DCS a j m ≠ 0 := fun h => by
  have := DCS_natAbs a j m
  rw [h] at this
  have h0 : 0 < 2 ^ (2 * (a - 1)) * (3 ^ v3E j * (m * m)) :=
    Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos hm hm))
  rw [← this] at h0
  exact absurd h0 (by decide)

include ha h2 in
theorem e2_DCS (j : ℕ) : e2 (DCS a j m) = 1 := by
  unfold DCS
  rw [e2_pow _ (ECS_odd h2 j), if_neg (by omega), if_neg (by rw [ECS_mod4 h2 j]; decide)]
  rcases ha with rfl | rfl <;> rfl

include h2 in
theorem cl_DCS (j : ℕ) : cl3 (DCS a j m) = 0 ∧ cl5 (DCS a j m) = 0 := by
  unfold DCS
  rw [cl3_pow _ (ECS_odd h2 j), cl5_pow _ (ECS_odd h2 j), if_neg (by rw [ECS_mod4 h2 j]; decide)]
  constructor <;> omega

theorem DCS_natAbs3 (a j m : ℕ) : (DCS a j m).natAbs = 3 ^ v3E j * (2 ^ (2 * (a - 1)) * (m * m)) := by
  rw [DCS_natAbs]; ring

theorem pow2_mod3 : ∀ k : ℕ, (2 ^ k) % 3 ≠ 0
  | 0 => by decide
  | k + 1 => by
    have := pow2_mod3 k
    rw [pow_succ, Nat.mul_mod]
    rcases Nat.lt_or_ge (2 ^ k % 3) 2 with h | h
    · rw [show 2 ^ k % 3 = 1 by omega]; decide
    · rw [show 2 ^ k % 3 = 2 by have := Nat.mod_lt (2 ^ k) (show 3 > 0 by decide); omega]; decide

include hm h3 in
theorem k3v_DCS (j : ℕ) : k3v (DCS a j m) = bCS j := by
  unfold k3v bCS
  rw [DCS_natAbs3, v3N_eq (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos hm hm))
    (mod3_mul (pow2_mod3 _) (mod3_mul h3 h3))]

include ha hm h3 in
theorem k3c_DCS (j : ℕ) : k3c (DCS a j m) = cCS a m := by
  unfold k3c cCS
  rw [DCS_natAbs3, r3N_eq (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.mul_pos hm hm))
    (mod3_mul (pow2_mod3 _) (mod3_mul h3 h3))]
  rcases ha with rfl | rfl
  · congr 2; push_cast; ring
  · congr 2; push_cast; ring

include hm h2 h3 in
theorem tcond_DCS (j : ℕ) : tcond (DCS a j m).natAbs = tcond m := by
  rw [DCS_natAbs, tcond_23 (Nat.mul_pos hm hm) (mm_odd h2) (mod3_mul h3 h3) (2 * (a - 1)) (v3E j), tcond_sq m hm]

include hm in
theorem sf6_DCS (hcf : ∀ l, IsPrime l → ¬ l ^ 3 ∣ m) (j : ℕ) : SF6 (DCS a j m).natAbs := by
  rw [DCS_natAbs, ← Nat.mul_assoc]; exact sf6_sq hm (fun l hl hd => lt5_of_dvd23 hl hd) hcf

include ha hm h3 in
theorem cls_DCS (j : ℕ) : s3 (DCS a j m) = s3C (cCS a m) (bCS j) ∧ f3 (DCS a j m) = f3C (cCS a m) (bCS j) ∧
    k3 (DCS a j m) = k3cb (cCS a m) (bCS j) ∧ e3 (DCS a j m) = e3c (bCS j) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold s3; rw [k3c_DCS ha hm h3, k3v_DCS hm h3]
  · unfold f3; rw [k3c_DCS ha hm h3, k3v_DCS hm h3]
  · unfold k3; rw [k3c_DCS ha hm h3, k3v_DCS hm h3]
  · unfold e3; rw [k3v_DCS hm h3]

include ha hm h2 h3

/-- **The root number of `x³ + y³ = 2^a 3^j m` (`a = 1, 2`) from the local data**:
`s₃ λ₂(f₃ t) λ₃(2t) λ_T(f₃) = s₃(c, b) · 1 · χ₋₃(2 tcond m) · 1 = rootCS a j m`. -/
theorem epsD_CS (j : ℕ) :
    s3 (DCS a j m) * lam2 (DCS a j m) (f3 (DCS a j m) * tW (DCS a j m)) *
      lam3 (DCS a j m) (((2 ^ e2 (DCS a j m) : ℕ) : ZW) * tW (DCS a j m)) * lamTm (DCS a j m) (f3 (DCS a j m)) =
      ((rootCS a j m : ℤ) : ZW) := by
  obtain ⟨hs, hf, -, -⟩ := cls_DCS ha hm h3 j
  have hD := DCS_ne hm a j
  have ht : tW (DCS a j m) = ((tcond m : ℕ) : ZW) := by
    show ((tcond (DCS a j m).natAbs : ℕ) : ZW) = _; rw [tcond_DCS hm h2 h3]
  have hpar := f3C_par (cCS a m) (bCS j) (tcond_mod2 m)
  have hl2 : lam2 (DCS a j m) (f3 (DCS a j m) * tW (DCS a j m)) = 1 := by
    rw [hf, ht]
    exact lam2_odd_one hD (cl_DCS h2 j).1 (cl_DCS h2 j).2 hpar.1 hpar.2
  have hl3 : lam3 (DCS a j m) (((2 ^ e2 (DCS a j m) : ℕ) : ZW) * tW (DCS a j m)) =
      chi3W ((2 * tcond m : ℕ) : ℤ) := by
    rw [e2_DCS ha h2, ht, lam3_eq hD, k3c_DCS ha hm h3, k3v_DCS hm h3,
      show ((2 ^ 1 : ℕ) : ZW) * ((tcond m : ℕ) : ZW) = ((((2 * tcond m : ℕ)) : ℤ) : ZW) by push_cast; ring]
    exact lam3c_int (cCS_lt a m) (bCS_lt j) (fun h => tcond_mod3 m (by push_cast at h; omega))
  have hlt : lamTm (DCS a j m) (f3 (DCS a j m)) = 1 := by
    rw [hf]
    exact lamTm_f3C (u := 2 ^ (2 * (a - 1)) * 3 ^ v3E j) (by rw [DCS_natAbs]; ring)
      (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide))) hm (fun l hl hd => lt5_of_dvd23 hl hd) _ _
  rw [hs, hl2, hl3, hlt]
  unfold rootCS
  have ha0 : a ≠ 0 := by rcases ha with rfl | rfl <;> decide
  rw [if_neg ha0, Int.cast_mul, s3Z_cast, chi3Z_cast]
  ring

/-- **The box modulus**: `2^{e₂} 3^{e₃} tcond|D| = QCS a j m`. -/
theorem QD_DCS (j : ℕ) : 2 ^ e2 (DCS a j m) * (3 ^ e3 (DCS a j m) * tcond (DCS a j m).natAbs) = QCS a j m := by
  have ha0 : a ≠ 0 := by rcases ha with rfl | rfl <;> decide
  unfold QCS
  rw [e2_DCS ha h2, (cls_DCS ha hm h3 j).2.2.2, tcond_DCS hm h2 h3, if_neg ha0, pow_one]

end RouteD

/-! ## 6. Primes -/

/-- **The root number of `x³ + y³ = p`**, `p ≥ 5` prime: `+1` for `p ≡ 1, 2, 5 (mod 9)`, `−1` for
`p ≡ 4, 7, 8`; the conductor `9p²` for `p ≡ 2, 7` and `27p²` otherwise. -/
theorem rootCS_prime {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p) :
    rootCS 0 0 p = (if p % 9 = 1 ∨ p % 9 = 2 ∨ p % 9 = 5 then 1 else -1) ∧
    condCS 0 0 p = (if p % 9 = 2 ∨ p % 9 = 7 then 9 * p ^ 2 else 27 * p ^ 2) := by
  have ht : tcond p = p := by
    have h := tcond_peel (n := p) (l := p) (e := 1) (m := 1) (by omega)
      (lf_eq (by omega) (by omega) (dvd_refl p) (small_ndvd_p1 hp)) (le_refl 1) (by ring)
      (fun h => by have := Nat.le_of_dvd (by decide) h; omega) (by decide)
    rw [h, if_pos h5, tcond_one, Nat.mul_one]
  have hp2 : p % 2 = 1 := prime_odd hp (by omega)
  have hp3 : p % 3 ≠ 0 := fun h => by
    rcases hp.2 3 (Nat.dvd_of_mod_eq_zero h) with e | e <;> omega
  have hc : cCS 0 p = e9 ((p * p : ℕ) : ℤ) % 3 := by unfold cCS; rw [pow_zero, Nat.one_mul]
  have hr : p % 9 < 9 := Nat.mod_lt _ (by decide)
  have he : e9 ((p * p : ℕ) : ℤ) = e9 (((p % 9) * (p % 9) % 9 : ℕ) : ℤ) := by
    have hN : (p * p) % 9 = ((p % 9) * (p % 9) % 9) % 9 := by rw [Nat.mod_mod, ← Nat.mul_mod]
    generalize p * p = X at hN ⊢
    generalize (p % 9) * (p % 9) % 9 = Y at hN ⊢
    have hZ : (X : ℤ) % 9 = (Y : ℤ) % 9 := by omega
    unfold e9; rw [hZ]
  have hpq : ((p : ℕ) : ℤ) % 3 = ((p % 9 : ℕ) : ℤ) % 3 := by push_cast; omega
  unfold rootCS condCS QCS
  rw [hc, he, ht, if_pos rfl, Nat.one_mul, Nat.one_mul, show bCS 0 = 0 from rfl,
    show e3c 0 = 1 from rfl, pow_one]
  unfold chi3Z
  rw [hpq]
  generalize hR : p % 9 = r at hr hp3 ⊢
  have hp3' : r % 3 ≠ 0 := by rw [← hR]; intro h; exact hp3 (by omega)
  have key : ∀ r, r < 9 → r % 3 ≠ 0 →
      s3Z (e9 ((r * r % 9 : ℕ) : ℤ) % 3) 0 * (if ((r : ℕ) : ℤ) % 3 = 1 then 1 else -1) =
        (if r = 1 ∨ r = 2 ∨ r = 5 then 1 else -1) ∧
      (k3cb (e9 ((r * r % 9 : ℕ) : ℤ) % 3) 0 = true ↔ (r = 2 ∨ r = 7)) := by decide +kernel
  obtain ⟨k1, k2⟩ := key r hr hp3'
  refine ⟨k1, ?_⟩
  by_cases h27 : r = 2 ∨ r = 7
  · rw [if_pos (k2.2 h27), if_pos h27]; ring
  · rw [if_neg (fun h => h27 (k2.1 h)), if_neg h27]; ring

end TDLean.Millennium.BSD.SX.CS.AD

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.epsX_CS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.epsX_CS

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.epsD_CS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.epsD_CS

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.QX_ECS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.QX_ECS

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.QD_DCS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.QD_DCS

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.cls_ECS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.cls_ECS

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.cls_DCS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.cls_DCS

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.e2_DCS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.e2_DCS

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.sf6_ECS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.sf6_ECS

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.sf6_DCS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.sf6_DCS

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.ECS_mod4' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.ECS_mod4

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.rootCS_prime' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.rootCS_prime

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.rootCS_val' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.rootCS_val

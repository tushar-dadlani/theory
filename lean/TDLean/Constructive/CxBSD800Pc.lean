/-
  TDLean.Constructive.CxBSD800Pc -- **BSD-800: the χ₅-twist of the lattice terms of `y² = x³ − x` as a sum of
  products** (theta transformation of `y² = x³ − 25x`, Cremona 800, step 1).

  UNCONDITIONAL. The twist `χ₅(n)` of the 32a2 theta series is not a product in the lattice coordinates, but over
  `𝔽₅` it is a combination of products of `1`, `δ₀` and `χ₅` (`Cx.w5d`, `Cx.w5c`, via `Cx.res5`):
  * `Cx.w5_idG`: `−2χ₅(A² + B²) = 1 − 3δ(A) − 3δ(B) + 5δ(A)δ(B) + χ₅(A)χ₅(B)`;
  * `Cx.w5_idF`, `Cx.w5_idF'`: `−2χ₅(8n² + 2M²) = −1 + 3δ(M) + 3δ(n) − 5δ(M)δ(n) + χ₅(M)χ₅(n)` (both orders);
  (finitely many decidable checks over residues). Generic tools for two-sided sums:
  * `Cx.zdw`: a weight `|z| ≤ 1` keeps a two-sided domination;
  * **`Cx.bzs_lin5`**: `Σ_n Σ_i c_i f_i(n) = Σ_i c_i Σ_n f_i(n)` (five terms);
  * **`Cx.bzs2_five`**: an iterated sum `Σ_b Σ_a t(a, b)` with `t(a, b) = Σ_{i ≤ 5} k_i u_i(b) v_i(a)` is
    `Σ_i k_i (Σ u_i)(Σ v_i)`;
  * the weighted lattice series `Cx.latGw`, `Cx.latHw`, `Cx.latSw`, `Cx.latAw` and their folds onto one-sided
    series for even weights (`Cx.fold_Gw`, `Cx.fold_Hw`, `Cx.fold_Sw`, `Cx.fold_Aw`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBSDTh8
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Residues mod 5 -/

/-- `x mod 5 ∈ [0, 5)`. -/
def res5 (x : Int) : Nat := (x % 5).toNat

/-- `χ₅(x)`. -/
def w5c (x : Int) : Int := chi5v (res5 x)

/-- `δ₀(x mod 5)`. -/
def w5d (x : Int) : Int := if res5 x = 0 then 1 else 0

theorem res5_lt (x : Int) : res5 x < 5 := by unfold res5; omega

theorem res5_add (a b : Int) : res5 (a + b) = (res5 a + res5 b) % 5 := by unfold res5; omega

theorem res5_neg (a : Int) : res5 (-a) = (4 * res5 a) % 5 := by unfold res5; omega

theorem res5_mul (a b : Int) : res5 (a * b) = (res5 a * res5 b) % 5 := by
  unfold res5
  rw [Int.mul_emod]
  have h1 : 0 ≤ a % 5 := Int.emod_nonneg _ (by decide)
  have h2 : 0 ≤ b % 5 := Int.emod_nonneg _ (by decide)
  have e : a % 5 * (b % 5) = (((a % 5).toNat * (b % 5).toNat : Nat) : Int) := by
    rw [Int.natCast_mul, Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2]
  rw [e]
  generalize (a % 5).toNat * (b % 5).toNat = n
  omega

theorem w5c_neg (x : Int) : w5c (-x) = w5c x := by
  unfold w5c; rw [res5_neg]; exact chi5_even _ (res5_lt x)

theorem w5d_neg (x : Int) : w5d (-x) = w5d x := by
  unfold w5d; rw [res5_neg]
  have h := res5_lt x
  generalize res5 x = r at h ⊢
  revert r; decide

theorem w5c_bd (x : Int) : -1 ≤ w5c x ∧ w5c x ≤ 1 := by
  unfold w5c
  have h := res5_lt x
  generalize res5 x = r at h ⊢
  revert r; decide

theorem w5d_bd (x : Int) : -1 ≤ w5d x ∧ w5d x ≤ 1 := by
  unfold w5d
  have h := res5_lt x
  generalize res5 x = r at h ⊢
  revert r; decide

/-- **The twist on the `G`-side**: `−2χ₅(A² + B²) = 1 − 3δ(A) − 3δ(B) + 5δ(A)δ(B) + χ₅(A)χ₅(B)`. -/
theorem w5_idG (A B : Int) :
    2 * -w5c (A * A + B * B) = 1 - 3 * w5d A - 3 * w5d B + 5 * (w5d A * w5d B) + w5c A * w5c B := by
  unfold w5c w5d
  rw [res5_add, res5_mul, res5_mul]
  have hA := res5_lt A
  have hB := res5_lt B
  generalize res5 A = r at hA ⊢
  generalize res5 B = s at hB ⊢
  revert r; revert s; decide

/-- **The twist on the `F`-side**: `−2χ₅(8n² + 2M²) = −1 + 3δ(M) + 3δ(n) − 5δ(M)δ(n) + χ₅(M)χ₅(n)`. -/
theorem w5_idF (n M : Int) :
    2 * -w5c (8 * (n * n) + 2 * (M * M)) =
      -1 + 3 * w5d M + 3 * w5d n - 5 * (w5d M * w5d n) + w5c M * w5c n := by
  unfold w5c w5d
  rw [res5_add, res5_mul, res5_mul, res5_mul, res5_mul]
  have hA := res5_lt n
  have hB := res5_lt M
  generalize res5 n = r at hA ⊢
  generalize res5 M = s at hB ⊢
  revert r; revert s; decide

theorem w5_idF' (M c : Int) :
    2 * -w5c (2 * (M * M) + 8 * (c * c)) =
      -1 + 3 * w5d M + 3 * w5d c - 5 * (w5d M * w5d c) + w5c M * w5c c := by
  rw [Int.add_comm]; exact w5_idF c M

/-- The twist `φ(N) = −χ₅(N)` (`= χ₅(N/2)` for even `N`). -/
abbrev phi5 (N : Int) : Int := -w5c N

theorem phi5_bd (N : Int) : -1 ≤ phi5 N ∧ phi5 N ≤ 1 := by
  have := w5c_bd N; unfold phi5; constructor <;> omega

/-! ## Weighted dominations and linear combinations -/

theorem zdw {g : Int → Cx} {K j : Nat} (z : Int → Int) (hz : ∀ n, -1 ≤ z n ∧ z n ≤ 1) (h : BZD g K j) :
    BZD (fun n => ofZ (z n) * g n) K j := fun n =>
  R.le_trans (norm_mul_le_of (ofZ_le1 (hz n).1 (hz n).2)) (R.le_trans (R.mul_le_mul_left'
    (R.ofQ_le (ofInt_nonneg _)) (h n))
    (R.le_of_eqv (RE.eqv [bRp j (zi n)]
      (e1 := .mul (.const (mq 1)) (.mul (.const (mq K)) (.var 0))) (e2 := .mul (.const (mq K)) (.var 0))
      fun v => by qringc)))

theorem add5_respects {a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 : Cx} (e1 : Eqv a1 b1) (e2 : Eqv a2 b2) (e3 : Eqv a3 b3)
    (e4 : Eqv a4 b4) (e5 : Eqv a5 b5) : Eqv (a1 + a2 + a3 + a4 + a5) (b1 + b2 + b3 + b4 + b5) :=
  add_respects (add_respects (add_respects (add_respects e1 e2) e3) e4) e5

/-- **Five-term linearity**: `Σ_n Σ_i c_i f_i(n) = Σ_i c_i Σ_n f_i(n)`. -/
theorem bzs_lin5 {g f1 f2 f3 f4 f5 : Int → Cx} {K j K1 K2 K3 K4 K5 : Nat} (hg : BZD g K j)
    (h1 : BZD f1 K1 0) (h2 : BZD f2 K2 0) (h3 : BZD f3 K3 0) (h4 : BZD f4 K4 0) (h5 : BZD f5 K5 0)
    (c1 c2 c3 c4 c5 : Cx)
    (e : ∀ n, Eqv (g n) (c1 * f1 n + c2 * f2 n + c3 * f3 n + c4 * f4 n + c5 * f5 n)) :
    Eqv (bzs g hg) (c1 * bzs f1 h1 + c2 * bzs f2 h2 + c3 * bzs f3 h3 + c4 * bzs f4 h4 + c5 * bzs f5 h5) := by
  have d1 := zd_cmul c1 h1
  have d2 := zd_cmul c2 h2
  have d3 := zd_cmul c3 h3
  have d4 := zd_cmul c4 h4
  have d5 := zd_cmul c5 h5
  have d12 := zd_add d1 d2
  have d123 := zd_add d12 d3
  have d1234 := zd_add d123 d4
  have d12345 := zd_add d1234 d5
  refine eqv_trans (bzs_congr hg d12345 e) ?_
  refine eqv_trans (bzs_add d1234 d5 d12345) (add_respects ?_ (bzs_cmul c5 h5 d5))
  refine eqv_trans (bzs_add d123 d4 d1234) (add_respects ?_ (bzs_cmul c4 h4 d4))
  refine eqv_trans (bzs_add d12 d3 d123) (add_respects ?_ (bzs_cmul c3 h3 d3))
  exact eqv_trans (bzs_add d1 d2 d12) (add_respects (bzs_cmul c1 h1 d1) (bzs_cmul c2 h2 d2))

theorem kuv_alg (k u V : Cx) : Eqv (k * (u * V)) ((k * u) * V) := eqv_symm (mul_assoc _ _ _)

theorem kVu_alg (k u V : Cx) : Eqv ((k * u) * V) ((k * V) * u) :=
  CE.eqv [k, u, V] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.mul (.var 0) (.var 2)) (.var 1))
    (fun v => by cering) (fun v => by cering)

theorem kVU_alg (k U V : Cx) : Eqv ((k * V) * U) (k * (U * V)) :=
  CE.eqv [k, U, V] (e1 := .mul (.mul (.var 0) (.var 2)) (.var 1)) (e2 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (fun v => by cering) (fun v => by cering)

/-- **Iterated sums of five products**: `Σ_b Σ_a Σ_i k_i u_i(b) v_i(a) = Σ_i k_i (Σ u_i)(Σ v_i)`. -/
theorem bzs2_five {t : Int → Int → Cx} {u1 u2 u3 u4 u5 v1 v2 v3 v4 v5 : Int → Cx} {Kr jr : Int → Nat}
    {Ko jo U1 U2 U3 U4 U5 V1 V2 V3 V4 V5 : Nat}
    (hr : ∀ b, BZD (fun a => t a b) (Kr b) (jr b)) (ho : BZD (fun b => bzs (fun a => t a b) (hr b)) Ko jo)
    (hu1 : BZD u1 U1 0) (hu2 : BZD u2 U2 0) (hu3 : BZD u3 U3 0) (hu4 : BZD u4 U4 0) (hu5 : BZD u5 U5 0)
    (hv1 : BZD v1 V1 0) (hv2 : BZD v2 V2 0) (hv3 : BZD v3 V3 0) (hv4 : BZD v4 V4 0) (hv5 : BZD v5 V5 0)
    (k1 k2 k3 k4 k5 : Cx)
    (e : ∀ a b, Eqv (t a b) (k1 * (u1 b * v1 a) + k2 * (u2 b * v2 a) + k3 * (u3 b * v3 a) +
      k4 * (u4 b * v4 a) + k5 * (u5 b * v5 a))) :
    Eqv (bzs _ ho) (k1 * (bzs u1 hu1 * bzs v1 hv1) + k2 * (bzs u2 hu2 * bzs v2 hv2) +
      k3 * (bzs u3 hu3 * bzs v3 hv3) + k4 * (bzs u4 hu4 * bzs v4 hv4) + k5 * (bzs u5 hu5 * bzs v5 hv5)) := by
  have inner : ∀ b, Eqv (bzs (fun a => t a b) (hr b))
      ((k1 * bzs v1 hv1) * u1 b + (k2 * bzs v2 hv2) * u2 b + (k3 * bzs v3 hv3) * u3 b +
        (k4 * bzs v4 hv4) * u4 b + (k5 * bzs v5 hv5) * u5 b) := fun b =>
    eqv_trans (bzs_lin5 (hr b) hv1 hv2 hv3 hv4 hv5 (k1 * u1 b) (k2 * u2 b) (k3 * u3 b) (k4 * u4 b) (k5 * u5 b)
      fun a => eqv_trans (e a b) (add5_respects (kuv_alg _ _ _) (kuv_alg _ _ _) (kuv_alg _ _ _) (kuv_alg _ _ _)
        (kuv_alg _ _ _)))
      (add5_respects (kVu_alg _ _ _) (kVu_alg _ _ _) (kVu_alg _ _ _) (kVu_alg _ _ _) (kVu_alg _ _ _))
  exact eqv_trans (bzs_lin5 ho hu1 hu2 hu3 hu4 hu5 _ _ _ _ _ inner)
    (add5_respects (kVU_alg _ _ _) (kVU_alg _ _ _) (kVU_alg _ _ _) (kVU_alg _ _ _) (kVU_alg _ _ _))

/-! ## Weighted lattice series -/

/-- `w(2a+1) q^{(2a+1)²}`. -/
abbrev latGw (w : Int → Int) (y : R) (a : Int) : Cx := ofZ (w (2 * a + 1)) * latG y a
/-- `w(2b+1) (−1)^b (2b+1) q^{(2b+1)²}`. -/
abbrev latHw (w : Int → Int) (y : R) (b : Int) : Cx := ofZ (w (2 * b + 1)) * latH y b
/-- `w(2c+1) (−1)^c (2c+1) q^{2(2c+1)²}`. -/
abbrev latSw (w : Int → Int) (y : R) (c : Int) : Cx := ofZ (w (2 * c + 1)) * latS y c
/-- `w(n) (−1)^n q^{8n²}`. -/
abbrev latAw (w : Int → Int) (y : R) (n : Int) : Cx := ofZ (w n) * latA y n

theorem negSucc_odd (m : Nat) : 2 * Int.negSucc m + 1 = -(2 * (m : Int) + 1) := by omega

section Fold

variable (w : Int → Int) (hw : ∀ x, w (-x) = w x) {y : R}

include hw in
theorem fold_Gw {K j : Nat} (h : BZD (latGw w y) K j) :
    Eqv (bzs _ h) (ofR (R.ofQ 2) * dLim (fun m : Nat => latGw w y (m : Int)) (fun m => h (m : Int))) :=
  bzs_even1 _ fun m => by
    show Eqv (ofZ (w (2 * Int.negSucc m + 1)) * gq y ((2 * Int.negSucc m + 1) * (2 * Int.negSucc m + 1))) _
    rw [negSucc_odd, hw]
    exact mul_respects (eqv_refl _) (gq_congr y (by iring))

include hw in
theorem fold_Hw {K j : Nat} (h : BZD (latHw w y) K j) :
    Eqv (bzs _ h) (ofR (R.ofQ 2) * dLim (fun m : Nat => latHw w y (m : Int)) (fun m => h (m : Int))) :=
  bzs_even1 _ fun m => by
    show Eqv (ofZ (w (2 * Int.negSucc m + 1)) * (ofZ (bsgn (Int.negSucc m) * (2 * Int.negSucc m + 1)) *
      gq y ((2 * Int.negSucc m + 1) * (2 * Int.negSucc m + 1)))) _
    rw [negSucc_odd, hw, bsgn_negSucc,
      show -bsgn (m : Int) * -(2 * (m : Int) + 1) = bsgn (m : Int) * (2 * (m : Int) + 1) by iring]
    exact mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (gq_congr y (by iring)))

include hw in
theorem fold_Sw {K j : Nat} (h : BZD (latSw w y) K j) :
    Eqv (bzs _ h) (ofR (R.ofQ 2) * dLim (fun m : Nat => latSw w y (m : Int)) (fun m => h (m : Int))) :=
  bzs_even1 _ fun m => by
    show Eqv (ofZ (w (2 * Int.negSucc m + 1)) * (ofZ (bsgn (Int.negSucc m) * (2 * Int.negSucc m + 1)) *
      gq y (2 * ((2 * Int.negSucc m + 1) * (2 * Int.negSucc m + 1))))) _
    rw [negSucc_odd, hw, bsgn_negSucc,
      show -bsgn (m : Int) * -(2 * (m : Int) + 1) = bsgn (m : Int) * (2 * (m : Int) + 1) by iring]
    exact mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (gq_congr y (by iring)))

include hw in
theorem fold_Aw {K j K1 j1 : Nat} (h : BZD (latAw w y) K j)
    (h1 : DBound (fun m : Nat => latAw w y ((m + 1 : Nat) : Int)) K1 j1) :
    Eqv (bzs _ h) (latAw w y ((0 : Nat) : Int) + ofR (R.ofQ 2) * dLim _ h1) :=
  bzs_even0 _ (fun m => by
    show Eqv (ofZ (w (Int.negSucc m)) * (ofZ (bsgn (Int.negSucc m)) * gq y (8 * (Int.negSucc m * Int.negSucc m)))) _
    rw [show Int.negSucc m = -(((m + 1 : Nat) : Int)) by omega, hw, bsg_neg]
    exact mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (gq_congr y (by iring)))) h1

end Fold

end Cx

end TDLean.Constructive

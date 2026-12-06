import TDLean.Millennium.HeckeC3TorU
import TDLean.Millennium.HeckeC3FOff
import TDLean.Millennium.HeckeC3TorsorApart
import TDLean.Millennium.HeckeC3Label

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

/-!
# PairCong consolidation L3.1 (label arithmetic): `FOff`, `UApart`, `hconj`, `hfrob` for route C

`docs/paircong_consolidation.md` §7, §8 (rows L3.1–L3.3). `HeckeC3TorU.RouteC.torAct_u` is conditional on
an `FOff` datum and on `RouteCHyp` (fields `hap`, `L`, `hL`, `hconj`, `hfrob`). This file discharges
everything except the ladder elements `L`/`hL`:

* **`foff_of_data`**: `HeckeC3FOff.FOffData P` (roots on the transversal `1 ≤ g₁ ≤ P`, `1 ≤ g₂ ≤ 2P`, in
  the form `uO x = (1 − D x²)/4`) ⟹ `RouteC.FOff` (roots at **all** labels `0 < x, y < p`, in the form
  `uOf`). Labels with `x > P` are normalised by `x₀(−v) = x₀(v)` (`xv_neg_nat`, two steps of
  `hXsig_torOrbitB`); degree `m + 1 = P²`.
* **`uapart`** (`UApart`): `u_O − u_O' = −D(x_O − x_O')(x_O + x_O')/4`; `x_O − x_O'` is apart by
  `xv_apart` after normalising both labels (`xv_apartK`), and `x_O + x_O' = x_O − x_{σO'}`
  (`xv_step`, `σ = [i]` on labels) is apart because `O` and `σO'` lie in different `±`-classes.
* **`hconj`**: from `wlab_conj` (`c(w_O) = −i w_{Ō}`) one gets `conj(x_O²) = x_{Ō}²` (`xsq_conj`), and
  `HeckeC3GoodU.conj_u` gives `D·conj u(Ō) = i + D̄·u(O)`.
* **`hfrob`**: `φ = [1+i]` is the class of `(1 − r, 1 + r)` (`phi_eq`); this label relabelling has
  `γ̄ = 1 + i`, i.e. `(a, b) = (1, 1)` in `wlab_relabel`, so `emMul i (x₀, 1) 1 1 = em1i i (x₀, 1)`, and
  `HeckeC3GoodU.mul1i_u` gives `u'(1 − 4u) = u(u − 1 + i)`.
* **`routeCHyp_of`**: `RouteCHyp` from `L`, `hL` alone; **`torAct_lab`**: `torAct_u` from
  `FOffData`, `L`, `hL`.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.HeckeC3RouteCLab

open TDLean.Constructive (CxQ)
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.TorsorAlg (Fev)
open TDLean.Millennium.HeckeC3Unram (TorAct)
open TDLean.Millennium.HeckeC3OddLoc (OL)
open TDLean.Millennium.HeckeC3PolyQuot (AF)
open TDLean.Millennium.HeckeC3Frob (presOL)
open TDLean.Millennium.HeckeC3Cx (Per2 hXsig_torOrbitB)
open TDLean.Millennium.HeckeC3Digit (tP obB)
open TDLean.Millennium.HeckeC3TorsorRoots (xv)
open TDLean.Millennium.HeckeC3GroupG (K K_val K_sub K_dom K_one_ne K_two_ne K_ne_zero rho_sq Un G phi phiU
  phi_unit unit_ne rel0 rho_ne_one Rel enumG)
open TDLean.Millennium.HeckeC3TorU.RouteC
open TDLean.Millennium.HeckeC3Conj (cjQ cjQ_mul cjQ_add cjQ_sub cjQ_one cjQ_i cjQ_pow cjQ_natCast)
open TDLean.Millennium.HeckeC3FOff (FOffData)
open TDLean.Millennium.HeckeC5Assembly (cxqHalfI wlab)
open TDLean.Constructive.EllGoodModel (Dt)

/-! ## 0. Small facts in `𝔽_p` and `CxQ` -/

theorem val_cast {P x : ℕ} (hx : x < 2 * P + 1) : ((x : K P)).val = x := ZMod.val_natCast_of_lt hx

theorem val_pos_of_ne {P : ℕ} {a : K P} (ha : a ≠ 0) : 0 < a.val := by
  rcases Nat.eq_zero_or_pos a.val with h0 | h0
  · exact absurd (by rw [← K_val P a, h0, Nat.cast_zero]) ha
  · exact h0

theorem val_le {P : ℕ} (a : K P) : a.val ≤ 2 * P := Nat.le_of_lt_succ (ZMod.val_lt a)

theorem eq_of_val {P : ℕ} {a b : K P} (h : a.val = b.val) : a = b := by
  rw [← K_val P a, ← K_val P b, h]

theorem pp_succ {P : ℕ} (hP : 1 ≤ P) : P * P = P * P - 1 + 1 := by
  have h := Nat.mul_pos hP hP
  generalize P * P = n at *
  omega

theorem sub_lt_p {P x : ℕ} (hx0 : 0 < x) (hx : x < 2 * P + 1) : 2 * P + 1 - x < 2 * P + 1 := by omega

/-- `(−a).val = p − a.val` for `a ≠ 0` -/
theorem val_neg {P : ℕ} {a : K P} (ha : a ≠ 0) : (-a).val = 2 * P + 1 - a.val := by
  have e : -a = ((2 * P + 1 - a.val : ℕ) : K P) := by
    rw [K_sub (Nat.le_of_lt (ZMod.val_lt a)), K_val]
  rw [e, val_cast (sub_lt_p (val_pos_of_ne ha) (ZMod.val_lt a))]

theorem four_uOf (x : CxQ) : 4 * uOf x = 1 - Dt CxQ.i * x * x := by
  unfold uOf
  linear_combination (1 - Dt CxQ.i * x * x) * TDLean.Millennium.HeckeC3EDS.four_inv

theorem uOf_eq_uO (x : CxQ) : uOf x = TDLean.Millennium.HeckeC3EDS.uO x := by
  unfold uOf TDLean.Millennium.HeckeC3EDS.uO; ring

theorem cjQ_two : cjQ 2 = 2 := by rw [← one_add_one_eq_two, cjQ_add, cjQ_one]

theorem cjQ_four : cjQ 4 = 4 := by
  have h := cjQ_natCast 4
  rwa [Nat.cast_ofNat] at h

theorem cjQ_D : cjQ (Dt CxQ.i) = 1 - 2 * CxQ.i := by
  unfold Dt
  rw [cjQ_add, cjQ_one, cjQ_mul, cjQ_two, cjQ_i]; ring

section lab

variable {P r : ℕ} (hp : IsPrime (2 * P + 1)) (hP : 1 ≤ P)
  (hm : ((2 * P + 1 : ℕ) : ℤ) = 4 * ((P / 2 : ℕ) : ℤ) + 1) (hr' : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1)
  (h2k : Per2 P P (tP P)) (hrp : r < 2 * P + 1)

include hp hP hr' in
theorem r_ne : (r : K P) ≠ 0 := by
  have h := rpow_ne hp hP hr' 1
  rwa [pow_one] at h

include hp hP hr' in
theorem mul_ne {a b : K P} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := fun h => by
  rcases K_dom P hp h with h1 | h1
  · exact ha h1
  · exact hb h1

/-! ## 1. Signs of labels: `x₀(σv) = −x₀(v)`, `x₀(−v) = x₀(v)` -/

include hp hrp in
/-- one step of `[i]` on labels: `x₀(r a, −r b) = −x₀(a, b)` -/
theorem xv_step {a : K P} (b : K P) (ha : a ≠ 0) :
    xv P r hP hm hr' h2k (((r : K P) * a).val, ((-(r : K P)) * b).val) = -xv P r hP hm hr' h2k (a.val, b.val) := by
  rw [lab_r, lab_nr hrp]
  have hx : a.val ≠ 0 := Nat.pos_iff_ne_zero.mp (val_pos_of_ne ha)
  have hX := hXsig_torOrbitB P r hP hp hrp (by rw [pow_two]; exact hr') _ hm P hP (tP P) h2k a.val b.val
    (ZMod.val_lt a) (ZMod.val_lt b) (Or.inl hx)
  exact hX

include hp hrp in
/-- `x₀(−a, −b) = x₀(a, b)` -/
theorem xv_neg {a : K P} (b : K P) (ha : a ≠ 0) :
    xv P r hP hm hr' h2k ((-a).val, (-b).val) = xv P r hP hm hr' h2k (a.val, b.val) := by
  have hρ := rho_sq P hr'
  have e1 : -a = (r : K P) * ((r : K P) * a) := by linear_combination (-a) * hρ
  have e2 : -b = (-(r : K P)) * ((-(r : K P)) * b) := by linear_combination (-b) * hρ
  rw [e1, e2, xv_step hp hP hm hr' h2k hrp _ (mul_ne hp hP hr' (r_ne hp hP hr') ha),
    xv_step hp hP hm hr' h2k hrp _ ha, neg_neg]

include hp hrp in
/-- `x₀(p − x, p − y) = x₀(x, y)` -/
theorem xv_neg_nat {x y : ℕ} (hx0 : 0 < x) (hx : x < 2 * P + 1) (hy0 : 0 < y) (hy : y < 2 * P + 1) :
    xv P r hP hm hr' h2k (2 * P + 1 - x, 2 * P + 1 - y) = xv P r hP hm hr' h2k (x, y) := by
  have h := xv_neg hp hP hm hr' h2k hrp (y : K P) (K_ne_zero P hx0 hx)
  rw [val_neg (K_ne_zero P hx0 hx), val_neg (K_ne_zero P hy0 hy), val_cast hx, val_cast hy] at h
  exact h

/-! ## 2. `FOffData ⟹ FOff` -/

theorem bnd_le {P x : ℕ} (hx : x < 2 * P + 1) : x ≤ 2 * P := by omega

theorem bnd_neg1 {P x : ℕ} (hx : x < 2 * P + 1) (h : ¬ x ≤ P) : 2 * P + 1 - x ≤ P := by omega

theorem bnd_neg2 {P x : ℕ} (hx0 : 0 < x) : 2 * P + 1 - x ≤ 2 * P := by omega

theorem bnd_neg0 {P x : ℕ} (hx : x < 2 * P + 1) : 1 ≤ 2 * P + 1 - x := by omega

include hp hrp in
/-- **the root condition at every label** from the transversal one -/
theorem root_all (Fd : FOffData P) {x y : ℕ} (hx0 : 0 < x) (hx : x < 2 * P + 1) (hy0 : 0 < y)
    (hy : y < 2 * P + 1) :
    Fev OL.toCxQ Fd.fo 1 (P * P) (uOf (xv P r hP hm hr' h2k (x, y))) = 0 := by
  rw [uOf_eq_uO]
  match Nat.decLe x P with
  | isTrue h => exact Fd.fo_root r hP hm hr' h2k hrp hx0 h hy0 (bnd_le hy)
  | isFalse h =>
    rw [← xv_neg_nat hp hP hm hr' h2k hrp hx0 hx hy0 hy]
    exact Fd.fo_root r hP hm hr' h2k hrp (bnd_neg0 hx) (bnd_neg1 hx h) (bnd_neg0 hy) (bnd_neg2 hy0)

/-- **`FOffData ⟹ FOff`**: the monic `F_off` over `ℤ₍₂₎[i]` of degree `P²` with roots at all labels -/
def foff_of_data (hp : IsPrime (2 * P + 1)) (hP : 1 ≤ P)
    (hm : ((2 * P + 1 : ℕ) : ℤ) = 4 * ((P / 2 : ℕ) : ℤ) + 1) (hr' : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1)
    (h2k : Per2 P P (tP P)) (hrp : r < 2 * P + 1) (Fd : FOffData P) : FOff P r hP hm hr' h2k where
  m := P * P - 1
  hdeg := pp_succ hP
  f := Fd.fo
  hroot x y hx0 hx hy0 hy := by
    rw [← pp_succ hP]
    exact root_all hp hP hm hr' h2k hrp Fd hx0 hx hy0 hy

theorem foff_of_data_f (Fd : FOffData P) : (foff_of_data hp hP hm hr' h2k hrp Fd).f = Fd.fo := rfl

/-! ## 3. Apartness -/

include hp in
/-- apartness for two normalised labels (`1 ≤ a.val ≤ P`) that are different -/
theorem xv_apart_core {a b a' b' : K P} (ha1 : 1 ≤ a.val) (haP : a.val ≤ P) (hb : b ≠ 0)
    (ha1' : 1 ≤ a'.val) (haP' : a'.val ≤ P) (hb' : b' ≠ 0) (hne : a = a' → b = b' → False) :
    ∃ w, (xv P r hP hm hr' h2k (a.val, b.val) - xv P r hP hm hr' h2k (a'.val, b'.val)) * w = 1 := by
  have hn : a.val ≠ a'.val ∨ b.val ≠ b'.val := by
    match decEq a.val a'.val, decEq b.val b'.val with
    | isTrue e1, isTrue e2 => exact (hne (eq_of_val e1) (eq_of_val e2)).elim
    | isFalse e1, _ => exact Or.inl e1
    | isTrue _, isFalse e2 => exact Or.inr e2
  exact TDLean.Millennium.HeckeC3TorsorApart.xv_apart hp hP hm hr' h2k ha1 haP (val_pos_of_ne hb) (val_le b)
    ha1' haP' (val_pos_of_ne hb') (val_le b') hn

theorem nrm1 {P : ℕ} {a : K P} (ha : a ≠ 0) (h : ¬ a.val ≤ P) : (-a).val ≤ P := by
  rw [val_neg ha]; exact bnd_neg1 (ZMod.val_lt a) h

theorem nrm0 {P : ℕ} {a : K P} (ha : a ≠ 0) : 1 ≤ (-a).val := by
  rw [val_neg ha]; exact bnd_neg0 (ZMod.val_lt a)

theorem neg_ne {P : ℕ} {a : K P} (ha : a ≠ 0) : -a ≠ 0 := fun h => ha (by linear_combination (-1 : K P) * h)

include hp hrp in
/-- **apartness of `x₀`-values at labels in different `±`-classes** -/
theorem xv_apartK {a b a' b' : K P} (ha : a ≠ 0) (hb : b ≠ 0) (ha' : a' ≠ 0) (hb' : b' ≠ 0)
    (h1 : a = a' → b = b' → False) (h2 : a = -a' → b = -b' → False) :
    ∃ w, (xv P r hP hm hr' h2k (a.val, b.val) - xv P r hP hm hr' h2k (a'.val, b'.val)) * w = 1 := by
  have hn := neg_ne ha
  have hn' := neg_ne ha'
  have hbn := neg_ne hb
  have hbn' := neg_ne hb'
  match Nat.decLe a.val P, Nat.decLe a'.val P with
  | isTrue e, isTrue e' =>
    exact xv_apart_core hp hP hm hr' h2k (val_pos_of_ne ha) e hb (val_pos_of_ne ha') e' hb' h1
  | isFalse e, isTrue e' =>
    rw [← xv_neg hp hP hm hr' h2k hrp b ha]
    exact xv_apart_core hp hP hm hr' h2k (nrm0 ha) (nrm1 ha e) hbn (val_pos_of_ne ha') e' hb'
      fun k1 k2 => h2 (by linear_combination (-1 : K P) * k1) (by linear_combination (-1 : K P) * k2)
  | isTrue e, isFalse e' =>
    rw [← xv_neg hp hP hm hr' h2k hrp b' ha']
    exact xv_apart_core hp hP hm hr' h2k (val_pos_of_ne ha) e hb (nrm0 ha') (nrm1 ha' e') hbn'
      fun k1 k2 => h2 k1 k2
  | isFalse e, isFalse e' =>
    rw [← xv_neg hp hP hm hr' h2k hrp b ha, ← xv_neg hp hP hm hr' h2k hrp b' ha']
    exact xv_apart_core hp hP hm hr' h2k (nrm0 ha) (nrm1 ha e) hbn (nrm0 ha') (nrm1 ha' e') hbn'
      fun k1 k2 => h1 (by linear_combination (-1 : K P) * k1) (by linear_combination (-1 : K P) * k2)

/-- `u − u' = −D(x − x')(x + x')/4` is invertible when both factors are -/
theorem uOf_apart {x x' w1 w2 : CxQ} (h1 : (x - x') * w1 = 1) (h2 : (x + x') * w2 = 1) :
    ∃ w, (uOf x - uOf x') * w = 1 := by
  have hD := TDLean.Millennium.HeckeC3TorU.Dinv_cx
  have h4 := TDLean.Millennium.HeckeC3EDS.four_inv
  refine ⟨-(OL.toCxQ TDLean.Millennium.HeckeC3TorU.Dinv * 4 * w1 * w2), ?_⟩
  unfold uOf
  linear_combination (4 * CxQ.invInt 4 * ((x - x') * w1) * ((x + x') * w2)) * hD
    + (((x - x') * w1) * ((x + x') * w2)) * h4 + ((x + x') * w2) * h1 + h2

include hp hrp in
/-- **`UApart`**: the `P²` values `u_g` are pairwise apart -/
theorem uapart : UApart hp hP hm hr' h2k hrp := by
  intro g h hgh
  obtain ⟨u, rfl⟩ := G.exists_mk g
  obtain ⟨v, rfl⟩ := G.exists_mk h
  have hρ := rho_sq P hr'
  have hua := unit_ne u.ha hP
  have hub := unit_ne u.hb hP
  have hva := unit_ne v.ha hP
  have hvb := unit_ne v.hb hP
  have hr0 := r_ne hp hP hr'
  -- `x_O − x_O'`
  obtain ⟨w1, hw1⟩ := xv_apartK hp hP hm hr' h2k hrp hua hub hva hvb
    (fun k1 k2 => hgh (G.sound (show Rel (r : K P) u v from
      ⟨0, by rw [pow_zero, one_mul, k1], by rw [pow_zero, one_mul, k2]⟩)))
    (fun k1 k2 => hgh (G.sound (show Rel (r : K P) u v from
      ⟨2, by linear_combination (-(r : K P) ^ 2) * k1 + v.a * hρ, by linear_combination (-(r : K P) ^ 2) * k2 + v.b * hρ⟩)))
  -- `x_O + x_O' = x_O − x_{σO'}`
  obtain ⟨w2, hw2⟩ := xv_apartK hp hP hm hr' h2k hrp hua hub (mul_ne hp hP hr' hr0 hva)
    (mul_ne hp hP hr' (neg_ne hr0) hvb)
    (fun k1 k2 => hgh (G.sound (show Rel (r : K P) u v from
      ⟨3, by linear_combination (-(r : K P) ^ 3) * k1 + (v.a * (1 - (r : K P) * r)) * hρ,
        by linear_combination ((r : K P) ^ 3) * k2 + (v.b * (1 - (r : K P) * r)) * hρ⟩)))
    (fun k1 k2 => hgh (G.sound (show Rel (r : K P) u v from
      ⟨1, by linear_combination (-(r : K P)) * k1 + v.a * hρ,
        by linear_combination ((r : K P)) * k2 + v.b * hρ⟩)))
  rw [xv_step hp hP hm hr' h2k hrp _ hva] at hw2
  rw [sub_neg_eq_add] at hw2
  exact uOf_apart hw1 hw2

/-! ## 4. Conjugation -/

include hp hrp in
/-- `conj(x₀(x, y)²) = x₀(y, x)²`, from N1 (`wlab_conj`) -/
theorem xsq_conj {x y : ℕ} (hx : x < 2 * P + 1) (hy : y < 2 * P + 1) (hne : x ≠ 0 ∨ y ≠ 0) :
    cjQ (xv P r hP hm hr' h2k (x, y)) * cjQ (xv P r hP hm hr' h2k (x, y))
      = xv P r hP hm hr' h2k (y, x) * xv P r hP hm hr' h2k (y, x) := by
  have hN := TDLean.Millennium.HeckeC3Conj.wlab_conj hP hp hrp hm hr' h2k hx hy hne
  have hs := (obB P r hP hm hr' h2k x y).hp cxqHalfI 0
  have ht := (obB P r hP hm hr' h2k y x).hp cxqHalfI 0
  have hsc := congrArg cjQ hs
  unfold wlab at hN
  change cjQ ((1 + CxQ.i) * (xv P r hP hm hr' h2k (x, y) ^ 2 - 1) * (obB P r hP hm hr' h2k x y).pinv cxqHalfI 0)
    = -(CxQ.i * ((1 + CxQ.i) * (xv P r hP hm hr' h2k (y, x) ^ 2 - 1) * (obB P r hP hm hr' h2k y x).pinv cxqHalfI 0)) at hN
  change (xv P r hP hm hr' h2k (x, y) ^ 2 + 1) * (obB P r hP hm hr' h2k x y).pinv cxqHalfI 0 = 1 at hs
  change (xv P r hP hm hr' h2k (y, x) ^ 2 + 1) * (obB P r hP hm hr' h2k y x).pinv cxqHalfI 0 = 1 at ht
  change cjQ ((xv P r hP hm hr' h2k (x, y) ^ 2 + 1) * (obB P r hP hm hr' h2k x y).pinv cxqHalfI 0) = cjQ 1 at hsc
  rw [cjQ_mul, cjQ_mul, cjQ_add, cjQ_sub, cjQ_one, cjQ_i, cjQ_pow] at hN
  rw [cjQ_mul, cjQ_add, cjQ_one, cjQ_pow] at hsc
  generalize cjQ (xv P r hP hm hr' h2k (x, y)) = A at hN hsc ⊢
  generalize cjQ ((obB P r hP hm hr' h2k x y).pinv cxqHalfI 0) = S at hN hsc
  generalize xv P r hP hm hr' h2k (y, x) = B at hN ht ⊢
  generalize (obB P r hP hm hr' h2k y x).pinv cxqHalfI 0 = T at hN ht
  have hi := CxQ.i_sq
  -- `(1 − i)·E = 0`, `E = (A² − 1)S − (B² − 1)T`
  have hE : (A ^ 2 - 1) * S - (B ^ 2 - 1) * T = 0 := by
    apply TDLean.Millennium.HeckeC3EDS.cxq_can2
    linear_combination (1 + CxQ.i) * hN + ((A ^ 2 - 1) * S - (CxQ.i + 2) * (B ^ 2 - 1) * T) * hi
  have h0 : A * A - B * B = 0 := by
    apply TDLean.Millennium.HeckeC3EDS.cxq_can2
    linear_combination (A ^ 2 + 1) * (B ^ 2 + 1) * hE - (A ^ 2 - 1) * (B ^ 2 + 1) * hsc
      + (B ^ 2 - 1) * (A ^ 2 + 1) * ht
  linear_combination h0

include hp hrp in
/-- **`hconj`**: `D·conj u(v̄) = i + D̄·u(v)` on `G` -/
theorem hconj (h : G P r hr') :
    Dt CxQ.i * cjQ (uG P r hp hP hm hr' h2k hrp (G.bar h))
      = CxQ.i + (1 - 2 * CxQ.i) * uG P r hp hP hm hr' h2k hrp h := by
  obtain ⟨u, rfl⟩ := G.exists_mk h
  change Dt CxQ.i * cjQ (uOf (xv P r hP hm hr' h2k (u.b.val, u.a.val)))
    = CxQ.i + (1 - 2 * CxQ.i) * uOf (xv P r hP hm hr' h2k (u.a.val, u.b.val))
  have hc := xsq_conj hp hP hm hr' h2k hrp (ZMod.val_lt u.b) (ZMod.val_lt u.a)
    (Or.inl (Nat.pos_iff_ne_zero.mp (val_pos_of_ne (unit_ne u.hb hP))))
  have k := congrArg cjQ (four_uOf (xv P r hP hm hr' h2k (u.b.val, u.a.val)))
  rw [cjQ_mul, cjQ_four, cjQ_sub, cjQ_one, cjQ_mul, cjQ_mul, cjQ_D] at k
  rw [mul_assoc (1 - 2 * CxQ.i), hc] at k
  have hv := four_uOf (xv P r hP hm hr' h2k (u.a.val, u.b.val))
  rw [mul_assoc (Dt CxQ.i)] at hv
  exact TDLean.Millennium.HeckeC3GoodU.conj_u k hv TDLean.Millennium.HeckeC3EDS.cxq_can2

/-! ## 5. Frobenius `[1+i]` -/

include hr' in
theorem phi_unit' (s : K P) (hs : s * s = 1) :
    (1 - s * (r : K P)) * ((1 + s * (r : K P)) * ((P : K P) + 1)) = 1 := by
  have h := phi_unit P r hr' s hs
  linear_combination h

/-- `1 + i ↦ (1 − r, 1 + r)`, the representative of `φ` with `γ̄ = 1 + i` -/
def phiU2 (P r : ℕ) (hr' : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1) : Un P :=
  ⟨1 - r, (1 + r) * ((P : K P) + 1), 1 + r, (1 - r) * ((P : K P) + 1),
    by have := phi_unit' hr' 1 (mul_one 1); simp only [one_mul] at this; exact this,
    by have := phi_unit' hr' (-1) (by ring); linear_combination this⟩

theorem phi_eq : phi P r hr' = G.mk (phiU2 P r hr') := by
  have hρ := rho_sq P hr'
  refine G.sound ⟨3, ?_, ?_⟩
  · change 1 - (r : K P) = (r : K P) ^ 3 * (1 + r)
    linear_combination (1 - (r : K P) - (r : K P) * r) * hρ
  · change 1 + (r : K P) = (-(r : K P)) ^ 3 * (1 - r)
    linear_combination (1 + (r : K P) - (r : K P) * r) * hρ

include hrp in
theorem val_1mr (a : K P) : ((1 - (r : K P)) * a).val = (2 * P + 1 - r + 1) * a.val % (2 * P + 1) := by
  have e : (1 - (r : K P)) * a = (((2 * P + 1 - r + 1) * a.val : ℕ) : K P) := by
    rw [Nat.cast_mul, Nat.cast_add, K_sub (Nat.le_of_lt hrp), Nat.cast_one, K_val P a]; ring
  rw [e, ZMod.val_natCast]

theorem val_1pr (b : K P) : ((1 + (r : K P)) * b).val = (1 + r) * b.val % (2 * P + 1) := by
  have e : (1 + (r : K P)) * b = (((1 + r) * b.val : ℕ) : K P) := by
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, K_val P b]
  rw [e, ZMod.val_natCast]

theorem half_eq (P : ℕ) : (((2 * P + 1 + 1) / 2 : ℕ) : ℤ) = (P : ℤ) + 1 := by omega

theorem g1_cast (hrp : r < 2 * P + 1) : ((2 * P + 1 - r + 1 : ℕ) : ℤ) = 2 * (P : ℤ) + 2 - r := by omega

include hrp in
theorem hca1 : ((2 * P + 1 : ℕ) : ℤ) ∣ ((1 : ℕ) : ℤ) - TDLean.Constructive.Cx.dlU (2 * P + 1) (2 * P + 1 - r + 1) (1 + r) := by
  unfold TDLean.Constructive.Cx.dlU
  rw [half_eq P]
  have e := TDLean.Constructive.Cx.emod_dvd_sub ((((2 * P + 1 - r + 1 : ℕ) : ℤ) + ((1 + r : ℕ) : ℤ)) * ((P : ℤ) + 1))
    ((2 * P + 1 : ℕ) : ℤ)
  have h1 : ((2 * P + 1 : ℕ) : ℤ) ∣ ((1 : ℕ) : ℤ) - (((2 * P + 1 - r + 1 : ℕ) : ℤ) + ((1 + r : ℕ) : ℤ)) * ((P : ℤ) + 1) :=
    ⟨-((P : ℤ) + 2), by rw [g1_cast hrp]; push_cast; ring⟩
  exact TDLean.Constructive.Cx.dvd_of_eq_lin _ (Int.dvd_sub h1 e) (by ring)

include hr' hrp in
theorem hcb1 : ((2 * P + 1 : ℕ) : ℤ) ∣ ((1 : ℕ) : ℤ) + TDLean.Constructive.Cx.dlV (2 * P + 1) r (2 * P + 1 - r + 1) (1 + r) := by
  unfold TDLean.Constructive.Cx.dlV
  rw [half_eq P]
  have e := TDLean.Constructive.Cx.emod_dvd_sub ((((1 + r : ℕ) : ℤ) - ((2 * P + 1 - r + 1 : ℕ) : ℤ)) * (r : ℤ) * ((P : ℤ) + 1))
    ((2 * P + 1 : ℕ) : ℤ)
  obtain ⟨k, hk⟩ := hr'
  have h1 : ((2 * P + 1 : ℕ) : ℤ) ∣ ((1 : ℕ) : ℤ) + (((1 + r : ℕ) : ℤ) - ((2 * P + 1 - r + 1 : ℕ) : ℤ)) * (r : ℤ) * ((P : ℤ) + 1) :=
    ⟨k + (r : ℤ) * r - (r : ℤ) * ((P : ℤ) + 1), by
      rw [g1_cast hrp]; push_cast at hk ⊢; linear_combination hk⟩
  exact TDLean.Constructive.Cx.dvd_of_eq_lin _ (Int.dvd_add h1 e) (by ring)

theorem one_lt_p (hP : 1 ≤ P) : 1 < 2 * P + 1 := by omega

include hp hrp in
/-- `x₀` at the relabelled label `((1 − r)a, (1 + r)b)` is `x₀([1+i]·)`: `x'·(2i x) = x² − 1` -/
theorem xv_mul1i (u : Un P) :
    xv P r hP hm hr' h2k (((1 - (r : K P)) * u.a).val, ((1 + (r : K P)) * u.b).val)
        * (2 * CxQ.i * xv P r hP hm hr' h2k (u.a.val, u.b.val))
      = xv P r hP hm hr' h2k (u.a.val, u.b.val) * xv P r hP hm hr' h2k (u.a.val, u.b.val) - 1 := by
  have hua := unit_ne u.ha hP
  have hub := unit_ne u.hb hP
  have hne : ((1 - (r : K P)) * u.a) ≠ 0 :=
    mul_ne hp hP hr' (fun h => rho_ne_one hP hr' (by linear_combination (-1 : K P) * h)) hua
  have hne' : (2 * P + 1 - r + 1) * u.a.val % (2 * P + 1) ≠ 0 := by
    rw [← val_1mr hrp]; exact Nat.pos_iff_ne_zero.mp (val_pos_of_ne hne)
  have k := (TDLean.Millennium.HeckeC3Label.wlab_relabel hp hP hm hr' h2k (ZMod.val_lt u.a) (ZMod.val_lt u.b)
    (Nat.pos_iff_ne_zero.mp (val_pos_of_ne hua)) (Nat.pos_iff_ne_zero.mp (val_pos_of_ne hub))
    (one_lt_p hP) (one_lt_p hP) (Or.inl Nat.one_ne_zero) (hca1 hrp) (hcb1 hr' hrp) (Or.inl hne')).2.1
  rw [val_1mr hrp, val_1pr]
  change xv P r hP hm hr' h2k ((2 * P + 1 - r + 1) * u.a.val % (2 * P + 1), (1 + r) * u.b.val % (2 * P + 1))
      * (2 * CxQ.i * xv P r hP hm hr' h2k (u.a.val, u.b.val) * 1)
    = xv P r hP hm hr' h2k (u.a.val, u.b.val) ^ 2 - 1 ^ 2 at k
  linear_combination k

include hp hrp in
/-- **`hfrob`**: `u(φh)(1 − 4u(h)) = u(h)(u(h) − 1 + i)` on `G` -/
theorem hfrob (h : G P r hr') :
    uG P r hp hP hm hr' h2k hrp (phi P r hr' * h) * (1 - 4 * uG P r hp hP hm hr' h2k hrp h)
      = uG P r hp hP hm hr' h2k hrp h * (uG P r hp hP hm hr' h2k hrp h - 1 + CxQ.i) := by
  obtain ⟨u, rfl⟩ := G.exists_mk h
  rw [phi_eq]
  change uOf (xv P r hP hm hr' h2k (((1 - (r : K P)) * u.a).val, ((1 + (r : K P)) * u.b).val))
      * (1 - 4 * uOf (xv P r hP hm hr' h2k (u.a.val, u.b.val)))
    = uOf (xv P r hP hm hr' h2k (u.a.val, u.b.val)) * (uOf (xv P r hP hm hr' h2k (u.a.val, u.b.val)) - 1 + CxQ.i)
  have hx := xv_mul1i hp hP hm hr' h2k hrp u
  have hu := four_uOf (xv P r hP hm hr' h2k (u.a.val, u.b.val))
  have hu' := four_uOf (xv P r hP hm hr' h2k (((1 - (r : K P)) * u.a).val, ((1 + (r : K P)) * u.b).val))
  rw [mul_assoc (Dt CxQ.i), ← pow_two] at hu hu'
  exact TDLean.Millennium.HeckeC3GoodU.mul1i_u CxQ.i_sq TDLean.Millennium.HeckeC3EDS.cxq_can2 hx hu hu'

/-! ## 6. Packaging -/

/-- **`RouteCHyp` from the ladder elements alone**: apartness, conjugation and `[1+i]` are proved here -/
def routeCHyp_of (F : FOff P r hP hm hr' h2k)
    (L : G P r hr' → AF (fdata hp hP hm hr' h2k hrp F (uapart hp hP hm hr' h2k hrp)).Q)
    (hL : ∀ g k (hk : k < F.m + 1), AF.val k hk (L g)
      = uG P r hp hP hm hr' h2k hrp (g * (enumG P r hp hP hr' hrp).en k)) :
    RouteCHyp hp hP hm hr' h2k hrp F where
  hap := uapart hp hP hm hr' h2k hrp
  L := L
  hL := hL
  hconj := hconj hp hP hm hr' h2k hrp
  hfrob := hfrob hp hP hm hr' h2k hrp

/-- **`torAct_u` from `FOffData` and the ladder elements** -/
def torAct_lab (Fd : FOffData P)
    (L : G P r hr' → AF (fdata hp hP hm hr' h2k hrp (foff_of_data hp hP hm hr' h2k hrp Fd)
      (uapart hp hP hm hr' h2k hrp)).Q)
    (hL : ∀ g k (hk : k < (foff_of_data hp hP hm hr' h2k hrp Fd).m + 1), AF.val k hk (L g)
      = uG P r hp hP hm hr' h2k hrp (g * (enumG P r hp hP hr' hrp).en k)) :
    TorAct (presOL (fdata hp hP hm hr' h2k hrp (foff_of_data hp hP hm hr' h2k hrp Fd)
      (uapart hp hP hm hr' h2k hrp)).Q) (G P r hr') :=
  torAct_u hp hP hm hr' h2k hrp _ (routeCHyp_of hp hP hm hr' h2k hrp _ L hL)

end lab

end TDLean.Millennium.HeckeC3RouteCLab

/-! ## Axiom guards -/
open TDLean.Millennium.HeckeC3RouteCLab

/-- info: 'TDLean.Millennium.HeckeC3RouteCLab.xv_neg_nat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xv_neg_nat

/-- info: 'TDLean.Millennium.HeckeC3RouteCLab.root_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms root_all

/-- info: 'TDLean.Millennium.HeckeC3RouteCLab.foff_of_data' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms foff_of_data

/-- info: 'TDLean.Millennium.HeckeC3RouteCLab.xv_apartK' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xv_apartK

/-- info: 'TDLean.Millennium.HeckeC3RouteCLab.uapart' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uapart

/-- info: 'TDLean.Millennium.HeckeC3RouteCLab.xsq_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xsq_conj

/-- info: 'TDLean.Millennium.HeckeC3RouteCLab.hconj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hconj

/-- info: 'TDLean.Millennium.HeckeC3RouteCLab.phi_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms phi_eq

/-- info: 'TDLean.Millennium.HeckeC3RouteCLab.xv_mul1i' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms xv_mul1i

/-- info: 'TDLean.Millennium.HeckeC3RouteCLab.hfrob' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hfrob

/-- info: 'TDLean.Millennium.HeckeC3RouteCLab.routeCHyp_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms routeCHyp_of

/-- info: 'TDLean.Millennium.HeckeC3RouteCLab.torAct_lab' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms torAct_lab

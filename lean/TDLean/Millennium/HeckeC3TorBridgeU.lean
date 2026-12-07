import TDLean.Millennium.HeckeC3WLab
import TDLean.Millennium.HeckeC3TorBridge

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

/-!
# PairCong consolidation L3.3: `TorAct` in the good coordinate `u` ⟹ `LocalWit` (route C)

`docs/paircong_consolidation.md` §2–§4, §7, §8 (row L3.3). This replaces `HeckeC3TorBridge.localWit_of_torAct`,
whose inputs `hden` (`D_h(T)` a unit) and `hF` (`F(T) = 0` in the `x₀`-coordinate) cannot be met at `2`.

The chain of rings: `A = ℤ₍₂₎[i][T]/F_off` (route C's torsor algebra in `u`), `φ : A → B` the unramified
place of `τ_{e_ι}` (`HeckeC3Inertia.localPC_eI`, the `B = A[1/u]` of `HeckeC3Unram.TorAct.localPC`), and

  **`B' = B[S]/(S² − φ(t))`, `t = D⁻¹(1 − 4T)`** (`HeckeC3Ladder.Q2`, free of rank 2).

`LocalWit` is built on `B'` with:
* `t := S` (so `S² = x₀² = (1 − 4u)/D`), and **`root`**: `4^{P²}·den·F_off(T) = 0` rewritten at
  `4u = 1 − DS²` (`fx_val_gen`, the general-ring form of `HeckeC3FOff.fx_val`);
* `a_h := φ(w_h)` (`HeckeC3WLab.wF_exists`: values `w(h·g_k)`, `w_h ≡ 1 mod (1+i)`);
* **`val`**: `D_h(S) = φ(D̃_h)`, `N_h(S) = φ(Ñ_h)` with `D̃_h, Ñ_h ∈ A` the `a`-parts of route C's ladder over
  `A[S]/(S² − t)` (parity, `HeckeC3Ladder.Q2.typ_emMul`), and `w_h D̃_h = Ñ_h` by values (`wl_rel`);
* **`den_can`**: `D̃_h` has invertible values, so `D̃_h V = (1+i)^e·unit` (pseudo-inverse), and `1 + i` is
  cancellable in `B'` (from `can2`): no unit hypothesis (`hden`) is needed;
* **`lc_can`**: `lcx = den·(−D)^{P²}` with `den` odd and `D` invertible in `ℤ₍₂₎[i]`;
* **`pc`, `res`**: `TorAct.localPC` at `e_ι`, with `hpair`: `τ_{e_ι}(w_h) = −i·w_{ιh}` by values
  (`wlab_conj` and class invariance), and the inertia input of `rfix_eI` from `w_{(1,1)}`
  (`c w = −i w` by values, `cc_of_vals`).

**`localWit_of_torAct_u`**: for route C (`p = 2P + 1` prime, normalised) and any `FOffData P`, a
`LocalWit p r (fx D) (lcx D) m` (`m + 1 = 2P²`).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.HeckeC3TorBridgeU

open TDLean.Constructive (CxQ)
open TDLean.TorsorAlg (Fev vsum vsum_succ vsum_zero vsum_congr vsum_mul_left)
open TDLean.Millennium.HeckeC3Unram (rh_sub rh_neg)
open TDLean.Millennium.HeckeC3OddLoc (OL)
open TDLean.Millennium.HeckeC3PolyQuot (QD AF)
open TDLean.Millennium.HeckeC3Ladder (Q2)
open TDLean.Millennium.HeckeC3Ladder.Q2 (inl S ext')
open TDLean.Millennium.HeckeC3TorsorRoots (gi gI gi_apply gi_I)
open TDLean.EllMul (emMul emMap emMul_map)

/-! ## 1. `B[S]/(S² − t)`: ring maps, `can2`, `nondeg`, cancelling `1 + i` -/

section q2

variable {A B : Type} [CommRing A] [CommRing B]

/-- `Q2` is functorial: `a + bS ↦ φ a + φ b·S` -/
def qmap (φ : A →+* B) (t : A) : Q2 A t →+* Q2 B (φ t) where
  toFun q := ⟨φ q.a, φ q.b⟩
  map_one' := ext' (map_one φ) (map_zero φ)
  map_mul' x y := ext' (by simp only [Q2.mul_a, map_add, map_mul]) (by simp only [Q2.mul_b, map_add, map_mul])
  map_zero' := ext' (map_zero φ) (map_zero φ)
  map_add' x y := ext' (by simp only [Q2.add_a, map_add]) (by simp only [Q2.add_b, map_add])

theorem qmap_inl (φ : A →+* B) (t z : A) : qmap φ t (inl z) = inl (φ z) := ext' rfl (map_zero φ)

theorem qmap_S (φ : A →+* B) (t : A) : qmap φ t S = S := ext' (map_zero φ) (map_one φ)

theorem inl_inj {t : B} {x y : B} (h : (inl x : Q2 B t) = inl y) : x = y := congrArg Q2.a h

theorem q2_can2 {t : B} (h2 : ∀ x : B, 2 * x = 0 → x = 0) (q : Q2 B t) (hq : 2 * q = 0) : q = 0 := by
  rw [two_mul] at hq
  have ha := congrArg Q2.a hq
  have hb := congrArg Q2.b hq
  simp only [Q2.add_a, Q2.add_b, Q2.zero_a, Q2.zero_b] at ha hb
  exact ext' (h2 _ (by rw [two_mul]; exact ha)) (h2 _ (by rw [two_mul]; exact hb))

theorem q2_nondeg {t i : B} (hnd : ∀ x : B, (1 + i) * x = 1 → False) (q : Q2 B t)
    (hq : (1 + inl i) * q = 1) : False := by
  have ha := congrArg Q2.a hq
  simp only [Q2.mul_a, Q2.add_a, Q2.add_b, Q2.one_a, Q2.one_b, Q2.inl_a, Q2.inl_b] at ha
  exact hnd q.a (by linear_combination ha)

/-- `1 + i` is cancellable once `2` is and `i² = −1` -/
theorem can1i {i : B} (hi : i * i = -1) (h2 : ∀ x : B, 2 * x = 0 → x = 0) (x : B) (hx : (1 + i) * x = 0) :
    x = 0 :=
  h2 x (by linear_combination (1 - i) * hx + x * hi)

theorem can1i_pow {i : B} (hi : i * i = -1) (h2 : ∀ x : B, 2 * x = 0 → x = 0) :
    ∀ (e : ℕ) (x : B), (1 + i) ^ e * x = 0 → x = 0
  | 0, x, hx => by rwa [pow_zero, one_mul] at hx
  | e + 1, x, hx => can1i_pow hi h2 e x (can1i hi h2 _ (by rw [← hx]; ring))

end q2

/-! ## 2. `ℤ₍₂₎[i]`: `gi` through `OL`, `D` and odd integers invertible -/

section ol

theorem gauss_decomp (z : GaussianInt) : z = (z.re : GaussianInt) + (z.im : GaussianInt) * gI :=
  Zsqrtd.ext (by simp [gI]) (by simp [gI])

/-- `gi j = κ ∘ OL.gi` for any ring map `κ : OL → S` with `κ i = j` -/
theorem gi_eq_ol {S' : Type} [CommRing S'] (κ : OL →+* S') {j : S'} (hj : j * j = -1) (hκ : κ OL.iR = j)
    (z : GaussianInt) : gi j hj z = κ (OL.gi z) := by
  rw [gi_apply]
  conv_rhs => rw [gauss_decomp z]
  rw [map_add, map_mul, map_add, map_mul, TDLean.Millennium.HeckeC3TorsorRoots.rh_int,
    TDLean.Millennium.HeckeC3TorsorRoots.rh_int, TDLean.Millennium.HeckeC3TorsorRoots.rh_int,
    TDLean.Millennium.HeckeC3TorsorRoots.rh_int]
  change _ = _ + _ * κ OL.iR
  rw [hκ]

theorem Dinv_mul : TDLean.Millennium.HeckeC3TorU.Dinv * (1 + 2 * OL.iR) = 1 := by
  have h := TDLean.Millennium.HeckeC3TorU.Dinv_cx
  refine sub_eq_zero.mp (OL.toCxQ_inj _ ?_)
  rw [rh_sub, map_mul, map_add, map_mul, map_one, map_ofNat, OL.toCxQ_iR]
  unfold TDLean.Constructive.EllGoodModel.Dt at h
  linear_combination h

/-- `1/d` in `OL` for odd `d` -/
def oinv (d : ℤ) (hd : d % 2 = 1) : OL := OL.mk ⟨1, d, hd⟩

theorem oinv_mul (d : ℤ) (hd : d % 2 = 1) : (d : OL) * oinv d hd = 1 := by
  refine sub_eq_zero.mp (OL.toCxQ_inj _ ?_)
  rw [rh_sub, map_mul, map_one, TDLean.Millennium.HeckeC3TorsorRoots.rh_int]
  change (d : CxQ) * (gi CxQ.i CxQ.i_sq 1 * CxQ.invInt d) - 1 = 0
  rw [map_one, one_mul, CxQ.intCast_mul_invInt (TDLean.Millennium.HeckeC3OddLoc.odd_ne_zero hd), sub_self]

end ol


/-! ## 3. `RootPoly`'s polynomial at a general point: `F_x(x) = 4^{P²}·den·F_off(u)` when `4u = 1 − Dx²` -/

section fx

open TDLean.TorsorAlg
open TDLean.Millennium.HeckeC3PolyU
open TDLean.Millennium.HeckeC3FOff (FOffData qL vx fx lcx deg_fx ev_Fev lift_ev mk_hornerL hornerL)

/-- **`fx_val` in any ring** (`HeckeC3FOff.fx_val` is the case `CxQ`) -/
theorem fx_val_gen {P : ℕ} (D : FOffData P) {S' : Type} [CommRing S'] (j : S') (hj : j * j = -1) (x u : S')
    (h4 : 4 * u = 1 - (1 + 2 * j) * x * x) :
    Fev (gi j hj) (fx D) (lcx D) (2 * (P * P)) x
      = 4 ^ (P * P) * Fev (gi j hj) D.num (D.den : GaussianInt) (P * P) u := by
  obtain ⟨h1, h2⟩ := deg_fx D
  have e := ev_Fev (gi j hj) x (hornerL qL (vx D) (P * P + 1)) (2 * (P * P)) h1
  unfold fx at h2
  rw [h2] at e
  unfold fx
  rw [← e, ← lift_mk, mk_hornerL, lift_ev, HeckeC3PolyQuot.ev_tl]
  have hq : lift (gi j hj) x (mk qL) = 4 * u := by
    rw [h4, lift_mk]
    unfold qL
    simp only [ev_cons, ev_nil, map_neg, map_add, map_mul, map_one, map_zero, map_ofNat, gi_I]
    ring
  rw [hq]
  unfold vev Fev
  rw [vsum_succ, mul_add, ← vsum_mul_left]
  congr 1
  · refine vsum_congr _ fun k hk => ?_
    unfold vx
    rw [if_pos hk, map_mul, map_pow, map_ofNat, mul_pow]
    have e4 : (4 : S') ^ (P * P - k) * 4 ^ k = 4 ^ (P * P) := by
      rw [← pow_add, Nat.sub_add_cancel (Nat.le_of_lt hk)]
    linear_combination (gi j hj (D.num k) * u ^ k) * e4
  · unfold vx
    rw [if_neg (Nat.lt_irrefl _), mul_pow]
    ring

end fx

/-! ## 4. Route C: the ladder polynomials `D_h(S)`, `N_h(S)` over `B' = B[S]/(S² − t)` -/

section route

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.HeckeC3Cx (Per2)
open TDLean.Millennium.HeckeC3Digit (obB tP)
open TDLean.Millennium.HeckeC3TorsorRoots (xv aR bR aR_spec bR_spec Dd Nn PP)
open TDLean.Millennium.HeckeC3TorU.RouteC (uOf uG FOff UApart fdata)
open TDLean.Millennium.HeckeC3GroupG (K Un G enumG)
open TDLean.Millennium.HeckeC3Ladder.RouteC (rep tA ladM ladM_vals)
open TDLean.Millennium.HeckeC3Ladder (val_of')
open TDLean.Millennium.HeckeC5Assembly (cxqHalfI wlab)
open TDLean.Millennium.HeckeC3CxMul (QUnit)

variable {P r : ℕ} (hp : IsPrime (2 * P + 1)) (hP : 1 ≤ P)
  (hm : ((2 * P + 1 : ℕ) : ℤ) = 4 * ((P / 2 : ℕ) : ℤ) + 1) (hr' : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1)
  (h2k : Per2 P P (tP P)) (hrp : r < 2 * P + 1)

/-- `D̃_h ∈ A`: the `a`-part of `Φ² + Ψ²`, `(Φ, Ψ) = emMul i (S, 1) a_h b_h` over `A[S]/(S² − t)` -/
def DdA (F : FOff P r hP hm hr' h2k) (hap : UApart hp hP hm hr' h2k hrp) (x y : ℕ) :
    AF (fdata hp hP hm hr' h2k hrp F hap).Q :=
  ((ladM hp hP hm hr' h2k hrp F hap (aR (2 * P + 1) x y) (bR (2 * P + 1) r x y)).1
      * (ladM hp hP hm hr' h2k hrp F hap (aR (2 * P + 1) x y) (bR (2 * P + 1) r x y)).1).a
    + ((ladM hp hP hm hr' h2k hrp F hap (aR (2 * P + 1) x y) (bR (2 * P + 1) r x y)).2
      * (ladM hp hP hm hr' h2k hrp F hap (aR (2 * P + 1) x y) (bR (2 * P + 1) r x y)).2).a

/-- `Ñ_h ∈ A`: the `a`-part of `(1 + i)(Φ² − Ψ²)` -/
def NnA (F : FOff P r hP hm hr' h2k) (hap : UApart hp hP hm hr' h2k hrp) (x y : ℕ) :
    AF (fdata hp hP hm hr' h2k hrp F hap).Q :=
  AF.of (1 + OL.iR) * (((ladM hp hP hm hr' h2k hrp F hap (aR (2 * P + 1) x y) (bR (2 * P + 1) r x y)).1
      * (ladM hp hP hm hr' h2k hrp F hap (aR (2 * P + 1) x y) (bR (2 * P + 1) r x y)).1).a
    - ((ladM hp hP hm hr' h2k hrp F hap (aR (2 * P + 1) x y) (bR (2 * P + 1) r x y)).2
      * (ladM hp hP hm hr' h2k hrp F hap (aR (2 * P + 1) x y) (bR (2 * P + 1) r x y)).2).a)

/-- the squares of the ladder have no `S`-part (parity) -/
theorem lad_sq (F : FOff P r hP hm hr' h2k) (hap : UApart hp hP hm hr' h2k hrp) (a b : ℕ) :
    (ladM hp hP hm hr' h2k hrp F hap a b).1 * (ladM hp hP hm hr' h2k hrp F hap a b).1
        = inl ((ladM hp hP hm hr' h2k hrp F hap a b).1 * (ladM hp hP hm hr' h2k hrp F hap a b).1).a ∧
      (ladM hp hP hm hr' h2k hrp F hap a b).2 * (ladM hp hP hm hr' h2k hrp F hap a b).2
        = inl ((ladM hp hP hm hr' h2k hrp F hap a b).2 * (ladM hp hP hm hr' h2k hrp F hap a b).2).a := by
  obtain ⟨ε, h1, h2⟩ := HeckeC3Ladder.Q2.typ_emMul (HeckeC3Ladder.Q2.par_inl (AF.of OL.iR))
    (HeckeC3Ladder.Q2.typ_S1 (B := AF (fdata hp hP hm hr' h2k hrp F hap).Q)
      (t := tA hp hP hm hr' h2k hrp F hap)) a b
  exact ⟨ext' rfl (HeckeC3Ladder.Q2.sq_ev h1), ext' rfl (HeckeC3Ladder.Q2.sq_ev h2)⟩

/-- the ladder over `B' = B[S]/(S² − φ t)` is the image of the ladder over `A[S]/(S² − t)` -/
theorem lad_map {B : Type} [CommRing B] (F : FOff P r hP hm hr' h2k) (hap : UApart hp hP hm hr' h2k hrp)
    (φ : AF (fdata hp hP hm hr' h2k hrp F hap).Q →+* B) (a b : ℕ) :
    emMul (inl (φ (AF.of OL.iR)) : Q2 B (φ (tA hp hP hm hr' h2k hrp F hap))) (S, 1) a b
      = emMap (qmap φ (tA hp hP hm hr' h2k hrp F hap)) (ladM hp hP hm hr' h2k hrp F hap a b) := by
  unfold ladM
  rw [emMul_map, qmap_inl]
  unfold emMap
  rw [qmap_S, map_one]

theorem lab_nz {x y : ℕ} (hne : x ≠ 0 ∨ y ≠ 0) : ¬ (x = 0 ∧ y = 0) := fun h => by
  rcases hne with h' | h'
  · exact h' h.1
  · exact h' h.2

theorem qmap_sq {B : Type} [CommRing B] (F : FOff P r hP hm hr' h2k) (hap : UApart hp hP hm hr' h2k hrp)
    (φ : AF (fdata hp hP hm hr' h2k hrp F hap).Q →+* B) (a b : ℕ) :
    qmap φ (tA hp hP hm hr' h2k hrp F hap)
        ((ladM hp hP hm hr' h2k hrp F hap a b).1 * (ladM hp hP hm hr' h2k hrp F hap a b).1)
      = inl (φ ((ladM hp hP hm hr' h2k hrp F hap a b).1 * (ladM hp hP hm hr' h2k hrp F hap a b).1).a) ∧
    qmap φ (tA hp hP hm hr' h2k hrp F hap)
        ((ladM hp hP hm hr' h2k hrp F hap a b).2 * (ladM hp hP hm hr' h2k hrp F hap a b).2)
      = inl (φ ((ladM hp hP hm hr' h2k hrp F hap a b).2 * (ladM hp hP hm hr' h2k hrp F hap a b).2).a) := by
  constructor
  · conv_lhs => rw [(lad_sq hp hP hm hr' h2k hrp F hap a b).1]
    exact qmap_inl _ _ _
  · conv_lhs => rw [(lad_sq hp hP hm hr' h2k hrp F hap a b).2]
    exact qmap_inl _ _ _

/-- **`D_h(S) = φ(D̃_h)`** in `B'` -/
theorem Dd_S {B : Type} [CommRing B] (F : FOff P r hP hm hr' h2k) (hap : UApart hp hP hm hr' h2k hrp)
    (φ : AF (fdata hp hP hm hr' h2k hrp F hap).Q →+* B) {x y : ℕ} (hne : x ≠ 0 ∨ y ≠ 0) :
    Dd (inl (φ (AF.of OL.iR)) : Q2 B (φ (tA hp hP hm hr' h2k hrp F hap))) S (2 * P + 1) r x y
      = inl (φ (DdA hp hP hm hr' h2k hrp F hap x y)) := by
  unfold Dd PP
  rw [if_neg (lab_nz hne), lad_map hp hP hm hr' h2k hrp F hap φ]
  unfold emMap DdA
  rw [pow_two, pow_two, ← map_mul, ← map_mul, (qmap_sq hp hP hm hr' h2k hrp F hap φ _ _).1,
    (qmap_sq hp hP hm hr' h2k hrp F hap φ _ _).2, map_add φ, map_add inl]

/-- **`N_h(S) = φ(Ñ_h)`** in `B'` -/
theorem Nn_S {B : Type} [CommRing B] (F : FOff P r hP hm hr' h2k) (hap : UApart hp hP hm hr' h2k hrp)
    (φ : AF (fdata hp hP hm hr' h2k hrp F hap).Q →+* B) {x y : ℕ} (hne : x ≠ 0 ∨ y ≠ 0) :
    Nn (inl (φ (AF.of OL.iR)) : Q2 B (φ (tA hp hP hm hr' h2k hrp F hap))) S (2 * P + 1) r x y
      = inl (φ (NnA hp hP hm hr' h2k hrp F hap x y)) := by
  unfold Nn PP
  rw [if_neg (lab_nz hne), lad_map hp hP hm hr' h2k hrp F hap φ]
  unfold emMap NnA
  rw [pow_two, pow_two, ← map_mul, ← map_mul, (qmap_sq hp hP hm hr' h2k hrp F hap φ _ _).1,
    (qmap_sq hp hP hm hr' h2k hrp F hap φ _ _).2, map_mul φ, rh_sub φ, map_mul inl, rh_sub inl, map_add AF.of,
    map_one, map_add φ, map_one, map_add inl, map_one]

/-- the values of `D̃_h`, `Ñ_h` at the root `k` -/
theorem DdA_val (F : FOff P r hP hm hr' h2k) (hap : UApart hp hP hm hr' h2k hrp) {x y : ℕ}
    (hne : x ≠ 0 ∨ y ≠ 0) (k : ℕ) (hk : k < F.m + 1) :
    AF.val k hk (DdA hp hP hm hr' h2k hrp F hap x y)
        = Dd CxQ.i (xv P r hP hm hr' h2k ((rep P r hp k).a.val, (rep P r hp k).b.val)) (2 * P + 1) r x y ∧
      AF.val k hk (NnA hp hP hm hr' h2k hrp F hap x y)
        = Nn CxQ.i (xv P r hP hm hr' h2k ((rep P r hp k).a.val, (rep P r hp k).b.val)) (2 * P + 1) r x y := by
  obtain ⟨e1, e2⟩ := ladM_vals hp hP hm hr' h2k hrp F hap (aR (2 * P + 1) x y) (bR (2 * P + 1) r x y) k hk
  unfold Dd Nn PP DdA NnA
  rw [if_neg (lab_nz hne), if_neg (lab_nz hne), map_add, e1, e2, map_mul, rh_sub, e1, e2,
    val_of' (fdata hp hP hm hr' h2k hrp F hap), map_add, map_one, TDLean.Millennium.HeckeC3OddLoc.OL.toCxQ_iR,
    pow_two, pow_two]
  exact ⟨rfl, rfl⟩

end route

/-! ## 5. Route C: `w_h D̃_h = Ñ_h`, `D̃_h` pseudo-invertible, the pairing and the conj-fixed label -/

section vals

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.HeckeC3Cx (Per2)
open TDLean.Millennium.HeckeC3Digit (obB tP)
open TDLean.Millennium.HeckeC3TorsorRoots (xv aR bR Dd Nn PP)
open TDLean.Millennium.HeckeC3TorU (TorVals)
open TDLean.Millennium.HeckeC3TorU.RouteC (uOf uG FOff UApart fdata RouteCHyp torVals torAct_u)
open TDLean.Millennium.HeckeC3GroupG (K Un G enumG umul ubar)
open TDLean.Millennium.HeckeC3Ladder.RouteC (rep tA ladM)
open TDLean.Millennium.HeckeC5Assembly (cxqHalfI wlab)
open TDLean.Millennium.HeckeC3CxMul (QUnit)
open TDLean.Millennium.HeckeC3Conj (cjQ)
open TDLean.Millennium.HeckeC3WLab (WSpec val_mulK wlab_class rep_facts)
open TDLean.Millennium.HeckeC3Inertia (eI)
open TDLean.Millennium.HeckeC3Frob (presOL)

variable {P r : ℕ} (hp : IsPrime (2 * P + 1)) (hP : 1 ≤ P)
  (hm : ((2 * P + 1 : ℕ) : ℤ) = 4 * ((P / 2 : ℕ) : ℤ) + 1) (hr' : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1)
  (h2k : Per2 P P (tP P)) (hrp : r < 2 * P + 1)

include hp hrp in
/-- **`w_h·D̃_h = Ñ_h`** in `A` (values: `wl_rel`) -/
theorem wDd (F : FOff P r hP hm hr' h2k) (hap : UApart hp hP hm hr' h2k hrp) {x y : ℕ}
    (hx : x < 2 * P + 1) (hy : y < 2 * P + 1) (hne : x ≠ 0 ∨ y ≠ 0) {wy : AF (fdata hp hP hm hr' h2k hrp F hap).Q × AF (fdata hp hP hm hr' h2k hrp F hap).Q}
    (hW : WSpec P r hp hP hm hr' h2k hrp F hap x y wy) :
    wy.1 * DdA hp hP hm hr' h2k hrp F hap x y = NnA hp hP hm hr' h2k hrp F hap x y := by
  refine AF.eq_of_val fun k hk => ?_
  obtain ⟨h1, h2, h3, h4⟩ := rep_facts (r := r) hP hp k
  rw [map_mul, hW.1 k hk, (DdA_val hp hP hm hr' h2k hrp F hap hne k hk).1,
    (DdA_val hp hP hm hr' h2k hrp F hap hne k hk).2]
  exact TDLean.Millennium.HeckeC3TorsorRoots.wl_rel hp hP hm hr' h2k h1 h2 h3 h4 hx hy hne

include hp hrp in
/-- **`D̃_h` is pseudo-invertible**: `D̃_h·V = (1 + i)^e·u` with `u` a unit of `ℤ₍₂₎[i]` -/
theorem DdA_pinv (F : FOff P r hP hm hr' h2k) (hap : UApart hp hP hm hr' h2k hrp) {x y : ℕ}
    (hx : x < 2 * P + 1) (hy : y < 2 * P + 1) (hne : x ≠ 0 ∨ y ≠ 0) :
    ∃ (V : AF (fdata hp hP hm hr' h2k hrp F hap).Q) (e : ℕ) (u u' : OL),
      DdA hp hP hm hr' h2k hrp F hap x y * V = AF.of ((1 + OL.iR) ^ e * u) ∧ u * u' = 1 := by
  obtain ⟨V, c, hc, hzV⟩ := TDLean.Millennium.HeckeC3PseudoInv.pinv_of_values
    TDLean.Millennium.HeckeC3PseudoInv.OLF.one_ne_zero' TDLean.Millennium.HeckeC3PseudoInv.OLF.dom
    (DdA hp hP hm hr' h2k hrp F hap x y) (fun k hk => by
      obtain ⟨h1, h2, h3, h4⟩ := rep_facts (r := r) hP hp k
      obtain ⟨⟨w, hw⟩, hX, ⟨q, hq⟩, -⟩ := HeckeC3WLab.pt_facts hp hP hm hr' h2k h1 h2 h3 h4 hx hy hne
      refine ⟨w * w * q, ?_⟩
      rw [(DdA_val hp hP hm hr' h2k hrp F hap hne k hk).1]
      unfold Dd PP
      rw [if_neg (lab_nz hne)]
      change ((emMul CxQ.i ((obB P r hP hm hr' h2k (rep P r hp k).a.val (rep P r hp k).b.val).xs 0, 1)
          (aR (2 * P + 1) x y) (bR (2 * P + 1) r x y)).1 ^ 2
        + (emMul CxQ.i ((obB P r hP hm hr' h2k (rep P r hp k).a.val (rep P r hp k).b.val).xs 0, 1)
          (aR (2 * P + 1) x y) (bR (2 * P + 1) r x y)).2 ^ 2) * (w * w * q) = 1
      generalize (emMul CxQ.i ((obB P r hP hm hr' h2k (rep P r hp k).a.val (rep P r hp k).b.val).xs 0, 1)
        (aR (2 * P + 1) x y) (bR (2 * P + 1) r x y)).1 = Φ at hX ⊢
      generalize (emMul CxQ.i ((obB P r hP hm hr' h2k (rep P r hp k).a.val (rep P r hp k).b.val).xs 0, 1)
        (aR (2 * P + 1) x y) (bR (2 * P + 1) r x y)).2 = Ψ at hX hw ⊢
      generalize xv P r hP hm hr' h2k (x * (rep P r hp k).a.val % (2 * P + 1),
        y * (rep P r hp k).b.val % (2 * P + 1)) = X at hX hq ⊢
      linear_combination (w * w * q * (X * Ψ + Φ)) * (-hX) + (q * (X * X + 1) * (Ψ * w + 1)) * hw + hq)
  obtain ⟨e, u, u', rfl, hu⟩ := TDLean.Millennium.HeckeC3PseudoInv.OLF.decomp c hc
  exact ⟨V, e, u, u', hzV, hu⟩

/-- `e_ι` as a unit -/
def eU (P : ℕ) : Un P := ⟨1, 1, -1, -1, mul_one 1, by ring⟩

include hp hrp in
/-- **the pairing at the value level**: `conj w(h·ḡ'·…) = −i·w(ιh·g)`, `ι(x, y) = (y, −x)` -/
theorem pair_val {x y : ℕ} (hx : x < 2 * P + 1) (hy : y < 2 * P + 1) (hne : x ≠ 0 ∨ y ≠ 0) (g : Un P) :
    cjQ (wlab cxqHalfI (obB P r hP hm hr' h2k) (x * (ubar (umul (eU P) g)).a.val % (2 * P + 1))
        (y * (ubar (umul (eU P) g)).b.val % (2 * P + 1)))
      = -CxQ.i * wlab cxqHalfI (obB P r hP hm hr' h2k) (y * g.a.val % (2 * P + 1))
          ((2 * P + 1 - 1) * x % (2 * P + 1) * g.b.val % (2 * P + 1)) := by
  have hmod : (2 * P + 1 - 1) * x % (2 * P + 1) < 2 * P + 1 := Nat.mod_lt _ (by omega)
  rw [val_mulK hx, val_mulK hy, val_mulK hy, val_mulK hmod]
  change cjQ (wlab cxqHalfI (obB P r hP hm hr' h2k) ((x : K P) * ((-1) * g.b)).val ((y : K P) * (1 * g.a)).val) = _
  have hne' : ((x : K P) * ((-1) * g.b)).val ≠ 0 ∨ ((y : K P) * (1 * g.a)).val ≠ 0 := by
    rcases hne with h | h
    · refine Or.inl (Nat.pos_iff_ne_zero.mp (HeckeC3RouteCLab.val_pos_of_ne ?_))
      refine HeckeC3RouteCLab.mul_ne hp hP hr' (HeckeC3GroupG.K_ne_zero P (Nat.pos_iff_ne_zero.mpr h) hx) ?_
      refine HeckeC3RouteCLab.mul_ne hp hP hr' (HeckeC3RouteCLab.neg_ne (HeckeC3GroupG.K_one_ne P hP)) ?_
      exact HeckeC3GroupG.unit_ne g.hb hP
    · refine Or.inr (Nat.pos_iff_ne_zero.mp (HeckeC3RouteCLab.val_pos_of_ne ?_))
      refine HeckeC3RouteCLab.mul_ne hp hP hr' (HeckeC3GroupG.K_ne_zero P (Nat.pos_iff_ne_zero.mpr h) hy) ?_
      rw [one_mul]
      exact HeckeC3GroupG.unit_ne g.ha hP
  rw [HeckeC3Conj.wlab_conj hP hp hrp hm hr' h2k (ZMod.val_lt _) (ZMod.val_lt _) hne']
  have e1 : (y : K P) * (1 * g.a) = (y : K P) * g.a := by ring
  have e2 : (((2 * P + 1 - 1) * x % (2 * P + 1) : ℕ) : K P) * g.b = (x : K P) * ((-1) * g.b) := by
    rw [HeckeC3GroupG.K_mod, Nat.cast_mul, HeckeC3GroupG.K_sub (by omega : 1 ≤ 2 * P + 1), Nat.cast_one]
    ring
  rw [e1, e2]
  ring

include hp hrp in
/-- **the conj-fixed label at the value level**: `conj w(ḡ) = −i·w(g)` at `h = (1, 1)` -/
theorem conj_val (g : Un P) :
    cjQ (wlab cxqHalfI (obB P r hP hm hr' h2k) (1 * (ubar g).a.val % (2 * P + 1)) (1 * (ubar g).b.val % (2 * P + 1)))
      = -CxQ.i * wlab cxqHalfI (obB P r hP hm hr' h2k) (1 * g.a.val % (2 * P + 1)) (1 * g.b.val % (2 * P + 1)) := by
  have h1 : 1 < 2 * P + 1 := by omega
  rw [val_mulK h1, val_mulK h1, val_mulK h1, val_mulK h1]
  change cjQ (wlab cxqHalfI (obB P r hP hm hr' h2k) (((1 : ℕ) : K P) * g.b).val (((1 : ℕ) : K P) * g.a).val) = _
  have hne' : (((1 : ℕ) : K P) * g.b).val ≠ 0 ∨ (((1 : ℕ) : K P) * g.a).val ≠ 0 := by
    refine Or.inl (Nat.pos_iff_ne_zero.mp (HeckeC3RouteCLab.val_pos_of_ne ?_))
    rw [Nat.cast_one, one_mul]
    exact HeckeC3GroupG.unit_ne g.hb hP
  rw [HeckeC3Conj.wlab_conj hP hp hrp hm hr' h2k (ZMod.val_lt _) (ZMod.val_lt _) hne']
  ring

theorem iota_ne {p x y : ℕ} (hx : x < p) (hne : x ≠ 0 ∨ y ≠ 0) : y ≠ 0 ∨ (p - 1) * x % p ≠ 0 := by
  rcases hne with h | h
  · exact Or.inr (HeckeC3TorBridge.neg_mod_ne hx h)
  · exact Or.inl h

include hp hrp in
/-- **`hpair`**: `τ_{e_ι}(w_h) = −i·w_{ιh}` in `A` (values) -/
theorem hpair_u (F : FOff P r hP hm hr' h2k) (H : RouteCHyp hp hP hm hr' h2k hrp F)
    (wF : ℕ → ℕ → AF (fdata hp hP hm hr' h2k hrp F H.hap).Q × AF (fdata hp hP hm hr' h2k hrp F H.hap).Q)
    (hW : ∀ x y, x < 2 * P + 1 → y < 2 * P + 1 → (x ≠ 0 ∨ y ≠ 0) →
      WSpec P r hp hP hm hr' h2k hrp F H.hap x y (wF x y))
    {x y : ℕ} (hx : x < 2 * P + 1) (hy : y < 2 * P + 1) (hne : x ≠ 0 ∨ y ≠ 0) :
    (torAct_u hp hP hm hr' h2k hrp F H).tau (eI P r hr') (wF x y).1
      = -(presOL (fdata hp hP hm hr' h2k hrp F H.hap).Q).i * (wF y ((2 * P + 1 - 1) * x % (2 * P + 1))).1 := by
  have hmod : (2 * P + 1 - 1) * x % (2 * P + 1) < 2 * P + 1 := Nat.mod_lt _ (by omega)
  refine AF.eq_of_val fun k hk => ?_
  change AF.val k hk ((torVals hp hP hm hr' h2k hrp F H).sg (eI P r hr') ((torVals hp hP hm hr' h2k hrp F H).cc (wF x y).1))
    = AF.val k hk (-AF.of OL.iR * (wF y ((2 * P + 1 - 1) * x % (2 * P + 1))).1)
  rw [TorVals.val_sg, TorVals.val_cc, (hW x y hx hy hne).1, map_mul, rh_neg, AF.val_of,
    (hW y _ hy hmod (iota_ne hx hne)).1 k hk]
  have huv : (G.mk (rep P r hp ((enumG P r hp hP hr' hrp).ix (G.bar ((enumG P r hp hP hr' hrp).en
      ((enumG P r hp hP hr' hrp).ix (eI P r hr' * (enumG P r hp hP hr' hrp).en k)))))) : G P r hr')
      = G.mk (ubar (umul (eU P) (rep P r hp k))) := by
    change (enumG P r hp hP hr' hrp).en ((enumG P r hp hP hr' hrp).ix _) = _
    rw [(enumG P r hp hP hr' hrp).en_ix, (enumG P r hp hP hr' hrp).en_ix]
    rfl
  change cjQ (wlab cxqHalfI (obB P r hP hm hr' h2k) (x * (rep P r hp ((enumG P r hp hP hr' hrp).ix (G.bar ((enumG P r hp hP hr' hrp).en
      ((enumG P r hp hP hr' hrp).ix (eI P r hr' * (enumG P r hp hP hr' hrp).en k)))))).a.val % (2 * P + 1))
    (y * (rep P r hp ((enumG P r hp hP hr' hrp).ix (G.bar ((enumG P r hp hP hr' hrp).en
      ((enumG P r hp hP hr' hrp).ix (eI P r hr' * (enumG P r hp hP hr' hrp).en k)))))).b.val % (2 * P + 1)))
    = -OL.toCxQ OL.iR * _
  rw [wlab_class hp hP hm hr' h2k hrp hx hy hne huv, pair_val hp hP hm hr' h2k hrp hx hy hne,
    TDLean.Millennium.HeckeC3OddLoc.OL.toCxQ_iR]

include hp hrp in
/-- **the inertia input of `rfix_eI`**: `c(w_{(1,1)}) = −i·w_{(1,1)}` in `A` (values) -/
theorem hc_u (F : FOff P r hP hm hr' h2k) (H : RouteCHyp hp hP hm hr' h2k hrp F)
    (wF : ℕ → ℕ → AF (fdata hp hP hm hr' h2k hrp F H.hap).Q × AF (fdata hp hP hm hr' h2k hrp F H.hap).Q)
    (hW : ∀ x y, x < 2 * P + 1 → y < 2 * P + 1 → (x ≠ 0 ∨ y ≠ 0) →
      WSpec P r hp hP hm hr' h2k hrp F H.hap x y (wF x y)) :
    (torAct_u hp hP hm hr' h2k hrp F H).c (wF 1 1).1
      = -(presOL (fdata hp hP hm hr' h2k hrp F H.hap).Q).i * (wF 1 1).1 := by
  have h1 : 1 < 2 * P + 1 := by omega
  refine HeckeC3Inertia.cc_of_vals (torVals hp hP hm hr' h2k hrp F H) _ fun k hk => ?_
  rw [(hW 1 1 h1 h1 (Or.inl one_ne_zero)).1, (hW 1 1 h1 h1 (Or.inl one_ne_zero)).1 k hk]
  have huv : (G.mk (rep P r hp ((enumG P r hp hP hr' hrp).ix (G.bar ((enumG P r hp hP hr' hrp).en k)))) : G P r hr')
      = G.mk (ubar (rep P r hp k)) := by
    change (enumG P r hp hP hr' hrp).en ((enumG P r hp hP hr' hrp).ix _) = _
    rw [(enumG P r hp hP hr' hrp).en_ix]
    rfl
  change cjQ (wlab cxqHalfI (obB P r hP hm hr' h2k)
    (1 * (rep P r hp ((enumG P r hp hP hr' hrp).ix (G.bar ((enumG P r hp hP hr' hrp).en k)))).a.val % (2 * P + 1))
    (1 * (rep P r hp ((enumG P r hp hP hr' hrp).ix (G.bar ((enumG P r hp hP hr' hrp).en k)))).b.val % (2 * P + 1))) = _
  rw [wlab_class hp hP hm hr' h2k hrp h1 h1 (Or.inl one_ne_zero) huv, conj_val hp hP hm hr' h2k hrp]

end vals

/-! ## 6. `localWit_of_torAct_u` -/

section main

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.HeckeC3Cx (Per2)
open TDLean.Millennium.HeckeC3Digit (obB tP)
open TDLean.Millennium.HeckeC3TorsorRoots (xv Dd Nn)
open TDLean.Millennium.HeckeC3TorU.RouteC (FOff UApart fdata RouteCHyp torAct_u)
open TDLean.Millennium.HeckeC3Ladder.RouteC (tA)
open TDLean.Millennium.HeckeC3FOff (FOffData fx lcx)
open TDLean.Millennium.HeckeC3LocalPC (LocalWit)
open TDLean.Millennium.HeckeC3TorBridge (Lab iota)
open TDLean.Millennium.HeckeC3WLab (WSpec)
open TDLean.Millennium.HeckeC3Frob (presOL)

variable {P r : ℕ} (hp : IsPrime (2 * P + 1)) (hP : 1 ≤ P)
  (hm : ((2 * P + 1 : ℕ) : ℤ) = 4 * ((P / 2 : ℕ) : ℤ) + 1) (hr' : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1)
  (h2k : Per2 P P (tP P)) (hrp : r < 2 * P + 1)

/-- `F_off(T) = 0` in `A`, in `RootPoly`'s numerator form `Σ num_k T^k + den·T^{P²}` -/
theorem num_root (F : FOff P r hP hm hr' h2k) (hap : UApart hp hP hm hr' h2k hrp) (Fd : FOffData P)
    (hf : ∀ k, F.f k = Fd.fo k) :
    Fev ((AF.of : OL →+* AF (fdata hp hP hm hr' h2k hrp F hap).Q).comp OL.gi) Fd.num (Fd.den : GaussianInt)
      (P * P) AF.T = 0 := by
  have h0 := AF.F_T (Q := (fdata hp hP hm hr' h2k hrp F hap).Q)
  change Fev AF.of F.f 1 (F.m + 1) AF.T = 0 at h0
  rw [← F.hdeg] at h0
  have e : Fev ((AF.of : OL →+* AF (fdata hp hP hm hr' h2k hrp F hap).Q).comp OL.gi) Fd.num (Fd.den : GaussianInt)
      (P * P) AF.T = AF.of (OL.gi (Fd.den : GaussianInt)) * Fev AF.of F.f 1 (P * P) AF.T := by
    unfold Fev
    rw [mul_add, ← vsum_mul_left, map_one, one_mul]
    congr 1
    refine vsum_congr _ fun k _ => ?_
    rw [hf k, RingHom.comp_apply, ← TDLean.Millennium.HeckeC3OddLoc.OL.gi_den_mul Fd.den Fd.hden (Fd.num k)]
    unfold HeckeC3FOff.FOffData.fo
    rw [map_mul]; ring
  rw [e, h0, mul_zero]

include hp hrp in
/-- **L3.3 core**: `LocalWit` on `B' = B[S]/(S² − φ t)` from a route C `FOff` datum `F` with `F.f = fo` -/
theorem localWit_core (F : FOff P r hP hm hr' h2k) (Fd : FOffData P) (hf : ∀ k, F.f k = Fd.fo k)
    {m : ℕ} (hmP : m + 1 = 2 * P * P) :
    Nonempty (LocalWit (2 * P + 1) r (fx Fd) (lcx Fd) m) := by
  obtain ⟨L, hL⟩ := HeckeC3Ladder.RouteC.ladder_exists hp hP hm hr' h2k hrp F
    (HeckeC3RouteCLab.uapart hp hP hm hr' h2k hrp) (HeckeC3RouteCLab.hfrob hp hP hm hr' h2k hrp)
  obtain ⟨wF, hW⟩ := HeckeC3WLab.wF_exists hp hP hm hr' h2k hrp F (HeckeC3RouteCLab.uapart hp hP hm hr' h2k hrp)
  have h1 : 1 < 2 * P + 1 := by omega
  obtain ⟨B, inst, φ, can2, nondeg, hpc, hres⟩ := HeckeC3Inertia.localPC_eI
    (torAct_u hp hP hm hr' h2k hrp F (HeckeC3RouteCLab.routeCHyp_of hp hP hm hr' h2k hrp F L hL)) hP
    (fun _ => rfl) (w0 := (wF 1 1).1) (y0 := (wF 1 1).2) (hW 1 1 h1 h1 (Or.inl one_ne_zero)).2
    (hc_u hp hP hm hr' h2k hrp F (HeckeC3RouteCLab.routeCHyp_of hp hP hm hr' h2k hrp F L hL) wF hW)
    (L := Lab (2 * P + 1)) (fun h => (wF h.1.1 h.1.2).1) (fun h => (wF h.1.1 h.1.2).2) (iota (2 * P + 1))
    (fun h => (hW _ _ h.2.1 h.2.2.1 h.2.2.2).2)
    (fun h => hpair_u hp hP hm hr' h2k hrp F (HeckeC3RouteCLab.routeCHyp_of hp hP hm hr' h2k hrp F L hL) wF hW
      h.2.1 h.2.2.1 h.2.2.2)
  -- the ring `B' = B[S]/(S² − φ t)`
  have hi' : (inl (φ (AF.of OL.iR)) : Q2 B (φ (tA hp hP hm hr' h2k hrp F (HeckeC3RouteCLab.uapart hp hP hm hr' h2k hrp))))
      * inl (φ (AF.of OL.iR)) = -1 := by
    rw [← map_mul, ← map_mul, ← map_mul, TDLean.Millennium.HeckeC3OddLoc.OL.iR_sq, map_neg, map_one, map_neg,
      map_one, map_neg, map_one]
  -- the coefficient map `κ : OL → B'`
  let κ : OL →+* Q2 B (φ (tA hp hP hm hr' h2k hrp F (HeckeC3RouteCLab.uapart hp hP hm hr' h2k hrp))) :=
    ((inl : B →+* Q2 B _).comp φ).comp AF.of
  have hκ : κ OL.iR = inl (φ (AF.of OL.iR)) := rfl
  have hcan2 := q2_can2 (t := φ (tA hp hP hm hr' h2k hrp F (HeckeC3RouteCLab.uapart hp hP hm hr' h2k hrp))) can2
  refine ⟨{
    B := Q2 B (φ (tA hp hP hm hr' h2k hrp F (HeckeC3RouteCLab.uapart hp hP hm hr' h2k hrp)))
    iB := inl (φ (AF.of OL.iR))
    hi := hi'
    can2 := hcan2
    nondeg := fun q hq => q2_nondeg nondeg q hq
    t := S
    root := ?_
    lc_can := ?_
    a := fun x y => inl (φ (wF x y).1)
    den_can := ?_
    val := ?_
    pc := ?_
    res := ?_ }⟩
  · -- `root`
    have hSS : (S : Q2 B (φ (tA hp hP hm hr' h2k hrp F (HeckeC3RouteCLab.uapart hp hP hm hr' h2k hrp)))) * S
        = inl (φ (tA hp hP hm hr' h2k hrp F (HeckeC3RouteCLab.uapart hp hP hm hr' h2k hrp))) :=
      ext' (by simp only [Q2.mul_a, Q2.inl_a]; change 0 * 0 + _ * (1 * 1) = _; ring)
        (by simp only [Q2.mul_b, Q2.inl_b]; change 0 * 1 + 1 * 0 = (0 : B); ring)
    have h4 : 4 * (inl (φ AF.T) : Q2 B (φ (tA hp hP hm hr' h2k hrp F (HeckeC3RouteCLab.uapart hp hP hm hr' h2k hrp)))) = 1 - (1 + 2 * inl (φ (AF.of OL.iR))) * S * S := by
      rw [mul_assoc _ S S, hSS]
      have e : (1 + 2 * AF.of OL.iR) * tA hp hP hm hr' h2k hrp F (HeckeC3RouteCLab.uapart hp hP hm hr' h2k hrp)
          = 1 - 4 * AF.T := by
        unfold tA
        have hD := congrArg (AF.of : OL →+* AF (fdata hp hP hm hr' h2k hrp F
          (HeckeC3RouteCLab.uapart hp hP hm hr' h2k hrp)).Q) Dinv_mul
        rw [map_mul, map_add, map_mul, map_one, map_ofNat] at hD
        linear_combination (1 - 4 * AF.T) * hD
      have e' : (inl (φ ((1 + 2 * AF.of OL.iR) * tA hp hP hm hr' h2k hrp F (HeckeC3RouteCLab.uapart hp hP hm hr' h2k hrp)))
          : Q2 B (φ (tA hp hP hm hr' h2k hrp F (HeckeC3RouteCLab.uapart hp hP hm hr' h2k hrp))))
          = inl (φ (1 - 4 * AF.T)) := by rw [e]
      simp only [map_mul, map_add, map_one, map_ofNat, rh_sub] at e'
      linear_combination e'
    rw [hmP, show 2 * P * P = 2 * (P * P) by ring, fx_val_gen Fd _ hi' S _ h4]
    have hgi : ∀ z, gi (inl (φ (AF.of OL.iR))) hi' z
        = (((inl : B →+* Q2 B _).comp φ).comp ((AF.of : OL →+* AF (fdata hp hP hm hr' h2k hrp F
          (HeckeC3RouteCLab.uapart hp hP hm hr' h2k hrp)).Q).comp OL.gi)) z :=
      fun z => gi_eq_ol κ hi' hκ z
    have e : Fev (gi (inl (φ (AF.of OL.iR))) hi') Fd.num (Fd.den : GaussianInt) (P * P) (inl (φ AF.T))
        = ((inl : B →+* Q2 B _).comp φ) (Fev ((AF.of : OL →+* AF (fdata hp hP hm hr' h2k hrp F
          (HeckeC3RouteCLab.uapart hp hP hm hr' h2k hrp)).Q).comp OL.gi) Fd.num (Fd.den : GaussianInt) (P * P) AF.T) := by
      rw [HeckeC3PolyQuot.Fev_map]
      unfold Fev
      simp only [hgi]
      rfl
    rw [e, num_root hp hP hm hr' h2k hrp F _ Fd hf, map_zero, mul_zero]
  · -- `lc_can`
    intro b hb
    have hden := congrArg κ (oinv_mul Fd.den Fd.hden)
    have hD := congrArg κ Dinv_mul
    rw [map_mul, map_one, TDLean.Millennium.HeckeC3TorsorRoots.rh_int] at hden
    rw [map_mul, map_add, map_mul, map_one, map_ofNat, hκ] at hD
    unfold lcx at hb
    rw [map_mul, map_pow, map_neg, map_add, map_one, map_mul, map_ofNat, gi_I, gi_apply,
      Zsqrtd.re_intCast, Zsqrtd.im_intCast, Int.cast_zero, zero_mul, add_zero] at hb
    have hb2 : b = (κ (oinv Fd.den Fd.hden) * (-(κ TDLean.Millennium.HeckeC3TorU.Dinv)) ^ (P * P))
        * (((Fd.den : ℤ) : Q2 B _) * (-(1 + 2 * inl (φ (AF.of OL.iR)))) ^ (P * P) * b) := by
      have hp1 : (-(κ TDLean.Millennium.HeckeC3TorU.Dinv)) ^ (P * P) * (-(1 + 2 * inl (φ (AF.of OL.iR)))) ^ (P * P) = 1 := by
        rw [← mul_pow, neg_mul_neg, hD, one_pow]
      linear_combination (-(b * (-(1 + 2 * inl (φ (AF.of OL.iR)))) ^ (P * P) * (-(κ TDLean.Millennium.HeckeC3TorU.Dinv)) ^ (P * P))) * hden
        - b * hp1
    rw [hb2, hb, mul_zero]
  · -- `den_can`
    intro x y hx hy hne b hb
    rw [Dd_S hp hP hm hr' h2k hrp F _ φ hne] at hb
    obtain ⟨V, e, u, u', hV, hu⟩ := DdA_pinv hp hP hm hr' h2k hrp F (HeckeC3RouteCLab.uapart hp hP hm hr' h2k hrp) hx hy hne
    have hV' : inl (φ (DdA hp hP hm hr' h2k hrp F _ x y * V)) = κ ((1 + OL.iR) ^ e * u) :=
      congrArg (fun z => (inl (φ z) : Q2 B (φ (tA hp hP hm hr' h2k hrp F (HeckeC3RouteCLab.uapart hp hP hm hr' h2k hrp))))) hV
    have hu' := congrArg κ hu
    rw [map_mul, map_one] at hu'
    rw [map_mul φ, map_mul inl, map_mul, map_pow, map_add, map_one, hκ] at hV'
    refine can1i_pow hi' hcan2 e b ?_
    have : (1 + inl (φ (AF.of OL.iR))) ^ e * κ u * b = 0 := by
      rw [← hV']; linear_combination inl (φ V) * hb
    linear_combination κ u' * this - (1 + inl (φ (AF.of OL.iR))) ^ e * b * hu'
  · -- `val`
    intro x y hx hy hne
    rw [Dd_S hp hP hm hr' h2k hrp F _ φ hne, Nn_S hp hP hm hr' h2k hrp F _ φ hne, ← map_mul, ← map_mul,
      wDd hp hP hm hr' h2k hrp F _ hx hy hne (hW x y hx hy hne)]
  · -- `pc`
    intro x y hx hy hne
    obtain ⟨s, hs⟩ := hpc ⟨(x, y), hx, hy, hne⟩
    refine ⟨inl s, ?_⟩
    have h := congrArg (inl : B →+* Q2 B (φ (tA hp hP hm hr' h2k hrp F (HeckeC3RouteCLab.uapart hp hP hm hr' h2k hrp)))) hs
    rw [map_add, map_add, map_mul, map_mul, map_add, map_one, map_ofNat] at h
    exact h
  · -- `res`
    intro x y hx hy hne
    obtain ⟨s, hs⟩ := hres ⟨(x, y), hx, hy, hne⟩
    refine ⟨inl s, ?_⟩
    have h := congrArg (inl : B →+* Q2 B (φ (tA hp hP hm hr' h2k hrp F (HeckeC3RouteCLab.uapart hp hP hm hr' h2k hrp)))) hs
    rw [map_add, map_one, map_mul, map_add, map_one] at h
    exact h

include hp hP hm hr' h2k hrp in
/-- **L3.3: `localWit_of_torAct_u`**. For route C's normalisation (`p = 2P + 1` prime, `r² ≡ −1`,
`Per2`) and any `F_off` datum `D`, a local witness `LocalWit p r (fx D) (lcx D) m` (`m + 1 = 2P²`): the ring
`B' = B[S]/(S² − φ t)` over the unramified place `φ : A → B` of `τ_{e_ι}` for route C's `torAct_u`. -/
theorem localWit_of_torAct_u (Fd : FOffData P) {m : ℕ} (hmP : m + 1 = 2 * P * P) :
    Nonempty (LocalWit (2 * P + 1) r (fx Fd) (lcx Fd) m) :=
  localWit_core hp hP hm hr' h2k hrp (HeckeC3RouteCLab.foff_of_data hp hP hm hr' h2k hrp Fd) Fd (fun _ => rfl) hmP

end main

/-! ## Axiom guards -/

/-- info: 'TDLean.Millennium.HeckeC3TorBridgeU.fx_val_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fx_val_gen

/-- info: 'TDLean.Millennium.HeckeC3TorBridgeU.q2_nondeg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms q2_nondeg

/-- info: 'TDLean.Millennium.HeckeC3TorBridgeU.Dd_S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Dd_S

/-- info: 'TDLean.Millennium.HeckeC3TorBridgeU.Nn_S' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Nn_S

/-- info: 'TDLean.Millennium.HeckeC3TorBridgeU.DdA_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DdA_val

/-- info: 'TDLean.Millennium.HeckeC3TorBridgeU.wDd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms wDd

/-- info: 'TDLean.Millennium.HeckeC3TorBridgeU.DdA_pinv' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DdA_pinv

/-- info: 'TDLean.Millennium.HeckeC3TorBridgeU.pair_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pair_val

/-- info: 'TDLean.Millennium.HeckeC3TorBridgeU.conj_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms conj_val

/-- info: 'TDLean.Millennium.HeckeC3TorBridgeU.hpair_u' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hpair_u

/-- info: 'TDLean.Millennium.HeckeC3TorBridgeU.hc_u' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hc_u

/-- info: 'TDLean.Millennium.HeckeC3TorBridgeU.num_root' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms num_root

/-- info: 'TDLean.Millennium.HeckeC3TorBridgeU.localWit_core' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms localWit_core

/-- info: 'TDLean.Millennium.HeckeC3TorBridgeU.localWit_of_torAct_u' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms localWit_of_torAct_u

end TDLean.Millennium.HeckeC3TorBridgeU

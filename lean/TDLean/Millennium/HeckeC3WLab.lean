import TDLean.Millennium.HeckeC3Inertia
import TDLean.Millennium.HeckeC3Ladder
import TDLean.Millennium.HeckeC3EdsRoot
import TDLean.Millennium.HeckeC3FOff

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

/-!
# PairCong consolidation L3.3 (A-level): the orbit units `w_h ∈ A = ℤ₍₂₎[i][T]/F_off` at every label

`docs/paircong_consolidation.md` §7, §8 (row L3.3). `A = AF Fd.Q` is route C's torsor algebra in the good
coordinate `u` (`HeckeC3TorU.RouteC.fdata`). For every nonzero label `h = (x, y)` (mod `p`) this file
builds `w_h, y_h ∈ A` with

* **values** `val_k (w_h) = w(h·g_k)` (route C's orbit unit `wlab` at the label `h·g_k`, `g_k = rep k` the
  representative of the `k`-th root), and
* **`w_h = 1 + (1+i)·y_h`**.

Construction (§3 of the design, the "integrality lemma"):
* `L_h ∈ A` with values `u(h·g_k) = (1 − D x₀(h·g_k)²)/4`: route C's ladder `(Φ, Ψ) = emMul i (S, 1) a_h b_h`
  over `A[S]/(S² − t)` (`HeckeC3Ladder.ladM`), `N = Ψ² − DΦ²`, `z = 4Ψ²`, pseudo-inverted and made integral
  (`lift_gen`, a version of `HeckeC3Ladder.lift_of_ratio` for any monic polynomial over `ℤ₍₂₎[i]`). The
  polynomial is `ψ_p(u)/p` (`psiOL`): `ψ_p` has leading coefficient `p` (odd, a unit of `ℤ₍₂₎[i]`) and
  vanishes at the `u`-value of **every** nonzero label (`edsRoot_all`, axis labels included; the proof of
  `HeckeC3EdsRoot.edsRoot` with `wB_ndvd` in place of the transversal bounds);
* `Dn(L_h) = 1 − (1 − i)L_h` is a **unit of `A`** (`unit_of_vals`: values invertible and `≡ 1 mod (1+i)`),
  and `w_h := −(2L_h + i)·Dn(L_h)⁻¹`, `y_h := −(L_h + 1)·Dn(L_h)⁻¹` (`HeckeC3GoodU.w_u`, `y_u`).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.HeckeC3WLab

open TDLean.Constructive (CxQ)
open TDLean.TorsorAlg (Fev vsum vsum_succ vsum_zero vsum_congr vsum_mul_left)
open TDLean.Millennium.HeckeC3Unram (rh_sub rh_neg)
open TDLean.Millennium.HeckeC3OddLoc (OL)
open TDLean.Millennium.HeckeC3PolyQuot (QD AF Fev_map vsum_map)
open TDLean.Millennium.HeckeC3Frob (hom integral_of_root)
open TDLean.Millennium.HeckeC3PseudoInv (pinv_of_values)
open TDLean.Millennium.HeckeC3TorU (FData TorVals)
open TDLean.Millennium.HeckeC3GroupG (Enum)
open TDLean.Millennium.HeckeC3Ladder (hom_root hom_map cx_unit can1i_A val_of')
open TDLean.Constructive.EllGoodModel (Dt)

/-! ## 1. Generic: integral lifts and units of `A` from values -/

section gen

variable {G : Type} [CommGroup G] [DecidableEq G] {E : Enum G} (Fd : FData E)

/-- **integral lift from a ratio of values**, for any monic `F'` over `ℤ₍₂₎[i]` vanishing at the target
values: `val N = val z · v_k` with `val z` invertible ⟹ some `L ∈ A` has `val L = v_k` -/
theorem lift_gen
    (hred : ∀ (z : AF Fd.Q) (k : ℕ), (∃ w, z ^ k = (1 + AF.of OL.iR) * w) → ∃ w, z = (1 + AF.of OL.iR) * w)
    (fq : ℕ → OL) (n : ℕ) (hn : 1 ≤ n) (v : ℕ → CxQ)
    (hv : ∀ k, k < Fd.m + 1 → Fev OL.toCxQ fq 1 n (v k) = 0)
    (N z : AF Fd.Q) (hz : ∀ k (hk : k < Fd.m + 1), ∃ w, AF.val k hk z * w = 1)
    (hN : ∀ k (hk : k < Fd.m + 1), AF.val k hk N = AF.val k hk z * v k) :
    ∃ L : AF Fd.Q, ∀ k (hk : k < Fd.m + 1), AF.val k hk L = v k := by
  obtain ⟨V, c, hc, hzV⟩ := pinv_of_values TDLean.Millennium.HeckeC3PseudoInv.OLF.one_ne_zero'
    TDLean.Millennium.HeckeC3PseudoInv.OLF.dom z hz
  obtain ⟨e, u, u', rfl, hu⟩ := TDLean.Millennium.HeckeC3PseudoInv.OLF.decomp c hc
  have hval : ∀ k (hk : k < Fd.m + 1), AF.val k hk (N * V)
      = OL.toCxQ ((1 + OL.iR) ^ e * u) * v k := by
    intro k hk
    have h := congrArg (AF.val k hk) hzV
    rw [map_mul, val_of'] at h
    rw [map_mul, hN k hk, ← h]; ring
  have hc' : (AF.of ((1 + OL.iR) ^ e * u) : AF Fd.Q) = (1 + AF.of OL.iR) ^ e * AF.of u := by
    rw [map_mul, map_pow, map_add, map_one]
  have hhom : hom AF.of fq n (N * V) ((1 + AF.of OL.iR) ^ e * AF.of u) = 0 := by
    refine AF.eq_of_val fun k hk => ?_
    rw [hom_map, TorVals.val_comp_of, hval k hk, ← hc', val_of', hom_root, map_zero, hv k hk, mul_zero]
  have hu' : (AF.of u : AF Fd.Q) * AF.of u' = 1 := by rw [← map_mul, hu, map_one]
  obtain ⟨W, hW⟩ := integral_of_root AF.of fq n (can1i_A Fd) hred hn hu' e (N * V) hhom
  refine ⟨W, fun k hk => ?_⟩
  rw [← hc'] at hW
  have h1 := congrArg (AF.val k hk) hW
  rw [hval k hk, show AF.val k hk (AF.of ((1 + OL.iR) ^ e * u) * W)
    = OL.toCxQ ((1 + OL.iR) ^ e * u) * AF.val k hk W from by rw [map_mul, val_of']] at h1
  have h2 := cx_unit e hu
  linear_combination (-(((1 - CxQ.i) * CxQ.invInt 2) ^ e * OL.toCxQ u')) * h1
    + (v k - AF.val k hk W) * h2

theorem unit_step {z yz : AF Fd.Q} (hzy : z = 1 + (1 + AF.of OL.iR) * yz) {U U' : AF Fd.Q} (hU : U * U' = 1) :
    ∀ (e : ℕ) (V : AF Fd.Q), z * V = (1 + AF.of OL.iR) ^ e * U → ∃ v, z * v = 1
  | 0, V, h => ⟨V * U', by rw [← mul_assoc, h, pow_zero, one_mul, hU]⟩
  | e + 1, V, h => by
    have hV : V = (1 + AF.of OL.iR) * ((1 + AF.of OL.iR) ^ e * U - yz * V) := by
      linear_combination h - V * hzy
    refine unit_step hzy hU e ((1 + AF.of OL.iR) ^ e * U - yz * V) (sub_eq_zero.mp (can1i_A Fd _ ?_))
    linear_combination (-z) * hV + h

/-- **units of `A` from values**: invertible values and `z ≡ 1 (mod 1+i)` ⟹ `z` is a unit -/
theorem unit_of_vals {z yz : AF Fd.Q} (hzy : z = 1 + (1 + AF.of OL.iR) * yz)
    (hz : ∀ k (hk : k < Fd.m + 1), ∃ w, AF.val k hk z * w = 1) : ∃ v, z * v = 1 := by
  obtain ⟨V, c, hc, hzV⟩ := pinv_of_values TDLean.Millennium.HeckeC3PseudoInv.OLF.one_ne_zero'
    TDLean.Millennium.HeckeC3PseudoInv.OLF.dom z hz
  obtain ⟨e, u, u', rfl, hu⟩ := TDLean.Millennium.HeckeC3PseudoInv.OLF.decomp c hc
  have hu' : (AF.of u : AF Fd.Q) * AF.of u' = 1 := by rw [← map_mul, hu, map_one]
  refine unit_step Fd hzy hu' e V ?_
  rw [hzV, map_mul, map_pow, map_add, map_one]

end gen

/-! ## 2. `ψ_p` at every nonzero label, and `ψ_p/p` as a monic polynomial over `ℤ₍₂₎[i]` -/

section eds

open TDLean.Constructive
open TDLean.Millennium.HeckeC3Cx
open TDLean.Millennium.HeckeC3CxMul
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.HeckeC3Digit (obB tP)
open TDLean.Millennium.HeckeC3TorsorRoots

/-- **`ψ_p(x₀) = 0` at every nonzero label** `(x, y)` (axis labels included) -/
theorem edsRoot_all {P r : ℕ} (hp : IsPrime (2 * P + 1)) (hP : 1 ≤ P)
    (hm : ((2 * P + 1 : ℕ) : ℤ) = 4 * ((P / 2 : ℕ) : ℤ) + 1) (hr' : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1)
    (h2k : Per2 P P (tP P)) {x y : ℕ} (hx : x < 2 * P + 1) (hy : y < 2 * P + 1) (hne : x ≠ 0 ∨ y ≠ 0) :
    TDLean.Millennium.HeckeC3EdsRoot.psiE (xv P r hP hm hr' h2k (x, y)) (2 * P + 1) = 0 := by
  have hT := torDataB P r hP ((P / 2 : ℕ) : ℤ) hm hr' P hP (tP P) h2k
  have hS := hT x y hx hy hne
  have hz : xn (wB (2 * P + 1) r x y) = xv P r hP hm hr' h2k (x, y) * xd (wB (2 * P + 1) r x y) :=
    CxQ.mk_eq_mk hS.1
  have ew := wB_apz P r x y
  have eN : xn (wB (2 * P + 1) r x y)
      = xn (Cx.apz (wbA (2 * P + 1) r x y) (wbB (2 * P + 1) r x y) (2 * P)) := CxQ.mk_eq_mk (Cx.ellXN_congr ew)
  have eD : xd (wB (2 * P + 1) r x y)
      = xd (Cx.apz (wbA (2 * P + 1) r x y) (wbB (2 * P + 1) r x y) (2 * P)) := CxQ.mk_eq_mk (Cx.ellXD_congr ew)
  rw [eN, eD] at hz
  exact TDLean.Millennium.HeckeC3EdsRoot.edsW_root_apz hp hP (wB_ndvd hm hr' hx hy hne) hz

/-- `ψ_p(u) = 0` (good coordinate `u = (1 − D x₀²)/4`) at every nonzero label -/
theorem psiU_root_all {P r : ℕ} (hp : IsPrime (2 * P + 1)) (hP : 1 ≤ P)
    (hm : ((2 * P + 1 : ℕ) : ℤ) = 4 * ((P / 2 : ℕ) : ℤ) + 1) (hr' : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1)
    (h2k : Per2 P P (tP P)) {x y : ℕ} (hx : x < 2 * P + 1) (hy : y < 2 * P + 1) (hne : x ≠ 0 ∨ y ≠ 0) :
    TDLean.Millennium.HeckeC3EDS.psiU CxQ.i
      (TDLean.Millennium.HeckeC3TorU.RouteC.uOf (xv P r hP hm hr' h2k (x, y))) (2 * P + 1) = 0 := by
  rw [TDLean.Millennium.HeckeC3RouteCLab.uOf_eq_uO]
  exact TDLean.Millennium.HeckeC3EDS.psiU_root_of CxQ.i_sq (TDLean.Millennium.HeckeC3EDS.four_uO _)
    (edsRoot_all hp hP hm hr' h2k hx hy hne) (TDLean.Millennium.HeckeC3EDS.cxq_can4 _)

open TDLean.Millennium.HeckeC3PolyU in
/-- **`ψ_p(u)/p` is monic of degree `P² + P` over `ℤ₍₂₎[i]`** (`p` odd) -/
theorem psiOL (P : ℕ) : ∃ fq : ℕ → OL, ∀ u : CxQ,
    TDLean.Millennium.HeckeC3EDS.psiU CxQ.i u (2 * P + 1) = 0 → Fev OL.toCxQ fq 1 (P * P + P) u = 0 := by
  obtain ⟨L, hL, htop, hlc⟩ := deg_psiU_p P
  have hodd : ((2 * P + 1 : ℕ) : ℤ) % 2 = 1 := by omega
  let ip : OL := OL.mk ⟨1, ((2 * P + 1 : ℕ) : ℤ), hodd⟩
  refine ⟨fun k => OL.gi (gc L k) * ip, fun u hu => ?_⟩
  have e0 : TDLean.TorsorAlg.ev HeckeC3FOff.gC u L = 0 := by
    rw [← lift_mk, hL, HeckeC3FOff.psiU_eval]; exact hu
  rw [HeckeC3FOff.ev_Fev HeckeC3FOff.gC u L (P * P + P) htop, hlc] at e0
  have hip : OL.toCxQ ip = CxQ.invInt ((2 * P + 1 : ℕ) : ℤ) := by
    change TDLean.Millennium.HeckeC3TorsorRoots.gi CxQ.i CxQ.i_sq 1 * CxQ.invInt ((2 * P + 1 : ℕ) : ℤ) = _
    rw [map_one, one_mul]
  have hg : ∀ z : GaussianInt, OL.toCxQ (OL.gi z) = HeckeC3FOff.gC z := fun z => OL.lift_gi _ _ _ _ z
  have hpc : HeckeC3FOff.gC ((2 * P + 1 : ℕ) : GaussianInt) = (((2 * P + 1 : ℕ) : ℤ) : CxQ) := by
    rw [map_natCast, Int.cast_natCast]
  have hd := CxQ.intCast_mul_invInt (d := ((2 * P + 1 : ℕ) : ℤ)) (by omega)
  unfold Fev at e0 ⊢
  rw [hpc] at e0
  have hv : vsum (fun k => OL.toCxQ (OL.gi (gc L k) * ip) * u ^ k) (P * P + P)
      = CxQ.invInt ((2 * P + 1 : ℕ) : ℤ) * vsum (fun k => HeckeC3FOff.gC (gc L k) * u ^ k) (P * P + P) := by
    rw [← vsum_mul_left]
    exact vsum_congr _ fun k _ => by rw [map_mul, hg, hip]; ring
  rw [hv, map_one]
  linear_combination CxQ.invInt ((2 * P + 1 : ℕ) : ℤ) * e0 - u ^ (P * P + P) * hd

end eds

/-! ## 3. Route C: `L_h`, `w_h`, `y_h` at every nonzero label -/

section route

open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.HeckeC3Cx (Per2)
open TDLean.Millennium.HeckeC3Digit (obB tP)
open TDLean.Millennium.HeckeC3TorsorRoots (xv aR bR aR_spec bR_spec ab_ne)
open TDLean.Millennium.HeckeC3TorU (Dinv Dinv_cx)
open TDLean.Millennium.HeckeC3TorU.RouteC (uOf uG FOff UApart fdata)
open TDLean.Millennium.HeckeC3GroupG (K Un G enumG phi phi_pow val_pos)
open TDLean.Millennium.HeckeC3Ladder.RouteC (rep tA ladM ladM_vals)
open TDLean.Millennium.HeckeC5Assembly (cxqHalfI wlab)
open TDLean.Millennium.HeckeC3CxMul (QUnit)
open TDLean.EllMul (emMul)

variable {P r : ℕ} (hp : IsPrime (2 * P + 1)) (hP : 1 ≤ P)
  (hm : ((2 * P + 1 : ℕ) : ℤ) = 4 * ((P / 2 : ℕ) : ℤ) + 1) (hr' : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1)
  (h2k : Per2 P P (tP P)) (hrp : r < 2 * P + 1)

include hp hP in
/-- a nonzero label times a unit label is nonzero -/
theorem lab_ne {g1 g2 x y : ℕ} (hg1 : g1 < 2 * P + 1) (hg2 : g2 < 2 * P + 1) (hg10 : g1 ≠ 0) (hg20 : g2 ≠ 0)
    (hx : x < 2 * P + 1) (hy : y < 2 * P + 1) (hne : x ≠ 0 ∨ y ≠ 0) :
    x * g1 % (2 * P + 1) ≠ 0 ∨ y * g2 % (2 * P + 1) ≠ 0 := by
  rcases hne with h | h
  · exact Or.inl (by
      rw [Nat.mul_comm]
      exact HeckeC5NT.mul_mod_ne_zero hp (TDLean.Millennium.HeckeC3TorsorRoots.ndvd_of_pos hg10 hg1) h hx)
  · exact Or.inr (by
      rw [Nat.mul_comm]
      exact HeckeC5NT.mul_mod_ne_zero hp (TDLean.Millennium.HeckeC3TorsorRoots.ndvd_of_pos hg20 hg2) h hy)

include hp in
/-- **the pointwise facts at one root** `g = (g₁, g₂)` for the label `h = (x, y)`: with
`(Φ, Ψ) = emMul i (x₀(g), 1) a_h b_h` and `X = x₀(h·g)`: `Ψ` invertible, `XΨ = Φ`, `X² + 1` invertible,
`w(h·g)·(X² + 1) = (1 + i)(X² − 1)` -/
theorem pt_facts {g1 g2 x y : ℕ} (hg1 : g1 < 2 * P + 1) (hg2 : g2 < 2 * P + 1) (hg10 : g1 ≠ 0)
    (hg20 : g2 ≠ 0) (hx : x < 2 * P + 1) (hy : y < 2 * P + 1) (hne : x ≠ 0 ∨ y ≠ 0) :
    QUnit (emMul CxQ.i ((obB P r hP hm hr' h2k g1 g2).xs 0, 1) (aR (2 * P + 1) x y) (bR (2 * P + 1) r x y)).2 ∧
    xv P r hP hm hr' h2k (x * g1 % (2 * P + 1), y * g2 % (2 * P + 1))
        * (emMul CxQ.i ((obB P r hP hm hr' h2k g1 g2).xs 0, 1) (aR (2 * P + 1) x y) (bR (2 * P + 1) r x y)).2
      = (emMul CxQ.i ((obB P r hP hm hr' h2k g1 g2).xs 0, 1) (aR (2 * P + 1) x y) (bR (2 * P + 1) r x y)).1 ∧
    (∃ q, (xv P r hP hm hr' h2k (x * g1 % (2 * P + 1), y * g2 % (2 * P + 1))
        * xv P r hP hm hr' h2k (x * g1 % (2 * P + 1), y * g2 % (2 * P + 1)) + 1) * q = 1) ∧
    wlab cxqHalfI (obB P r hP hm hr' h2k) (x * g1 % (2 * P + 1)) (y * g2 % (2 * P + 1))
        * (xv P r hP hm hr' h2k (x * g1 % (2 * P + 1), y * g2 % (2 * P + 1))
          * xv P r hP hm hr' h2k (x * g1 % (2 * P + 1), y * g2 % (2 * P + 1)) + 1)
      = (1 + CxQ.i) * (xv P r hP hm hr' h2k (x * g1 % (2 * P + 1), y * g2 % (2 * P + 1))
          * xv P r hP hm hr' h2k (x * g1 % (2 * P + 1), y * g2 % (2 * P + 1)) - 1) := by
  have hab := ab_ne hp hP hr' hx hy hne
  obtain ⟨hU, hX, -⟩ := HeckeC3Label.wlab_relabel hp hP hm hr' h2k hg1 hg2 hg10 hg20
    (aR_spec P x y).1 (bR_spec P r x y).1 hab (aR_spec P x y).2 (bR_spec P r x y).2
    (lab_ne hp hP hg1 hg2 hg10 hg20 hx hy hne)
  have hs := (obB P r hP hm hr' h2k (x * g1 % (2 * P + 1)) (y * g2 % (2 * P + 1))).hp cxqHalfI 0
  change (xv P r hP hm hr' h2k (x * g1 % (2 * P + 1), y * g2 % (2 * P + 1)) ^ 2 + 1)
    * (obB P r hP hm hr' h2k (x * g1 % (2 * P + 1)) (y * g2 % (2 * P + 1))).pinv cxqHalfI 0 = 1 at hs
  refine ⟨hU, hX, ⟨_, by rw [← pow_two (xv P r hP hm hr' h2k _)]; exact hs⟩, ?_⟩
  unfold wlab
  change (1 + CxQ.i) * (xv P r hP hm hr' h2k (x * g1 % (2 * P + 1), y * g2 % (2 * P + 1)) ^ 2 - 1)
    * (obB P r hP hm hr' h2k (x * g1 % (2 * P + 1)) (y * g2 % (2 * P + 1))).pinv cxqHalfI 0 * _ = _
  linear_combination ((1 + CxQ.i) * (xv P r hP hm hr' h2k (x * g1 % (2 * P + 1), y * g2 % (2 * P + 1)) ^ 2 - 1)) * hs

theorem rep_facts (hP : 1 ≤ P) (hp : IsPrime (2 * P + 1)) (k : ℕ) :
    (rep P r hp k).a.val < 2 * P + 1 ∧ (rep P r hp k).b.val < 2 * P + 1 ∧
      (rep P r hp k).a.val ≠ 0 ∧ (rep P r hp k).b.val ≠ 0 :=
  ⟨ZMod.val_lt _, ZMod.val_lt _, Nat.pos_iff_ne_zero.mp (val_pos (rep P r hp k).ha hP),
    Nat.pos_iff_ne_zero.mp (val_pos (rep P r hp k).hb hP)⟩

include hp hrp in
/-- the reducedness of `A/(1+i)` for route C -/
theorem hred_u (F : FOff P r hP hm hr' h2k) (hap : UApart hp hP hm hr' h2k hrp) :
    ∀ (z : AF (fdata hp hP hm hr' h2k hrp F hap).Q) (k : ℕ), (∃ w, z ^ k = (1 + AF.of OL.iR) * w) →
      ∃ w, z = (1 + AF.of OL.iR) * w :=
  HeckeC3Ladder.red_of_phi (fdata hp hP hm hr' h2k hrp F hap) (phi P r hr') (4 * P - 1)
    (by rw [show 4 * P - 1 + 1 = 4 * P by omega]; exact phi_pow hp hP hr' hrp)
    (HeckeC3RouteCLab.hfrob hp hP hm hr' h2k hrp)

include hp hrp in
/-- **`L_h ∈ A`** with values `u(h·g_k)` -/
theorem L_exists (F : FOff P r hP hm hr' h2k) (hap : UApart hp hP hm hr' h2k hrp)
    {x y : ℕ} (hx : x < 2 * P + 1) (hy : y < 2 * P + 1) (hne : x ≠ 0 ∨ y ≠ 0) :
    ∃ L : AF (fdata hp hP hm hr' h2k hrp F hap).Q, ∀ k (hk : k < F.m + 1), AF.val k hk L
      = uOf (xv P r hP hm hr' h2k (x * (rep P r hp k).a.val % (2 * P + 1), y * (rep P r hp k).b.val % (2 * P + 1))) := by
  obtain ⟨fq, hfq⟩ := psiOL P
  have hp0 : 0 < 2 * P + 1 := by omega
  refine lift_gen (fdata hp hP hm hr' h2k hrp F hap) (hred_u hp hP hm hr' h2k hrp F hap) fq (P * P + P)
    (le_trans hP (Nat.le_add_left P (P * P))) _
    (fun k _ => by
      obtain ⟨h1, h2, h3, h4⟩ := rep_facts (r := r) hP hp k
      exact hfq _ (psiU_root_all hp hP hm hr' h2k (Nat.mod_lt _ hp0) (Nat.mod_lt _ hp0)
        (lab_ne hp hP h1 h2 h3 h4 hx hy hne)))
    (((ladM hp hP hm hr' h2k hrp F hap (aR (2 * P + 1) x y) (bR (2 * P + 1) r x y)).2
        * (ladM hp hP hm hr' h2k hrp F hap (aR (2 * P + 1) x y) (bR (2 * P + 1) r x y)).2).a
      - AF.of (1 + 2 * OL.iR) * ((ladM hp hP hm hr' h2k hrp F hap (aR (2 * P + 1) x y) (bR (2 * P + 1) r x y)).1
        * (ladM hp hP hm hr' h2k hrp F hap (aR (2 * P + 1) x y) (bR (2 * P + 1) r x y)).1).a)
    (4 * ((ladM hp hP hm hr' h2k hrp F hap (aR (2 * P + 1) x y) (bR (2 * P + 1) r x y)).2
        * (ladM hp hP hm hr' h2k hrp F hap (aR (2 * P + 1) x y) (bR (2 * P + 1) r x y)).2).a) ?_ ?_
  · intro k hk
    obtain ⟨h1, h2, h3, h4⟩ := rep_facts (r := r) hP hp k
    obtain ⟨⟨w, hw⟩, -, -, -⟩ := pt_facts hp hP hm hr' h2k h1 h2 h3 h4 hx hy hne
    refine ⟨CxQ.invInt 4 * w * w, ?_⟩
    rw [map_mul, map_ofNat, (ladM_vals hp hP hm hr' h2k hrp F hap _ _ k hk).2]
    change 4 * ((emMul CxQ.i ((obB P r hP hm hr' h2k (rep P r hp k).a.val (rep P r hp k).b.val).xs 0, 1)
      (aR (2 * P + 1) x y) (bR (2 * P + 1) r x y)).2
      * (emMul CxQ.i ((obB P r hP hm hr' h2k (rep P r hp k).a.val (rep P r hp k).b.val).xs 0, 1)
      (aR (2 * P + 1) x y) (bR (2 * P + 1) r x y)).2) * _ = 1
    generalize (emMul CxQ.i ((obB P r hP hm hr' h2k (rep P r hp k).a.val (rep P r hp k).b.val).xs 0, 1)
      (aR (2 * P + 1) x y) (bR (2 * P + 1) r x y)).2 = Ψ at hw ⊢
    linear_combination (w * w * Ψ * Ψ) * HeckeC3Ladder.cx_four + (w * Ψ + 1) * hw
  · intro k hk
    obtain ⟨h1, h2, h3, h4⟩ := rep_facts (r := r) hP hp k
    obtain ⟨-, hX, -, -⟩ := pt_facts hp hP hm hr' h2k h1 h2 h3 h4 hx hy hne
    obtain ⟨e1, e2⟩ := ladM_vals hp hP hm hr' h2k hrp F hap (aR (2 * P + 1) x y) (bR (2 * P + 1) r x y) k hk
    rw [rh_sub, map_mul, map_mul, map_ofNat, e1, e2, val_of' (fdata hp hP hm hr' h2k hrp F hap), map_add,
      map_one, map_mul, map_ofNat, TDLean.Millennium.HeckeC3OddLoc.OL.toCxQ_iR]
    unfold uOf Dt
    generalize (emMul CxQ.i ((obB P r hP hm hr' h2k (rep P r hp k).a.val (rep P r hp k).b.val).xs 0, 1)
      (aR (2 * P + 1) x y) (bR (2 * P + 1) r x y)).1 = Φ at hX ⊢
    generalize (emMul CxQ.i ((obB P r hP hm hr' h2k (rep P r hp k).a.val (rep P r hp k).b.val).xs 0, 1)
      (aR (2 * P + 1) x y) (bR (2 * P + 1) r x y)).2 = Ψ at hX ⊢
    generalize xv P r hP hm hr' h2k (x * (rep P r hp k).a.val % (2 * P + 1), y * (rep P r hp k).b.val % (2 * P + 1)) = X at hX ⊢
    linear_combination (-(Ψ * Ψ) + (1 + 2 * CxQ.i) * X * X * Ψ * Ψ) * HeckeC3Ladder.cx_four
      + (1 + 2 * CxQ.i) * (X * Ψ + Φ) * hX

include hp hrp in
/-- **`w_h, y_h ∈ A`**: values `w(h·g_k)` and `w_h = 1 + (1+i)·y_h` -/
theorem w_exists (F : FOff P r hP hm hr' h2k) (hap : UApart hp hP hm hr' h2k hrp)
    {x y : ℕ} (hx : x < 2 * P + 1) (hy : y < 2 * P + 1) (hne : x ≠ 0 ∨ y ≠ 0) :
    ∃ wy : AF (fdata hp hP hm hr' h2k hrp F hap).Q × AF (fdata hp hP hm hr' h2k hrp F hap).Q,
      (∀ k (hk : k < F.m + 1), AF.val k hk wy.1 = wlab cxqHalfI (obB P r hP hm hr' h2k)
        (x * (rep P r hp k).a.val % (2 * P + 1)) (y * (rep P r hp k).b.val % (2 * P + 1))) ∧
      wy.1 = 1 + (1 + AF.of OL.iR) * wy.2 := by
  obtain ⟨L, hL⟩ := L_exists hp hP hm hr' h2k hrp F hap hx hy hne
  have hi : (AF.of OL.iR : AF (fdata hp hP hm hr' h2k hrp F hap).Q) * AF.of OL.iR = -1 := by
    rw [← map_mul, TDLean.Millennium.HeckeC3OddLoc.OL.iR_sq, map_neg, map_one]
  -- `Dn(L) = 1 − (1 − i)L` is a unit
  obtain ⟨v, hv⟩ := unit_of_vals (fdata hp hP hm hr' h2k hrp F hap)
    (z := 1 - (1 - AF.of OL.iR) * L) (yz := AF.of OL.iR * L) (by linear_combination (-L) * hi) (fun k hk => by
      obtain ⟨h1, h2, h3, h4⟩ := rep_facts (r := r) hP hp k
      obtain ⟨-, -, ⟨q, hq⟩, -⟩ := pt_facts hp hP hm hr' h2k h1 h2 h3 h4 hx hy hne
      refine ⟨4 * ((3 - CxQ.i) * CxQ.invInt 10) * q, ?_⟩
      rw [rh_sub, map_one, map_mul, rh_sub, map_one, val_of', TDLean.Millennium.HeckeC3OddLoc.OL.toCxQ_iR, hL k hk]
      have h4u := HeckeC3RouteCLab.four_uOf (xv P r hP hm hr' h2k
        (x * (rep P r hp k).a.val % (2 * P + 1), y * (rep P r hp k).b.val % (2 * P + 1)))
      have h10 := CxQ.intCast_mul_invInt (d := 10) (by decide)
      rw [show ((10 : ℤ) : CxQ) = 10 by norm_num] at h10
      unfold Dt at h4u
      generalize xv P r hP hm hr' h2k
        (x * (rep P r hp k).a.val % (2 * P + 1), y * (rep P r hp k).b.val % (2 * P + 1)) = X at h4u hq ⊢
      generalize uOf X = u at h4u ⊢
      linear_combination (10 * CxQ.invInt 10) * hq + h10
        + (-(CxQ.invInt 10 * q * (X * X + 1)) - 2 * (3 - CxQ.i) * CxQ.invInt 10 * q * X * X) * CxQ.i_sq
        - ((3 - CxQ.i) * CxQ.invInt 10 * q * (1 - CxQ.i)) * h4u)
  refine ⟨(-(2 * L + AF.of OL.iR) * v, -(L + 1) * v), fun k hk => ?_, by linear_combination hv⟩
  obtain ⟨h1, h2, h3, h4⟩ := rep_facts (r := r) hP hp k
  obtain ⟨-, -, -, hw⟩ := pt_facts hp hP hm hr' h2k h1 h2 h3 h4 hx hy hne
  have hv' := congrArg (AF.val k hk) hv
  simp only [map_mul, rh_sub, map_one, val_of' (fdata hp hP hm hr' h2k hrp F hap), TDLean.Millennium.HeckeC3OddLoc.OL.toCxQ_iR, hL k hk] at hv'
  change AF.val k hk (-(2 * L + AF.of OL.iR) * v) = _
  rw [map_mul, rh_neg, map_add, map_mul, map_ofNat, val_of' (fdata hp hP hm hr' h2k hrp F hap), TDLean.Millennium.HeckeC3OddLoc.OL.toCxQ_iR, hL k hk]
  have h4u := HeckeC3RouteCLab.four_uOf (xv P r hP hm hr' h2k
    (x * (rep P r hp k).a.val % (2 * P + 1), y * (rep P r hp k).b.val % (2 * P + 1)))
  have hWu := TDLean.Millennium.HeckeC3GoodU.w_u CxQ.i_sq TDLean.Millennium.HeckeC3EDS.cxq_can2
    (t := xv P r hP hm hr' h2k (x * (rep P r hp k).a.val % (2 * P + 1), y * (rep P r hp k).b.val % (2 * P + 1))
      * xv P r hP hm hr' h2k (x * (rep P r hp k).a.val % (2 * P + 1), y * (rep P r hp k).b.val % (2 * P + 1)))
    (u := uOf (xv P r hP hm hr' h2k (x * (rep P r hp k).a.val % (2 * P + 1), y * (rep P r hp k).b.val % (2 * P + 1))))
    (by linear_combination h4u) hw
  unfold TDLean.Millennium.HeckeC3GoodU.Dnu at hWu
  generalize wlab cxqHalfI (obB P r hP hm hr' h2k)
    (x * (rep P r hp k).a.val % (2 * P + 1)) (y * (rep P r hp k).b.val % (2 * P + 1)) = W at hWu ⊢
  generalize uOf (xv P r hP hm hr' h2k
    (x * (rep P r hp k).a.val % (2 * P + 1), y * (rep P r hp k).b.val % (2 * P + 1))) = u at hWu hv' ⊢
  linear_combination (-(AF.val k hk v)) * hWu + W * hv'

/-! ### Labels in `𝔽_p`: class invariance of `w(h·g)` -/

theorem val_mulK {x : ℕ} (hx : x < 2 * P + 1) (a : K P) : x * a.val % (2 * P + 1) = ((x : K P) * a).val := by
  rw [ZMod.val_mul, HeckeC3RouteCLab.val_cast hx]

include hp hrp in
/-- one step of `[i]` on labels leaves `w` unchanged -/
theorem wK_step {c d : K P} (hne : c ≠ 0 ∨ d ≠ 0) :
    wlab cxqHalfI (obB P r hP hm hr' h2k) ((r : K P) * c).val ((-(r : K P)) * d).val
      = wlab cxqHalfI (obB P r hP hm hr' h2k) c.val d.val := by
  rw [TDLean.Millennium.HeckeC3TorU.RouteC.lab_r, TDLean.Millennium.HeckeC3TorU.RouteC.lab_nr hrp]
  have hne' : c.val ≠ 0 ∨ d.val ≠ 0 := by
    rcases hne with h | h
    · exact Or.inl (Nat.pos_iff_ne_zero.mp (HeckeC3RouteCLab.val_pos_of_ne h))
    · exact Or.inr (Nat.pos_iff_ne_zero.mp (HeckeC3RouteCLab.val_pos_of_ne h))
  exact HeckeC3Conj.wlab_sig hP hp hrp hm hr' h2k (ZMod.val_lt c) (ZMod.val_lt d) hne'

include hp hrp in
theorem wK_iter : ∀ (k : ℕ) {c d : K P}, (c ≠ 0 ∨ d ≠ 0) →
    wlab cxqHalfI (obB P r hP hm hr' h2k) ((r : K P) ^ k * c).val ((-(r : K P)) ^ k * d).val
      = wlab cxqHalfI (obB P r hP hm hr' h2k) c.val d.val
  | 0, c, d, _ => by rw [pow_zero, pow_zero, one_mul, one_mul]
  | k + 1, c, d, hne => by
    have hr0 := HeckeC3RouteCLab.r_ne hp hP hr'
    have hnr : -(r : K P) ≠ 0 := HeckeC3RouteCLab.neg_ne hr0
    have hne1 : (r : K P) * c ≠ 0 ∨ (-(r : K P)) * d ≠ 0 := by
      rcases hne with h | h
      · exact Or.inl (HeckeC3RouteCLab.mul_ne hp hP hr' hr0 h)
      · exact Or.inr (HeckeC3RouteCLab.mul_ne hp hP hr' hnr h)
    rw [pow_succ, pow_succ, mul_assoc, mul_assoc, wK_iter k hne1, wK_step hp hP hm hr' h2k hrp hne]

include hp hrp in
/-- **`w(h·g)` depends only on the class of `g`** -/
theorem wlab_class {x y : ℕ} (hx : x < 2 * P + 1) (hy : y < 2 * P + 1) (hne : x ≠ 0 ∨ y ≠ 0) {u v : Un P}
    (huv : (G.mk u : G P r hr') = G.mk v) :
    wlab cxqHalfI (obB P r hP hm hr' h2k) (x * u.a.val % (2 * P + 1)) (y * u.b.val % (2 * P + 1))
      = wlab cxqHalfI (obB P r hP hm hr' h2k) (x * v.a.val % (2 * P + 1)) (y * v.b.val % (2 * P + 1)) := by
  obtain ⟨k, h1, h2⟩ := G.exact huv
  rw [val_mulK hx, val_mulK hy, val_mulK hx, val_mulK hy, h1, h2]
  have hne' : (x : K P) * u.a ≠ 0 ∨ (y : K P) * u.b ≠ 0 := by
    rcases hne with h | h
    · exact Or.inl (HeckeC3RouteCLab.mul_ne hp hP hr' (HeckeC3GroupG.K_ne_zero P (Nat.pos_iff_ne_zero.mpr h) hx)
        (HeckeC3GroupG.unit_ne u.ha hP))
    · exact Or.inr (HeckeC3RouteCLab.mul_ne hp hP hr' (HeckeC3GroupG.K_ne_zero P (Nat.pos_iff_ne_zero.mpr h) hy)
        (HeckeC3GroupG.unit_ne u.hb hP))
  rw [show (x : K P) * ((r : K P) ^ k * u.a) = (r : K P) ^ k * ((x : K P) * u.a) by ring,
    show (y : K P) * ((-(r : K P)) ^ k * u.b) = (-(r : K P)) ^ k * ((y : K P) * u.b) by ring,
    wK_iter hp hP hm hr' h2k hrp k hne']

/-! ### All labels at once -/

/-- the specification of `(w_h, y_h)` at the label `h = (x, y)` -/
def WSpec (P r : ℕ) (hp : IsPrime (2 * P + 1)) (hP : 1 ≤ P)
    (hm : ((2 * P + 1 : ℕ) : ℤ) = 4 * ((P / 2 : ℕ) : ℤ) + 1) (hr' : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1)
    (h2k : Per2 P P (tP P)) (hrp : r < 2 * P + 1) (F : FOff P r hP hm hr' h2k) (hap : UApart hp hP hm hr' h2k hrp)
    (x y : ℕ) (wy : AF (fdata hp hP hm hr' h2k hrp F hap).Q × AF (fdata hp hP hm hr' h2k hrp F hap).Q) : Prop :=
  (∀ k (hk : k < F.m + 1), AF.val k hk wy.1 = wlab cxqHalfI (obB P r hP hm hr' h2k)
    (x * (rep P r hp k).a.val % (2 * P + 1)) (y * (rep P r hp k).b.val % (2 * P + 1))) ∧
  wy.1 = 1 + (1 + AF.of OL.iR) * wy.2

include hp hrp in
/-- **`w_h, y_h` for all labels at once** (finite choice) -/
theorem wF_exists (F : FOff P r hP hm hr' h2k) (hap : UApart hp hP hm hr' h2k hrp) :
    ∃ wF : ℕ → ℕ → AF (fdata hp hP hm hr' h2k hrp F hap).Q × AF (fdata hp hP hm hr' h2k hrp F hap).Q,
      ∀ x y, x < 2 * P + 1 → y < 2 * P + 1 → (x ≠ 0 ∨ y ≠ 0) →
        WSpec P r hp hP hm hr' h2k hrp F hap x y (wF x y) := by
  have hrow : ∀ x, x < 2 * P + 1 → ∃ g : ℕ → AF (fdata hp hP hm hr' h2k hrp F hap).Q × AF (fdata hp hP hm hr' h2k hrp F hap).Q,
      ∀ y, y < 2 * P + 1 → (x ≠ 0 ∨ y ≠ 0) → WSpec P r hp hP hm hr' h2k hrp F hap x y (g y) := by
    intro x hx
    refine HeckeC3PolyQuot.fin_choice (p := fun y wy => (x ≠ 0 ∨ y ≠ 0) → WSpec P r hp hP hm hr' h2k hrp F hap x y wy)
      (2 * P + 1) fun y hy => ?_
    by_cases h0 : x = 0 ∧ y = 0
    · exact ⟨0, fun hne => (by rcases hne with h | h; exacts [(h h0.1).elim, (h h0.2).elim])⟩
    · have hne : x ≠ 0 ∨ y ≠ 0 := by
        by_cases hx0 : x = 0
        · exact Or.inr fun hy0 => h0 ⟨hx0, hy0⟩
        · exact Or.inl hx0
      obtain ⟨wy, hwy⟩ := w_exists hp hP hm hr' h2k hrp F hap hx hy hne
      exact ⟨wy, fun _ => hwy⟩
  obtain ⟨g, hg⟩ := HeckeC3PolyQuot.fin_choice (p := fun x (g : ℕ → AF (fdata hp hP hm hr' h2k hrp F hap).Q × AF (fdata hp hP hm hr' h2k hrp F hap).Q) =>
      ∀ y, y < 2 * P + 1 → (x ≠ 0 ∨ y ≠ 0) → WSpec P r hp hP hm hr' h2k hrp F hap x y (g y)) (2 * P + 1) hrow
  exact ⟨fun x y => g x y, fun x y hx hy hne => hg x hx y hy hne⟩

end route

end TDLean.Millennium.HeckeC3WLab

/-! ## Axiom guards -/

/-- info: 'TDLean.Millennium.HeckeC3WLab.lift_gen' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3WLab.lift_gen

/-- info: 'TDLean.Millennium.HeckeC3WLab.unit_of_vals' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3WLab.unit_of_vals

/-- info: 'TDLean.Millennium.HeckeC3WLab.edsRoot_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3WLab.edsRoot_all

/-- info: 'TDLean.Millennium.HeckeC3WLab.psiU_root_all' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3WLab.psiU_root_all

/-- info: 'TDLean.Millennium.HeckeC3WLab.psiOL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3WLab.psiOL

/-- info: 'TDLean.Millennium.HeckeC3WLab.pt_facts' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3WLab.pt_facts

/-- info: 'TDLean.Millennium.HeckeC3WLab.L_exists' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3WLab.L_exists

/-- info: 'TDLean.Millennium.HeckeC3WLab.w_exists' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3WLab.w_exists

/-- info: 'TDLean.Millennium.HeckeC3WLab.wlab_class' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3WLab.wlab_class

/-- info: 'TDLean.Millennium.HeckeC3WLab.wF_exists' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3WLab.wF_exists

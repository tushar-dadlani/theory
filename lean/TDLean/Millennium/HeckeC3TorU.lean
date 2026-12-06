import TDLean.Millennium.HeckeC3GroupG
import TDLean.Millennium.HeckeC3Frob
import TDLean.Millennium.HeckeC3GoodU
import TDLean.Millennium.HeckeC3Conj

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

/-!
# PairCong consolidation L3.1: the torsor action on `A = ℤ₍₂₎[i][T]/F_off` in the good coordinate `u`

`docs/paircong_consolidation.md` §3, §6, §7, §8 (L3.1).

## §1–§3: torsor from values (abstract)

Data:
* `E : Enum G` (a finite commutative group, enumerated, `HeckeC3GroupG`);
* `Fd : FData G E`: a monic `F = Σ_{k≤m} f_k X^k + X^{m+1}` over `OL = ℤ₍₂₎[i]` with `m + 1 = |G|`, and roots
  `ρ g ∈ CxQ` (`g ∈ G`), pairwise apart. This gives `Fd.Q : QD OL CxQ` (roots `ρ (en j)`), and
  `A = AF Fd.Q = R[T]/F`;
* `V : TorVals Fd`: elements `L g ∈ A` whose value at the root `ρ h` is `ρ (g h)`; an involutive
  multiplicative `bar` with `D·conj(ρ (bar h)) = i + D̄·ρ h`; an element `φ` (intended `1 + i`) of finite
  order with `ρ(φh)(1 − 4ρ h) = ρ h (ρ h − 1 + i)` (route C's `[1+i]` on `u`, `HeckeC3GoodU.mul1i_u`).

Output **`TorVals.torAct : TorAct (presOL Fd.Q) G`**, every field proved:
* `σ_g := lift (T ↦ L g)`; `val_sg`: `val_k ∘ σ_g = val_{ix(g·en k)}`; `σ_one`, `σ_mul` by values;
* `c := lift (r ↦ conj r, T ↦ (i + D̄T)/D)`; `val_cc`: `val_k ∘ c = conj ∘ val_{ix(bar(en k))}`; `c_c`, `c_σ`
  by values;
* `hprod` in universal form (`hprod_univ`, any `A`-algebra, so also the dual numbers): the coefficients of
  `∏_{g}(X − σ_g T)` are those of `F` (`coeff`, by values and `coeff_eq_of_roots`);
* `σ_φ T ≡ T²` (`HeckeC3GoodU.frob_res`), `σ_φ^{e+1} = id` ⟹ `z^{2^{e+1}} ≡ z` ⟹ `hsep`, `hdec`
  (`HeckeC3Frob`); `hnd` (`hnd_OL`).

## §4: route C (`RouteC`)

`G = HeckeC3GroupG.G P r hr'` with `enumG` (`n = P²`). `uG : G → CxQ`, `[v] ↦ (1 − D·x₀(v)²)/4`, well
defined by `x₀(σv) = −x₀(v)` (`uAB_iter`, from `hXsig_torOrbitB`). `FOff`: the abstract `F_off` (monic,
degree `P²`, roots at all off-axis `u`-values). `RouteCHyp`: the named hypotheses still open here (apartness
`UApart`, the ladder elements `L g` with their values, conjugation `hconj`, `[1+i]` on `u` `hfrob`).
`bar` (coordinate swap) and `φ = [1 + i]`, `φ^{4P} = 1` are proved. **`torAct_u`**.
-/

namespace TDLean.Millennium.HeckeC3TorU

open TDLean.Constructive (CxQ)
open TDLean.TorsorAlg (Fev vsum vsum_succ vsum_zero vsum_congr tl tl_length lev_tl allZ_tl AllZ lagrange shift)
open TDLean.Millennium.HeckeC3Unram (Pres pev pev_cons pev_nil lprod lprod_cons lprod_nil rh_sub rh_neg TorAct Compat)
open TDLean.Millennium.HeckeC3OddLoc (OL)
open TDLean.Millennium.HeckeC3PolyQuot (QD AF Fev_map vsum_sub)
open TDLean.Millennium.HeckeC3PseudoDiv (idx pv pv_spec)
open TDLean.Millennium.HeckeC3Frob
open TDLean.Millennium.HeckeC3Conj (cjQ cjQHom cjQ_mul cjQ_add cjQ_i cjQ_intCast cjQ_cjQ cjQ_one)
open TDLean.Millennium.HeckeC3GroupG (Enum glE mem_glE)
open TDLean.Constructive.EllGoodModel (Dt)

/-! ## 0. Lists and products -/

section lists

variable {B : Type} [CommRing B]

theorem lprod_zero (f : ℕ → B) : ∀ n i, i < n → f i = 0 → lprod f (idx n) = 0
  | 0, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | n + 1, i, hi, h => by
    rw [idx, lprod_cons]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h' | h'
    · rw [lprod_zero f n i h' h, mul_zero]
    · rw [← h', h, zero_mul]

theorem lprod_idx_succ (f : ℕ → B) : ∀ m, lprod f (idx (m + 1)) = f 0 * lprod (fun k => f (k + 1)) (idx m)
  | 0 => by
    change f 0 * lprod f [] = f 0 * lprod (fun k => f (k + 1)) []
    rw [lprod_nil, lprod_nil]
  | m + 1 => by
    change f (m + 1) * lprod f (idx (m + 1)) = f 0 * (f (m + 1) * lprod (fun k => f (k + 1)) (idx m))
    rw [lprod_idx_succ f m]; ring

theorem lprod_map_list {G : Type} (f : G → B) (h : ℕ → G) :
    ∀ L : List ℕ, lprod (fun k => f (h k)) L = lprod f (L.map h)
  | [] => rfl
  | k :: L => by rw [lprod_cons, List.map_cons, lprod_cons, lprod_map_list f h L]

theorem pev_tl (X : B) : ∀ (v : ℕ → B) (n : ℕ), pev (tl v n) X = vsum (fun k => v k * X ^ k) n
  | _, 0 => rfl
  | v, n + 1 => by
    rw [TDLean.TorsorAlg.vsum_succ', tl, pev_cons, pev_tl X _ n, pow_zero, mul_one,
      ← TDLean.TorsorAlg.vsum_mul_left]
    congr 1
    exact vsum_congr n fun k _ => by ring

theorem mem_tl {a : B} : ∀ (v : ℕ → B) (n : ℕ), List.Mem a (tl v n) → ∃ k, a = v k
  | _, 0, h => nomatch h
  | v, n + 1, h => by
    cases h with
    | head => exact ⟨0, rfl⟩
    | tail _ h' =>
      obtain ⟨k, hk⟩ := mem_tl _ n h'
      exact ⟨k + 1, hk⟩

/-- coefficients of `∏ (X − b i)` commute with ring maps -/
theorem pv_map {C : Type} [CommRing C] (φ : C →+* B) (a : ℕ → C) :
    ∀ n k, φ (pv a n k) = pv (fun i => φ (a i)) n k
  | 0, k => by
    change φ 0 = 0
    rw [map_zero]
  | n + 1, k => by
    change φ (shift (pv a n) k - a n * TDLean.Millennium.HeckeC3PseudoDiv.ext (pv a n) n k)
      = shift (pv (fun i => φ (a i)) n) k
        - φ (a n) * TDLean.Millennium.HeckeC3PseudoDiv.ext (pv (fun i => φ (a i)) n) n k
    rw [rh_sub, map_mul]
    congr 2
    · cases k with
      | zero => exact map_zero φ
      | succ k => exact pv_map φ a n k
    · unfold TDLean.Millennium.HeckeC3PseudoDiv.ext
      by_cases h : k = n
      · rw [if_pos h, if_pos h, map_one]
      · rw [if_neg h, if_neg h]; exact pv_map φ a n k

/-- **coefficients from roots**: a monic `F` with `m + 1` apart roots `ρ j`, and `b` such that every
`ρ j` is a root of `∏_{i ≤ m}(X − b i)`: then `F` and `∏(X − b i)` have the same coefficients. -/
theorem coeff_eq_of_roots {R C : Type} [CommRing R] [CommRing C] (ι : R →+* C) (f : ℕ → R) (m : ℕ)
    (ρ : ℕ → C) (hap : ∀ j k, j < m + 1 → k < m + 1 → j ≠ k → ∃ u, (ρ j - ρ k) * u = 1)
    (hroot : ∀ j, j < m + 1 → Fev ι f 1 (m + 1) (ρ j) = 0) (b : ℕ → C)
    (hb : ∀ j, j < m + 1 → lprod (fun i => ρ j - b i) (idx (m + 1)) = 0) :
    ∀ k, k < m + 1 → ι (f k) = pv b (m + 1) k := by
  have hz : AllZ (tl (fun k => ι (f k) - pv b (m + 1) k) (m + 1)) := by
    refine lagrange ρ (m + 1) hap _ (by rw [tl_length]) fun j hj => ?_
    rw [lev_tl]
    have e1 := hroot j hj
    have e2 := pv_spec b (RingHom.id C) (ρ j) (m + 1)
    simp only [RingHom.id_apply] at e2
    rw [hb j hj] at e2
    unfold Fev at e1 e2
    simp only [RingHom.id_apply] at e2
    rw [map_one] at e1
    rw [vsum_congr (m + 1) (h := fun k => ι (f k) * ρ j ^ k - pv b (m + 1) k * ρ j ^ k)
      (fun k _ => by ring), vsum_sub]
    linear_combination e1 - e2
  have h0 := allZ_tl _ _ hz
  intro k hk
  have := h0 k hk
  linear_combination this

end lists

/-! ## 1. `OL` facts: conjugation commutes with `toCxQ`, `D⁻¹` -/

/-- `conj (1/d) = 1/d` -/
theorem cjQ_invInt {d : ℤ} (hd : d ≠ 0) : cjQ (CxQ.invInt d) = CxQ.invInt d := by
  have h1 := CxQ.intCast_mul_invInt hd
  have h2 := congrArg cjQ h1
  rw [cjQ_mul, cjQ_intCast, cjQ_one] at h2
  linear_combination (CxQ.invInt d) * h2 - cjQ (CxQ.invInt d) * h1

/-- **`toCxQ ∘ conj = conj ∘ toCxQ`** -/
theorem toCxQ_cR (x : OL) : OL.toCxQ (OL.cR x) = cjQ (OL.toCxQ x) := by
  obtain ⟨a, rfl⟩ := OL.exists_mk x
  rw [OL.cR_mk]
  change TDLean.Millennium.HeckeC3TorsorRoots.gi CxQ.i CxQ.i_sq (TDLean.Millennium.HeckeC3OddLoc.gconj a.num)
      * CxQ.invInt a.den
    = cjQ (TDLean.Millennium.HeckeC3TorsorRoots.gi CxQ.i CxQ.i_sq a.num * CxQ.invInt a.den)
  rw [cjQ_mul, cjQ_invInt (TDLean.Millennium.HeckeC3OddLoc.odd_ne_zero a.odd),
    TDLean.Millennium.HeckeC3TorsorRoots.gi_apply, TDLean.Millennium.HeckeC3TorsorRoots.gi_apply, cjQ_add,
    cjQ_mul, cjQ_intCast, cjQ_intCast, cjQ_i]
  change ((a.num.re : ℤ) + ((-a.num.im : ℤ) : CxQ) * CxQ.i) * CxQ.invInt a.den = _
  rw [Int.cast_neg]; ring

/-- `toCxQ ∘ conj` as ring maps -/
theorem toCxQ_comp_cR : OL.toCxQ.comp OL.cR = cjQHom.comp OL.toCxQ := RingHom.ext toCxQ_cR

/-- `D⁻¹ = (1 − 2i)/5` in `ℤ₍₂₎[i]` -/
def Dinv : OL := OL.mk ⟨⟨1, -2⟩, 5, by decide⟩

theorem Dinv_cx : OL.toCxQ Dinv * Dt CxQ.i = 1 := by
  change (TDLean.Millennium.HeckeC3TorsorRoots.gi CxQ.i CxQ.i_sq ⟨1, -2⟩ * CxQ.invInt 5) * (1 + 2 * CxQ.i) = 1
  rw [TDLean.Millennium.HeckeC3TorsorRoots.gi_apply]
  have h5 := CxQ.intCast_mul_invInt (d := 5) (by decide)
  change (((1 : ℤ) : CxQ) + ((-2 : ℤ) : CxQ) * CxQ.i) * CxQ.invInt 5 * (1 + 2 * CxQ.i) = 1
  rw [Int.cast_one, Int.cast_neg]
  have e5 : ((5 : ℤ) : CxQ) = 5 := by norm_num
  have e2 : ((2 : ℤ) : CxQ) = 2 := by norm_num
  rw [e5] at h5; rw [e2]
  linear_combination h5 + (-4 * CxQ.invInt 5) * CxQ.i_sq

/-! ## 2. The data -/

variable {G : Type} [CommGroup G] [DecidableEq G]

/-- **the polynomial datum**: monic `F` of degree `m + 1 = |G|` over `ℤ₍₂₎[i]`, with pairwise apart roots
`ρ g` (`g ∈ G`) in `CxQ`. -/
structure FData (E : Enum G) where
  m : ℕ
  hm : E.n = m + 1
  f : ℕ → OL
  ρ : G → CxQ
  hap : ∀ g h : G, g ≠ h → ∃ u, (ρ g - ρ h) * u = 1
  hroot : ∀ g, Fev OL.toCxQ f 1 (m + 1) (ρ g) = 0

variable {E : Enum G}

namespace FData

variable (Fd : FData E)

theorem en_inj {j k : ℕ} (hj : j < Fd.m + 1) (hk : k < Fd.m + 1) (h : E.en j = E.en k) : j = k := by
  rw [← E.ix_en j (by rw [Fd.hm]; exact hj), ← E.ix_en k (by rw [Fd.hm]; exact hk), h]

/-- `R[T]/F` data: roots `ρ (en j)` -/
def Q : QD OL CxQ where
  ι := OL.toCxQ
  hι := OL.toCxQ_inj
  m := Fd.m
  f := Fd.f
  ρ := fun j => Fd.ρ (E.en j)
  hap := fun j k hj hk hjk => Fd.hap _ _ fun h => hjk (Fd.en_inj hj hk h)
  hroot := fun _ _ => Fd.hroot _

theorem ixl (g : G) : E.ix g < Fd.m + 1 := by rw [← Fd.hm]; exact E.ix_lt g

end FData

/-- **the action and conjugation, by values**: `L g` has value `ρ (g h)` at the root `ρ h`; `bar` is an
involutive endomorphism with `D·conj(ρ(bar h)) = i + D̄·ρ h`; `φ^{e+1} = 1` and
`ρ(φh)(1 − 4ρh) = ρh(ρh − 1 + i)`. -/
structure TorVals (Fd : FData E) where
  L : G → AF Fd.Q
  hL : ∀ g k (hk : k < Fd.m + 1), AF.val k hk (L g) = Fd.ρ (g * E.en k)
  bar : G → G
  bar_bar : ∀ g, bar (bar g) = g
  bar_mul : ∀ g h, bar (g * h) = bar g * bar h
  hconj : ∀ h, Dt CxQ.i * cjQ (Fd.ρ (bar h)) = CxQ.i + (1 - 2 * CxQ.i) * Fd.ρ h
  φ : G
  e : ℕ
  hφ : φ ^ (e + 1) = 1
  hfrob : ∀ h, Fd.ρ (φ * h) * (1 - 4 * Fd.ρ h) = Fd.ρ h * (Fd.ρ h - 1 + CxQ.i)

namespace TorVals

variable {Fd : FData E} (V : TorVals Fd)

/-- the value at a root depends only on the root -/
theorem val_congr {j k : ℕ} (hj : j < Fd.m + 1) (hk : k < Fd.m + 1) (h : Fd.ρ (E.en j) = Fd.ρ (E.en k))
    (z : AF Fd.Q) : AF.val j hj z = AF.val k hk z :=
  AF.hom_ext (AF.val j hj) (AF.val k hk) (fun c => by rw [AF.val_of, AF.val_of])
    (by rw [AF.val_T, AF.val_T]; exact h) z

theorem val_comp_of (k : ℕ) (hk : k < Fd.m + 1) : (AF.val k hk).comp (AF.of : OL →+* AF Fd.Q) = OL.toCxQ :=
  RingHom.ext (AF.val_of k hk)

/-! ### The action `σ` -/

theorem hF (g : G) : Fev AF.of Fd.f 1 (Fd.m + 1) (V.L g) = 0 := by
  refine AF.eq_of_val fun k hk => ?_
  rw [Fev_map, map_zero, val_comp_of, V.hL]
  exact Fd.hroot _

/-- `σ_g : T ↦ L g` -/
def sg (g : G) : AF Fd.Q →+* AF Fd.Q := AF.lift AF.of (V.L g) (V.hF g)

theorem sg_T (g : G) : V.sg g AF.T = V.L g := AF.lift_T _ _ _

theorem sg_of (g : G) (c : OL) : V.sg g (AF.of c) = AF.of c := AF.lift_of _ _ _ c

/-- **`val_k ∘ σ_g = val_{g·k}`** -/
theorem val_sg (g : G) (k : ℕ) (hk : k < Fd.m + 1) (z : AF Fd.Q) :
    AF.val k hk (V.sg g z) = AF.val (E.ix (g * E.en k)) (Fd.ixl _) z := by
  have h := AF.hom_ext ((AF.val k hk).comp (V.sg g)) (AF.val (E.ix (g * E.en k)) (Fd.ixl _))
    (fun c => by
      change AF.val k hk (V.sg g (AF.of c)) = _
      rw [V.sg_of, AF.val_of, AF.val_of])
    (by
      change AF.val k hk (V.sg g AF.T) = _
      rw [V.sg_T, V.hL, AF.val_T]
      change _ = Fd.ρ (E.en (E.ix _))
      rw [E.en_ix]) z
  exact h

theorem sg_one (z : AF Fd.Q) : V.sg 1 z = z := by
  refine AF.eq_of_val fun k hk => ?_
  rw [V.val_sg]
  exact val_congr _ hk (by rw [E.en_ix, one_mul]) z

theorem sg_mul (g h : G) (z : AF Fd.Q) : V.sg (g * h) z = V.sg g (V.sg h z) := by
  refine AF.eq_of_val fun k hk => ?_
  rw [V.val_sg (g * h) k hk, V.val_sg g k hk, V.val_sg h _ (Fd.ixl _)]
  refine val_congr _ _ ?_ z
  rw [E.en_ix, E.en_ix, E.en_ix, mul_comm g h, mul_assoc]

/-! ### Conjugation `c` -/

/-- `r ↦ conj r` into `A` -/
def κc (Fd : FData E) : OL →+* AF Fd.Q := AF.of.comp OL.cR

/-- `c T = (i + D̄ T)/D` -/
def tc (Fd : FData E) : AF Fd.Q := AF.of Dinv * (AF.of OL.iR + AF.of (1 - 2 * OL.iR) * AF.T)

theorem val_tc (k : ℕ) (hk : k < Fd.m + 1) : AF.val k hk (tc Fd) = cjQ (Fd.ρ (V.bar (E.en k))) := by
  unfold tc
  rw [map_mul, map_add, map_mul, AF.val_of, AF.val_of, AF.val_of, AF.val_T]
  change OL.toCxQ Dinv * (OL.toCxQ OL.iR + OL.toCxQ (1 - 2 * OL.iR) * Fd.ρ (E.en k)) = _
  rw [rh_sub, map_one, map_mul, map_ofNat, OL.toCxQ_iR]
  have h1 := Dinv_cx
  have h2 := V.hconj (E.en k)
  rw [← h2]
  linear_combination cjQ (Fd.ρ (V.bar (E.en k))) * h1

include V in
theorem hc0 : Fev (κc Fd) Fd.f 1 (Fd.m + 1) (tc Fd) = 0 := by
  refine AF.eq_of_val fun k hk => ?_
  have e : (AF.val k hk).comp (κc Fd) = cjQHom.comp OL.toCxQ := by
    rw [← toCxQ_comp_cR]
    exact RingHom.ext fun x => AF.val_of k hk (OL.cR x)
  rw [Fev_map, map_zero, e, V.val_tc]
  change Fev (cjQHom.comp OL.toCxQ) Fd.f 1 (Fd.m + 1) (cjQHom (Fd.ρ (V.bar (E.en k)))) = 0
  rw [← Fev_map, Fd.hroot]
  exact map_zero _

/-- **`c`**: conjugate the coefficients, `T ↦ (i + D̄T)/D` -/
def cc : AF Fd.Q →+* AF Fd.Q := AF.lift (κc Fd) (tc Fd) V.hc0

theorem cc_of (r : OL) : V.cc (AF.of r) = AF.of (OL.cR r) := AF.lift_of _ _ _ r

theorem cc_T : V.cc AF.T = tc Fd := AF.lift_T _ _ _

/-- **`val_k ∘ c = conj ∘ val_{bar k}`** -/
theorem val_cc (k : ℕ) (hk : k < Fd.m + 1) (z : AF Fd.Q) :
    AF.val k hk (V.cc z) = cjQ (AF.val (E.ix (V.bar (E.en k))) (Fd.ixl _) z) := by
  have h := AF.hom_ext ((AF.val k hk).comp V.cc) (cjQHom.comp (AF.val (E.ix (V.bar (E.en k))) (Fd.ixl _)))
    (fun c => by
      change AF.val k hk (V.cc (AF.of c)) = cjQ (AF.val _ _ (AF.of c))
      rw [V.cc_of, AF.val_of, AF.val_of]
      exact toCxQ_cR c)
    (by
      change AF.val k hk (V.cc AF.T) = cjQ (AF.val _ _ AF.T)
      rw [V.cc_T, V.val_tc, AF.val_T]
      change _ = cjQ (Fd.ρ (E.en (E.ix _)))
      rw [E.en_ix]) z
  exact h

theorem cc_cc (z : AF Fd.Q) : V.cc (V.cc z) = z := by
  refine AF.eq_of_val fun k hk => ?_
  rw [V.val_cc, V.val_cc, cjQ_cjQ]
  refine val_congr _ _ ?_ z
  rw [E.en_ix, E.en_ix, V.bar_bar]

theorem cc_sg (g : G) (z : AF Fd.Q) : V.cc (V.sg g z) = V.sg (V.bar g) (V.cc z) := by
  refine AF.eq_of_val fun k hk => ?_
  rw [V.val_cc, V.val_sg, V.val_sg, V.val_cc]
  congr 1
  refine val_congr _ _ ?_ z
  simp only [E.en_ix, V.bar_mul, V.bar_bar]

theorem cc_i : V.cc (AF.of OL.iR) = -AF.of OL.iR := by
  rw [V.cc_of, OL.cR_iR, rh_neg]

/-! ### The product formula -/

/-- the coefficients of `∏_{i ≤ m}(X − σ_{en i} T)` are those of `F` -/
theorem coeff (k : ℕ) (hk : k < Fd.m + 1) :
    (AF.of (Fd.f k) : AF Fd.Q) = pv (fun i => V.sg (E.en i) AF.T) (Fd.m + 1) k := by
  refine AF.eq_of_val fun j hj => ?_
  rw [AF.val_of, pv_map]
  have hv : ∀ i, AF.val j hj (V.sg (E.en i) AF.T) = Fd.ρ (E.en i * E.en j) := fun i => by
    rw [V.sg_T, V.hL]
  simp only [hv]
  refine coeff_eq_of_roots OL.toCxQ Fd.f Fd.m Fd.Q.ρ Fd.Q.hap Fd.Q.hroot _ (fun j' hj' => ?_) k hk
  refine lprod_zero _ (Fd.m + 1) (E.ix (E.en j' * (E.en j)⁻¹)) (Fd.ixl _) ?_
  change Fd.ρ (E.en j') - Fd.ρ (E.en (E.ix (E.en j' * (E.en j)⁻¹)) * E.en j) = 0
  rw [E.en_ix, inv_mul_cancel_right, sub_self]

/-- the list of `g ≠ 1` -/
def gl (Fd : FData E) : List G := glE E Fd.m

theorem hgl (Fd : FData E) (g : G) (hg : g ≠ 1) : List.Mem g (gl Fd) := mem_glE E Fd.hm g hg

/-- **the product formula, at every point of every `A`-algebra** -/
theorem hprod_univ {B : Type} [CommRing B] (ψ : AF Fd.Q →+* B) (X : B) :
    Fev (ψ.comp AF.of) Fd.f 1 (Fd.m + 1) X
      = (X - ψ AF.T) * lprod (fun g => X - ψ (V.sg g AF.T)) (gl Fd) := by
  have h1 : Fev (ψ.comp AF.of) Fd.f 1 (Fd.m + 1) X
      = Fev ψ (pv (fun i => V.sg (E.en i) AF.T) (Fd.m + 1)) 1 (Fd.m + 1) X := by
    unfold Fev
    congr 1
    · exact vsum_congr _ fun k hk => by rw [RingHom.comp_apply, V.coeff k hk]
  rw [h1, pv_spec, lprod_idx_succ, gl, glE, ← lprod_map_list]
  simp only [E.en_zero, V.sg_one]

/-- `F` as a list over `A` -/
def cs (Fd : FData E) : List (AF Fd.Q) := tl (fun k => if k < Fd.m + 1 then AF.of (Fd.f k) else 1) (Fd.m + 2)

theorem pev_cs (Fd : FData E) (X : AF Fd.Q) : pev (cs Fd) X = Fev AF.of Fd.f 1 (Fd.m + 1) X := by
  unfold cs Fev
  rw [pev_tl, vsum_succ, if_neg (Nat.lt_irrefl _), map_one]
  congr 1
  exact vsum_congr _ fun k hk => by rw [if_pos hk]

theorem hcs (Fd : FData E) (r : AF Fd.Q) (hr : List.Mem r (cs Fd)) : ∃ r0, r = AF.of r0 := by
  obtain ⟨k, rfl⟩ := mem_tl _ _ hr
  by_cases h : k < Fd.m + 1
  · rw [if_pos h]; exact ⟨_, rfl⟩
  · rw [if_neg h]; exact ⟨1, (map_one _).symm⟩

/-! ### Frobenius -/

theorem L_frob : V.L V.φ * (1 - 4 * AF.T) = AF.T * (AF.T - 1 + AF.of OL.iR) := by
  refine AF.eq_of_val fun k hk => ?_
  simp only [map_mul, rh_sub, map_add, map_one, map_ofNat, V.hL, AF.val_T, AF.val_of]
  exact V.hfrob _

theorem hσT : Cong (1 + (presOL Fd.Q).i) (V.sg V.φ (presOL Fd.Q).T) ((presOL Fd.Q).T * (presOL Fd.Q).T) := by
  change Cong (1 + AF.of OL.iR) (V.sg V.φ AF.T) (AF.T * AF.T)
  rw [V.sg_T]
  exact ⟨_, TDLean.Millennium.HeckeC3GoodU.frob_res (presOL Fd.Q).hi V.L_frob⟩

theorem itr_sg (k : ℕ) (z : AF Fd.Q) : itr (V.sg V.φ) k z = V.sg (V.φ ^ k) z := by
  induction k with
  | zero => rw [itr, pow_zero, V.sg_one]
  | succ k ih => rw [itr, ih, pow_succ', V.sg_mul]

/-- **`z^{2^{e+1}} ≡ z (mod 1+i)`** for every `z ∈ A` -/
theorem hfr (z : AF Fd.Q) : Cong (1 + (presOL Fd.Q).i) (z ^ (2 ^ (V.e + 1))) z := by
  refine pow_two_pow_cong (V.sg V.φ) (frob_of_sq (presOL Fd.Q) (hRc_OL Fd.Q) (V.sg V.φ) ?_ V.hσT)
    (V.e + 1) (fun z => by rw [V.itr_sg, V.hφ, V.sg_one]) z
  rintro r ⟨r0, rfl⟩
  exact cong_of_eq (V.sg_of V.φ r0)

/-! ### Assembly -/

/-- **the torsor action on `A = ℤ₍₂₎[i][T]/F`** -/
def torAct : TorAct (presOL Fd.Q) G where
  σ := V.sg
  σ_one := V.sg_one
  σ_mul := V.sg_mul
  σ_i g := V.sg_of g OL.iR
  σ_R g r := by
    rintro ⟨r0, rfl⟩
    exact V.sg_of g r0
  c := V.cc
  c_i := V.cc_i
  c_R := compat_conj Fd.Q V.cc V.cc_of
  c_c := V.cc_cc
  bar := V.bar
  c_σ := V.cc_sg
  cs := cs Fd
  hcs := hcs Fd
  gl := gl Fd
  hgl := hgl Fd
  hprod X := by
    rw [pev_cs]
    exact V.hprod_univ (RingHom.id _) X
  hsep := hsep_OL Fd.Q (fun g => V.sg g AF.T) (gl Fd) (fun X => V.hprod_univ DN.inl X) V.e (V.hfr _)
  hnd := hnd_OL Fd.Q
  hdec := hdec_OL Fd.Q (2 ^ (V.e + 1) - 2) (frob_shift V.e V.hfr)

theorem torAct_σ (g : G) (z : AF Fd.Q) : V.torAct.σ g z = V.sg g z := rfl

theorem torAct_c (z : AF Fd.Q) : V.torAct.c z = V.cc z := rfl

end TorVals

end TDLean.Millennium.HeckeC3TorU

/-! ## 4. Route C: `G = (𝒪/p)^×/μ₄`, roots `u(O) = (1 − D·x₀(O)²)/4` -/

namespace TDLean.Millennium.HeckeC3TorU.RouteC

open TDLean.Constructive (CxQ)
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.TorsorAlg (Fev)
open TDLean.Millennium.HeckeC3Unram (TorAct)
open TDLean.Millennium.HeckeC3OddLoc (OL)
open TDLean.Millennium.HeckeC3PolyQuot (AF)
open TDLean.Millennium.HeckeC3Frob (presOL)
open TDLean.Millennium.HeckeC3Conj (cjQ)
open TDLean.Constructive.EllGoodModel (Dt)
open TDLean.Millennium.HeckeC3Cx (Per2 hXsig_torOrbitB)
open TDLean.Millennium.HeckeC3Digit (tP)
open TDLean.Millennium.HeckeC3TorsorRoots (xv)
open TDLean.Millennium.HeckeC3GroupG (K K_val K_sub K_dom K_one_ne rho_sq Un G enumG phi phi_pow val_pos unit_ne)

/-- the good coordinate `u = (1 − D x²)/4`, `D = 1 + 2i` -/
def uOf (x : CxQ) : CxQ := (1 - Dt CxQ.i * x * x) * CxQ.invInt 4

theorem uOf_neg (x : CxQ) : uOf (-x) = uOf x := by unfold uOf; ring

variable {P r : ℕ} (hp : IsPrime (2 * P + 1)) (hP : 1 ≤ P)
  (hm : ((2 * P + 1 : ℕ) : ℤ) = 4 * ((P / 2 : ℕ) : ℤ) + 1) (hr' : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1)
  (h2k : Per2 P P (tP P)) (hrp : r < 2 * P + 1)

theorem lab_r (a : K P) : ((r : K P) * a).val = r * a.val % (2 * P + 1) := by
  have e : (r : K P) * a = ((r * a.val : ℕ) : K P) := by rw [Nat.cast_mul, K_val P a]
  rw [e, ZMod.val_natCast]

include hrp in
theorem lab_nr (b : K P) : ((-(r : K P)) * b).val = (2 * P + 1 - r) * b.val % (2 * P + 1) := by
  have e : (-(r : K P)) * b = (((2 * P + 1 - r) * b.val : ℕ) : K P) := by
    rw [Nat.cast_mul, K_sub (Nat.le_of_lt hrp), K_val P b]
  rw [e, ZMod.val_natCast]

/-- the `u`-value at the label `(a, b) ∈ 𝔽_p × 𝔽_p` -/
def uAB (P r : ℕ) (hP : 1 ≤ P) (hm : ((2 * P + 1 : ℕ) : ℤ) = 4 * ((P / 2 : ℕ) : ℤ) + 1)
    (hr' : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1) (h2k : Per2 P P (tP P)) (a b : K P) : CxQ :=
  uOf (xv P r hP hm hr' h2k (a.val, b.val))

include hp hrp in
/-- `μ₄`-invariance, one step: `x₀(σv) = −x₀(v)` (`hXsig_torOrbitB`) -/
theorem uAB_step {a : K P} (b : K P) (ha : a ≠ 0) :
    uAB P r hP hm hr' h2k ((r : K P) * a) ((-(r : K P)) * b) = uAB P r hP hm hr' h2k a b := by
  unfold uAB
  rw [lab_r, lab_nr hrp]
  have hx : a.val ≠ 0 := fun h => ha (by rw [← K_val P a, h, Nat.cast_zero])
  have hX := hXsig_torOrbitB P r hP hp hrp (by rw [pow_two]; exact hr') _ hm P hP (tP P) h2k a.val b.val
    (ZMod.val_lt a) (ZMod.val_lt b) (Or.inl hx)
  have e : xv P r hP hm hr' h2k (r * a.val % (2 * P + 1), (2 * P + 1 - r) * b.val % (2 * P + 1))
      = -xv P r hP hm hr' h2k (a.val, b.val) := hX
  rw [e, uOf_neg]

include hp hP hr' in
theorem rpow_ne (k : ℕ) : (r : K P) ^ k ≠ 0 := by
  induction k with
  | zero => rw [pow_zero]; exact K_one_ne P hP
  | succ k ih =>
    intro h
    rw [pow_succ] at h
    rcases K_dom P hp h with h1 | h1
    · exact ih h1
    · have hρ := rho_sq P hr'
      rw [h1, zero_mul] at hρ
      exact K_one_ne P hP (by linear_combination hρ)

include hp hrp in
theorem uAB_iter : ∀ (k : ℕ) (a b : K P), a ≠ 0 →
    uAB P r hP hm hr' h2k ((r : K P) ^ k * a) ((-(r : K P)) ^ k * b) = uAB P r hP hm hr' h2k a b
  | 0, a, b, _ => by rw [pow_zero, pow_zero, one_mul, one_mul]
  | k + 1, a, b, ha => by
    have hk : (r : K P) ^ k * a ≠ 0 := fun h => by
      rcases K_dom P hp h with h1 | h1
      · exact rpow_ne hp hP hr' k h1
      · exact ha h1
    rw [pow_succ', pow_succ', mul_assoc, mul_assoc, uAB_step hp hP hm hr' h2k hrp _ hk,
      uAB_iter k a b ha]

/-- **`ρ` on `G`**: `[v] ↦ u(x₀(v))`, well defined by `μ₄`-invariance -/
def uG (P r : ℕ) (hp : IsPrime (2 * P + 1)) (hP : 1 ≤ P)
    (hm : ((2 * P + 1 : ℕ) : ℤ) = 4 * ((P / 2 : ℕ) : ℤ) + 1) (hr' : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1)
    (h2k : Per2 P P (tP P)) (hrp : r < 2 * P + 1) : G P r hr' → CxQ :=
  @Quotient.lift _ _ (TDLean.Millennium.HeckeC3GroupG.setoid (rho_sq P hr'))
    (fun u : Un P => uAB P r hP hm hr' h2k u.a u.b) fun u v h => by
      obtain ⟨k, h1, h2⟩ := h
      show _ = uAB P r hP hm hr' h2k v.a v.b
      rw [h1, h2, uAB_iter hp hP hm hr' h2k hrp k _ _ (unit_ne u.ha hP)]

theorem uG_mk (u : Un P) :
    uG P r hp hP hm hr' h2k hrp (G.mk u) = uOf (xv P r hP hm hr' h2k (u.a.val, u.b.val)) := rfl

/-- **The `F_off` parameter**: a monic `F = Σ_{k≤m} f_k X^k + X^{m+1}` over `ℤ₍₂₎[i]` of degree
`m + 1 = P² = (p − 1)²/4`, vanishing at every off-axis `u`-value `u_O = (1 − D·x₀(O)²)/4`,
`x₀(O) = xv … (x, y)`, `x, y ∈ [1, p)`. -/
structure FOff (P r : ℕ) (hP : 1 ≤ P) (hm : ((2 * P + 1 : ℕ) : ℤ) = 4 * ((P / 2 : ℕ) : ℤ) + 1)
    (hr' : ((2 * P + 1 : ℕ) : ℤ) ∣ (r : ℤ) * r + 1) (h2k : Per2 P P (tP P)) where
  m : ℕ
  hdeg : P * P = m + 1
  f : ℕ → OL
  hroot : ∀ x y : ℕ, 0 < x → x < 2 * P + 1 → 0 < y → y < 2 * P + 1 →
    Fev OL.toCxQ f 1 (m + 1) (uOf (xv P r hP hm hr' h2k (x, y))) = 0

/-- **apartness of the `P²` roots** (named hypothesis) -/
def UApart : Prop :=
  ∀ g h : G P r hr', g ≠ h → ∃ w, (uG P r hp hP hm hr' h2k hrp g - uG P r hp hP hm hr' h2k hrp h) * w = 1

/-- the polynomial datum of route C -/
def fdata (F : FOff P r hP hm hr' h2k) (hap : UApart hp hP hm hr' h2k hrp) :
    FData (enumG P r hp hP hr' hrp) where
  m := F.m
  hm := F.hdeg
  f := F.f
  ρ := uG P r hp hP hm hr' h2k hrp
  hap := hap
  hroot g := by
    obtain ⟨u, rfl⟩ := G.exists_mk g
    exact F.hroot _ _ (val_pos u.ha hP) (ZMod.val_lt _) (val_pos u.hb hP) (ZMod.val_lt _)

/-- **the named hypotheses of route C** not yet proved here: apartness, the elements `L g ∈ A` with
values `u(g·h)` (the `[g]`-ladder in `u`, integral), conjugation `D·conj u(v̄) = i + D̄·u(v)` and
`[1 + i]` on `u` (`HeckeC3GoodU.mul1i_u`). -/
structure RouteCHyp (F : FOff P r hP hm hr' h2k) where
  hap : UApart hp hP hm hr' h2k hrp
  L : G P r hr' → AF (fdata hp hP hm hr' h2k hrp F hap).Q
  hL : ∀ g k (hk : k < F.m + 1), AF.val k hk (L g)
    = uG P r hp hP hm hr' h2k hrp (g * (enumG P r hp hP hr' hrp).en k)
  hconj : ∀ h, Dt CxQ.i * cjQ (uG P r hp hP hm hr' h2k hrp (G.bar h))
    = CxQ.i + (1 - 2 * CxQ.i) * uG P r hp hP hm hr' h2k hrp h
  hfrob : ∀ h, uG P r hp hP hm hr' h2k hrp (phi P r hr' * h) * (1 - 4 * uG P r hp hP hm hr' h2k hrp h)
    = uG P r hp hP hm hr' h2k hrp h * (uG P r hp hP hm hr' h2k hrp h - 1 + CxQ.i)

/-- the torsor values of route C: `bar` = coordinate swap, `φ = [1 + i]`, `φ^{4P} = 1` (proved) -/
def torVals (F : FOff P r hP hm hr' h2k) (H : RouteCHyp hp hP hm hr' h2k hrp F) :
    TorVals (fdata hp hP hm hr' h2k hrp F H.hap) where
  L := H.L
  hL := H.hL
  bar := G.bar
  bar_bar := fun g => G.bar_bar g
  bar_mul := fun g h => G.bar_mul g h
  hconj := H.hconj
  φ := phi P r hr'
  e := 4 * P - 1
  hφ := by rw [show 4 * P - 1 + 1 = 4 * P by omega]; exact phi_pow hp hP hr' hrp
  hfrob := H.hfrob

/-- **L3.1: `torAct_u : TorAct (presU …) G`** for route C, `G = (𝒪/p)^×/μ₄`, `σ_g T = L_g` -/
def torAct_u (F : FOff P r hP hm hr' h2k) (H : RouteCHyp hp hP hm hr' h2k hrp F) :
    TorAct (presOL (fdata hp hP hm hr' h2k hrp F H.hap).Q) (G P r hr') :=
  (torVals hp hP hm hr' h2k hrp F H).torAct

theorem torAct_u_σ (F : FOff P r hP hm hr' h2k) (H : RouteCHyp hp hP hm hr' h2k hrp F) (g : G P r hr') :
    (torAct_u hp hP hm hr' h2k hrp F H).σ g AF.T = H.L g := by
  change (torVals hp hP hm hr' h2k hrp F H).sg g AF.T = _
  exact TorVals.sg_T _ g

end TDLean.Millennium.HeckeC3TorU.RouteC

/-! ## Axiom guards -/
open TDLean.Millennium.HeckeC3TorU

/-- info: 'TDLean.Millennium.HeckeC3TorU.coeff_eq_of_roots' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms coeff_eq_of_roots

/-- info: 'TDLean.Millennium.HeckeC3TorU.toCxQ_cR' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms toCxQ_cR

/-- info: 'TDLean.Millennium.HeckeC3TorU.Dinv_cx' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Dinv_cx

/-- info: 'TDLean.Millennium.HeckeC3TorU.TorVals.sg_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TorVals.sg_mul

/-- info: 'TDLean.Millennium.HeckeC3TorU.TorVals.cc_sg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TorVals.cc_sg

/-- info: 'TDLean.Millennium.HeckeC3TorU.TorVals.hprod_univ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TorVals.hprod_univ

/-- info: 'TDLean.Millennium.HeckeC3TorU.TorVals.hfr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TorVals.hfr

/-- info: 'TDLean.Millennium.HeckeC3TorU.TorVals.torAct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TorVals.torAct

/-- info: 'TDLean.Millennium.HeckeC3TorU.RouteC.uAB_iter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RouteC.uAB_iter

/-- info: 'TDLean.Millennium.HeckeC3TorU.RouteC.uG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RouteC.uG

/-- info: 'TDLean.Millennium.HeckeC3TorU.RouteC.fdata' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RouteC.fdata

/-- info: 'TDLean.Millennium.HeckeC3TorU.RouteC.torAct_u' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RouteC.torAct_u

/-- info: 'TDLean.Millennium.HeckeC3TorU.RouteC.torAct_u_σ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms RouteC.torAct_u_σ

import TDLean.Millennium.HeckeC3PolyQuot
import TDLean.Millennium.HeckeC3EDS

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

/-!
# PairCong consolidation L2.1 (polynomial layer): the universal polynomial ring, coefficients, degrees

`docs/paircong_consolidation.md` §5 step 1, §8 row L2.1. Choice-free, no `Mathlib.Polynomial`.

* §1 `PU R`: coefficient lists modulo "same value at every point of every `R`-algebra" (the polynomial
  ring `R[X]`, built like `HeckeC3PolyQuot.AF`); `C`, `X`, `lift` (evaluation, a ring map), `mk_eq_ev`.
* §2 coefficients: `gc` (coefficient of a list), `gc_lmul` (convolution); with a faithful evaluation
  (`Faith`: `ι : R → C` with trivial kernel and pairwise apart points `ρ j`) **`gc_wd`**: two lists
  representing the same element have the same coefficients (Vandermonde, `TorsorAlg.lagrange`).
* §3 `Deg x d c` ("`x` has degree `≤ d`, coefficient `c` at `X^d`"): closed under `+`, `−`, `·`, powers;
  `deg_unique`, `deg_div` (exact division by a polynomial with cancellable leading coefficient),
  `deg_horner` (`Σ v_k q^k` for `q` of degree 2), `deg_comp` (degree through `u ↦ q(X)`, `q` monic of
  degree 2).
* §4 **`deg_edsW`**: `Deg B 3 4`, `Deg f₃ 4 3`, `Deg f₄ 6 2` ⟹ `Deg (edsW B f₃ f₄ n) (2·wt n) (lcw n)`,
  i.e. degree `(n² − 1)/2` and leading coefficient `n` for odd `n` (`(n² − 4)/2`, `n/2` for even `n`).
* §5 the instances over `ℤ[i]`: `deg_psiG` (good model, in `X`) and **`deg_psiU`**: the descended
  `ψ_n(u) := psiU i u n` has degree `wt n` in `u` with leading coefficient `lcw n`; for `n = 2P + 1`:
  degree `P² + P`, leading coefficient `2P + 1`.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.HeckeC3PolyU

open TDLean.TorsorAlg
open TDLean.Millennium.HeckeC3EdsRoot (edsW edsW_one edsW_two edsW_three edsW_four edsW_odd edsW_even)
open TDLean.Millennium.HeckeC3EDS

/-! ## 1. The universal polynomial ring -/

section ring

variable {R : Type} [CommRing R]

/-- same value everywhere -/
def urel (P Q : List R) : Prop := ∀ (S : Type) [CommRing S] (κ : R →+* S) (t : S), ev κ t P = ev κ t Q

def setoid (R : Type) [CommRing R] : Setoid (List R) where
  r := urel
  iseqv := ⟨fun _ _ _ _ _ => rfl, fun h S _ κ t => (h S κ t).symm,
    fun h1 h2 S _ κ t => (h1 S κ t).trans (h2 S κ t)⟩

/-- **the polynomial ring `R[X]`** -/
def PU (R : Type) [CommRing R] : Type := Quotient (setoid R)

def mk (P : List R) : PU R := @Quotient.mk _ (setoid R) P

theorem sound {P Q : List R} (h : urel P Q) : (mk P : PU R) = mk Q := @Quotient.sound _ (setoid R) _ _ h

theorem exact {P Q : List R} (h : (mk P : PU R) = mk Q) : urel P Q := @Quotient.exact _ (setoid R) _ _ h

theorem ind {p : PU R → Prop} (h : ∀ P, p (mk P)) : ∀ x, p x := @Quotient.ind _ (setoid R) _ h

theorem exists_mk (x : PU R) : ∃ P, mk P = x := ind (p := fun x => ∃ P, mk P = x) (fun P => ⟨P, rfl⟩) x

instance : Zero (PU R) := ⟨mk []⟩
instance : One (PU R) := ⟨mk [1]⟩
theorem rel_add {P P' Q Q' : List R} (h1 : urel P P') (h2 : urel Q Q') : urel (ladd P Q) (ladd P' Q') :=
  fun S _ κ t => by simp only [ev_ladd, h1 S κ t, h2 S κ t]

theorem rel_mul {P P' Q Q' : List R} (h1 : urel P P') (h2 : urel Q Q') : urel (lmul P Q) (lmul P' Q') :=
  fun S _ κ t => by simp only [ev_lmul, h1 S κ t, h2 S κ t]

theorem rel_neg {P P' : List R} (h1 : urel P P') : urel (lneg P) (lneg P') :=
  fun S _ κ t => by simp only [ev_lneg, h1 S κ t]

instance : Add (PU R) := letI := setoid R; ⟨Quotient.map₂ ladd fun _ _ h1 _ _ h2 => rel_add h1 h2⟩
instance : Mul (PU R) := letI := setoid R; ⟨Quotient.map₂ lmul fun _ _ h1 _ _ h2 => rel_mul h1 h2⟩
instance : Neg (PU R) := letI := setoid R; ⟨Quotient.map lneg fun _ _ h1 => rel_neg h1⟩
instance : Sub (PU R) := ⟨fun a b => a + -b⟩

theorem mk_add (P Q : List R) : (mk P : PU R) + mk Q = mk (ladd P Q) := rfl
theorem mk_mul (P Q : List R) : (mk P : PU R) * mk Q = mk (lmul P Q) := rfl
theorem mk_neg (P : List R) : -(mk P : PU R) = mk (lneg P) := rfl
theorem zero_def : (0 : PU R) = mk [] := rfl
theorem one_def : (1 : PU R) = mk [1] := rfl

theorem ev_one' {S : Type} [CommRing S] (κ : R →+* S) (t : S) : ev κ t [1] = 1 := by rw [ev_const, map_one]

instance instCommRing : CommRing (PU R) where
  add_assoc := by
    refine ind fun a => ind fun b => ind fun c => ?_
    exact sound fun S _ κ t => by simp only [ev_ladd]; ring
  zero_add := by
    refine ind fun a => ?_
    exact sound fun S _ κ t => by simp only [ev_ladd, ev_nil]; ring
  add_zero := by
    refine ind fun a => ?_
    exact sound fun S _ κ t => by simp only [ev_ladd, ev_nil]; ring
  nsmul := nsmulRec
  add_comm := by
    refine ind fun a => ind fun b => ?_
    exact sound fun S _ κ t => by simp only [ev_ladd]; ring
  left_distrib := by
    refine ind fun a => ind fun b => ind fun c => ?_
    exact sound fun S _ κ t => by simp only [ev_ladd, ev_lmul]; ring
  right_distrib := by
    refine ind fun a => ind fun b => ind fun c => ?_
    exact sound fun S _ κ t => by simp only [ev_ladd, ev_lmul]; ring
  zero_mul := by
    refine ind fun a => ?_
    exact sound fun S _ κ t => by simp only [ev_lmul, ev_nil]; ring
  mul_zero := by
    refine ind fun a => ?_
    exact sound fun S _ κ t => by simp only [ev_lmul, ev_nil]; ring
  mul_assoc := by
    refine ind fun a => ind fun b => ind fun c => ?_
    exact sound fun S _ κ t => by simp only [ev_lmul]; ring
  one_mul := by
    refine ind fun a => ?_
    exact sound fun S _ κ t => by simp only [ev_lmul, ev_one']; ring
  mul_one := by
    refine ind fun a => ?_
    exact sound fun S _ κ t => by simp only [ev_lmul, ev_one']; ring
  zsmul := zsmulRec
  neg_add_cancel := by
    refine ind fun a => ?_
    change mk _ + mk _ = mk _
    exact sound fun S _ κ t => by simp only [ev_ladd, ev_lneg, ev_nil]; ring
  mul_comm := by
    refine ind fun a => ind fun b => ?_
    exact sound fun S _ κ t => by simp only [ev_lmul]; ring

/-- constants -/
def C : R →+* PU R where
  toFun c := mk [c]
  map_one' := rfl
  map_mul' a b := sound fun S _ κ t => by simp only [ev_lmul, ev_const, κ.map_mul]
  map_zero' := sound fun S _ κ t => by simp only [ev_const, ev_nil, κ.map_zero]
  map_add' a b := sound fun S _ κ t => by simp only [ev_ladd, ev_const, κ.map_add]

/-- the variable -/
def X : PU R := mk [0, 1]

theorem mk_cons (c : R) (P : List R) : (mk (c :: P) : PU R) = C c + X * mk P :=
  sound fun S _ κ t => by
    rw [ev_ladd, ev_lmul, ev_const, ev_X, ev_cons]

theorem mk_eq_ev : ∀ P : List R, (mk P : PU R) = ev C X P
  | [] => rfl
  | c :: P => by rw [mk_cons, mk_eq_ev P, ev_cons]

section lift

variable {S : Type} [CommRing S] (κ : R →+* S) (t : S)

/-- **evaluation** `R[X] → S`, `X ↦ t` -/
def lift : PU R →+* S where
  toFun := @Quotient.lift _ _ (setoid R) (ev κ t) fun _ _ h => h S κ t
  map_one' := ev_one' κ t
  map_mul' := by
    refine ind fun a => ind fun b => ?_
    exact ev_lmul κ t a b
  map_zero' := ev_nil κ t
  map_add' := by
    refine ind fun a => ind fun b => ?_
    exact ev_ladd κ t a b

theorem lift_mk (P : List R) : lift κ t (mk P) = ev κ t P := rfl
theorem lift_C (c : R) : lift κ t (C c) = κ c := ev_const κ t c
theorem lift_X : lift κ t X = t := ev_X κ t

end lift

end ring

/-! ## 2. Coefficients -/

section coef

variable {R : Type} [CommRing R]

/-- the `k`-th coefficient of a list -/
def gc : List R → ℕ → R
  | [], _ => 0
  | c :: _, 0 => c
  | _ :: P, k + 1 => gc P k

theorem gc_nil (k : ℕ) : gc ([] : List R) k = 0 := by cases k <;> rfl
theorem gc_cons_zero (c : R) (P : List R) : gc (c :: P) 0 = c := rfl
theorem gc_cons_succ (c : R) (P : List R) (k : ℕ) : gc (c :: P) (k + 1) = gc P k := rfl

theorem gc_len : ∀ (P : List R) (k : ℕ), P.length ≤ k → gc P k = 0
  | [], k, _ => gc_nil k
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | _ :: P, k + 1, h => gc_len P k (Nat.le_of_succ_le_succ h)

theorem gc_ladd : ∀ (P Q : List R) (k : ℕ), gc (ladd P Q) k = gc P k + gc Q k
  | [], Q, k => by rw [ladd, gc_nil, zero_add]
  | a :: P, [], k => by rw [ladd, gc_nil, add_zero]
  | a :: P, b :: Q, 0 => rfl
  | a :: P, b :: Q, k + 1 => gc_ladd P Q k

theorem gc_lsmul (a : R) : ∀ (P : List R) (k : ℕ), gc (lsmul a P) k = a * gc P k
  | [], k => by rw [lsmul, gc_nil, mul_zero]
  | b :: P, 0 => rfl
  | b :: P, k + 1 => gc_lsmul a P k

theorem gc_lneg : ∀ (P : List R) (k : ℕ), gc (lneg P) k = -gc P k
  | [], k => by rw [lneg, gc_nil, neg_zero]
  | b :: P, 0 => rfl
  | b :: P, k + 1 => gc_lneg P k

/-- **convolution** -/
theorem gc_lmul : ∀ (P Q : List R) (k : ℕ), gc (lmul P Q) k = vsum (fun i => gc P i * gc Q (k - i)) (k + 1)
  | [], Q, k => by
    rw [lmul, gc_nil]
    exact (vsum_eq_zero _ fun i _ => by rw [gc_nil, zero_mul]).symm
  | a :: P, Q, 0 => by
    rw [lmul, gc_ladd, gc_lsmul, vsum_succ, vsum_zero]
    change a * gc Q 0 + 0 = 0 + gc (a :: P) 0 * gc Q (0 - 0)
    rw [gc_cons_zero]; ring
  | a :: P, Q, k + 1 => by
    rw [lmul, gc_ladd, gc_lsmul, gc_cons_succ, gc_lmul P Q k, vsum_succ' _ (k + 1)]
    rw [gc_cons_zero, Nat.sub_zero]
    congr 1
    exact vsum_congr _ fun i _ => by
      rw [gc_cons_succ, Nat.add_sub_add_right]

theorem vsum_single (g : ℕ → R) : ∀ (n j : ℕ), j < n → (∀ i, i < n → i ≠ j → g i = 0) → vsum g n = g j
  | 0, _, hj, _ => absurd hj (Nat.not_lt_zero _)
  | n + 1, j, hj, h => by
    rw [vsum_succ]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj' | hj'
    · rw [vsum_single g n j hj' fun i hi hij => h i (Nat.lt_succ_of_lt hi) hij,
        h n (Nat.lt_succ_self n) (fun e => Nat.lt_irrefl _ (e ▸ hj')), add_zero]
    · subst hj'
      rw [vsum_eq_zero _ fun i hi => h i (Nat.lt_succ_of_lt hi) (Nat.ne_of_lt hi), zero_add]

theorem ev_vev {S : Type} [CommRing S] (κ : R →+* S) (t : S) :
    ∀ (P : List R) (N : ℕ), P.length ≤ N → ev κ t P = vev κ t (gc P) N
  | [], N, _ => by
    unfold vev
    rw [ev_nil]
    exact (vsum_eq_zero _ fun k _ => by rw [gc_nil, κ.map_zero, zero_mul]).symm
  | _ :: _, 0, h => absurd h (Nat.not_succ_le_zero _)
  | c :: P, N + 1, h => by
    unfold vev
    rw [ev_cons, vsum_succ', ev_vev κ t P N (Nat.le_of_succ_le_succ h)]
    rw [gc_cons_zero, pow_zero, mul_one]
    unfold vev
    rw [← vsum_mul_left]
    congr 1
    exact vsum_congr _ fun k _ => by
      rw [gc_cons_succ, pow_succ]; ring

/-- a faithful evaluation: `ι : R → C` with trivial kernel and infinitely many pairwise apart points -/
structure Faith (R : Type) [CommRing R] where
  C : Type
  [inst : CommRing C]
  ι : R →+* C
  hι : ∀ a, ι a = 0 → a = 0
  ρ : ℕ → C
  hap : ∀ j k, j ≠ k → ∃ u, (ρ j - ρ k) * u = 1

attribute [instance] Faith.inst

/-- **coefficients are well defined** -/
theorem gc_wd (F : Faith R) {P Q : List R} (h : urel P Q) (k : ℕ) : gc P k = gc Q k := by
  have hz : AllZ (tl (fun k => F.ι (gc P k) - F.ι (gc Q k)) (P.length + Q.length)) := by
    refine lagrange F.ρ (P.length + Q.length) (fun j k _ _ hjk => F.hap j k hjk) _ (by rw [tl_length])
      fun j _ => ?_
    rw [lev_tl]
    have e := h F.C F.ι (F.ρ j)
    rw [ev_vev F.ι (F.ρ j) P (P.length + Q.length) (Nat.le_add_right _ _),
      ev_vev F.ι (F.ρ j) Q (P.length + Q.length) (Nat.le_add_left _ _)] at e
    unfold vev at e
    have e2 : vsum (fun k => (F.ι (gc P k) - F.ι (gc Q k)) * F.ρ j ^ k) (P.length + Q.length)
        = vsum (fun k => F.ι (gc P k) * F.ρ j ^ k) (P.length + Q.length)
          - vsum (fun k => F.ι (gc Q k) * F.ρ j ^ k) (P.length + Q.length) := by
      rw [← HeckeC3PolyQuot.vsum_sub]
      exact vsum_congr _ fun k _ => by ring
    rw [e2, e, sub_self]
  rcases Nat.lt_or_ge k (P.length + Q.length) with hk | hk
  · have e := allZ_tl _ _ hz k hk
    have e' : F.ι (gc P k - gc Q k) = 0 := by rw [rh_sub]; exact e
    exact sub_eq_zero.mp (F.hι _ e')
  · rw [gc_len P k (by omega), gc_len Q k (by omega)]

end coef

/-! ## 3. Degrees -/

section deg

variable {R : Type} [CommRing R]

/-- **`x` has degree `≤ d` with coefficient `c` at `X^d`** -/
def Deg (x : PU R) (d : ℕ) (c : R) : Prop := ∃ P : List R, mk P = x ∧ (∀ k, d < k → gc P k = 0) ∧ gc P d = c

theorem deg_mul {x y : PU R} {d e : ℕ} {a b : R} (hx : Deg x d a) (hy : Deg y e b) : Deg (x * y) (d + e) (a * b) := by
  obtain ⟨P, rfl, hP, hPd⟩ := hx
  obtain ⟨Q, rfl, hQ, hQe⟩ := hy
  refine ⟨lmul P Q, rfl, fun k hk => ?_, ?_⟩
  · rw [gc_lmul]
    refine vsum_eq_zero _ fun i _ => ?_
    rcases Nat.lt_or_ge d i with h | h
    · rw [hP i h, zero_mul]
    · rw [hQ (k - i) (by omega), mul_zero]
  · have hs : vsum (fun i => gc P i * gc Q (d + e - i)) (d + e + 1) = gc P d * gc Q (d + e - d) :=
      vsum_single _ (d + e + 1) d (by omega) fun i _ hi => by
        rcases Nat.lt_or_ge d i with h | h
        · rw [hP i h, zero_mul]
        · have hi' : i < d := Nat.lt_of_le_of_ne h hi
          rw [hQ (d + e - i) (by omega), mul_zero]
    rw [gc_lmul, hs, Nat.add_sub_cancel_left, hPd, hQe]

theorem deg_add {x y : PU R} {d : ℕ} {a b : R} (hx : Deg x d a) (hy : Deg y d b) : Deg (x + y) d (a + b) := by
  obtain ⟨P, rfl, hP, hPd⟩ := hx
  obtain ⟨Q, rfl, hQ, hQd⟩ := hy
  exact ⟨ladd P Q, rfl, fun k hk => by rw [gc_ladd, hP k hk, hQ k hk, add_zero], by rw [gc_ladd, hPd, hQd]⟩

theorem deg_neg {x : PU R} {d : ℕ} {a : R} (hx : Deg x d a) : Deg (-x) d (-a) := by
  obtain ⟨P, rfl, hP, hPd⟩ := hx
  exact ⟨lneg P, rfl, fun k hk => by rw [gc_lneg, hP k hk, neg_zero], by rw [gc_lneg, hPd]⟩

theorem deg_sub {x y : PU R} {d : ℕ} {a b : R} (hx : Deg x d a) (hy : Deg y d b) : Deg (x - y) d (a - b) := by
  have h := deg_add hx (deg_neg hy)
  rw [← sub_eq_add_neg, ← sub_eq_add_neg] at h
  exact h

theorem deg_C (a : R) : Deg (C a) 0 a :=
  ⟨[a], rfl, fun k hk => by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    rw [gc_cons_succ, gc_nil], rfl⟩

theorem deg_one : Deg (1 : PU R) 0 1 := by
  have h := deg_C (1 : R)
  rw [map_one] at h
  exact h

theorem deg_X : Deg (X : PU R) 1 1 :=
  ⟨[0, 1], rfl, fun k hk => by
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 2 := ⟨k - 2, by omega⟩
    rw [gc_cons_succ, gc_cons_succ, gc_nil], rfl⟩

theorem deg_up {x : PU R} {d e : ℕ} {a : R} (hx : Deg x d a) (h : d < e) : Deg x e 0 := by
  obtain ⟨P, rfl, hP, _⟩ := hx
  exact ⟨P, rfl, fun k hk => hP k (by omega), hP e h⟩

theorem deg_add_low {x y : PU R} {d e : ℕ} {a b : R} (hx : Deg x d a) (hy : Deg y e b) (h : e < d) :
    Deg (x + y) d a := by
  have h' := deg_add hx (deg_up hy h)
  rw [add_zero] at h'
  exact h'

theorem deg_pow {x : PU R} {d : ℕ} {a : R} (hx : Deg x d a) : ∀ n, Deg (x ^ n) (n * d) (a ^ n)
  | 0 => by rw [pow_zero, pow_zero, Nat.zero_mul]; exact deg_one
  | n + 1 => by
    rw [pow_succ, pow_succ, Nat.succ_mul]
    exact deg_mul (deg_pow hx n) hx

theorem deg_congr {x : PU R} {d e : ℕ} {a b : R} (hx : Deg x d a) (hd : d = e) (ha : a = b) : Deg x e b := by
  subst hd ha; exact hx

theorem deg_coef (F : Faith R) {P : List R} {d : ℕ} {c : R} (h : Deg (mk P) d c) :
    (∀ k, d < k → gc P k = 0) ∧ gc P d = c := by
  obtain ⟨Q, hQ, h1, h2⟩ := h
  have e := fun k => gc_wd F (exact hQ) k
  exact ⟨fun k hk => by rw [← e k]; exact h1 k hk, by rw [← e d]; exact h2⟩

/-- uniqueness of the top coefficient -/
theorem deg_unique (F : Faith R) {x : PU R} {d : ℕ} {a b : R} (ha : Deg x d a) (hb : Deg x d b) : a = b := by
  obtain ⟨P, rfl, _, hP⟩ := ha
  exact hP.symm.trans (deg_coef F hb).2

theorem deg_unique_lt (F : Faith R) {x : PU R} {d e : ℕ} {a b : R} (ha : Deg x d a) (hb : Deg x e b) (h : d < e) :
    b = 0 := deg_unique F hb (deg_up ha h)

theorem vsum_ext_zero {S : Type} [CommRing S] (g : ℕ → S) (N : ℕ) (h : ∀ k, N ≤ k → g k = 0) :
    ∀ m, vsum g (N + m) = vsum g N
  | 0 => rfl
  | m + 1 => by rw [← Nat.add_assoc, vsum_succ, vsum_ext_zero g N h m, h (N + m) (Nat.le_add_right _ _), add_zero]

/-- truncation -/
theorem mk_tl (P : List R) (N : ℕ) (h : ∀ k, N ≤ k → gc P k = 0) : (mk P : PU R) = mk (tl (gc P) N) :=
  sound fun S _ κ t => by
    rw [HeckeC3PolyQuot.ev_tl, ev_vev κ t P (N + P.length) (Nat.le_add_left _ _)]
    unfold vev
    exact vsum_ext_zero _ N (fun k hk => by rw [h k hk, κ.map_zero, zero_mul]) _

/-- **Horner sums with a quadratic** `Σ_{k≤n} v_k q^k` -/
theorem deg_horner {q : PU R} {l : R} (hq : Deg q 2 l) (v : ℕ → R) :
    ∀ n, Deg (ev C q (tl v (n + 1))) (2 * n) (v n * l ^ n)
  | 0 => by
    rw [tl, tl, ev_cons, ev_nil, mul_zero, add_zero, pow_zero, mul_one]
    exact deg_C _
  | n + 1 => by
    rw [tl, ev_cons]
    have h : Deg (ev C q (tl (fun k => v (k + 1)) (n + 1))) (2 * n) (v (n + 1) * l ^ n) :=
      deg_horner hq (fun k => v (k + 1)) n
    have h2 := deg_mul hq h
    rw [add_comm]
    refine deg_add_low (deg_congr h2 (by ring) (by ring)) (deg_C _) (by omega)

/-- **exact division** by `g` with cancellable top coefficient -/
theorem deg_div (F : Faith R) {g h : PU R} {d e : ℕ} {a c : R} (hg : Deg g d a) (ha : ∀ z, a * z = 0 → z = 0)
    (hgh : Deg (g * h) (d + e) (a * c)) : Deg h e c := by
  obtain ⟨G, rfl, hG, hGd⟩ := hg
  obtain ⟨Q, rfl⟩ := exists_mk h
  have hc := deg_coef F (P := lmul G Q) hgh
  have key : ∀ k, e ≤ k → (∀ k', k < k' → gc Q k' = 0) → gc (lmul G Q) (d + k) = a * gc Q k := by
    intro k _ hk
    have hs : vsum (fun i => gc G i * gc Q (d + k - i)) (d + k + 1) = gc G d * gc Q (d + k - d) :=
      vsum_single _ (d + k + 1) d (by omega) fun i _ hi => by
        rcases Nat.lt_or_ge d i with h | h
        · rw [hG i h, zero_mul]
        · have hi' : i < d := Nat.lt_of_le_of_ne h hi
          rw [hk (d + k - i) (by omega), mul_zero]
    rw [gc_lmul, hs, Nat.add_sub_cancel_left, hGd]
  have hz : ∀ m k, e < k → Q.length ≤ k + m → gc Q k = 0 := by
    intro m
    induction m with
    | zero => intro k _ hk; exact gc_len Q k (by omega)
    | succ m ih =>
      intro k hek hk
      have hhi : ∀ k', k < k' → gc Q k' = 0 := fun k' hk' => ih k' (by omega) (by omega)
      have e1 := key k (Nat.le_of_lt hek) hhi
      rw [hc.1 (d + k) (by omega)] at e1
      exact ha _ e1.symm
  refine ⟨Q, rfl, fun k hk => hz Q.length k hk (Nat.le_add_left _ _), ?_⟩
  have e1 := key e (Nat.le_refl e) fun k' hk' => hz Q.length k' hk' (Nat.le_add_left _ _)
  rw [hc.2] at e1
  exact (sub_eq_zero.mp (ha (c - gc Q e) (by linear_combination e1))).symm

/-- **degree through `u ↦ q(X)`**, `q` monic of degree `2` -/
theorem deg_comp (F : Faith R) {q : PU R} (hq : Deg q 2 1) {A : PU R} {d : ℕ} {c : R}
    (h : Deg (lift C q A) (2 * d) c) : Deg A d c := by
  obtain ⟨P, rfl⟩ := exists_mk A
  have trunc : ∀ k, (∀ k', k < k' → gc P k' = 0) → Deg (lift C q (mk P)) (2 * k) (gc P k) := by
    intro k hk
    rw [mk_tl P (k + 1) fun k' hk' => hk k' (by omega), lift_mk]
    have e := deg_horner hq (gc P) k
    rw [one_pow, mul_one] at e
    exact e
  have hz : ∀ m k, d < k → P.length ≤ k + m → gc P k = 0 := by
    intro m
    induction m with
    | zero => intro k _ hk; exact gc_len P k (by omega)
    | succ m ih =>
      intro k hdk hk
      exact deg_unique_lt F h (trunc k fun k' hk' => ih k' (by omega) (by omega)) (by omega)
  refine ⟨P, rfl, fun k hk => hz P.length k hk (Nat.le_add_left _ _), ?_⟩
  exact deg_unique F (trunc d fun k' hk' => hz P.length k' hk' (Nat.le_add_left _ _)) h

end deg

/-! ## 4. Degree and leading coefficient of the EDS -/

section edsdeg

variable {R : Type} [CommRing R]

/-- leading coefficient of `f_n`: `n` (odd `n`), `n/2` (even `n`) -/
def lcw (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else n

theorem lcw_odd (h : ℕ) : lcw (2 * h + 1) = 2 * h + 1 := by unfold lcw; rw [if_neg (odd_ne h)]

theorem lcw_even (h : ℕ) : lcw (2 * h + 2) = h + 1 := by
  have h1 : (2 * h + 2) % 2 = 0 := by omega
  have h2 : (2 * h + 2) / 2 = h + 1 := by omega
  unfold lcw; rw [if_pos h1, h2]

/-- **degree `2·wt n` and leading coefficient `lcw n`** -/
theorem deg_edsW {B f3 f4 : PU R} (hB : Deg B 3 4) (h3 : Deg f3 4 3) (h4 : Deg f4 6 2) :
    ∀ n, 1 ≤ n → Deg (edsW B f3 f4 n) (2 * wt n) (lcw n : R) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro hn
    match n, ih, hn with
    | 0, _, hn => exact absurd hn (Nat.not_succ_le_zero 0)
    | 1, _, _ => rw [edsW_one, wt_one, show lcw 1 = 1 from rfl, Nat.cast_one]; exact deg_one
    | 2, _, _ => rw [edsW_two, wt_two, show lcw 2 = 1 from rfl, Nat.cast_one]; exact deg_one
    | 3, _, _ => rw [edsW_three, wt_three, show lcw 3 = 3 from rfl]; exact deg_congr h3 rfl (by rw [Nat.cast_ofNat])
    | 4, _, _ => rw [edsW_four, wt_four, show lcw 4 = 2 from rfl]; exact deg_congr h4 rfl (by rw [Nat.cast_ofNat])
    | n + 5, ih, _ =>
      have I : ∀ m, m < n + 5 → 1 ≤ m → Deg (edsW B f3 f4 m) (2 * wt m) (lcw m : R) := ih
      rcases Nat.mod_two_eq_zero_or_one n with hn2 | hn2
      · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
        rw [edsW_odd]
        rcases Nat.mod_two_eq_zero_or_one k with hk | hk
        · obtain ⟨l, rfl⟩ : ∃ l, k = 2 * l := ⟨k / 2, by omega⟩
          rw [if_pos hk]
          have t1 := deg_mul (deg_mul (deg_pow hB 2) (I (2 * l + 4) (by omega) (by omega)))
            (deg_pow (I (2 * l + 2) (by omega) (by omega)) 3)
          have t2 := deg_mul (I (2 * l + 1) (by omega) (by omega)) (deg_pow (I (2 * l + 3) (by omega) (by omega)) 3)
          have e := eo_ev l
          have hl : (4 : R) ^ 2 * (lcw (2 * l + 4) : R) * (lcw (2 * l + 2) : R) ^ 3
              - (lcw (2 * l + 1) : R) * (lcw (2 * l + 3) : R) ^ 3 = (lcw (2 * (2 * l) + 5) : R) := by
            rw [show 2 * l + 4 = 2 * (l + 1) + 2 by ring, show 2 * l + 3 = 2 * (l + 1) + 1 by ring,
              show 2 * (2 * l) + 5 = 2 * (2 * l + 2) + 1 by ring, lcw_even, lcw_even, lcw_odd, lcw_odd, lcw_odd]
            push_cast; ring
          rw [← hl]
          exact deg_sub (deg_congr t1 (by omega) rfl) (deg_congr t2 (by omega) rfl)
        · obtain ⟨l, rfl⟩ : ∃ l, k = 2 * l + 1 := ⟨k / 2, by omega⟩
          rw [if_neg (odd_ne l)]
          have t1 := deg_mul (I (2 * l + 1 + 4) (by omega) (by omega)) (deg_pow (I (2 * l + 1 + 2) (by omega) (by omega)) 3)
          have t2 := deg_mul (deg_mul (deg_pow hB 2) (I (2 * l + 1 + 1) (by omega) (by omega)))
            (deg_pow (I (2 * l + 1 + 3) (by omega) (by omega)) 3)
          have e := eo_od l
          have hl : (lcw (2 * l + 1 + 4) : R) * (lcw (2 * l + 1 + 2) : R) ^ 3
              - (4 : R) ^ 2 * (lcw (2 * l + 1 + 1) : R) * (lcw (2 * l + 1 + 3) : R) ^ 3
              = (lcw (2 * (2 * l + 1) + 5) : R) := by
            rw [show 2 * l + 1 + 4 = 2 * (l + 2) + 1 by ring, show 2 * l + 1 + 2 = 2 * (l + 1) + 1 by ring,
              show 2 * l + 1 + 1 = 2 * l + 2 by ring, show 2 * l + 1 + 3 = 2 * (l + 1) + 2 by ring,
              show 2 * (2 * l + 1) + 5 = 2 * (2 * l + 3) + 1 by ring, lcw_even, lcw_even, lcw_odd, lcw_odd, lcw_odd]
            push_cast; ring
          rw [← hl]
          exact deg_sub (deg_congr t1 (by omega) rfl) (deg_congr t2 (by omega) rfl)
      · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
        rw [show 2 * k + 1 + 5 = 2 * k + 6 from rfl] at I ⊢
        rw [edsW_even]
        rcases Nat.mod_two_eq_zero_or_one k with hk | hk
        · obtain ⟨l, rfl⟩ : ∃ l, k = 2 * l := ⟨k / 2, by omega⟩
          have t0 := I (2 * l + 3) (by omega) (by omega)
          have t1 := deg_mul (I (2 * l + 5) (by omega) (by omega)) (deg_pow (I (2 * l + 2) (by omega) (by omega)) 2)
          have t2 := deg_mul (I (2 * l + 1) (by omega) (by omega)) (deg_pow (I (2 * l + 4) (by omega) (by omega)) 2)
          have e := ee_ev l
          have hl : (lcw (2 * l + 3) : R) * ((lcw (2 * l + 5) : R) * (lcw (2 * l + 2) : R) ^ 2
              - (lcw (2 * l + 1) : R) * (lcw (2 * l + 4) : R) ^ 2) = (lcw (2 * (2 * l) + 6) : R) := by
            rw [show 2 * l + 3 = 2 * (l + 1) + 1 by ring, show 2 * l + 5 = 2 * (l + 2) + 1 by ring,
              show 2 * l + 4 = 2 * (l + 1) + 2 by ring, show 2 * (2 * l) + 6 = 2 * (2 * l + 2) + 2 by ring,
              lcw_even, lcw_even, lcw_even, lcw_odd, lcw_odd, lcw_odd]
            push_cast; ring
          rw [← hl]
          exact deg_congr (deg_mul t0 (deg_sub t1 (deg_congr t2 (by omega) rfl))) (by omega) rfl
        · obtain ⟨l, rfl⟩ : ∃ l, k = 2 * l + 1 := ⟨k / 2, by omega⟩
          have t0 := I (2 * l + 1 + 3) (by omega) (by omega)
          have t1 := deg_mul (I (2 * l + 1 + 5) (by omega) (by omega)) (deg_pow (I (2 * l + 1 + 2) (by omega) (by omega)) 2)
          have t2 := deg_mul (I (2 * l + 1 + 1) (by omega) (by omega)) (deg_pow (I (2 * l + 1 + 4) (by omega) (by omega)) 2)
          have e := ee_od l
          have hl : (lcw (2 * l + 1 + 3) : R) * ((lcw (2 * l + 1 + 5) : R) * (lcw (2 * l + 1 + 2) : R) ^ 2
              - (lcw (2 * l + 1 + 1) : R) * (lcw (2 * l + 1 + 4) : R) ^ 2) = (lcw (2 * (2 * l + 1) + 6) : R) := by
            rw [show 2 * l + 1 + 3 = 2 * (l + 1) + 2 by ring, show 2 * l + 1 + 5 = 2 * (l + 2) + 2 by ring,
              show 2 * l + 1 + 2 = 2 * (l + 1) + 1 by ring, show 2 * l + 1 + 1 = 2 * l + 2 by ring,
              show 2 * l + 1 + 4 = 2 * (l + 2) + 1 by ring, show 2 * (2 * l + 1) + 6 = 2 * (2 * l + 3) + 2 by ring,
              lcw_even, lcw_even, lcw_even, lcw_even, lcw_odd, lcw_odd]
            push_cast; ring
          rw [← hl]
          exact deg_congr (deg_mul t0 (deg_sub t1 (deg_congr t2 (by omega) rfl))) (by omega) rfl

end edsdeg

/-! ## 5. The good model over `ℤ[i]` and the descended `ψ_n(u)` -/

section gauss

open TDLean.Millennium.HeckeC3TorsorRoots (gi gI gi_inj)
open TDLean.Constructive

/-- the faithful evaluation `ℤ[i] → CxQ` at the integers -/
def faithG : Faith GaussianInt where
  C := CxQ
  ι := gi CxQ.i CxQ.i_sq
  hι := gi_inj
  ρ j := ((j : ℤ) : CxQ)
  hap j k hjk := ⟨CxQ.invInt ((j : ℤ) - k), by
    rw [← Int.cast_sub]
    exact CxQ.intCast_mul_invInt fun h => hjk (by omega)⟩

theorem gauss_can2 (z : GaussianInt) (h : 2 * z = 0) : z = 0 := by
  rw [two_mul] at h
  have h1 := congrArg Zsqrtd.re h
  have h2 := congrArg Zsqrtd.im h
  rw [Zsqrtd.re_add, Zsqrtd.re_zero] at h1
  rw [Zsqrtd.im_add, Zsqrtd.im_zero] at h2
  exact Zsqrtd.ext (by rw [Zsqrtd.re_zero]; omega) (by rw [Zsqrtd.im_zero]; omega)

theorem pu_can2 (x : PU GaussianInt) (h : 2 * x = 0) : x = 0 := by
  obtain ⟨L, rfl⟩ := exists_mk x
  have e : (2 : PU GaussianInt) * mk L = mk (lsmul 2 L) :=
    sound fun S _ κ t => by
      change ev κ t (lmul [2] L) = _
      rw [ev_lmul, ev_lsmul, ev_const]
  rw [e] at h
  have hz : ∀ k, gc L k = 0 := fun k => by
    have := gc_wd faithG (exact h) k
    rw [gc_lsmul, gc_nil] at this
    exact gauss_can2 _ this
  rw [mk_tl L 0 fun k _ => hz k]
  rfl

theorem gI_sq' : gI * gI = -1 :=
  Zsqrtd.ext (by simp only [gI, Zsqrtd.re_mul, Zsqrtd.re_neg, Zsqrtd.re_one]; ring)
    (by simp only [gI, Zsqrtd.im_mul, Zsqrtd.im_neg, Zsqrtd.im_one]; ring)

/-- `i` in `ℤ[i][X]` -/
def iP : PU GaussianInt := C gI

theorem iP_sq : iP * iP = -1 := by
  unfold iP; rw [← map_mul, gI_sq', map_neg, map_one]

theorem deg_Bg : Deg (Bb (-6 * iP) (-1 + iP) 1 (X : PU GaussianInt)) 3 4 :=
  ⟨[1, 2 * (-1 + gI), -6 * gI, 4], by
    rw [mk_eq_ev]; unfold Bb iP
    simp only [ev_cons, ev_nil, map_mul, map_add, map_neg, map_one, map_ofNat]; ring,
    fun k hk => gc_len _ k hk, rfl⟩

theorem deg_f3g : Deg (f3b (-6 * iP) (-1 + iP) 1 (-iP) (X : PU GaussianInt)) 4 3 :=
  ⟨[-gI, 3, 3 * (-1 + gI), -6 * gI, 3], by
    rw [mk_eq_ev]; unfold f3b iP
    simp only [ev_cons, ev_nil, map_mul, map_add, map_neg, map_one, map_ofNat]; ring,
    fun k hk => gc_len _ k hk, rfl⟩

theorem deg_f4g : Deg (f4b (-6 * iP) (-1 + iP) 1 (-iP) (X : PU GaussianInt)) 6 2 :=
  ⟨[(-1 + gI) * -gI - 1 ^ 2, -6 * gI * -gI - (-1 + gI) * 1, 10 * -gI, 10 * 1, 5 * (-1 + gI), -6 * gI, 2], by
    rw [mk_eq_ev]; unfold f4b iP
    simp only [ev_cons, ev_nil, map_mul, map_add, map_neg, map_one, map_ofNat, map_pow, rh_sub]; ring,
    fun k hk => gc_len _ k hk, rfl⟩

/-- **degree of the good-model EDS** in `X` -/
theorem deg_psiG (n : ℕ) (hn : 1 ≤ n) : Deg (psiG iP (X : PU GaussianInt) n) (2 * wt n) (lcw n : GaussianInt) :=
  deg_edsW deg_Bg deg_f3g deg_f4g n hn

/-- `q = X² − iX` -/
def qu : PU GaussianInt := X ^ 2 - iP * X

theorem deg_qu : Deg qu 2 1 := by
  have h := deg_sub (deg_pow (deg_X (R := GaussianInt)) 2) (deg_up (deg_mul (deg_C gI) (deg_X (R := GaussianInt))) (by omega))
  rw [one_pow, sub_zero] at h
  exact h

/-- **degree of the descended EDS** `ψ_n(u) = psiU i u n` in `u`: `wt n`, leading coefficient `lcw n` -/
theorem deg_psiU (n : ℕ) (hn : 1 ≤ n) : Deg (psiU iP (X : PU GaussianInt) n) (wt n) (lcw n : GaussianInt) := by
  refine deg_comp faithG deg_qu ?_
  rw [psiU_map, lift_X]
  have e1 : lift C qu iP = iP := lift_C C qu gI
  rw [e1]
  have h := deg_psiG n hn
  rw [psiG_eq_psiU iP_sq pu_can2] at h
  exact h

/-- **`ψ_p(u)` for `p = 2P + 1`: degree `P² + P`, leading coefficient `p`** -/
theorem deg_psiU_p (P : ℕ) : Deg (psiU iP (X : PU GaussianInt) (2 * P + 1)) (P * P + P) ((2 * P + 1 : ℕ) : GaussianInt) := by
  have h := deg_psiU (2 * P + 1) (by omega)
  rw [wt_odd, lcw_odd] at h
  exact deg_congr h (by ring) rfl

end gauss

end TDLean.Millennium.HeckeC3PolyU

/-! ## Axiom guards -/

/-- info: 'TDLean.Millennium.HeckeC3PolyU.gc_wd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3PolyU.gc_wd

/-- info: 'TDLean.Millennium.HeckeC3PolyU.gc_lmul' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3PolyU.gc_lmul

/-- info: 'TDLean.Millennium.HeckeC3PolyU.deg_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3PolyU.deg_mul

/-- info: 'TDLean.Millennium.HeckeC3PolyU.deg_div' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3PolyU.deg_div

/-- info: 'TDLean.Millennium.HeckeC3PolyU.deg_horner' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3PolyU.deg_horner

/-- info: 'TDLean.Millennium.HeckeC3PolyU.deg_comp' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3PolyU.deg_comp

/-- info: 'TDLean.Millennium.HeckeC3PolyU.deg_edsW' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3PolyU.deg_edsW

/-- info: 'TDLean.Millennium.HeckeC3PolyU.pu_can2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3PolyU.pu_can2

/-- info: 'TDLean.Millennium.HeckeC3PolyU.deg_psiG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3PolyU.deg_psiG

/-- info: 'TDLean.Millennium.HeckeC3PolyU.deg_psiU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3PolyU.deg_psiU

/-- info: 'TDLean.Millennium.HeckeC3PolyU.deg_psiU_p' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.HeckeC3PolyU.deg_psiU_p

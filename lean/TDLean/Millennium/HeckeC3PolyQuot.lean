import TDLean.Millennium.HeckeC3TorsorAlg
import TDLean.Millennium.HeckeC3Unram

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

/-!
# PairCong consolidation L0.2: the algebra `R[T]/F` for a monic `F` with apart roots, choice-free

`docs/paircong_consolidation.md` §4, §8 (L0.2). Data (`QD R C`): a ring map `ι : R →+* C` with trivial
kernel, a monic `F = Σ_{k≤m} f_k X^k + X^{m+1}` over `R`, and `m + 1` roots `ρ 0, …, ρ m` of `F` in
`C` with pairwise invertible differences. `F` and `m` stay abstract throughout.

* `AF Q`: lists over `R` modulo "equal values at the `m + 1` roots". It is a commutative ring for free
  (values are a ring map), and it **is** `R[T]/F`: `mk_eq_iff_red` (equality ⟺ equal reductions mod `F`,
  by `TorsorAlg.lagrange` and injectivity of `ι`), and `lift` (the universal property: a root `t` of `F` in
  any `R`-algebra `κ : R →+* B` gives `AF Q →+* B`, `T ↦ t`), `hom_ext`.
* `val j = lift ι (ρ j)` and `eq_of_val`: an identity in `AF` may be proved at the `m + 1` values.
* `T`, `of : R →+* AF`, `gen` (every element is `pev (map of P) T`), `F_T` (`F(T) = 0`), `can2`.
* `mem_iff_coeff`: `x ∈ πA` ⟺ every reduced coefficient of `x` lies in `πR`; `decMem` (decidable if
  `πR`-membership is), `nd` (`1 ∉ πA` if `1 ∉ πR`), `instDecEq` (if `R` has decidable equality).
* `pres`: the `HeckeC3Unram.Pres` instance (`Rc = of(R)`, `i = of iR`).
* `red_univ`: the remainder identity `vev (red Q) = lc^{|Q|} Q(t) − F(t)·H(t)` at **every** `t`.
-/

namespace TDLean.Millennium.HeckeC3PolyQuot

open TDLean.TorsorAlg

/-! ## 0. Generic list / vector lemmas -/

section gen

variable {R S : Type} [CommRing R] [CommRing S]

theorem vsum_sub (g h : ℕ → S) : ∀ n, vsum (fun k => g k - h k) n = vsum g n - vsum h n
  | 0 => by simp only [vsum_zero, sub_zero]
  | n + 1 => by simp only [vsum_succ, vsum_sub g h n]; ring

theorem vsum_map (φ : R →+* S) (g : ℕ → R) : ∀ n, φ (vsum g n) = vsum (fun k => φ (g k)) n
  | 0 => by simp only [vsum_zero, map_zero]
  | n + 1 => by simp only [vsum_succ, map_add, vsum_map φ g n]

theorem ev_map {B : Type} [CommRing B] (κ : R →+* S) (φ : S →+* B) (t : S) :
    ∀ L : List R, φ (ev κ t L) = ev (φ.comp κ) (φ t) L
  | [] => by simp only [ev_nil, map_zero]
  | c :: L => by simp only [ev_cons, map_add, map_mul, ev_map κ φ t L]; rfl

theorem Fev_map {B : Type} [CommRing B] (κ : R →+* S) (φ : S →+* B) (f : ℕ → R) (lc : R) (n : ℕ) (t : S) :
    φ (Fev κ f lc n t) = Fev (φ.comp κ) f lc n (φ t) := by
  unfold Fev
  rw [map_add, vsum_map, map_mul, map_pow]
  congr 1
  exact vsum_congr _ fun k _ => by rw [map_mul, map_pow]; rfl

theorem ev_tl (κ : R →+* S) (t : S) : ∀ (v : ℕ → R) (n : ℕ), ev κ t (tl v n) = vev κ t v n
  | _, 0 => rfl
  | v, n + 1 => by
    unfold vev
    rw [vsum_succ', tl, ev_cons, ev_tl κ t _ n, pow_zero, mul_one]
    unfold vev
    rw [← vsum_mul_left]
    congr 1
    exact vsum_congr n fun k _ => by ring

theorem vev_congr (κ : R →+* S) (t : S) {v w : ℕ → R} (n : ℕ) (h : ∀ k, k < n → v k = w k) :
    vev κ t v n = vev κ t w n :=
  vsum_congr n fun k hk => by rw [h k hk]

/-- finite choice, by induction (no `Classical.choice`) -/
theorem fin_choice {p : ℕ → R → Prop} : ∀ n, (∀ k, k < n → ∃ s, p k s) → ∃ g : ℕ → R, ∀ k, k < n → p k (g k)
  | 0, _ => ⟨fun _ => 0, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩
  | n + 1, h => by
    obtain ⟨g, hg⟩ := fin_choice n fun k hk => h k (Nat.lt_succ_of_lt hk)
    obtain ⟨s, hs⟩ := h n (Nat.lt_succ_self n)
    refine ⟨fun k => if k = n then s else g k, fun k hk => ?_⟩
    by_cases e : k = n
    · subst e; simp only [if_true]; exact hs
    · simp only [if_neg e]
      exact hg k (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hk) e)

/-- bounded quantifier, decidable by recursion -/
def decBall (p : ℕ → Prop) (hp : ∀ k, Decidable (p k)) : ∀ n, Decidable (∀ k, k < n → p k)
  | 0 => isTrue fun _ hk => absurd hk (Nat.not_lt_zero _)
  | n + 1 =>
    match decBall p hp n, hp n with
    | isTrue h1, isTrue h2 => isTrue fun k hk => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | h
        · exact h1 k h
        · rw [h]; exact h2
    | isFalse h1, _ => isFalse fun h => h1 fun k hk => h k (Nat.lt_succ_of_lt hk)
    | _, isFalse h2 => isFalse fun h => h2 (h n (Nat.lt_succ_self n))

theorem length_lsmul (a : R) : ∀ P : List R, (lsmul a P).length = P.length
  | [] => rfl
  | _ :: P => by simp only [lsmul, List.length_cons, length_lsmul a P]

/-- reduction commutes with scalars (monic case) -/
theorem red_lsmul (f : ℕ → R) (m : ℕ) (a : R) :
    ∀ P : List R, ∀ k, red f 1 m (lsmul a P) k = a * red f 1 m P k
  | [], k => by simp only [lsmul, red, mul_zero]
  | q :: P, k => by
    have ih := red_lsmul f m a P
    have ih' : red f 1 m (lsmul a P) = fun k => a * red f 1 m P k := funext ih
    change e0 (1 ^ ((lsmul a P).length + 1) * (a * q)) k + mulXred f 1 m (red f 1 m (lsmul a P)) k
      = a * (e0 (1 ^ (P.length + 1) * q) k + mulXred f 1 m (red f 1 m P) k)
    rw [ih']
    unfold mulXred
    cases k with
    | zero => simp only [e0, shift, one_pow, one_mul]; ring
    | succ k => simp only [e0, shift, one_mul]; ring

/-- **the remainder identity at every point** -/
theorem red_univ (f : ℕ → R) (lc : R) (m : ℕ) : ∀ Q : List R, ∃ H : List R,
    ∀ (S : Type) [CommRing S] (κ : R →+* S) (t : S),
      vev κ t (red f lc m Q) (m + 1) = κ lc ^ Q.length * ev κ t Q - Fev κ f lc (m + 1) t * ev κ t H
  | [] => ⟨[], fun S _ κ t => by
      unfold vev red
      simp only [ev_nil, mul_zero, sub_zero]
      exact vsum_eq_zero _ fun k _ => by rw [κ.map_zero, zero_mul]⟩
  | q :: Q => by
    obtain ⟨H, hH⟩ := red_univ f lc m Q
    refine ⟨red f lc m Q m :: lsmul lc H, fun S _ κ t => ?_⟩
    have ih := hH S κ t
    change vev κ t (fun k => e0 (lc ^ (Q.length + 1) * q) k + mulXred f lc m (red f lc m Q) k) (m + 1) = _
    rw [vev_add, vev_e0, vev_mulXred, ih, ev_cons, ev_cons, ev_lsmul, List.length_cons, κ.map_mul, κ.map_pow]
    ring

end gen

/-! ## 1. The data and the quotient -/

/-- **data of `R[T]/F`**: `ι : R → C` with trivial kernel, monic `F` of degree `m + 1` with coefficients
`f 0, …, f m` (and leading `1`), and `m + 1` pairwise apart roots in `C`. -/
structure QD (R C : Type) [CommRing R] [CommRing C] where
  ι : R →+* C
  hι : ∀ a, ι a = 0 → a = 0
  m : ℕ
  f : ℕ → R
  ρ : ℕ → C
  hap : ∀ j k, j < m + 1 → k < m + 1 → j ≠ k → ∃ u, (ρ j - ρ k) * u = 1
  hroot : ∀ j, j < m + 1 → Fev ι f 1 (m + 1) (ρ j) = 0

variable {R C : Type} [CommRing R] [CommRing C] (Q : QD R C)

namespace QD

/-- equal values at the roots -/
def vrel (P P' : List R) : Prop := ∀ j, j < Q.m + 1 → ev Q.ι (Q.ρ j) P = ev Q.ι (Q.ρ j) P'

def setoid : Setoid (List R) :=
  ⟨Q.vrel, ⟨fun _ _ _ => rfl, fun h j hj => (h j hj).symm, fun h1 h2 j hj => (h1 j hj).trans (h2 j hj)⟩⟩

/-- the reduction modulo the monic `F` -/
def rd (P : List R) : ℕ → R := red Q.f 1 Q.m P

/-- at a root, a list equals its reduction -/
theorem ev_eq_vev {S : Type} [CommRing S] (κ : R →+* S) (t : S) (ht : Fev κ Q.f 1 (Q.m + 1) t = 0)
    (P : List R) : ev κ t P = vev κ t (Q.rd P) (Q.m + 1) := by
  rw [rd, vev_red κ t Q.f 1 Q.m ht P, κ.map_one, one_pow, one_mul]

/-- **values agree ⟺ reductions agree** -/
theorem vrel_iff (P P' : List R) : Q.vrel P P' ↔ ∀ k, k < Q.m + 1 → Q.rd P k = Q.rd P' k := by
  constructor
  · intro h
    have hz : AllZ (tl (fun k => Q.ι (Q.rd P k - Q.rd P' k)) (Q.m + 1)) := by
      refine lagrange Q.ρ (Q.m + 1) Q.hap _ (by rw [tl_length]) fun j hj => ?_
      rw [lev_tl]
      have e1 := Q.ev_eq_vev Q.ι (Q.ρ j) (Q.hroot j hj) P
      have e2 := Q.ev_eq_vev Q.ι (Q.ρ j) (Q.hroot j hj) P'
      unfold vev at e1 e2
      rw [vsum_congr (Q.m + 1) (h := fun k => Q.ι (Q.rd P k) * Q.ρ j ^ k - Q.ι (Q.rd P' k) * Q.ρ j ^ k)
        (fun k _ => by rw [rh_sub]; ring), vsum_sub, ← e1, ← e2, h j hj, sub_self]
    have h0 := allZ_tl _ _ hz
    intro k hk
    have := Q.hι _ (h0 k hk)
    linear_combination this
  · intro h j hj
    rw [Q.ev_eq_vev Q.ι (Q.ρ j) (Q.hroot j hj) P, Q.ev_eq_vev Q.ι (Q.ρ j) (Q.hroot j hj) P']
    exact vev_congr _ _ _ h

end QD

/-- **`A = R[T]/F`** -/
def AF : Type := Quotient Q.setoid

namespace AF

variable {Q}

def mk (P : List R) : AF Q := @Quotient.mk _ Q.setoid P

theorem sound {P P' : List R} (h : Q.vrel P P') : (mk P : AF Q) = mk P' := @Quotient.sound _ Q.setoid _ _ h

theorem exact {P P' : List R} (h : (mk P : AF Q) = mk P') : Q.vrel P P' := @Quotient.exact _ Q.setoid _ _ h

theorem ind {p : AF Q → Prop} (h : ∀ P, p (mk P)) : ∀ x, p x := @Quotient.ind _ Q.setoid _ h

theorem exists_mk (x : AF Q) : ∃ P, mk P = x := @Quotient.exists_rep _ Q.setoid x

instance : Zero (AF Q) := ⟨mk []⟩
instance : One (AF Q) := ⟨mk [1]⟩
instance : Add (AF Q) := letI := Q.setoid
  ⟨Quotient.map₂ ladd fun _ _ h₁ _ _ h₂ j hj => by simp only [ev_ladd, h₁ j hj, h₂ j hj]⟩
instance : Mul (AF Q) := letI := Q.setoid
  ⟨Quotient.map₂ lmul fun _ _ h₁ _ _ h₂ j hj => by simp only [ev_lmul, h₁ j hj, h₂ j hj]⟩
instance : Neg (AF Q) := letI := Q.setoid; ⟨Quotient.map lneg fun _ _ h j hj => by simp only [ev_lneg, h j hj]⟩
instance : Sub (AF Q) := ⟨fun a b => a + -b⟩

theorem mk_add (P P' : List R) : (mk P : AF Q) + mk P' = mk (ladd P P') := rfl
theorem mk_mul (P P' : List R) : (mk P : AF Q) * mk P' = mk (lmul P P') := rfl
theorem mk_neg (P : List R) : -(mk P : AF Q) = mk (lneg P) := rfl
theorem zero_def : (0 : AF Q) = mk [] := rfl
theorem one_def : (1 : AF Q) = mk [1] := rfl

theorem ev_one (t : C) : ev Q.ι t [1] = 1 := by rw [ev_const, map_one]

/-- `R[T]/F` is a commutative ring. -/
instance instCommRing : CommRing (AF Q) where
  add_assoc := by
    refine ind fun a => ind fun b => ind fun c => ?_
    exact sound fun j _ => by simp only [ev_ladd]; ring
  zero_add := by
    refine ind fun a => ?_
    exact sound fun j _ => by simp only [ev_ladd, ev_nil]; ring
  add_zero := by
    refine ind fun a => ?_
    exact sound fun j _ => by simp only [ev_ladd, ev_nil]; ring
  nsmul := nsmulRec
  add_comm := by
    refine ind fun a => ind fun b => ?_
    exact sound fun j _ => by simp only [ev_ladd]; ring
  left_distrib := by
    refine ind fun a => ind fun b => ind fun c => ?_
    exact sound fun j _ => by simp only [ev_ladd, ev_lmul]; ring
  right_distrib := by
    refine ind fun a => ind fun b => ind fun c => ?_
    exact sound fun j _ => by simp only [ev_ladd, ev_lmul]; ring
  zero_mul := by
    refine ind fun a => ?_
    exact sound fun j _ => by simp only [ev_lmul, ev_nil]; ring
  mul_zero := by
    refine ind fun a => ?_
    exact sound fun j _ => by simp only [ev_lmul, ev_nil]; ring
  mul_assoc := by
    refine ind fun a => ind fun b => ind fun c => ?_
    exact sound fun j _ => by simp only [ev_lmul]; ring
  one_mul := by
    refine ind fun a => ?_
    exact sound fun j _ => by simp only [ev_lmul, ev_one]; ring
  mul_one := by
    refine ind fun a => ?_
    exact sound fun j _ => by simp only [ev_lmul, ev_one]; ring
  zsmul := zsmulRec
  neg_add_cancel := by
    refine ind fun a => ?_
    change mk _ + mk _ = mk _
    exact sound fun j _ => by simp only [ev_ladd, ev_lneg, ev_nil]; ring
  mul_comm := by
    refine ind fun a => ind fun b => ?_
    exact sound fun j _ => by simp only [ev_lmul]; ring

/-- **equality in `R[T]/F` is equality of reductions** -/
theorem mk_eq_iff_red (P P' : List R) :
    (mk P : AF Q) = mk P' ↔ ∀ k, k < Q.m + 1 → Q.rd P k = Q.rd P' k :=
  ⟨fun h => (Q.vrel_iff P P').1 (exact h), fun h => sound ((Q.vrel_iff P P').2 h)⟩

/-- decidable equality, by comparing reductions -/
instance instDecEq [DecidableEq R] : DecidableEq (AF Q) := fun x y => letI := Q.setoid
  Quotient.recOnSubsingleton₂ x y fun P P' =>
    decidable_of_iff _ (show (∀ k, k < Q.m + 1 → Q.rd P k = Q.rd P' k) ↔ (mk P : AF Q) = mk P' from
      (mk_eq_iff_red P P').symm)

/-! ## 2. Coefficients, generator, universal property -/

/-- the coefficient map `R → R[T]/F` -/
def of : R →+* AF Q where
  toFun c := mk [c]
  map_one' := rfl
  map_mul' c d := sound fun j _ => by simp only [ev_lmul, ev_const, map_mul]
  map_zero' := sound fun j _ => by simp only [ev_const, ev_nil, map_zero]
  map_add' c d := sound fun j _ => by simp only [ev_ladd, ev_const, map_add]

theorem of_apply (c : R) : (of c : AF Q) = mk [c] := rfl

/-- the generator `T` -/
def T : AF Q := mk [0, 1]

theorem mk_cons (c : R) (P : List R) : (mk (c :: P) : AF Q) = of c + T * mk P :=
  sound fun j _ => by rw [ev_ladd, ev_lmul, ev_const, ev_X, ev_cons]

theorem mk_nil : (mk [] : AF Q) = 0 := rfl

/-- **generation**: every element is a polynomial in `T` with coefficients in `of(R)` -/
theorem gen (z : AF Q) : ∃ P : List (AF Q), (∀ c, List.Mem c P → ∃ r, c = of r) ∧
    z = TDLean.Millennium.HeckeC3Unram.pev P T := by
  obtain ⟨L, rfl⟩ := exists_mk z
  induction L with
  | nil => exact ⟨[], (fun _ h => nomatch h), rfl⟩
  | cons c L ih =>
    obtain ⟨P, hP, e⟩ := ih
    refine ⟨of c :: P, fun c' hc' => ?_, ?_⟩
    · cases hc' with
      | head => exact ⟨c, rfl⟩
      | tail _ h => exact hP c' h
    · rw [mk_cons, TDLean.Millennium.HeckeC3Unram.pev_cons, ← e]

/-- `mk P = P(T)` -/
theorem mk_eq_ev (P : List R) : (mk P : AF Q) = ev of T P := by
  induction P with
  | nil => rfl
  | cons c P ih => rw [mk_cons, ev_cons, ih]

section lift

variable {B : Type} [CommRing B] (κ : R →+* B) (t : B) (ht : Fev κ Q.f 1 (Q.m + 1) t = 0)

include ht in
theorem lift_resp {P P' : List R} (h : Q.vrel P P') : ev κ t P = ev κ t P' := by
  rw [Q.ev_eq_vev κ t ht, Q.ev_eq_vev κ t ht]
  exact vev_congr _ _ _ ((Q.vrel_iff P P').1 h)

/-- **the universal property**: a root `t` of `F` in an `R`-algebra `B` gives `R[T]/F → B`, `T ↦ t` -/
def lift : AF Q →+* B where
  toFun := letI := Q.setoid; Quotient.lift (ev κ t) fun _ _ h => lift_resp κ t ht h
  map_one' := by change ev κ t [1] = 1; rw [ev_const, map_one]
  map_mul' := by
    refine ind fun a => ind fun b => ?_
    exact ev_lmul κ t a b
  map_zero' := rfl
  map_add' := by
    refine ind fun a => ind fun b => ?_
    exact ev_ladd κ t a b

theorem lift_mk (P : List R) : lift κ t ht (mk P) = ev κ t P := rfl

theorem lift_of (c : R) : lift κ t ht (of c) = κ c := ev_const κ t c

theorem lift_T : lift κ t ht T = t := ev_X κ t

end lift

/-- two ring maps out of `R[T]/F` agreeing on `of` and `T` are equal -/
theorem hom_ext {B : Type} [CommRing B] (g h : AF Q →+* B) (hof : ∀ c, g (of c) = h (of c))
    (hT : g T = h T) (z : AF Q) : g z = h z := by
  obtain ⟨P, rfl⟩ := exists_mk z
  induction P with
  | nil => rw [mk_nil, map_zero, map_zero]
  | cons c P ih => rw [mk_cons, map_add, map_add, map_mul, map_mul, hof, hT, ih]

/-- the value at the `j`-th root -/
def val (j : ℕ) (hj : j < Q.m + 1) : AF Q →+* C := lift Q.ι (Q.ρ j) (Q.hroot j hj)

theorem val_mk (j : ℕ) (hj : j < Q.m + 1) (P : List R) : val j hj (mk P : AF Q) = ev Q.ι (Q.ρ j) P := rfl

theorem val_of (j : ℕ) (hj : j < Q.m + 1) (c : R) : val j hj (of c : AF Q) = Q.ι c := lift_of _ _ _ c

theorem val_T (j : ℕ) (hj : j < Q.m + 1) : val j hj (T : AF Q) = Q.ρ j := lift_T _ _ _

/-- **identities by values** -/
theorem eq_of_val {x y : AF Q} (h : ∀ j (hj : j < Q.m + 1), val j hj x = val j hj y) : x = y := by
  obtain ⟨P, rfl⟩ := exists_mk x
  obtain ⟨P', rfl⟩ := exists_mk y
  exact sound fun j hj => h j hj

/-- **`F(T) = 0`** -/
theorem F_T : Fev of Q.f 1 (Q.m + 1) (T : AF Q) = 0 := by
  refine eq_of_val fun j hj => ?_
  have e : (val j hj).comp of = Q.ι := RingHom.ext (val_of j hj)
  rw [Fev_map, map_zero, e, val_T]
  exact Q.hroot j hj

/-- `2` cancellable in `R[T]/F` when it is in `C` -/
theorem can2 (h2 : ∀ c : C, 2 * c = 0 → c = 0) (x : AF Q) (hx : 2 * x = 0) : x = 0 := by
  refine eq_of_val fun j hj => ?_
  have e := congrArg (val j hj) hx
  rw [map_mul, map_ofNat, map_zero] at e
  rw [h2 _ e, map_zero]

/-! ## 3. Coefficientwise membership in `πA` -/

theorem of_mul_mk (a : R) (P : List R) : (of a : AF Q) * mk P = mk (lsmul a P) :=
  sound fun j _ => by simp only [ev_lmul, ev_lsmul, ev_const]

theorem mk_eq_tl (P : List R) : (mk P : AF Q) = mk (tl (Q.rd P) (Q.m + 1)) :=
  sound fun j hj => by rw [ev_tl, Q.ev_eq_vev Q.ι (Q.ρ j) (Q.hroot j hj)]

/-- **`x ∈ πA` ⟺ all reduced coefficients lie in `πR`** -/
theorem mem_iff_coeff (π : R) (P : List R) :
    (∃ y : AF Q, mk P = of π * y) ↔ ∀ k, k < Q.m + 1 → ∃ s, Q.rd P k = π * s := by
  constructor
  · rintro ⟨y, hy⟩ k hk
    obtain ⟨P', rfl⟩ := exists_mk y
    rw [of_mul_mk, mk_eq_iff_red] at hy
    exact ⟨Q.rd P' k, by rw [hy k hk]; exact red_lsmul Q.f Q.m π P' k⟩
  · intro h
    obtain ⟨g, hg⟩ := fin_choice (Q.m + 1) h
    refine ⟨mk (tl g (Q.m + 1)), ?_⟩
    rw [mk_eq_tl P, of_mul_mk]
    refine sound fun j _ => ?_
    rw [ev_tl, ev_lsmul, ev_tl]
    unfold vev
    rw [← vsum_mul_left]
    exact vsum_congr _ fun k hk => by rw [hg k hk, map_mul]; ring

/-- membership in `πA` is decidable when membership in `πR` is -/
def decMem (π : R) (hd : ∀ r : R, Decidable (∃ s, r = π * s)) (x : AF Q) :
    Decidable (∃ y : AF Q, x = of π * y) := letI := Q.setoid
  Quotient.recOnSubsingleton (motive := fun x => Decidable (∃ y : AF Q, x = of π * y)) x fun P =>
    @decidable_of_iff _ _ (mem_iff_coeff π P).symm
      (decBall (fun k => ∃ s, Q.rd P k = π * s) (fun _ => hd _) (Q.m + 1))

theorem rd_one : Q.rd [1] 0 = 1 := by
  change e0 (1 ^ (0 + 1) * 1) 0 + mulXred Q.f 1 Q.m (red Q.f 1 Q.m []) 0 = 1
  simp only [e0, mulXred, shift, red, one_pow, one_mul, mul_one, zero_mul, sub_zero, add_zero]

/-- **nondegeneracy**: `1 ∉ πR` ⟹ `1 ∉ πA` -/
theorem nd (π : R) (hπ : ∀ r : R, π * r ≠ 1) (x : AF Q) : of π * x ≠ 1 := by
  intro h
  obtain ⟨s, hs⟩ := (mem_iff_coeff π [1]).1 ⟨x, h.symm⟩ 0 (Nat.succ_pos _)
  rw [rd_one] at hs
  exact hπ s hs.symm

/-- **the basis `1, T, …, T^m` is free**: equal coefficient vectors from equal elements -/
theorem tl_inj (v w : ℕ → R) (h : (mk (tl v (Q.m + 1)) : AF Q) = mk (tl w (Q.m + 1))) :
    ∀ k, k < Q.m + 1 → v k = w k := by
  have hv := exact h
  have hz : AllZ (tl (fun k => Q.ι (v k - w k)) (Q.m + 1)) := by
    refine lagrange Q.ρ (Q.m + 1) Q.hap _ (by rw [tl_length]) fun j hj => ?_
    rw [lev_tl]
    have e := hv j hj
    rw [ev_tl, ev_tl] at e
    unfold vev at e
    rw [vsum_congr (Q.m + 1) (h := fun k => Q.ι (v k) * Q.ρ j ^ k - Q.ι (w k) * Q.ρ j ^ k)
      (fun k _ => by rw [rh_sub]; ring), vsum_sub, e, sub_self]
  have h0 := allZ_tl _ _ hz
  intro k hk
  have := Q.hι _ (h0 k hk)
  linear_combination this

theorem mk_tl (v : ℕ → R) : (mk (tl v (Q.m + 1)) : AF Q) = vev of T v (Q.m + 1) := by
  rw [mk_eq_ev, ev_tl]

/-- **`π`-freeness of the basis** (the `hfree` input of `HeckeC3Frob.hsep_of_frob`) -/
theorem free_mem (π : R) (v : ℕ → R) (h : ∃ y : AF Q, vev of T v (Q.m + 1) = of π * y) :
    ∀ k, k < Q.m + 1 → ∃ y : AF Q, of (v k) = of π * y := by
  obtain ⟨y, hy⟩ := h
  obtain ⟨P, rfl⟩ := exists_mk y
  rw [← mk_tl, of_mul_mk, mk_eq_tl (lsmul π P)] at hy
  intro k hk
  refine ⟨of (Q.rd P k), ?_⟩
  rw [tl_inj v _ hy k hk, ← map_mul]
  exact congrArg of (red_lsmul Q.f Q.m π P k)

/-! ## 4. The `Pres` instance -/

/-- **`R[T]/F` as a presented algebra** (`HeckeC3Unram.Pres`): `i = of iR`, `Rc = of(R)`. -/
def pres (iR : R) (hiR : iR * iR = -1) (h2 : ∀ c : C, 2 * c = 0 → c = 0) :
    TDLean.Millennium.HeckeC3Unram.Pres (AF Q) where
  i := of iR
  hi := by rw [← map_mul, hiR, TDLean.Millennium.HeckeC3Unram.rh_neg, map_one]
  T := T
  Rc := fun a => ∃ r, a = of r
  gen := gen
  can2 := can2 h2

theorem pres_hnd (iR : R) (hiR : iR * iR = -1) (h2 : ∀ c : C, 2 * c = 0 → c = 0)
    (hnd : ∀ r : R, (1 + iR) * r ≠ 1) (x : AF Q) : (1 + (pres iR hiR h2 : TDLean.Millennium.HeckeC3Unram.Pres (AF Q)).i) * x ≠ 1 := by
  have e : (1 + (pres iR hiR h2 : TDLean.Millennium.HeckeC3Unram.Pres (AF Q)).i) = of (1 + iR) := by
    change 1 + of iR = of (1 + iR); rw [map_add, map_one]
  rw [e]; exact nd _ hnd x

end AF

end TDLean.Millennium.HeckeC3PolyQuot

/-! ## Axiom guards -/
open TDLean.Millennium.HeckeC3PolyQuot

/-- info: 'TDLean.Millennium.HeckeC3PolyQuot.red_univ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms red_univ

/-- info: 'TDLean.Millennium.HeckeC3PolyQuot.fin_choice' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms fin_choice

/-- info: 'TDLean.Millennium.HeckeC3PolyQuot.AF.instCommRing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AF.instCommRing

/-- info: 'TDLean.Millennium.HeckeC3PolyQuot.AF.mk_eq_iff_red' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AF.mk_eq_iff_red

/-- info: 'TDLean.Millennium.HeckeC3PolyQuot.AF.instDecEq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AF.instDecEq

/-- info: 'TDLean.Millennium.HeckeC3PolyQuot.AF.lift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AF.lift

/-- info: 'TDLean.Millennium.HeckeC3PolyQuot.AF.hom_ext' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AF.hom_ext

/-- info: 'TDLean.Millennium.HeckeC3PolyQuot.AF.eq_of_val' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AF.eq_of_val

/-- info: 'TDLean.Millennium.HeckeC3PolyQuot.AF.F_T' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AF.F_T

/-- info: 'TDLean.Millennium.HeckeC3PolyQuot.AF.mem_iff_coeff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AF.mem_iff_coeff

/-- info: 'TDLean.Millennium.HeckeC3PolyQuot.AF.decMem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AF.decMem

/-- info: 'TDLean.Millennium.HeckeC3PolyQuot.AF.nd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AF.nd

/-- info: 'TDLean.Millennium.HeckeC3PolyQuot.AF.free_mem' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AF.free_mem

/-- info: 'TDLean.Millennium.HeckeC3PolyQuot.AF.pres' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AF.pres

/-- info: 'TDLean.Millennium.HeckeC3PolyQuot.AF.pres_hnd' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms AF.pres_hnd

import TDLean.Millennium.HeckeC3PolyQuot
import TDLean.Millennium.HeckeC3OddLoc

set_option linter.style.longLine false
set_option linter.unusedSectionVars false

/-!
# PairCong consolidation L1.2: the Frobenius argument for `hsep`, `hdec`, reducedness, integrality

`docs/paircong_consolidation.md` §6 steps 1–6 and §3 (integrality lemma), stated abstractly: `A` a
commutative ring, `π ∈ A` (intended `1 + i`), `Cong π x y := x − y ∈ πA`.

* **`frob_of_sq`** (§6.2): over a presented algebra (`HeckeC3Unram.Pres`), if coefficients satisfy
  `r² ≡ r`, a ring endomorphism `σ` fixes coefficients mod `π` and `σT ≡ T²`, then `σz ≡ z²` for every
  `z` (here `π = 1 + i`, so `2 ∈ πA` automatically).
* **`pow_two_pow_cong`** (§6.3): `σ` also fixes `i` and `σ^f = id` ⟹ `z^{2^f} ≡ z` for every `z`.
* **`hsep_of_frob`** (§6.4): `F = Σ_{k≤m} f_k X^k + X^{m+1}` over a coefficient ring `R → A`; the product
  formula `F(X) = (X − T)·∏_g(X − s_g)` over the dual numbers `A[ε]`; `π`-freeness of the basis `T^k`;
  `T^{2^{e+1}} ≡ T`. Then `∏_g(T − s_g)` is a unit mod `π`. (Proof: reduce `X^N − X` mod `F`, its remainder
  is `≡ 0`; evaluate the remainder identity at `T + ε` and take the `ε`-part.)
* **`unit_iff_pow`, `hdec_of_frob`** (§6.5): `y` unit mod `π` ⟺ `y^{K+1} ≡ 1`, hence decidable.
* **`reduced_of_frob`** (§6.6): `z^k ∈ πA` ⟹ `z ∈ πA`.
* §6, the instance `A = R[T]/F` over `R = ℤ₍₂₎[i]` (`QD OL CxQ`): `presOL`, `hnd_OL`, `hRc_OL`,
  `hfree_OL`, `compat_conj`, `hdec_OL`, `hsep_OL` (the `TorAct` fields `hsep`, `hnd`, `hdec`, `c_R`
  in the exact shape `HeckeC3Unram.TorAct` asks for).
* **`integral_of_root`** (§3): `π` cancellable, `A/π` reduced, `c = π^e·u` (`u` a unit), and
  `Σ_{k≤m} f_k V^k c^{n−k} + V^n = 0` ⟹ `V ∈ cA`.
-/

namespace TDLean.Millennium.HeckeC3Frob

open TDLean.TorsorAlg (ev Fev vsum vsum_succ vsum_zero vsum_congr vsum_mul_left vev red)
open TDLean.Millennium.HeckeC3Unram (Pres pev pev_cons lprod lprod_cons lprod_nil rh_sub)
open TDLean.Millennium.HeckeC3PolyQuot (red_univ fin_choice Fev_map vsum_map)

variable {A : Type} [CommRing A]

/-! ## 0. Congruence modulo `πA` -/

/-- `x ≡ y (mod πA)` -/
def Cong (π x y : A) : Prop := ∃ s, x - y = π * s

theorem cong_refl (π x : A) : Cong π x x := ⟨0, by ring⟩

theorem cong_symm {π x y : A} (h : Cong π x y) : Cong π y x := by
  obtain ⟨s, hs⟩ := h; exact ⟨-s, by linear_combination -hs⟩

theorem cong_trans {π x y z : A} (h1 : Cong π x y) (h2 : Cong π y z) : Cong π x z := by
  obtain ⟨s, hs⟩ := h1; obtain ⟨t, ht⟩ := h2; exact ⟨s + t, by linear_combination hs + ht⟩

theorem cong_add {π x y x' y' : A} (h1 : Cong π x y) (h2 : Cong π x' y') : Cong π (x + x') (y + y') := by
  obtain ⟨s, hs⟩ := h1; obtain ⟨t, ht⟩ := h2; exact ⟨s + t, by linear_combination hs + ht⟩

theorem cong_mul {π x y x' y' : A} (h1 : Cong π x y) (h2 : Cong π x' y') : Cong π (x * x') (y * y') := by
  obtain ⟨s, hs⟩ := h1; obtain ⟨t, ht⟩ := h2
  exact ⟨s * x' + y * t, by linear_combination x' * hs + y * ht⟩

theorem cong_of_eq {π x y : A} (h : x = y) : Cong π x y := ⟨0, by rw [h]; ring⟩

/-- ring maps fixing `π` preserve congruences -/
theorem cong_map {π : A} (σ : A →+* A) (hσ : σ π = π) {x y : A} (h : Cong π x y) : Cong π (σ x) (σ y) := by
  obtain ⟨s, hs⟩ := h
  exact ⟨σ s, by rw [← rh_sub, hs, map_mul, hσ]⟩

/-! ## 1. `σ ≡ Frobenius` -/

/-- **`σT ≡ T²` ⟹ `σz ≡ z²` for every `z`** (`π = 1 + i`). -/
theorem frob_of_sq (D : Pres A) (hRc : ∀ r, D.Rc r → Cong (1 + D.i) (r * r) r) (σ : A →+* A)
    (hσR : ∀ r, D.Rc r → Cong (1 + D.i) (σ r) r) (hσT : Cong (1 + D.i) (σ D.T) (D.T * D.T)) (z : A) :
    Cong (1 + D.i) (σ z) (z * z) := by
  obtain ⟨P, hP, rfl⟩ := D.gen z
  induction P with
  | nil => exact cong_of_eq (by simp only [TDLean.Millennium.HeckeC3Unram.pev_nil, map_zero, mul_zero])
  | cons c P ih =>
    have ih' := ih fun c' hc' => hP c' (List.Mem.tail _ hc')
    have hc := hP c (List.Mem.head _)
    rw [pev_cons, map_add, map_mul]
    have h1 : Cong (1 + D.i) (σ c + σ D.T * σ (pev P D.T))
        (c + D.T * D.T * (pev P D.T * pev P D.T)) := cong_add (hσR c hc) (cong_mul hσT ih')
    refine cong_trans h1 ?_
    obtain ⟨s, hs⟩ := hRc c hc
    refine ⟨-s - (1 - D.i) * c * D.T * pev P D.T, ?_⟩
    linear_combination -hs - c * D.T * pev P D.T * D.hi

/-- iteration of an endomorphism -/
def itr (σ : A →+* A) : ℕ → A → A
  | 0, z => z
  | k + 1, z => σ (itr σ k z)

/-- **`σ^f = id` ⟹ `z^{2^f} ≡ z`** -/
theorem pow_two_pow_cong {π : A} (σ : A →+* A) (hfr : ∀ z, Cong π (σ z) (z * z))
    (f : ℕ) (hf : ∀ z, itr σ f z = z) (z : A) : Cong π (z ^ (2 ^ f)) z := by
  have key : ∀ k, Cong π (itr σ k z) (z ^ (2 ^ k)) := by
    intro k
    induction k with
    | zero => exact cong_of_eq (by rw [itr, pow_zero, pow_one])
    | succ k ih =>
      have h1 := hfr (itr σ k z)
      have h2 := cong_mul ih ih
      refine cong_trans h1 (cong_trans h2 (cong_of_eq ?_))
      rw [← pow_add, pow_succ, mul_two]
  have h := key f
  rw [hf z] at h
  exact cong_symm h

/-- `1 + i` is fixed by any ring map fixing `i` -/
theorem fix_one_add {i : A} (σ : A →+* A) (hσ : σ i = i) : σ (1 + i) = 1 + i := by
  rw [map_add, map_one, hσ]

/-! ## 2. Dual numbers `A[ε]` -/

/-- `a + bε`, `ε² = 0` -/
structure DN (A : Type) where
  a : A
  b : A

namespace DN

theorem ext' {x y : DN A} (h1 : x.a = y.a) (h2 : x.b = y.b) : x = y := by
  cases x; cases y; simp only at h1 h2; rw [h1, h2]

instance : Zero (DN A) := ⟨⟨0, 0⟩⟩
instance : One (DN A) := ⟨⟨1, 0⟩⟩
instance : Add (DN A) := ⟨fun x y => ⟨x.a + y.a, x.b + y.b⟩⟩
instance : Mul (DN A) := ⟨fun x y => ⟨x.a * y.a, x.a * y.b + x.b * y.a⟩⟩
instance : Neg (DN A) := ⟨fun x => ⟨-x.a, -x.b⟩⟩
instance : Sub (DN A) := ⟨fun x y => ⟨x.a - y.a, x.b - y.b⟩⟩

@[simp] theorem zero_a : (0 : DN A).a = 0 := rfl
@[simp] theorem zero_b : (0 : DN A).b = 0 := rfl
@[simp] theorem one_a : (1 : DN A).a = 1 := rfl
@[simp] theorem one_b : (1 : DN A).b = 0 := rfl
@[simp] theorem add_a (x y : DN A) : (x + y).a = x.a + y.a := rfl
@[simp] theorem add_b (x y : DN A) : (x + y).b = x.b + y.b := rfl
@[simp] theorem mul_a (x y : DN A) : (x * y).a = x.a * y.a := rfl
@[simp] theorem mul_b (x y : DN A) : (x * y).b = x.a * y.b + x.b * y.a := rfl
@[simp] theorem neg_a (x : DN A) : (-x).a = -x.a := rfl
@[simp] theorem neg_b (x : DN A) : (-x).b = -x.b := rfl
@[simp] theorem sub_a (x y : DN A) : (x - y).a = x.a - y.a := rfl
@[simp] theorem sub_b (x y : DN A) : (x - y).b = x.b - y.b := rfl

instance instCommRing : CommRing (DN A) where
  add_assoc x y z := ext' (by simp only [add_a]; ring) (by simp only [add_b]; ring)
  zero_add x := ext' (by simp only [add_a, zero_a]; ring) (by simp only [add_b, zero_b]; ring)
  add_zero x := ext' (by simp only [add_a, zero_a]; ring) (by simp only [add_b, zero_b]; ring)
  nsmul := nsmulRec
  add_comm x y := ext' (by simp only [add_a]; ring) (by simp only [add_b]; ring)
  left_distrib x y z := ext' (by simp only [add_a, mul_a]; ring) (by simp only [add_a, add_b, mul_b]; ring)
  right_distrib x y z := ext' (by simp only [add_a, mul_a]; ring) (by simp only [add_a, add_b, mul_b]; ring)
  zero_mul x := ext' (by simp only [mul_a, zero_a]; ring) (by simp only [mul_b, zero_a, zero_b]; ring)
  mul_zero x := ext' (by simp only [mul_a, zero_a]; ring) (by simp only [mul_b, zero_a, zero_b]; ring)
  mul_assoc x y z := ext' (by simp only [mul_a]; ring) (by simp only [mul_a, mul_b]; ring)
  one_mul x := ext' (by simp only [mul_a, one_a]; ring) (by simp only [mul_b, one_a, one_b]; ring)
  mul_one x := ext' (by simp only [mul_a, one_a]; ring) (by simp only [mul_b, one_a, one_b]; ring)
  zsmul := zsmulRec
  neg_add_cancel x := ext' (by simp only [add_a, neg_a, zero_a]; ring) (by simp only [add_b, neg_b, zero_b]; ring)
  sub_eq_add_neg x y := ext' (by simp only [sub_a, add_a, neg_a]; ring) (by simp only [sub_b, add_b, neg_b]; ring)
  mul_comm x y := ext' (by simp only [mul_a]; ring) (by simp only [mul_b]; ring)

/-- `A → A[ε]` -/
def inl : A →+* DN A where
  toFun r := ⟨r, 0⟩
  map_one' := rfl
  map_mul' x y := ext' rfl (by simp only [mul_b]; ring)
  map_zero' := rfl
  map_add' x y := ext' rfl (by simp only [add_b]; ring)

@[simp] theorem inl_a (r : A) : (inl r).a = r := rfl
@[simp] theorem inl_b (r : A) : (inl r).b = 0 := rfl

/-- `A[ε] → A`, `ε ↦ 0` -/
def fst : DN A →+* A where
  toFun x := x.a
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

theorem fst_apply (x : DN A) : fst x = x.a := rfl

theorem fst_inl : (fst : DN A →+* A).comp inl = RingHom.id A := RingHom.ext fun _ => rfl

/-- `(a + 2bε)^n` has even `ε`-part -/
theorem pow_even_b (x : A) (y : A) : ∀ n : ℕ, ∃ c, (⟨x, 2 * y⟩ : DN A) ^ n = ⟨x ^ n, 2 * c⟩
  | 0 => ⟨0, ext' (by rw [pow_zero, pow_zero]; rfl) (by rw [pow_zero, mul_zero]; rfl)⟩
  | n + 1 => by
    obtain ⟨c, hc⟩ := pow_even_b x y n
    refine ⟨x ^ n * y + c * x, ?_⟩
    rw [pow_succ, hc]
    exact ext' (by simp only [mul_a]; ring) (by simp only [mul_b]; ring)

end DN

open DN

theorem lprod_map {B : Type} [CommRing B] {G : Type} (φ : A →+* B) (X : A) (s : G → A) :
    ∀ L : List G, φ (lprod (fun g => X - s g) L) = lprod (fun g => φ X - φ (s g)) L
  | [] => by rw [lprod_nil, lprod_nil, map_one]
  | g :: L => by rw [lprod_cons, lprod_cons, map_mul, rh_sub, lprod_map φ X s L]

/-! ## 3. `hsep` -/

section hsep

variable {R : Type} [CommRing R]

/-- the list of `X^N` -/
def xpow : ℕ → List R
  | 0 => [1]
  | N + 1 => 0 :: xpow N

theorem ev_xpow {S : Type} [CommRing S] (κ : R →+* S) (t : S) : ∀ N, ev κ t (xpow N) = t ^ N
  | 0 => by rw [xpow, TDLean.TorsorAlg.ev_const, map_one, pow_zero]
  | N + 1 => by rw [xpow, TDLean.TorsorAlg.ev_cons, ev_xpow κ t N, map_zero, pow_succ]; ring

/-- the list of `X^N − X` -/
def xpowSub (N : ℕ) : List R := TDLean.TorsorAlg.ladd (xpow N) (TDLean.TorsorAlg.lneg [0, 1])

theorem ev_xpowSub {S : Type} [CommRing S] (κ : R →+* S) (t : S) (N : ℕ) :
    ev κ t (xpowSub N) = t ^ N - t := by
  rw [xpowSub, TDLean.TorsorAlg.ev_ladd, TDLean.TorsorAlg.ev_lneg, TDLean.TorsorAlg.ev_X, ev_xpow]; ring

/-- **`hsep` from Frobenius** (§6.4). -/
theorem hsep_of_frob (κ : R →+* A) (f : ℕ → R) (m : ℕ) {π τ : A} (h2 : (2 : A) = π * τ) (T : A)
    {G : Type} (s : G → A) (gl : List G)
    (hprod : ∀ X : DN A, Fev (inl.comp κ) f 1 (m + 1) X = (X - inl T) * lprod (fun g => X - inl (s g)) gl)
    (hfree : ∀ v : ℕ → R, (∃ y, vev κ T v (m + 1) = π * y) → ∀ k, k < m + 1 → ∃ y, κ (v k) = π * y)
    (e : ℕ) (hfrob : Cong π (T ^ (2 ^ (e + 1))) T) :
    ∃ v w, lprod (fun g => T - s g) gl * v = 1 + π * w := by
  -- `F(T) = 0`
  have hF : Fev κ f 1 (m + 1) T = 0 := by
    have h := congrArg fst (hprod (inl T))
    rw [Fev_map, map_mul, rh_sub, sub_self, zero_mul] at h
    have e1 : (fst : DN A →+* A).comp (inl.comp κ) = κ := RingHom.ext fun _ => rfl
    rw [e1] at h
    exact h
  -- the remainder of `X^N − X`
  obtain ⟨H, hH⟩ := red_univ f 1 m (xpowSub (2 ^ (e + 1)) : List R)
  have hA := hH A κ T
  rw [hF, zero_mul, sub_zero, map_one, one_pow, one_mul, ev_xpowSub] at hA
  obtain ⟨y0, hy0⟩ := hfrob
  have hc := hfree (red f 1 m (xpowSub (2 ^ (e + 1)))) ⟨y0, by rw [hA, hy0]⟩
  obtain ⟨g, hg⟩ := fin_choice (m + 1) hc
  -- evaluate at `T + ε`
  have hD := hH (DN A) (inl.comp κ) ⟨T, 1⟩
  rw [map_one, one_pow, one_mul, ev_xpowSub, hprod] at hD
  have hV : vev (inl.comp κ) (⟨T, 1⟩ : DN A) (red f 1 m (xpowSub (2 ^ (e + 1)))) (m + 1)
      = inl π * vsum (fun k => inl (g k) * (⟨T, 1⟩ : DN A) ^ k) (m + 1) := by
    unfold vev
    rw [← vsum_mul_left]
    exact vsum_congr _ fun k hk => by
      change inl (κ _) * _ = _
      rw [hg k hk, map_mul]; ring
  rw [hV] at hD
  have hb := congrArg DN.b hD
  -- `ε`-parts
  have hX : (⟨T, 1⟩ : DN A) - inl T = ⟨0, 1⟩ := ext' (by simp only [sub_a, inl_a]; ring)
    (by simp only [sub_b, inl_b]; ring)
  rw [hX] at hb
  obtain ⟨c, hcN⟩ : ∃ c, (⟨T, 1⟩ : DN A) ^ (2 ^ (e + 1)) = ⟨T ^ (2 ^ (e + 1)), 2 * c⟩ := by
    have hsq : (⟨T, 1⟩ : DN A) ^ 2 = ⟨T * T, 2 * T⟩ :=
      ext' (by rw [pow_two]; simp only [mul_a]) (by rw [pow_two]; simp only [mul_b]; ring)
    obtain ⟨c, hc⟩ := pow_even_b (T * T) T (2 ^ e)
    refine ⟨c, ?_⟩
    rw [pow_succ', pow_mul, hsq, hc, pow_mul, pow_two]
  rw [sub_b, sub_b, hcN] at hb
  simp only [mul_b, mul_a, inl_a, inl_b, zero_mul, add_zero, one_mul] at hb
  have hP : (lprod (fun g => (⟨T, 1⟩ : DN A) - inl (s g)) gl).a = lprod (fun g => T - s g) gl := by
    have h := lprod_map (fst : DN A →+* A) (⟨T, 1⟩ : DN A) (fun g => inl (s g)) gl
    exact h
  have hHa : (ev (inl.comp κ) (⟨T, 1⟩ : DN A) H).a = ev κ T H := by
    have h := TDLean.Millennium.HeckeC3PolyQuot.ev_map (inl.comp κ) (fst : DN A →+* A) ⟨T, 1⟩ H
    have e1 : (fst : DN A →+* A).comp (inl.comp κ) = κ := RingHom.ext fun _ => rfl
    rw [e1] at h
    exact h
  rw [hP, hHa] at hb
  refine ⟨-ev κ T H, (vsum (fun k => inl (g k) * (⟨T, 1⟩ : DN A) ^ k) (m + 1)).b - τ * c, ?_⟩
  linear_combination -hb - c * h2

end hsep

/-! ## 4. `hdec`, reducedness -/

/-- **unit mod `π` ⟺ `y^{K+1} ≡ 1`**, given `z^{K+2} ≡ z` for all `z` -/
theorem unit_iff_pow {π : A} (K : ℕ) (hfr : ∀ z, Cong π (z ^ (K + 2)) z) (y : A) :
    (∃ a b, π * a + y * b = 1) ↔ Cong π (y ^ (K + 1)) 1 := by
  constructor
  · rintro ⟨a, b, hab⟩
    obtain ⟨w, hw⟩ := hfr y
    exact ⟨y ^ (K + 1) * a + b * w - a, by
      rw [pow_succ y (K + 1)] at hw
      linear_combination (-(y ^ (K + 1))) * hab + b * hw + hab⟩
  · rintro ⟨w, hw⟩
    exact ⟨-w, y ^ K, by rw [pow_succ] at hw; linear_combination hw⟩

/-- **`hdec`**: "unit mod `π`" is decidable when membership in `πA` is -/
def hdec_of_frob {π : A} (K : ℕ) (hfr : ∀ z, Cong π (z ^ (K + 2)) z)
    (hdm : ∀ x : A, Decidable (∃ s, x = π * s)) (y : A) : Decidable (∃ a b, π * a + y * b = 1) :=
  match hdm (y ^ (K + 1) - 1) with
  | isTrue h => isTrue ((unit_iff_pow K hfr y).2 h)
  | isFalse h => isFalse fun h' => h ((unit_iff_pow K hfr y).1 h')

/-- the exponent shape `2^{e+1} = (2^{e+1} − 2) + 2` -/
theorem frob_shift {π : A} (e : ℕ) (hfr : ∀ z, Cong π (z ^ (2 ^ (e + 1))) z) :
    ∀ z, Cong π (z ^ ((2 ^ (e + 1) - 2) + 2)) z := by
  have h1 : 1 ≤ 2 ^ e := Nat.one_le_two_pow
  have h : 2 ^ (e + 1) - 2 + 2 = 2 ^ (e + 1) := by
    rw [pow_succ]; generalize 2 ^ e = q at h1 ⊢; omega
  intro z; rw [h]; exact hfr z

/-- **reducedness of `A/π`** -/
theorem reduced_of_frob {π : A} (K : ℕ) (hfr : ∀ z, Cong π (z ^ (K + 2)) z) (z : A) (k : ℕ)
    (hk : ∃ w, z ^ k = π * w) : ∃ w, z = π * w := by
  have key : ∀ j, Cong π z (z ^ (j * (K + 1) + 1)) := by
    intro j
    induction j with
    | zero => exact cong_of_eq (by rw [zero_mul, zero_add, pow_one])
    | succ j ih =>
      refine cong_trans ih ?_
      have h := cong_mul (cong_refl π (z ^ (j * (K + 1)))) (cong_symm (hfr z))
      refine cong_trans (cong_of_eq ?_) (cong_trans h (cong_of_eq ?_))
      · rw [pow_succ]
      · rw [← pow_add]; congr 1; ring
  obtain ⟨s, hs⟩ := key k
  obtain ⟨w, hw⟩ := hk
  refine ⟨s + w * z ^ (k * K + 1), ?_⟩
  have e : z ^ (k * (K + 1) + 1) = z ^ k * z ^ (k * K + 1) := by rw [← pow_add]; congr 1; ring
  rw [e, hw] at hs
  linear_combination hs

/-! ## 5. The integrality lemma (§3) -/

section integral

variable {R : Type} [CommRing R] (κ : R →+* A) (f : ℕ → R) (n : ℕ)

/-- the homogenised `F(V/c)·c^n = Σ_{k<n} f_k V^k c^{n−k} + V^n` -/
def hom (V c : A) : A := vsum (fun k => κ (f k) * V ^ k * c ^ (n - k)) n + V ^ n

theorem hom_scale (π V c : A) : hom κ f n (π * V) (π * c) = π ^ n * hom κ f n V c := by
  unfold hom
  rw [mul_add, ← vsum_mul_left, mul_pow]
  congr 1
  refine vsum_congr n fun k hk => ?_
  have hk' : k + (n - k) = n := by omega
  calc κ (f k) * (π * V) ^ k * (π * c) ^ (n - k)
      = κ (f k) * V ^ k * c ^ (n - k) * (π ^ k * π ^ (n - k)) := by rw [mul_pow, mul_pow]; ring
    _ = π ^ n * (κ (f k) * V ^ k * c ^ (n - k)) := by rw [← pow_add, hk']; ring

theorem pow_cancel {π : A} (hcan : ∀ x, π * x = 0 → x = 0) : ∀ (k : ℕ) (x : A), π ^ k * x = 0 → x = 0
  | 0, x, h => by rwa [pow_zero, one_mul] at h
  | k + 1, x, h => pow_cancel hcan k x (hcan _ (by rw [pow_succ] at h; linear_combination h))

/-- **integrality**: `π` cancellable, `A/π` reduced, `c = π^e·u` with `u` a unit, `F(V/c)·c^n = 0`
(`n ≥ 1`) ⟹ `V ∈ cA`. -/
theorem integral_of_root {π : A} (hcan : ∀ x, π * x = 0 → x = 0)
    (hred : ∀ (z : A) (k : ℕ), (∃ w, z ^ k = π * w) → ∃ w, z = π * w) (hn : 1 ≤ n)
    {u u' : A} (hu : u * u' = 1) :
    ∀ (e : ℕ) (V : A), hom κ f n V (π ^ e * u) = 0 → ∃ W, V = π ^ e * u * W
  | 0, V, _ => ⟨V * u', by rw [pow_zero, one_mul]; linear_combination (-V) * hu⟩
  | e + 1, V, h => by
    -- `V^n ∈ πA`
    have hVn : ∃ w, V ^ n = π * w := by
      refine ⟨-vsum (fun k => κ (f k) * V ^ k * (π ^ (e + 1) * u) ^ (n - k - 1) * (π ^ e * u)) n, ?_⟩
      have hs : vsum (fun k => κ (f k) * V ^ k * (π ^ (e + 1) * u) ^ (n - k)) n
          = π * vsum (fun k => κ (f k) * V ^ k * (π ^ (e + 1) * u) ^ (n - k - 1) * (π ^ e * u)) n := by
        rw [← vsum_mul_left]
        refine vsum_congr n fun k hk => ?_
        have hk' : n - k = (n - k - 1) + 1 := by omega
        rw [hk', pow_succ, Nat.add_sub_cancel, pow_succ]; ring
      unfold hom at h
      rw [hs] at h
      linear_combination h
    obtain ⟨V', hV'⟩ := hred V n hVn
    have hc : π ^ (e + 1) * u = π * (π ^ e * u) := by rw [pow_succ]; ring
    rw [hc, hV', hom_scale] at h
    obtain ⟨W, hW⟩ := integral_of_root hcan hred hn hu e V' (pow_cancel hcan n _ h)
    exact ⟨W, by rw [hV', hW, pow_succ]; ring⟩

end integral

/-! ## 6. The instance over `R = ℤ₍₂₎[i]` -/

section OLinst

open TDLean.Constructive (CxQ)
open TDLean.Millennium.HeckeC3OddLoc (OL)
open TDLean.Millennium.HeckeC3PolyQuot (QD AF)

/-- `2` is cancellable in `CxQ` -/
theorem cxq_can2 (c : CxQ) (h : 2 * c = 0) : c = 0 := by
  have hi := CxQ.intCast_mul_invInt (d := 2) (by decide)
  rw [Int.cast_ofNat] at hi
  linear_combination (CxQ.invInt 2) * h - c * hi

variable (Q : QD OL CxQ)

/-- **`R[T]/F` over `ℤ₍₂₎[i]` as a presented algebra** -/
def presOL : Pres (AF Q) := AF.pres OL.iR OL.iR_sq cxq_can2

theorem presOL_T : (presOL Q).T = AF.T := rfl

theorem one_add_i : 1 + (presOL Q).i = AF.of (1 + OL.iR) := by
  change 1 + AF.of OL.iR = _; rw [map_add, map_one]

theorem two_eq_OL : (2 : AF Q) = (1 + (presOL Q).i) * (1 - (presOL Q).i) := by
  linear_combination (presOL Q).hi

/-- **`hnd`** -/
theorem hnd_OL (x : AF Q) : (1 + (presOL Q).i) * x ≠ 1 := AF.pres_hnd _ _ _ OL.nondeg x

/-- membership in `(1+i)A` is decidable -/
def decMem_OL (x : AF Q) : Decidable (∃ s, x = (1 + (presOL Q).i) * s) := by
  rw [one_add_i]; exact AF.decMem _ (fun r => OL.instDecMem1i r) x

/-- coefficients satisfy `r² ≡ r (mod 1+i)` -/
theorem hRc_OL (r : AF Q) (hr : (presOL Q).Rc r) : Cong (1 + (presOL Q).i) (r * r) r := by
  obtain ⟨r0, rfl⟩ := hr
  obtain ⟨y, hy⟩ := OL.sq_sub_mem r0
  exact ⟨AF.of y, by rw [one_add_i, ← map_mul, ← map_mul, ← rh_sub, hy]⟩

/-- `(1+i)`-freeness of the basis -/
theorem hfree_OL (v : ℕ → OL) (h : ∃ y, vev AF.of (AF.T : AF Q) v (Q.m + 1) = (1 + (presOL Q).i) * y) :
    ∀ k, k < Q.m + 1 → ∃ y, (AF.of (v k) : AF Q) = (1 + (presOL Q).i) * y := by
  rw [one_add_i] at h ⊢; exact AF.free_mem _ v h

/-- **`c_R`**: a ring map conjugating coefficients is compatible -/
theorem compat_conj (c : AF Q →+* AF Q) (hc : ∀ r, c (AF.of r) = AF.of (OL.cR r)) :
    TDLean.Millennium.HeckeC3Unram.Compat (presOL Q) c := by
  rintro r ⟨r0, rfl⟩
  obtain ⟨y, hy⟩ := OL.conj_sub_two r0
  exact ⟨AF.of y, by rw [hc, hy, map_add, map_mul, map_ofNat]⟩

/-- **`hdec`** from Frobenius -/
def hdec_OL (K : ℕ) (hfr : ∀ z, Cong (1 + (presOL Q).i) (z ^ (K + 2)) z) (y : AF Q) :
    Decidable (∃ a b, (1 + (presOL Q).i) * a + y * b = 1) :=
  hdec_of_frob K hfr (decMem_OL Q) y

/-- **`hsep`** from Frobenius, in the shape of `TorAct.hsep` -/
theorem hsep_OL {G : Type} (s : G → AF Q) (gl : List G)
    (hprod : ∀ X : DN (AF Q), Fev (inl.comp AF.of) Q.f 1 (Q.m + 1) X
      = (X - inl AF.T) * lprod (fun g => X - inl (s g)) gl)
    (e : ℕ) (hfrob : Cong (1 + (presOL Q).i) ((presOL Q).T ^ (2 ^ (e + 1))) (presOL Q).T) :
    ∃ v w, lprod (fun g => (presOL Q).T - s g) gl * v = 1 + (1 + (presOL Q).i) * w :=
  hsep_of_frob AF.of Q.f Q.m (two_eq_OL Q) AF.T s gl hprod (hfree_OL Q) e hfrob

end OLinst

end TDLean.Millennium.HeckeC3Frob

/-! ## Axiom guards -/
open TDLean.Millennium.HeckeC3Frob

/-- info: 'TDLean.Millennium.HeckeC3Frob.frob_of_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms frob_of_sq

/-- info: 'TDLean.Millennium.HeckeC3Frob.pow_two_pow_cong' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms pow_two_pow_cong

/-- info: 'TDLean.Millennium.HeckeC3Frob.DN.instCommRing' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms DN.instCommRing

/-- info: 'TDLean.Millennium.HeckeC3Frob.hsep_of_frob' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hsep_of_frob

/-- info: 'TDLean.Millennium.HeckeC3Frob.unit_iff_pow' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unit_iff_pow

/-- info: 'TDLean.Millennium.HeckeC3Frob.hdec_of_frob' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hdec_of_frob

/-- info: 'TDLean.Millennium.HeckeC3Frob.frob_shift' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms frob_shift

/-- info: 'TDLean.Millennium.HeckeC3Frob.reduced_of_frob' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms reduced_of_frob

/-- info: 'TDLean.Millennium.HeckeC3Frob.integral_of_root' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms integral_of_root

/-- info: 'TDLean.Millennium.HeckeC3Frob.hnd_OL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hnd_OL

/-- info: 'TDLean.Millennium.HeckeC3Frob.hRc_OL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hRc_OL

/-- info: 'TDLean.Millennium.HeckeC3Frob.compat_conj' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms compat_conj

/-- info: 'TDLean.Millennium.HeckeC3Frob.hdec_OL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hdec_OL

/-- info: 'TDLean.Millennium.HeckeC3Frob.hsep_OL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hsep_OL

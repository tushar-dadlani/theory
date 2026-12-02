/-
  TDLean.Millennium.BSDFricke3 -- **Birch's sum vanishes for every odd `n ≡ 5, 7 (mod 8)`**: the finite form
  of the root number `−1`. Choice-free.

  From the Fricke symmetry `κ(4a/n) = κ(4a*/n)`, `32 a a* ≡ −1 (mod n)` (`BSDFricke2.kappa_fricke`), the
  reindexing `a ↦ a*` (an involution of the units mod `n`) and `(a*/n) = (−2/n)(a/n)` give
  `S_n = (−2/n) S_n`, so `S_n = 0` when `(−2/n) = −1`, i.e. `n ≡ 5, 7 (mod 8)`.

  * **`wsum_fricke_zero`** (generic): for any weight `χ` with `χ(0) = 0`, `χ(a*) = −χ(a)` whenever
    `32aa* ≡ −1 (mod n)`, and `χ(a) ≠ 0 ⇒ a` invertible mod `n`: `Σ_{a=1}^{n−1} χ(a) κ(4a/n) = 0`;
  * `jacK_fricke`: the Jacobi symbol `(·/n)` (`MCx.jacK`, `n = ∏ ps` odd primes, **not** necessarily distinct)
    has that property when `n ≡ 5, 7 (mod 8)` (`legK_neg_two`: `(−2/n) = 1` iff `n ≡ 1, 3 (mod 8)`, from
    the supplementary laws `MCx.leg_two_mod8`, `MCx.chiP_neg_one`);
  * **`SK_fricke_zero`**: `MCx.SK ps = 0` for every list of odd primes with `∏ ps ≡ 5, 7 (mod 8)`;
  * **`SN_fricke_zero`**: `KN.SN p q = 0` for odd primes `p, q` with `pq ≡ 5, 7 (mod 8)`;
  * **`S_fricke_zero`**: `K41.S p = 0` for every prime `p ≡ 5, 7 (mod 8)` (the arithmetic counterpart of the
    analytic `MCx.LamP_one_zero_odd`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDFricke2
import TDLean.Millennium.BSDkBirch
import TDLean.Millennium.BSDpRoot
import TDLean.Millennium.BSDnBirchSum

namespace TDLean.Millennium.BSD.Fricke

open TDLean.Millennium.BSD.K41 (GI ipow gmul rnd kapO)
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false
set_option linter.style.multiGoal false
set_option linter.style.show false

/-! ## 1. Integer sums and involutions -/

/-- `Σ_{a<N} f a`. -/
def isum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | m + 1 => isum f m + f m

theorem isum_congr {f g : Nat → Int} : ∀ N, (∀ a, a < N → f a = g a) → isum f N = isum g N
  | 0, _ => rfl
  | N + 1, h => by
    show isum f N + f N = isum g N + g N
    rw [isum_congr N (fun a ha => h a (by omega)), h N (by omega)]

theorem isum_add (f g : Nat → Int) : ∀ N, isum (fun a => f a + g a) N = isum f N + isum g N
  | 0 => rfl
  | N + 1 => by
    show isum _ N + (f N + g N) = (isum f N + f N) + (isum g N + g N)
    rw [isum_add f g N]; ring

theorem isum_neg (f : Nat → Int) : ∀ N, isum (fun a => -f a) N = -isum f N
  | 0 => rfl
  | N + 1 => by
    show isum _ N + -f N = -(isum f N + f N)
    rw [isum_neg f N]; ring

theorem isum_zero (f : Nat → Int) : ∀ N, (∀ a, a < N → f a = 0) → isum f N = 0
  | 0, _ => rfl
  | N + 1, h => by
    show isum f N + f N = 0
    rw [isum_zero f N (fun a ha => h a (by omega)), h N (by omega)]; rfl

theorem isum_delta (g : Nat → Int) (t : Nat) : ∀ N, t < N → isum (fun a => if a = t then g a else 0) N = g t
  | 0, h => absurd h (Nat.not_lt_zero _)
  | N + 1, h => by
    show isum _ N + (if N = t then g N else 0) = g t
    by_cases hN : N = t
    · subst hN
      rw [if_pos rfl, isum_zero _ N (fun a ha => if_neg (by omega)), Int.zero_add]
    · rw [if_neg hN, isum_delta g t N (by omega), Int.add_zero]

theorem isum_swap (F : Nat → Nat → Int) (M : Nat) : ∀ N,
    isum (fun a => isum (fun t => F a t) M) N = isum (fun t => isum (fun a => F a t) N) M
  | 0 => (isum_zero _ M (fun _ _ => rfl)).symm
  | N + 1 => by
    show isum _ N + isum (fun t => F N t) M = isum (fun t => isum (fun a => F a t) N + F N t) M
    rw [isum_add, isum_swap F M N]

/-- **Reindexing by an involution** of `[0, N)`. -/
theorem isum_invol (g : Nat → Int) (σ : Nat → Nat) (N : Nat) (hσ : ∀ a, a < N → σ a < N)
    (hσσ : ∀ a, a < N → σ (σ a) = a) : isum (fun a => g (σ a)) N = isum g N := by
  have h1 : isum (fun a => g (σ a)) N = isum (fun a => isum (fun t => if t = σ a then g t else 0) N) N :=
    isum_congr N (fun a ha => (isum_delta g (σ a) N (hσ a ha)).symm)
  rw [h1, isum_swap]
  apply isum_congr
  intro t ht
  rw [isum_congr N (g := fun a => if a = σ t then g t else 0) (fun a ha => ?_)]
  · exact isum_delta (fun _ => g t) (σ t) N (hσ t ht)
  · by_cases h : t = σ a
    · have e : a = σ t := by rw [h, hσσ a ha]
      show (if t = σ a then g t else 0) = (if a = σ t then g t else 0)
      rw [if_pos h, if_pos e]
    · have e : ¬ a = σ t := fun e => h (by rw [e, hσσ t ht])
      show (if t = σ a then g t else 0) = (if a = σ t then g t else 0)
      rw [if_neg h, if_neg e]

/-- An antisymmetric function under an involution sums to `0`. -/
theorem isum_anti (f : Nat → Int) (σ : Nat → Nat) (N : Nat) (hσ : ∀ a, a < N → σ a < N)
    (hσσ : ∀ a, a < N → σ (σ a) = a) (hanti : ∀ a, a < N → f (σ a) = -f a) : isum f N = 0 := by
  have h := isum_invol f σ N hσ hσσ
  rw [isum_congr N hanti, isum_neg] at h
  omega

/-! ## 2. The involution `a ↦ a*` -/

/-- `32 a b ≡ −1 (mod n)`. -/
def inv32 (n a b : Nat) : Prop := (32 * a * b + 1) % n = 0

instance (n a b : Nat) : Decidable (inv32 n a b) := inferInstanceAs (Decidable (_ = _))

theorem inv32_symm {n a b : Nat} (h : inv32 n a b) : inv32 n b a := by
  unfold inv32 at h ⊢; rw [show 32 * b * a = 32 * a * b by ring]; exact h

theorem inv32_dvd {n a b : Nat} (h : inv32 n a b) : (n : Int) ∣ 32 * (a : Int) * b + 1 := by
  have := Nat.dvd_of_mod_eq_zero h
  have e := Int.ofNat_dvd.2 this
  push_cast at e; exact e

/-- The inverse is unique below `n`. -/
theorem inv32_unique {n a c b : Nat} (ha : a < n) (hc : c < n) (h1 : inv32 n a b) (h2 : inv32 n c b) : a = c := by
  obtain ⟨u, hu⟩ := inv32_dvd h1
  obtain ⟨v, hv⟩ := inv32_dvd h2
  have e : (c : Int) - a = n * (u * c - v * a) := by linear_combination (c : Int) * hu - (a : Int) * hv
  generalize u * c - v * a = w at e
  rcases Int.lt_trichotomy w 0 with hw | hw | hw
  · have : (n : Int) * w ≤ (n : Int) * (-1) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  · subst hw; rw [Int.mul_zero] at e; omega
  · have : (n : Int) * 1 ≤ (n : Int) * w := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega

/-- The first `b < m` with `32ab ≡ −1 (mod n)`. -/
def findInv (n a : Nat) : Nat → Option Nat
  | 0 => none
  | m + 1 => match findInv n a m with
    | some b => some b
    | none => if inv32 n a m then some m else none

theorem findInv_spec (n a : Nat) : ∀ m b, findInv n a m = some b → b < m ∧ inv32 n a b
  | 0, _, h => by simp only [findInv, reduceCtorEq] at h
  | m + 1, b, h => by
    simp only [findInv] at h
    cases hf : findInv n a m with
    | some b' =>
      rw [hf] at h
      simp only [Option.some.injEq] at h
      subst h
      have := findInv_spec n a m b' hf
      exact ⟨by omega, this.2⟩
    | none =>
      rw [hf] at h
      by_cases hi : inv32 n a m
      · rw [if_pos hi] at h
        simp only [Option.some.injEq] at h
        subst h; exact ⟨by omega, hi⟩
      · rw [if_neg hi] at h; exact absurd h (by simp only [reduceCtorEq, not_false_eq_true])

theorem findInv_some (n a : Nat) : ∀ m b, b < m → inv32 n a b → (findInv n a m).isSome = true
  | 0, _, h, _ => absurd h (Nat.not_lt_zero _)
  | m + 1, b, hb, hi => by
    simp only [findInv]
    cases hf : findInv n a m with
    | some b' => rfl
    | none =>
      by_cases hbm : b < m
      · have := findInv_some n a m b hbm hi
        rw [hf] at this; exact absurd this (by decide)
      · have e : b = m := by omega
        subst e
        rw [if_pos hi]; rfl

/-- `a* mod n` (or `a` itself when `a` is not invertible). -/
def sig (n a : Nat) : Nat := (findInv n a n).getD a

theorem sig_lt (n a : Nat) (ha : a < n) : sig n a < n := by
  unfold sig
  cases hf : findInv n a n with
  | none => exact ha
  | some b => exact (findInv_spec n a n b hf).1

theorem sig_sig (n a : Nat) (ha : a < n) : sig n (sig n a) = a := by
  unfold sig
  cases hf : findInv n a n with
  | none => simp only [Option.getD_none, hf]
  | some b =>
    simp only [Option.getD_some]
    have hb := findInv_spec n a n b hf
    have hs := findInv_some n b n a ha (inv32_symm hb.2)
    cases hg : findInv n b n with
    | none => rw [hg] at hs; exact absurd hs (by decide)
    | some c =>
      simp only [Option.getD_some]
      have hc := findInv_spec n b n c hg
      exact (inv32_unique ha hc.1 hb.2 (inv32_symm hc.2)).symm

/-! ## 3. The generic vanishing -/

/-- **Generic**: `Σ_{a<n} χ(a) k(a) = 0` for `k` Fricke-invariant and `χ` Fricke-antisymmetric. -/
theorem isum_fricke (n : Nat) (χ k : Nat → Int) (hk : ∀ a b, inv32 n a b → k a = k b)
    (h1 : ∀ a b, inv32 n a b → χ b = -χ a) (h2 : ∀ a, a < n → χ a ≠ 0 → ∃ b, b < n ∧ inv32 n a b) :
    isum (fun a => χ a * k a) n = 0 := by
  refine isum_anti _ (sig n) n (sig_lt n) (sig_sig n) fun a ha => ?_
  show χ (sig n a) * k (sig n a) = -(χ a * k a)
  unfold sig
  cases hf : findInv n a n with
  | some b =>
    have hb := (findInv_spec n a n b hf).2
    simp only [Option.getD_some]
    rw [h1 a b hb, ← hk a b hb]; ring
  | none =>
    simp only [Option.getD_none]
    by_cases hχ : χ a = 0
    · rw [hχ, Int.zero_mul, Int.neg_zero]
    · exfalso
      have hs : ∀ b, b < n → inv32 n a b → False := fun b hb hi => by
        have := findInv_some n a n b hb hi
        rw [hf] at this; exact absurd this (by decide)
      have := h2 a ha hχ
      obtain ⟨b, hb, hi⟩ := this
      exact hs b hb hi

/-- Weighted Birch sums `Σ_{a=1}^{m} χ(a) κ(4a/n)` (the recursion of `K41.Ssum`, `KN.SNsum`, `MCx.SKsum`). -/
def wsum (χ : Nat → Int) (n : Nat) : Nat → GI
  | 0 => (0, 0)
  | m + 1 => let s := wsum χ n m; let c := K41.kappa (m + 1) n; let j := χ (m + 1)
    (s.1 + j * c.1, s.2 + j * c.2)

theorem wsum_congr {χ χ' : Nat → Int} (n : Nat) (h : ∀ a, χ a = χ' a) : ∀ m, wsum χ n m = wsum χ' n m
  | 0 => rfl
  | m + 1 => by
    show (let s := wsum χ n m; let c := K41.kappa (m + 1) n; let j := χ (m + 1)
      (s.1 + j * c.1, s.2 + j * c.2)) = (let s := wsum χ' n m; let c := K41.kappa (m + 1) n; let j := χ' (m + 1)
      (s.1 + j * c.1, s.2 + j * c.2))
    rw [wsum_congr n h m, h (m + 1)]

theorem wsum_isum (χ : Nat → Int) (n : Nat) : ∀ m, wsum χ n m =
    (isum (fun a => χ (a + 1) * (K41.kappa (a + 1) n).1) m, isum (fun a => χ (a + 1) * (K41.kappa (a + 1) n).2) m)
  | 0 => rfl
  | m + 1 => by
    show (let s := wsum χ n m; let c := K41.kappa (m + 1) n; let j := χ (m + 1)
      (s.1 + j * c.1, s.2 + j * c.2)) = _
    rw [wsum_isum χ n m]; rfl

theorem isum_succL (f : Nat → Int) : ∀ N, isum f (N + 1) = f 0 + isum (fun a => f (a + 1)) N
  | 0 => by show (0 : Int) + f 0 = f 0 + 0; ring
  | N + 1 => by
    show isum f (N + 1) + f (N + 1) = f 0 + (isum (fun a => f (a + 1)) N + f (N + 1))
    rw [isum_succL f N]; ring

/-- **The vanishing of a Birch sum from the Fricke symmetry** (generic weight). -/
theorem wsum_fricke_zero (n : Nat) (hn : 0 < n) (χ : Nat → Int) (h0 : χ 0 = 0)
    (h1 : ∀ a b, inv32 n a b → χ b = -χ a) (h2 : ∀ a, a < n → χ a ≠ 0 → ∃ b, b < n ∧ inv32 n a b) :
    wsum χ n (n - 1) = (0, 0) := by
  have z0 := isum_fricke n χ (fun a => (K41.kappa a n).1) (fun a b h => by
    show (K41.kappa a n).1 = (K41.kappa b n).1; rw [kappa_fricke n a b hn h]) h1 h2
  have z1 := isum_fricke n χ (fun a => (K41.kappa a n).2) (fun a b h => by
    show (K41.kappa a n).2 = (K41.kappa b n).2; rw [kappa_fricke n a b hn h]) h1 h2
  obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
  rw [isum_succL, h0, Int.zero_mul, Int.zero_add] at z0 z1
  rw [show N + 1 - 1 = N by omega, wsum_isum]
  rw [z0, z1]

/-! ## 4. The Jacobi symbol is Fricke-antisymmetric for `n ≡ 5, 7 (mod 8)` -/

open TDLean.Constructive.Cx (legK chiK OddPrimes)

/-- `(−2/m) = 1` iff `m ≡ 1, 3 (mod 8)` (as a function of `m mod 8`). -/
def e8r (r : Nat) : Int := if r = 1 ∨ r = 3 then 1 else -1

/-- `(−2/m)` for odd `m`. -/
def e8 (m : Nat) : Int := e8r (m % 8)

theorem e8r_mul : ∀ r, r < 8 → ∀ s, s < 8 → r % 2 = 1 → s % 2 = 1 → e8r (r * s % 8) = e8r r * e8r s := by
  decide

theorem e8_mul (m n : Nat) (hm : m % 2 = 1) (hn : n % 2 = 1) : e8 (m * n) = e8 m * e8 n := by
  unfold e8
  rw [Nat.mul_mod]
  exact e8r_mul _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide)) (by omega) (by omega)

theorem prod_odd : ∀ {ps : List Nat}, OddPrimes ps → ps.prod % 2 = 1
  | [], _ => rfl
  | p :: ps, h => by
    rw [List.prod_cons, Nat.mul_mod, CF.prime_odd (h p List.mem_cons_self).1 (h p List.mem_cons_self).2,
      prod_odd (fun x hx => h x (List.mem_cons_of_mem _ hx))]

/-- `(−1/p) = s(p)`, Legendre form. -/
theorem leg_neg_one_sgn {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) :
    CF.leg p (-1) = TDLean.Constructive.Cx.sgnP p := by
  rw [← MCx.chiP_neg_one hp h3]
  have e := CF.leg_chiP hp h3 (p - 1)
  rw [Nat.mod_eq_of_lt (show p - 1 < p by omega)] at e
  rw [← e]
  exact CF.leg_congr p ⟨-1, by push_cast [show 1 ≤ p by omega]; ring⟩

/-- **`(−2/p) = 1` iff `p ≡ 1, 3 (mod 8)`.** -/
theorem leg_neg_two {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) : CF.leg p (-2) = e8 p := by
  have hodd := CF.prime_odd hp h3
  rw [show (-2 : Int) = -1 * 2 by rfl, CF.leg_mul hp h3, leg_neg_one_sgn hp h3, MCx.leg_two_mod8 hp h3]
  unfold TDLean.Constructive.Cx.sgnP e8 e8r
  have h8 := Nat.mod_lt p (show 0 < 8 by decide)
  rcases Nat.lt_or_ge (p % 8) 2 with h | h
  · have e : p % 8 = 1 := by omega
    rw [if_pos (by omega), if_pos (Or.inl e), if_pos (Or.inl e)]; rfl
  rcases Nat.lt_or_ge (p % 8) 4 with h' | h'
  · have e : p % 8 = 3 := by omega
    rw [if_neg (by omega), if_neg (by omega), if_pos (Or.inr e)]; rfl
  rcases Nat.lt_or_ge (p % 8) 6 with h'' | h''
  · have e : p % 8 = 5 := by omega
    rw [if_pos (by omega), if_neg (by omega), if_neg (by omega)]; rfl
  · have e : p % 8 = 7 := by omega
    rw [if_neg (by omega), if_pos (Or.inr e), if_neg (by omega)]; rfl

/-- **The Jacobi symbol `(−2/n)`**, `n = ∏ ps`: `1` iff `n ≡ 1, 3 (mod 8)`. -/
theorem legK_neg_two : ∀ {ps : List Nat}, OddPrimes ps → legK ps (-2) = e8 ps.prod
  | [], _ => rfl
  | p :: ps, h => by
    have hp := h p List.mem_cons_self
    have hps : OddPrimes ps := fun x hx => h x (List.mem_cons_of_mem _ hx)
    show CF.leg p (-2) * legK ps (-2) = _
    rw [leg_neg_two hp.1 hp.2, legK_neg_two hps, List.prod_cons,
      e8_mul _ _ (CF.prime_odd hp.1 hp.2) (prod_odd hps)]

theorem legK_unit_val {ps : List Nat} (h : OddPrimes ps) (z : Int) (hz : legK ps z ≠ 0) :
    legK ps z = 1 ∨ legK ps z = -1 := by
  have := TDLean.Constructive.Cx.legK_bd h z
  rcases Int.lt_or_le (legK ps z) 0 with h1 | h1
  · exact Or.inr (by omega)
  · exact Or.inl (by omega)

theorem not_dvd_four {p : Nat} (hp : IsPrime p) (h3 : 3 ≤ p) : ¬ (p : Int) ∣ 4 := fun h => by
  have h' : p ∣ 4 := Int.ofNat_dvd.1 h
  have hle := Nat.le_of_dvd (by decide) h'
  have : p = 3 ∨ p = 4 := by
    rcases Nat.lt_or_ge p 4 with h | h
    · exact Or.inl (by omega)
    · exact Or.inr (by omega)
  rcases this with e | e
  · subst e; exact absurd h' (by decide)
  · subst e; have := CF.prime_odd hp h3; omega

/-- **Fricke antisymmetry of the Jacobi symbol**: `32 a b ≡ −1 (mod n)`, `n ≡ 5, 7 (mod 8)` ⇒
`(b/n) = −(a/n)`. -/
theorem jacK_fricke {ps : List Nat} (h : OddPrimes ps) (h8 : ps.prod % 8 = 5 ∨ ps.prod % 8 = 7) (a b : Nat)
    (hab : inv32 ps.prod a b) : MCx.jacK ps b = -MCx.jacK ps a := by
  rw [MCx.jacK_chiK h, MCx.jacK_chiK h]
  unfold chiK
  have hm : legK ps (32 * (a : Int) * b) = legK ps 2 * legK ps a * legK ps b := by
    rw [TDLean.Constructive.Cx.legK_mul h, TDLean.Constructive.Cx.legK_mul h,
      show (32 : Int) = 4 ^ 2 * 2 by rfl,
      TDLean.Constructive.Cx.legK_sq_mul h 4 2 (fun p hp => not_dvd_four (h p hp).1 (h p hp).2)]
  have hc : legK ps (32 * (a : Int) * b) = legK ps (-1) := by
    apply TDLean.Constructive.Cx.legK_congr
    rw [show 32 * (a : Int) * b - -1 = 32 * (a : Int) * b + 1 by ring]
    exact inv32_dvd hab
  have h2 : legK ps (-1) * legK ps 2 = -1 := by
    rw [← TDLean.Constructive.Cx.legK_mul h, show (-1 : Int) * 2 = -2 by rfl, legK_neg_two h]
    unfold e8 e8r
    rw [if_neg (by omega)]
  rw [hc] at hm
  have bA := TDLean.Constructive.Cx.legK_bd h (a : Int)
  have bB := TDLean.Constructive.Cx.legK_bd h (b : Int)
  have b1 := TDLean.Constructive.Cx.legK_bd h (-1)
  have b2 := TDLean.Constructive.Cx.legK_bd h 2
  generalize legK ps (a : Int) = A at hm bA ⊢
  generalize legK ps (b : Int) = B at hm bB ⊢
  generalize legK ps (-1) = M at hm h2 b1
  generalize legK ps 2 = T at hm h2 b2
  have vA : A = -1 ∨ A = 0 ∨ A = 1 := by
    rcases Int.lt_or_le A 0 with h | h
    · exact Or.inl (by omega)
    rcases Int.lt_or_le A 1 with h' | h'
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))
  have vB : B = -1 ∨ B = 0 ∨ B = 1 := by
    rcases Int.lt_or_le B 0 with h | h
    · exact Or.inl (by omega)
    rcases Int.lt_or_le B 1 with h' | h'
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))
  have vT : T = -1 ∨ T = 0 ∨ T = 1 := by
    rcases Int.lt_or_le T 0 with h | h
    · exact Or.inl (by omega)
    rcases Int.lt_or_le T 1 with h' | h'
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))
  have vM : M = -1 ∨ M = 0 ∨ M = 1 := by
    rcases Int.lt_or_le M 0 with h | h
    · exact Or.inl (by omega)
    rcases Int.lt_or_le M 1 with h' | h'
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))
  rcases vA with rfl | rfl | rfl <;> rcases vB with rfl | rfl | rfl <;> rcases vT with rfl | rfl | rfl <;>
    rcases vM with rfl | rfl | rfl <;> first | rfl | (exfalso; revert hm h2; decide)

/-- `(a/n) ≠ 0 ⇒ 32 a` is invertible mod `n`. -/
theorem coprime_of_legK : ∀ {ps : List Nat}, OddPrimes ps → ∀ a : Nat, legK ps (a : Int) ≠ 0 →
    Nat.Coprime (32 * a) ps.prod
  | [], _, _, _ => Nat.coprime_one_right _
  | p :: ps, h, a, ha => by
    have hp := h p List.mem_cons_self
    have hps : OddPrimes ps := fun x hx => h x (List.mem_cons_of_mem _ hx)
    have ha' : CF.leg p (a : Int) * legK ps (a : Int) ≠ 0 := ha
    rw [List.prod_cons]
    refine Nat.Coprime.mul_right ?_ (coprime_of_legK hps a (fun e => ha' (by rw [e, Int.mul_zero])))
    have hg := hp.1.2 (Nat.gcd (32 * a) p) (Nat.gcd_dvd_right _ _)
    rcases hg with hg | hg
    · exact hg
    · exfalso
      have hd : p ∣ 32 * a := by rw [← hg]; exact Nat.gcd_dvd_left _ _
      have hd' : (p : Int) ∣ 32 * (a : Int) := by
        have := Int.ofNat_dvd.2 hd; push_cast at this; exact this
      rcases CF.zdvd_mul hp.1 _ _ hd' with h32 | hpa
      · have h' : p ∣ 32 := Int.ofNat_dvd.1 h32
        have hle := Nat.le_of_dvd (by decide) h'
        have hodd := CF.prime_odd hp.1 hp.2
        have key : ∀ q, q < 33 → q % 2 = 1 → 32 % q = 0 → q = 1 := by decide
        have := key p (by omega) hodd (Nat.mod_eq_zero_of_dvd h')
        omega
      · exact ha' (by rw [CF.leg_dvd hp.1 hpa, Int.zero_mul])

/-- **Bezout**: an invertible `32a` has an inverse `b < n` with `32ab ≡ −1`. -/
theorem inv32_of_coprime (n a : Nat) (hn : 0 < n) (h : Nat.Coprime (32 * a) n) : ∃ b, b < n ∧ inv32 n a b := by
  have hB := Nat.gcd_eq_gcd_ab (32 * a) n
  rw [show Nat.gcd (32 * a) n = 1 from h] at hB
  generalize Nat.gcdA (32 * a) n = A at hB
  generalize Nat.gcdB (32 * a) n = B at hB
  have h0 := Int.emod_nonneg (-A) (show (n : Int) ≠ 0 by omega)
  have h1 := Int.emod_lt_of_pos (-A) (show (0 : Int) < n by omega)
  have hd := Int.emod_add_mul_ediv (-A) (n : Int)
  refine ⟨((-A) % (n : Int)).toNat, by omega, ?_⟩
  unfold inv32
  apply Nat.mod_eq_zero_of_dvd
  apply Int.ofNat_dvd.1
  have e : (((-A) % (n : Int)).toNat : Int) = (-A) % (n : Int) := Int.toNat_of_nonneg h0
  push_cast
  rw [e]
  generalize (-A) % (n : Int) = r at hd
  generalize (-A) / (n : Int) = s at hd
  exact ⟨B - 32 * a * s, by push_cast at hB; linear_combination (32 * (a : Int)) * hd + hB⟩

/-! ## 5. The Birch sums -/

theorem SKsum_wsum (ps : List Nat) : ∀ m, MCx.SKsum ps m = wsum (MCx.jacK ps) ps.prod m
  | 0 => rfl
  | m + 1 => by
    show (let s := MCx.SKsum ps m; let c := K41.kappa (m + 1) ps.prod; let j := MCx.jacK ps (m + 1)
      (s.1 + j * c.1, s.2 + j * c.2)) = _
    rw [SKsum_wsum ps m]; rfl

theorem jacK_zero {ps : List Nat} (h : OddPrimes ps) (hne : ps ≠ []) : MCx.jacK ps 0 = 0 := by
  rw [MCx.jacK_chiK h]; exact MCx.chiK_zero h hne

/-- **Birch's sum vanishes for `n ≡ 5, 7 (mod 8)`**: `S_n = Σ_{a=1}^{n−1} (a/n) κ(4a/n) = 0` for every
`n = ∏ ps`, `ps` odd primes (repetitions allowed), `n ≡ 5, 7 (mod 8)`. -/
theorem SK_fricke_zero {ps : List Nat} (h : OddPrimes ps) (h8 : ps.prod % 8 = 5 ∨ ps.prod % 8 = 7) :
    MCx.SK ps = (0, 0) := by
  have hne : ps ≠ [] := by intro e; subst e; simp only [List.prod_nil] at h8; omega
  have hn : 0 < ps.prod := by have := prod_odd h; omega
  unfold MCx.SK
  rw [SKsum_wsum]
  refine wsum_fricke_zero ps.prod hn _ (jacK_zero h hne) (jacK_fricke h h8) fun a _ ha => ?_
  refine inv32_of_coprime _ a hn (coprime_of_legK h a ?_)
  rw [MCx.jacK_chiK h] at ha; exact ha

/-- **`S_{pq} = 0` for `pq ≡ 5, 7 (mod 8)`** (`p, q` odd primes). -/
theorem SN_fricke_zero {p q : Nat} (hp : IsPrime p) (hp3 : 3 ≤ p) (hq : IsPrime q) (hq3 : 3 ≤ q)
    (h8 : (p * q) % 8 = 5 ∨ (p * q) % 8 = 7) : KN.SN p q = (0, 0) := by
  have h : OddPrimes [p, q] := by
    intro x hx
    rcases List.mem_cons.1 hx with e | hx
    · subst e; exact ⟨hp, hp3⟩
    · rcases List.mem_cons.1 hx with e | hx
      · subst e; exact ⟨hq, hq3⟩
      · exact absurd hx (List.not_mem_nil)
  have hpr : [p, q].prod = p * q := by simp only [List.prod_cons, List.prod_nil, Nat.mul_one]
  have hS := SK_fricke_zero h (by rw [hpr]; exact h8)
  unfold MCx.SK at hS
  rw [SKsum_wsum, hpr] at hS
  have e : ∀ m, KN.SNsum p q m = wsum (KN.jacPQ p q) (p * q) m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      show (let s := KN.SNsum p q m; let c := K41.kappa (m + 1) (p * q); let j := KN.jacPQ p q (m + 1)
        (s.1 + j * c.1, s.2 + j * c.2)) = _
      rw [ih]; rfl
  unfold KN.SN
  rw [e, wsum_congr (p * q) (χ' := MCx.jacK [p, q]) (fun a => by
    show K41.leg a p * K41.leg a q = K41.leg a p * (K41.leg a q * 1); rw [Int.mul_one])]
  exact hS

/-- **`S_p = 0` for every prime `p ≡ 5, 7 (mod 8)`** (the arithmetic side of `MCx.LamP_one_zero_odd`). -/
theorem S_fricke_zero {p : Nat} (hp : IsPrime p) (h8 : p % 8 = 5 ∨ p % 8 = 7) : K41.S p = (0, 0) := by
  have hp3 : 3 ≤ p := by have := hp.1; omega
  have h : OddPrimes [p] := by
    intro x hx
    rcases List.mem_cons.1 hx with e | hx
    · subst e; exact ⟨hp, hp3⟩
    · exact absurd hx (List.not_mem_nil)
  have hpr : [p].prod = p := by simp only [List.prod_cons, List.prod_nil, Nat.mul_one]
  have hS := SK_fricke_zero h (by rw [hpr]; exact h8)
  unfold MCx.SK at hS
  rw [SKsum_wsum, hpr] at hS
  have e : ∀ m, K41.Ssum p m = wsum (fun a => K41.leg a p) p m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      show (let s := K41.Ssum p m; let c := K41.kappa (m + 1) p
        (s.1 + K41.leg (m + 1) p * c.1, s.2 + K41.leg (m + 1) p * c.2)) = _
      rw [ih]; rfl
  unfold K41.S
  rw [e, wsum_congr p (χ' := MCx.jacK [p]) (fun a => by
    show K41.leg a p = K41.leg a p * 1; rw [Int.mul_one])]
  exact hS

end TDLean.Millennium.BSD.Fricke

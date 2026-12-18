/-
  TDLean.Constructive.CxBSD41Q1 -- **BSD rank 2, `y² = x³ − 1681x`: finite lattice sums and the coefficients of the
  class-sum products** (theta function of conductor 53792, step Q1), choice-free.

  UNCONDITIONAL, finite (`Int`-valued sums `chIsum`):
  * generic tools: `cs41_congr`, `cs41_add`, `cs41_mul`, `cs41_comm` (exchange), `cs41_pick`, `cs41_split`,
    `cs41_rev`, and the box sums `zbx41 f n = Σ_{|a| ≤ n} f(a)` with `zbx41_ext` (enlarging the box), `zbx41_neg`;
  * the coefficients of the one-dimensional class sums as power series in `q`:
    `oS41 r n = Σ_{a² = n, a ≡ r (164)} a`, `eS41 s n = #{b : b² = n, b ≡ s (164)}`, and for a table `U` on `(ℤ/164)²`
    the coefficients `CU41 U n = Σ_{r,s} U(r,s) Σ_{d ≤ n} oS41 r d · eS41 s (n − d)` of `Σ_{r,s} U(r,s) O_r E_s`;
  * **`CU41_eq`**: `CU41 U n = cU41 U n = Σ_{a² + b² = n} U(a mod 164, b mod 164) a` (the lattice coefficient;
    `c41L = cU41 T41`, `c41L_eq`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBSD41Defs
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace Cx

/-! ## Finite integer sums -/

theorem cs41_congr {f g : Nat → Int} : ∀ {N : Nat}, (∀ i, i < N → f i = g i) → chIsum f N = chIsum g N
  | 0, _ => rfl
  | N + 1, h => by
    show chIsum f N + f N = chIsum g N + g N
    rw [cs41_congr (fun i hi => h i (by omega)), h N (by omega)]

theorem cs41_zero {f : Nat → Int} : ∀ {N : Nat}, (∀ i, i < N → f i = 0) → chIsum f N = 0
  | 0, _ => rfl
  | N + 1, h => by
    show chIsum f N + f N = 0
    rw [cs41_zero (fun i hi => h i (by omega)), h N (by omega)]; rfl

theorem cs41_add (f g : Nat → Int) : ∀ N, chIsum (fun i => f i + g i) N = chIsum f N + chIsum g N
  | 0 => rfl
  | N + 1 => by
    show chIsum (fun i => f i + g i) N + (f N + g N) = (chIsum f N + f N) + (chIsum g N + g N)
    rw [cs41_add f g N]; iring

theorem cs41_mul (c : Int) (f : Nat → Int) : ∀ N, chIsum (fun i => c * f i) N = c * chIsum f N
  | 0 => by show (0 : Int) = c * 0; iring
  | N + 1 => by
    show chIsum (fun i => c * f i) N + c * f N = c * (chIsum f N + f N)
    rw [cs41_mul c f N]; iring

theorem cs41_mulr (c : Int) (f : Nat → Int) (N : Nat) : chIsum (fun i => f i * c) N = chIsum f N * c := by
  rw [cs41_congr (g := fun i => c * f i) (fun i _ => Int.mul_comm _ _), cs41_mul, Int.mul_comm]

theorem cs41_comm (F : Nat → Nat → Int) (M : Nat) : ∀ N,
    chIsum (fun i => chIsum (fun j => F i j) M) N = chIsum (fun j => chIsum (fun i => F i j) N) M
  | 0 => by
    show (0 : Int) = chIsum (fun j => (0 : Int)) M
    exact (cs41_zero (fun _ _ => rfl)).symm
  | N + 1 => by
    show chIsum (fun i => chIsum (fun j => F i j) M) N + chIsum (fun j => F N j) M =
      chIsum (fun j => chIsum (fun i => F i j) N + F N j) M
    rw [cs41_comm F M N, cs41_add]

theorem cs41_pick (g : Nat → Int) {x : Nat} : ∀ {N : Nat}, x < N →
    chIsum (fun i => if i = x then g i else 0) N = g x
  | 0, h => absurd h (Nat.not_lt_zero _)
  | N + 1, h => by
    show chIsum (fun i => if i = x then g i else 0) N + (if N = x then g N else 0) = g x
    by_cases hN : N = x
    · rw [if_pos hN, cs41_zero (fun i hi => by rw [if_neg (by omega)]), hN]; iring
    · rw [if_neg hN, cs41_pick g (by omega)]; iring

theorem cs41_pick0 (g : Nat → Int) {x N : Nat} (hx : N ≤ x) :
    chIsum (fun i => if i = x then g i else 0) N = 0 :=
  cs41_zero fun i hi => by rw [if_neg (by omega)]

theorem cs41_split (f : Nat → Int) (N : Nat) : ∀ M, chIsum f (N + M) = chIsum f N + chIsum (fun i => f (N + i)) M
  | 0 => by show chIsum f N = chIsum f N + 0; iring
  | M + 1 => by
    show chIsum f (N + M) + f (N + M) = chIsum f N + (chIsum (fun i => f (N + i)) M + f (N + M))
    rw [cs41_split f N M]; iring

theorem cs41_rev (f : Nat → Int) : ∀ N, chIsum f N = chIsum (fun i => f (N - 1 - i)) N
  | 0 => rfl
  | N + 1 => by
    have h1 : chIsum f (N + 1) = f 0 + chIsum (fun i => f (i + 1)) N := by
      rw [show N + 1 = 1 + N by omega, cs41_split f 1 N]
      show (0 + f 0) + _ = _
      rw [Int.zero_add]; congr 1; exact cs41_congr fun i _ => by rw [Nat.add_comm]
    rw [h1, cs41_rev (fun i => f (i + 1)) N]
    show _ = chIsum (fun i => f (N + 1 - 1 - i)) N + f (N + 1 - 1 - N)
    rw [show N + 1 - 1 - N = 0 by omega, Int.add_comm]
    congr 1; exact cs41_congr fun i hi => by congr 1; omega

/-! ## Box sums over `[−n, n]` -/

/-- `Σ_{|a| ≤ n} f(a)`. -/
def zbx41 (f : Int → Int) (n : Nat) : Int := chIsum (fun i => f ((i : Int) - n)) (2 * n + 1)

theorem zbx41_congr {f g : Int → Int} {n : Nat} (h : ∀ a : Int, -(n : Int) ≤ a → a ≤ n → f a = g a) :
    zbx41 f n = zbx41 g n :=
  cs41_congr fun i hi => h _ (by omega) (by omega)

theorem zbx41_add (f g : Int → Int) (n : Nat) : zbx41 (fun a => f a + g a) n = zbx41 f n + zbx41 g n :=
  cs41_add _ _ _

theorem zbx41_mul (c : Int) (f : Int → Int) (n : Nat) : zbx41 (fun a => c * f a) n = c * zbx41 f n :=
  cs41_mul _ _ _

theorem zbx41_zero {f : Int → Int} {n : Nat} (h : ∀ a : Int, -(n : Int) ≤ a → a ≤ n → f a = 0) : zbx41 f n = 0 :=
  cs41_zero fun i hi => h _ (by omega) (by omega)

theorem zbx41_comm (F : Int → Int → Int) (n m : Nat) :
    zbx41 (fun a => zbx41 (fun b => F a b) m) n = zbx41 (fun b => zbx41 (fun a => F a b) n) m :=
  cs41_comm (fun i j => F ((i : Int) - n) ((j : Int) - m)) _ _

/-- Reflection `a ↦ −a`. -/
theorem zbx41_neg (f : Int → Int) (n : Nat) : zbx41 f n = zbx41 (fun a => f (-a)) n := by
  unfold zbx41
  rw [cs41_rev]
  exact cs41_congr fun i hi => by congr 1; omega

/-- Picking a point of the box. -/
theorem zbx41_pick (g : Int → Int) {x : Int} {n : Nat} (h1 : -(n : Int) ≤ x) (h2 : x ≤ n) :
    zbx41 (fun a => if a = x then g a else 0) n = g x := by
  unfold zbx41
  have hx : (x + n).toNat < 2 * n + 1 := by omega
  rw [cs41_congr (g := fun i => if i = (x + n).toNat then g ((i : Int) - n) else 0) fun i _ => by
    show (if ((i : Int) - n) = x then g ((i : Int) - n) else 0) = (if i = (x + n).toNat then g ((i : Int) - n) else 0)
    by_cases hi : i = (x + n).toNat
    · rw [if_pos (by omega), if_pos hi]
    · rw [if_neg (by omega), if_neg hi]]
  rw [cs41_pick (fun i => g ((i : Int) - n)) hx]
  congr 1; omega

/-- Enlarging the box when `f` vanishes outside `[−n, n]`. -/
theorem zbx41_ext {f : Int → Int} {n n' : Nat} (hn : n ≤ n')
    (h : ∀ a : Int, (n : Int) < a ∨ a < -(n : Int) → f a = 0) : zbx41 f n' = zbx41 f n := by
  unfold zbx41
  have e : 2 * n' + 1 = (n' - n) + ((2 * n + 1) + (n' - n)) := by omega
  rw [e, cs41_split, cs41_split]
  rw [cs41_zero (f := fun i => f ((i : Int) - n')) fun i hi => h _ (by omega),
    cs41_zero (f := fun i => f ((((n' - n) + ((2 * n + 1) + i) : Nat) : Int) - n')) fun i hi => h _ (by omega)]
  rw [Int.zero_add, Int.add_zero]
  exact cs41_congr fun i _ => by congr 1; omega

/-! ## Residues mod 164 -/

/-- `a mod 164` as a natural number. -/
abbrev md164 (a : Int) : Nat := (a % 164).toNat

theorem md164_lt (a : Int) : md164 a < 164 := by unfold md164; omega

theorem md164_cast (a : Int) : ((md164 a : Nat) : Int) = a % 164 := by unfold md164; omega

theorem md164_neg (a : Int) : md164 (-a) = (164 - md164 a) % 164 := by unfold md164; omega

theorem md164_add (a b : Int) : md164 (a + b) = (md164 a + md164 b) % 164 := by unfold md164; omega

theorem md164_sub (a b : Int) : md164 (a - b) = (md164 a + (164 - md164 b)) % 164 := by unfold md164; omega

theorem md164_nat (r : Nat) (hr : r < 164) : md164 (r : Int) = r := by unfold md164; omega


/-! ## Coefficients -/

theorem sq_ge41 (a : Int) (h : 1 ≤ a ∨ a ≤ -1) : a ≤ a * a ∧ -a ≤ a * a := by
  rcases h with h | h
  · have h1 : a * 1 ≤ a * a := Int.mul_le_mul_of_nonneg_left h (by omega)
    constructor <;> omega
  · have h1 : (-a) * 1 ≤ (-a) * (-a) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    have h2 : (-a) * (-a) = a * a := by iring
    constructor <;> omega

theorem sq_nn41 (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (show 0 ≤ -a by omega) (show 0 ≤ -a by omega)
    have h2 : (-a) * (-a) = a * a := by iring
    omega

/-- `Σ_{a² = n, a ≡ r (164)} a`: the `qⁿ` coefficient of `Σ_{a ≡ r} a q^{a²}`. -/
def oS41 (r n : Nat) : Int := zbx41 (fun a => if a * a = (n : Int) ∧ md164 a = r then a else 0) n

/-- `#{b : b² = n, b ≡ s (164)}`: the `qⁿ` coefficient of `Σ_{b ≡ s} q^{b²}`. -/
def eS41 (s n : Nat) : Int := zbx41 (fun b => if b * b = (n : Int) ∧ md164 b = s then 1 else 0) n

/-- The coefficients of `Σ_{r,s} U(r,s) O_r E_s` (Cauchy products). -/
def CU41 (U : Nat → Nat → Int) (n : Nat) : Int :=
  chIsum (fun r => chIsum (fun s => U r s * chIsum (fun d => oS41 r d * eS41 s (n - d)) (n + 1)) 164) 164

/-- **The lattice coefficient** `Σ_{a² + b² = n} U(a mod 164, b mod 164)·a`. -/
def cU41 (U : Nat → Nat → Int) (n : Nat) : Int :=
  zbx41 (fun a => zbx41 (fun b => if a * a + b * b = (n : Int) then U (md164 a) (md164 b) * a else 0) n) n

theorem c41L_eq (n : Nat) : c41L n = cU41 T41 n := rfl

theorem zbx41_cs (F : Nat → Int → Int) (N n : Nat) :
    chIsum (fun r => zbx41 (fun a => F r a) n) N = zbx41 (fun a => chIsum (fun r => F r a) N) n :=
  cs41_comm (fun r i => F r ((i : Int) - n)) _ _

theorem zbx41_prod (f g : Int → Int) (n m : Nat) :
    zbx41 f n * zbx41 g m = zbx41 (fun a => zbx41 (fun b => f a * g b) m) n := by
  unfold zbx41
  rw [← cs41_mulr]
  exact cs41_congr fun i _ => by rw [← cs41_mul]

theorem oS41_ext (r : Nat) {d n : Nat} (h : d ≤ n) :
    oS41 r d = zbx41 (fun a => if a * a = (d : Int) ∧ md164 a = r then a else 0) n := by
  unfold oS41
  refine (zbx41_ext h fun a ha => ?_).symm
  have := sq_ge41 a (by omega)
  rw [if_neg (by omega)]

theorem eS41_ext (s : Nat) {d n : Nat} (h : d ≤ n) :
    eS41 s d = zbx41 (fun b => if b * b = (d : Int) ∧ md164 b = s then 1 else 0) n := by
  unfold eS41
  refine (zbx41_ext h fun b hb => ?_).symm
  have := sq_ge41 b (by omega)
  rw [if_neg (by omega)]

/-- The sum over `d` of the product of the two square conditions. -/
theorem dsum41 (n r s : Nat) (a b : Int) :
    chIsum (fun d => (if a * a = (d : Int) ∧ md164 a = r then a else 0) *
      (if b * b = ((n - d : Nat) : Int) ∧ md164 b = s then 1 else 0)) (n + 1) =
    (if a * a + b * b = (n : Int) ∧ md164 a = r ∧ md164 b = s then a else 0) := by
  have ha := sq_nn41 a
  have hb := sq_nn41 b
  generalize a * a = A at *
  generalize b * b = B at *
  rw [cs41_congr (g := fun d => if d = A.toNat then
      (if A + B = (n : Int) ∧ md164 a = r ∧ md164 b = s then a else 0) else 0) fun d hd => by
    try dsimp only
    by_cases hdA : d = A.toNat
    · rw [if_pos hdA]
      by_cases hc : A + B = (n : Int) ∧ md164 a = r ∧ md164 b = s
      · rw [if_pos hc, if_pos ⟨by omega, hc.2.1⟩, if_pos ⟨by omega, hc.2.2⟩, Int.mul_one]
      · rw [if_neg hc]
        by_cases h1 : A = (d : Int) ∧ md164 a = r
        · rw [if_pos h1, if_neg (fun h2 => hc ⟨by omega, h1.2, h2.2⟩), Int.mul_zero]
        · rw [if_neg h1, Int.zero_mul]
    · rw [if_neg hdA, if_neg (fun h1 => hdA (by omega)), Int.zero_mul]]
  by_cases hA : A.toNat < n + 1
  · exact cs41_pick (fun _ => if A + B = (n : Int) ∧ md164 a = r ∧ md164 b = s then a else 0) hA
  · rw [cs41_pick0 _ (by omega), if_neg (by omega)]

/-- Collapsing the residue sums. -/
theorem rsum41 (U : Nat → Nat → Int) (n : Nat) (a b : Int) :
    chIsum (fun r => chIsum (fun s => U r s *
      (if a * a + b * b = (n : Int) ∧ md164 a = r ∧ md164 b = s then a else 0)) 164) 164 =
    (if a * a + b * b = (n : Int) then U (md164 a) (md164 b) * a else 0) := by
  by_cases hn : a * a + b * b = (n : Int)
  · rw [if_pos hn]
    rw [cs41_congr (g := fun r => if r = md164 a then U r (md164 b) * a else 0) fun r _ => by
      try dsimp only
      by_cases hr : r = md164 a
      · rw [if_pos hr]
        rw [cs41_congr (g := fun s => if s = md164 b then U r s * a else 0) fun s _ => by
          try dsimp only
          by_cases hs : s = md164 b
          · rw [if_pos hs, if_pos ⟨hn, hr.symm, hs.symm⟩]
          · rw [if_neg hs, if_neg (fun h => hs h.2.2.symm), Int.mul_zero]]
        exact cs41_pick (fun s => U r s * a) (md164_lt b)
      · rw [if_neg hr]
        exact cs41_zero fun s _ => by rw [if_neg (fun h => hr h.2.1.symm), Int.mul_zero]]
    exact cs41_pick (fun r => U r (md164 b) * a) (md164_lt a)
  · rw [if_neg hn]
    exact cs41_zero fun r _ => cs41_zero fun s _ => by rw [if_neg (fun h => hn h.1), Int.mul_zero]

/-- **The coefficients of the class-sum products are the lattice coefficients.** -/
theorem CU41_eq (U : Nat → Nat → Int) (n : Nat) : CU41 U n = cU41 U n := by
  unfold CU41 cU41
  -- expand each Cauchy coefficient as a box double sum
  have hd : ∀ r s, chIsum (fun d => oS41 r d * eS41 s (n - d)) (n + 1) =
      zbx41 (fun a => zbx41 (fun b => if a * a + b * b = (n : Int) ∧ md164 a = r ∧ md164 b = s then a else 0) n) n := by
    intro r s
    rw [cs41_congr (g := fun d => zbx41 (fun a => zbx41 (fun b =>
        (if a * a = (d : Int) ∧ md164 a = r then a else 0) *
        (if b * b = ((n - d : Nat) : Int) ∧ md164 b = s then 1 else 0)) n) n) fun d hd => by
      rw [oS41_ext r (show d ≤ n by omega), eS41_ext s (show n - d ≤ n by omega), zbx41_prod]]
    unfold zbx41
    rw [cs41_comm]
    refine cs41_congr fun i _ => ?_
    rw [cs41_comm]
    exact cs41_congr fun j _ => dsum41 n r s _ _
  rw [cs41_congr (g := fun r => chIsum (fun s => zbx41 (fun a => zbx41 (fun b => U r s *
      (if a * a + b * b = (n : Int) ∧ md164 a = r ∧ md164 b = s then a else 0)) n) n) 164) fun r _ =>
    cs41_congr fun s _ => by rw [hd r s, ← zbx41_mul]; exact zbx41_congr fun a _ _ => by rw [← zbx41_mul]]
  rw [cs41_congr (g := fun r => zbx41 (fun a => chIsum (fun s => zbx41 (fun b => U r s *
      (if a * a + b * b = (n : Int) ∧ md164 a = r ∧ md164 b = s then a else 0)) n) 164) n) fun r _ => by
    rw [zbx41_cs (fun s a => zbx41 (fun b => U r s *
      (if a * a + b * b = (n : Int) ∧ md164 a = r ∧ md164 b = s then a else 0)) n)]]
  rw [zbx41_cs]
  refine zbx41_congr fun a _ _ => ?_
  rw [cs41_congr (g := fun r => zbx41 (fun b => chIsum (fun s => U r s *
      (if a * a + b * b = (n : Int) ∧ md164 a = r ∧ md164 b = s then a else 0)) 164) n) fun r _ => by
    rw [zbx41_cs (fun s b => U r s * (if a * a + b * b = (n : Int) ∧ md164 a = r ∧ md164 b = s then a else 0))]]
  rw [zbx41_cs]
  exact zbx41_congr fun b _ _ => rsum41 U n a b

end Cx

end TDLean.Constructive

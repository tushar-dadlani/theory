/-
  TDLean.Constructive.CxBSD17Q1 -- **BSD rank 2, `y² = x³ − 17x`: finite lattice sums and the coefficients of the
  class-sum products** (theta function of conductor 9248, step Q1), choice-free.

  UNCONDITIONAL, finite (`Int`-valued sums `chIsum`):
  * generic tools: `cs17_congr`, `cs17_add`, `cs17_mul`, `cs17_comm` (exchange), `cs17_pick`, `cs17_split`,
    `cs17_rev`, and the box sums `zb17 f n = Σ_{|a| ≤ n} f(a)` with `zb17_ext` (enlarging the box), `zb17_neg`;
  * the coefficients of the one-dimensional class sums as power series in `q`:
    `oS17 r n = Σ_{a² = n, a ≡ r (68)} a`, `eS17 s n = #{b : b² = n, b ≡ s (68)}`, and for a table `U` on `(ℤ/68)²`
    the coefficients `CU17 U n = Σ_{r,s} U(r,s) Σ_{d ≤ n} oS17 r d · eS17 s (n − d)` of `Σ_{r,s} U(r,s) O_r E_s`;
  * **`CU17_eq`**: `CU17 U n = cU17 U n = Σ_{a² + b² = n} U(a mod 68, b mod 68) a` (the lattice coefficient;
    `c17 = cU17 T17`, `c17_eq`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBSD17Defs
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace Cx

/-! ## Finite integer sums -/

theorem cs17_congr {f g : Nat → Int} : ∀ {N : Nat}, (∀ i, i < N → f i = g i) → chIsum f N = chIsum g N
  | 0, _ => rfl
  | N + 1, h => by
    show chIsum f N + f N = chIsum g N + g N
    rw [cs17_congr (fun i hi => h i (by omega)), h N (by omega)]

theorem cs17_zero {f : Nat → Int} : ∀ {N : Nat}, (∀ i, i < N → f i = 0) → chIsum f N = 0
  | 0, _ => rfl
  | N + 1, h => by
    show chIsum f N + f N = 0
    rw [cs17_zero (fun i hi => h i (by omega)), h N (by omega)]; rfl

theorem cs17_add (f g : Nat → Int) : ∀ N, chIsum (fun i => f i + g i) N = chIsum f N + chIsum g N
  | 0 => rfl
  | N + 1 => by
    show chIsum (fun i => f i + g i) N + (f N + g N) = (chIsum f N + f N) + (chIsum g N + g N)
    rw [cs17_add f g N]; iring

theorem cs17_mul (c : Int) (f : Nat → Int) : ∀ N, chIsum (fun i => c * f i) N = c * chIsum f N
  | 0 => by show (0 : Int) = c * 0; iring
  | N + 1 => by
    show chIsum (fun i => c * f i) N + c * f N = c * (chIsum f N + f N)
    rw [cs17_mul c f N]; iring

theorem cs17_mulr (c : Int) (f : Nat → Int) (N : Nat) : chIsum (fun i => f i * c) N = chIsum f N * c := by
  rw [cs17_congr (g := fun i => c * f i) (fun i _ => Int.mul_comm _ _), cs17_mul, Int.mul_comm]

theorem cs17_comm (F : Nat → Nat → Int) (M : Nat) : ∀ N,
    chIsum (fun i => chIsum (fun j => F i j) M) N = chIsum (fun j => chIsum (fun i => F i j) N) M
  | 0 => by
    show (0 : Int) = chIsum (fun j => (0 : Int)) M
    exact (cs17_zero (fun _ _ => rfl)).symm
  | N + 1 => by
    show chIsum (fun i => chIsum (fun j => F i j) M) N + chIsum (fun j => F N j) M =
      chIsum (fun j => chIsum (fun i => F i j) N + F N j) M
    rw [cs17_comm F M N, cs17_add]

theorem cs17_pick (g : Nat → Int) {x : Nat} : ∀ {N : Nat}, x < N →
    chIsum (fun i => if i = x then g i else 0) N = g x
  | 0, h => absurd h (Nat.not_lt_zero _)
  | N + 1, h => by
    show chIsum (fun i => if i = x then g i else 0) N + (if N = x then g N else 0) = g x
    by_cases hN : N = x
    · rw [if_pos hN, cs17_zero (fun i hi => by rw [if_neg (by omega)]), hN]; iring
    · rw [if_neg hN, cs17_pick g (by omega)]; iring

theorem cs17_pick0 (g : Nat → Int) {x N : Nat} (hx : N ≤ x) :
    chIsum (fun i => if i = x then g i else 0) N = 0 :=
  cs17_zero fun i hi => by rw [if_neg (by omega)]

theorem cs17_split (f : Nat → Int) (N : Nat) : ∀ M, chIsum f (N + M) = chIsum f N + chIsum (fun i => f (N + i)) M
  | 0 => by show chIsum f N = chIsum f N + 0; iring
  | M + 1 => by
    show chIsum f (N + M) + f (N + M) = chIsum f N + (chIsum (fun i => f (N + i)) M + f (N + M))
    rw [cs17_split f N M]; iring

theorem cs17_rev (f : Nat → Int) : ∀ N, chIsum f N = chIsum (fun i => f (N - 1 - i)) N
  | 0 => rfl
  | N + 1 => by
    have h1 : chIsum f (N + 1) = f 0 + chIsum (fun i => f (i + 1)) N := by
      rw [show N + 1 = 1 + N by omega, cs17_split f 1 N]
      show (0 + f 0) + _ = _
      rw [Int.zero_add]; congr 1; exact cs17_congr fun i _ => by rw [Nat.add_comm]
    rw [h1, cs17_rev (fun i => f (i + 1)) N]
    show _ = chIsum (fun i => f (N + 1 - 1 - i)) N + f (N + 1 - 1 - N)
    rw [show N + 1 - 1 - N = 0 by omega, Int.add_comm]
    congr 1; exact cs17_congr fun i hi => by congr 1; omega

/-! ## Box sums over `[−n, n]` -/

/-- `Σ_{|a| ≤ n} f(a)`. -/
def zb17 (f : Int → Int) (n : Nat) : Int := chIsum (fun i => f ((i : Int) - n)) (2 * n + 1)

theorem zb17_congr {f g : Int → Int} {n : Nat} (h : ∀ a : Int, -(n : Int) ≤ a → a ≤ n → f a = g a) :
    zb17 f n = zb17 g n :=
  cs17_congr fun i hi => h _ (by omega) (by omega)

theorem zb17_add (f g : Int → Int) (n : Nat) : zb17 (fun a => f a + g a) n = zb17 f n + zb17 g n :=
  cs17_add _ _ _

theorem zb17_mul (c : Int) (f : Int → Int) (n : Nat) : zb17 (fun a => c * f a) n = c * zb17 f n :=
  cs17_mul _ _ _

theorem zb17_zero {f : Int → Int} {n : Nat} (h : ∀ a : Int, -(n : Int) ≤ a → a ≤ n → f a = 0) : zb17 f n = 0 :=
  cs17_zero fun i hi => h _ (by omega) (by omega)

theorem zb17_comm (F : Int → Int → Int) (n m : Nat) :
    zb17 (fun a => zb17 (fun b => F a b) m) n = zb17 (fun b => zb17 (fun a => F a b) n) m :=
  cs17_comm (fun i j => F ((i : Int) - n) ((j : Int) - m)) _ _

/-- Reflection `a ↦ −a`. -/
theorem zb17_neg (f : Int → Int) (n : Nat) : zb17 f n = zb17 (fun a => f (-a)) n := by
  unfold zb17
  rw [cs17_rev]
  exact cs17_congr fun i hi => by congr 1; omega

/-- Picking a point of the box. -/
theorem zb17_pick (g : Int → Int) {x : Int} {n : Nat} (h1 : -(n : Int) ≤ x) (h2 : x ≤ n) :
    zb17 (fun a => if a = x then g a else 0) n = g x := by
  unfold zb17
  have hx : (x + n).toNat < 2 * n + 1 := by omega
  rw [cs17_congr (g := fun i => if i = (x + n).toNat then g ((i : Int) - n) else 0) fun i _ => by
    show (if ((i : Int) - n) = x then g ((i : Int) - n) else 0) = (if i = (x + n).toNat then g ((i : Int) - n) else 0)
    by_cases hi : i = (x + n).toNat
    · rw [if_pos (by omega), if_pos hi]
    · rw [if_neg (by omega), if_neg hi]]
  rw [cs17_pick (fun i => g ((i : Int) - n)) hx]
  congr 1; omega

/-- Enlarging the box when `f` vanishes outside `[−n, n]`. -/
theorem zb17_ext {f : Int → Int} {n n' : Nat} (hn : n ≤ n')
    (h : ∀ a : Int, (n : Int) < a ∨ a < -(n : Int) → f a = 0) : zb17 f n' = zb17 f n := by
  unfold zb17
  have e : 2 * n' + 1 = (n' - n) + ((2 * n + 1) + (n' - n)) := by omega
  rw [e, cs17_split, cs17_split]
  rw [cs17_zero (f := fun i => f ((i : Int) - n')) fun i hi => h _ (by omega),
    cs17_zero (f := fun i => f ((((n' - n) + ((2 * n + 1) + i) : Nat) : Int) - n')) fun i hi => h _ (by omega)]
  rw [Int.zero_add, Int.add_zero]
  exact cs17_congr fun i _ => by congr 1; omega

/-! ## Residues mod 68 -/

/-- `a mod 68` as a natural number. -/
abbrev md68 (a : Int) : Nat := (a % 68).toNat

theorem md68_lt (a : Int) : md68 a < 68 := by unfold md68; omega

theorem md68_cast (a : Int) : ((md68 a : Nat) : Int) = a % 68 := by unfold md68; omega

theorem md68_neg (a : Int) : md68 (-a) = (68 - md68 a) % 68 := by unfold md68; omega

theorem md68_add (a b : Int) : md68 (a + b) = (md68 a + md68 b) % 68 := by unfold md68; omega

theorem md68_sub (a b : Int) : md68 (a - b) = (md68 a + (68 - md68 b)) % 68 := by unfold md68; omega

theorem md68_nat (r : Nat) (hr : r < 68) : md68 (r : Int) = r := by unfold md68; omega


/-! ## Coefficients -/

theorem sq_ge17 (a : Int) (h : 1 ≤ a ∨ a ≤ -1) : a ≤ a * a ∧ -a ≤ a * a := by
  rcases h with h | h
  · have h1 : a * 1 ≤ a * a := Int.mul_le_mul_of_nonneg_left h (by omega)
    constructor <;> omega
  · have h1 : (-a) * 1 ≤ (-a) * (-a) := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    have h2 : (-a) * (-a) = a * a := by iring
    constructor <;> omega

theorem sq_nn17 (a : Int) : 0 ≤ a * a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.mul_nonneg h h
  · have := Int.mul_nonneg (show 0 ≤ -a by omega) (show 0 ≤ -a by omega)
    have h2 : (-a) * (-a) = a * a := by iring
    omega

/-- `Σ_{a² = n, a ≡ r (68)} a`: the `qⁿ` coefficient of `Σ_{a ≡ r} a q^{a²}`. -/
def oS17 (r n : Nat) : Int := zb17 (fun a => if a * a = (n : Int) ∧ md68 a = r then a else 0) n

/-- `#{b : b² = n, b ≡ s (68)}`: the `qⁿ` coefficient of `Σ_{b ≡ s} q^{b²}`. -/
def eS17 (s n : Nat) : Int := zb17 (fun b => if b * b = (n : Int) ∧ md68 b = s then 1 else 0) n

/-- The coefficients of `Σ_{r,s} U(r,s) O_r E_s` (Cauchy products). -/
def CU17 (U : Nat → Nat → Int) (n : Nat) : Int :=
  chIsum (fun r => chIsum (fun s => U r s * chIsum (fun d => oS17 r d * eS17 s (n - d)) (n + 1)) 68) 68

/-- **The lattice coefficient** `Σ_{a² + b² = n} U(a mod 68, b mod 68)·a`. -/
def cU17 (U : Nat → Nat → Int) (n : Nat) : Int :=
  zb17 (fun a => zb17 (fun b => if a * a + b * b = (n : Int) then U (md68 a) (md68 b) * a else 0) n) n

theorem c17_eq (n : Nat) : c17 n = cU17 T17 n := rfl

theorem zb17_cs (F : Nat → Int → Int) (N n : Nat) :
    chIsum (fun r => zb17 (fun a => F r a) n) N = zb17 (fun a => chIsum (fun r => F r a) N) n :=
  cs17_comm (fun r i => F r ((i : Int) - n)) _ _

theorem zb17_prod (f g : Int → Int) (n m : Nat) :
    zb17 f n * zb17 g m = zb17 (fun a => zb17 (fun b => f a * g b) m) n := by
  unfold zb17
  rw [← cs17_mulr]
  exact cs17_congr fun i _ => by rw [← cs17_mul]

theorem oS17_ext (r : Nat) {d n : Nat} (h : d ≤ n) :
    oS17 r d = zb17 (fun a => if a * a = (d : Int) ∧ md68 a = r then a else 0) n := by
  unfold oS17
  refine (zb17_ext h fun a ha => ?_).symm
  have := sq_ge17 a (by omega)
  rw [if_neg (by omega)]

theorem eS17_ext (s : Nat) {d n : Nat} (h : d ≤ n) :
    eS17 s d = zb17 (fun b => if b * b = (d : Int) ∧ md68 b = s then 1 else 0) n := by
  unfold eS17
  refine (zb17_ext h fun b hb => ?_).symm
  have := sq_ge17 b (by omega)
  rw [if_neg (by omega)]

/-- The sum over `d` of the product of the two square conditions. -/
theorem dsum17 (n r s : Nat) (a b : Int) :
    chIsum (fun d => (if a * a = (d : Int) ∧ md68 a = r then a else 0) *
      (if b * b = ((n - d : Nat) : Int) ∧ md68 b = s then 1 else 0)) (n + 1) =
    (if a * a + b * b = (n : Int) ∧ md68 a = r ∧ md68 b = s then a else 0) := by
  have ha := sq_nn17 a
  have hb := sq_nn17 b
  generalize a * a = A at *
  generalize b * b = B at *
  rw [cs17_congr (g := fun d => if d = A.toNat then
      (if A + B = (n : Int) ∧ md68 a = r ∧ md68 b = s then a else 0) else 0) fun d hd => by
    try dsimp only
    by_cases hdA : d = A.toNat
    · rw [if_pos hdA]
      by_cases hc : A + B = (n : Int) ∧ md68 a = r ∧ md68 b = s
      · rw [if_pos hc, if_pos ⟨by omega, hc.2.1⟩, if_pos ⟨by omega, hc.2.2⟩, Int.mul_one]
      · rw [if_neg hc]
        by_cases h1 : A = (d : Int) ∧ md68 a = r
        · rw [if_pos h1, if_neg (fun h2 => hc ⟨by omega, h1.2, h2.2⟩), Int.mul_zero]
        · rw [if_neg h1, Int.zero_mul]
    · rw [if_neg hdA, if_neg (fun h1 => hdA (by omega)), Int.zero_mul]]
  by_cases hA : A.toNat < n + 1
  · exact cs17_pick (fun _ => if A + B = (n : Int) ∧ md68 a = r ∧ md68 b = s then a else 0) hA
  · rw [cs17_pick0 _ (by omega), if_neg (by omega)]

/-- Collapsing the residue sums. -/
theorem rsum17 (U : Nat → Nat → Int) (n : Nat) (a b : Int) :
    chIsum (fun r => chIsum (fun s => U r s *
      (if a * a + b * b = (n : Int) ∧ md68 a = r ∧ md68 b = s then a else 0)) 68) 68 =
    (if a * a + b * b = (n : Int) then U (md68 a) (md68 b) * a else 0) := by
  by_cases hn : a * a + b * b = (n : Int)
  · rw [if_pos hn]
    rw [cs17_congr (g := fun r => if r = md68 a then U r (md68 b) * a else 0) fun r _ => by
      try dsimp only
      by_cases hr : r = md68 a
      · rw [if_pos hr]
        rw [cs17_congr (g := fun s => if s = md68 b then U r s * a else 0) fun s _ => by
          try dsimp only
          by_cases hs : s = md68 b
          · rw [if_pos hs, if_pos ⟨hn, hr.symm, hs.symm⟩]
          · rw [if_neg hs, if_neg (fun h => hs h.2.2.symm), Int.mul_zero]]
        exact cs17_pick (fun s => U r s * a) (md68_lt b)
      · rw [if_neg hr]
        exact cs17_zero fun s _ => by rw [if_neg (fun h => hr h.2.1.symm), Int.mul_zero]]
    exact cs17_pick (fun r => U r (md68 b) * a) (md68_lt a)
  · rw [if_neg hn]
    exact cs17_zero fun r _ => cs17_zero fun s _ => by rw [if_neg (fun h => hn h.1), Int.mul_zero]

/-- **The coefficients of the class-sum products are the lattice coefficients.** -/
theorem CU17_eq (U : Nat → Nat → Int) (n : Nat) : CU17 U n = cU17 U n := by
  unfold CU17 cU17
  -- expand each Cauchy coefficient as a box double sum
  have hd : ∀ r s, chIsum (fun d => oS17 r d * eS17 s (n - d)) (n + 1) =
      zb17 (fun a => zb17 (fun b => if a * a + b * b = (n : Int) ∧ md68 a = r ∧ md68 b = s then a else 0) n) n := by
    intro r s
    rw [cs17_congr (g := fun d => zb17 (fun a => zb17 (fun b =>
        (if a * a = (d : Int) ∧ md68 a = r then a else 0) *
        (if b * b = ((n - d : Nat) : Int) ∧ md68 b = s then 1 else 0)) n) n) fun d hd => by
      rw [oS17_ext r (show d ≤ n by omega), eS17_ext s (show n - d ≤ n by omega), zb17_prod]]
    unfold zb17
    rw [cs17_comm]
    refine cs17_congr fun i _ => ?_
    rw [cs17_comm]
    exact cs17_congr fun j _ => dsum17 n r s _ _
  rw [cs17_congr (g := fun r => chIsum (fun s => zb17 (fun a => zb17 (fun b => U r s *
      (if a * a + b * b = (n : Int) ∧ md68 a = r ∧ md68 b = s then a else 0)) n) n) 68) fun r _ =>
    cs17_congr fun s _ => by rw [hd r s, ← zb17_mul]; exact zb17_congr fun a _ _ => by rw [← zb17_mul]]
  rw [cs17_congr (g := fun r => zb17 (fun a => chIsum (fun s => zb17 (fun b => U r s *
      (if a * a + b * b = (n : Int) ∧ md68 a = r ∧ md68 b = s then a else 0)) n) 68) n) fun r _ => by
    rw [zb17_cs (fun s a => zb17 (fun b => U r s *
      (if a * a + b * b = (n : Int) ∧ md68 a = r ∧ md68 b = s then a else 0)) n)]]
  rw [zb17_cs]
  refine zb17_congr fun a _ _ => ?_
  rw [cs17_congr (g := fun r => zb17 (fun b => chIsum (fun s => U r s *
      (if a * a + b * b = (n : Int) ∧ md68 a = r ∧ md68 b = s then a else 0)) 68) n) fun r _ => by
    rw [zb17_cs (fun s b => U r s * (if a * a + b * b = (n : Int) ∧ md68 a = r ∧ md68 b = s then a else 0))]]
  rw [zb17_cs]
  exact zb17_congr fun b _ _ => rsum17 U n a b

end Cx

end TDLean.Constructive

/-
  TDLean.PureReal.CFinDiff -- **H93: finite differences of complex sequences, with no axioms at all** (the parts of
  `TDLean.Constructive.CxFinDiff` the RH chain uses): `Δg(k) = g(k+1) − g(k)` and `Δⁿ` (`C.fdn`), linear
  (`C.fdn_add`, `C.fdn_cmul`, `C.fdn_esum`), commuting with shifts, with `|Δⁿg(x)| ≤ 2ⁿ max|g|` on `[x, x+n]`
  (`C.fdn_bd`). On powers, without binomial sums: from `Δ(k·g) = k·Δg + g(·+1)`, if `Δᵈg` is a constant `L` then
  `Δᵈ⁺¹(k·g)` is `(d+1)L` (`C.fdn_mulk`), so **`Δᵐ(kᵐ) = m!`** and **`Δⁿ(kᵐ) = 0` for `n > m`**
  (`C.fdn_pow_top`, `C.fdn_pow_low`).

  Guards: `TDLean/Audit/PureRealWave133.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CExactIVT

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-- `Δg(k) = g(k+1) − g(k)`. -/
def fdf (g : Nat → C) : Nat → C := fun x => g (x + 1) + -g x

/-- `Δⁿ g`. -/
def fdn : Nat → (Nat → C) → Nat → C
  | 0, g => g
  | n + 1, g => fdn n (fdf g)

theorem fdn_congr : ∀ (n : Nat) {g g' : Nat → C}, (∀ x, Eqv (g x) (g' x)) → ∀ x, Eqv (fdn n g x) (fdn n g' x)
  | 0, _, _, h, x => h x
  | n + 1, _, _, h, x => fdn_congr n (fun y => add_respects (h (y + 1)) (neg_respects (h y))) x

def add_neg_algL : CE := .add (.add (.var 0) (.var 2)) (.neg (.add (.var 1) (.var 3)))
def add_neg_algR : CE := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 2) (.neg (.var 3)))

theorem add_neg_alg (a b c d : C) : Eqv ((a + c) + -(b + d)) ((a + -b) + (c + -d)) := by
  have e : Eqv (add_neg_algL.toC [a, b, c, d]) (add_neg_algR.toC [a, b, c, d]) :=
    CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

theorem fdn_add : ∀ (n : Nat) (g h : Nat → C) (x : Nat),
    Eqv (fdn n (fun y => g y + h y) x) (fdn n g x + fdn n h x)
  | 0, _, _, _ => eqv_refl _
  | n + 1, g, h, x => eqv_trans (fdn_congr n (fun y => add_neg_alg (g (y + 1)) (g y) (h (y + 1)) (h y)) x)
      (fdn_add n (fdf g) (fdf h) x)

def cmul_sub_algL : CE := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 0) (.var 2)))
def cmul_sub_algR : CE := .mul (.var 0) (.add (.var 1) (.neg (.var 2)))

theorem cmul_sub_alg (c a b : C) : Eqv (c * a + -(c * b)) (c * (a + -b)) := by
  have e : Eqv (cmul_sub_algL.toC [c, a, b]) (cmul_sub_algR.toC [c, a, b]) :=
    CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

theorem fdn_cmul : ∀ (n : Nat) (c : C) (g : Nat → C) (x : Nat),
    Eqv (fdn n (fun y => c * g y) x) (c * fdn n g x)
  | 0, _, _, _ => eqv_refl _
  | n + 1, c, g, x => eqv_trans (fdn_congr n (fun y => cmul_sub_alg c (g (y + 1)) (g y)) x) (fdn_cmul n c (fdf g) x)

/-- `Δⁿ` commutes with the shift. -/
theorem fdn_shift : ∀ (n : Nat) (g : Nat → C) (x : Nat), fdn n (fun y => g (y + 1)) x = fdn n g (x + 1)
  | 0, _, _ => rfl
  | n + 1, g, x => fdn_shift n (fdf g) x

theorem fdn_zero : ∀ (n : Nat) (x : Nat), Eqv (fdn n (fun _ => ofR (R.ofQ 0)) x) (ofR (R.ofQ 0))
  | 0, _ => eqv_refl _
  | n + 1, x => eqv_trans (fdn_congr n (fun _ => add_neg _) x) (fdn_zero n x)

def neg_as_cmulL : CE := .neg (.var 0)
def neg_as_cmulR : CE := .mul (.neg (.ofQ 1)) (.var 0)

theorem neg_as_cmul (a : C) : Eqv (-a) (-ofR (R.ofQ 1) * a) := by
  have e : Eqv (neg_as_cmulL.toC [a]) (neg_as_cmulR.toC [a]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

theorem fdn_neg (n : Nat) (g : Nat → C) (x : Nat) : Eqv (fdn n (fun y => -g y) x) (-fdn n g x) :=
  eqv_trans (fdn_congr n (fun y => neg_as_cmul (g y)) x)
    (eqv_trans (fdn_cmul n _ g x) (eqv_symm (neg_as_cmul _)))

/-- **`Δⁿ⁺¹g(x) = Δⁿg(x+1) − Δⁿg(x)`.** -/
theorem fdn_succR (n : Nat) (g : Nat → C) (x : Nat) :
    Eqv (fdn (n + 1) g x) (fdn n g (x + 1) + -fdn n g x) := by
  show Eqv (fdn n (fun y => g (y + 1) + -g y) x) _
  refine eqv_trans (fdn_add n _ _ x) (add_respects ?_ (fdn_neg n g x))
  rw [fdn_shift]; exact eqv_refl _

theorem fdn_esum (n : Nat) (h : Nat → Nat → C) (x : Nat) :
    ∀ N, Eqv (fdn n (fun k => esum (fun m => h m k) N) x) (esum (fun m => fdn n (h m) x) N)
  | 0 => fdn_zero n x
  | N + 1 => eqv_trans (fdn_add n _ _ x) (add_respects (fdn_esum n h x N) (eqv_refl _))

/-! ## On powers -/

/-- `k` as a complex number. -/
abbrev kN (k : Nat) : C := ofR (R.ofQ (qn k))

theorem kN_succ (y : Nat) : Eqv (kN (y + 1)) (kN y + ofR (R.ofQ 1)) :=
  ⟨RE.eqv [] (e1 := .const (qn (y + 1))) (e2 := .add (.const (qn y)) (.const 1)) fun _ =>
      show Q.Eqv (qn (y + 1)) (qn y + 1) by pring,
   RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun _ => show Q.Eqv 0 (0 + 0) by pring⟩

def mulk_algL : CE := .add (.mul (.add (.var 0) (.ofQ 1)) (.var 1)) (.neg (.mul (.var 0) (.var 2)))
def mulk_algR : CE := .add (.mul (.var 0) (.add (.var 1) (.neg (.var 2)))) (.var 1)

theorem mulk_alg (k a b : C) :
    Eqv ((k + ofR (R.ofQ 1)) * a + -(k * b)) (k * (a + -b) + a) := by
  have e : Eqv (mulk_algL.toC [k, a, b]) (mulk_algR.toC [k, a, b]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

/-- `Δ(k·g)(y) = k·Δg(y) + g(y+1)`. -/
theorem fdf_mulk (g : Nat → C) (y : Nat) :
    Eqv (fdf (fun k => kN k * g k) y) (kN y * fdf g y + g (y + 1)) :=
  eqv_trans (add_respects (mul_respects (kN_succ y) (eqv_refl _)) (eqv_refl _)) (mulk_alg _ _ _)

def kmul_algL : CE := .add (.mul (.var 0) (.var 1)) (.var 1)
def kmul_algR : CE := .mul (.add (.var 0) (.ofQ 1)) (.var 1)

theorem kmul_alg (d : Nat) (L : C) : Eqv (kN (d + 1) * L + L) (kN (d + 1 + 1) * L) := by
  have e : Eqv (kmul_algL.toC [kN (d + 1), L]) (kmul_algR.toC [kN (d + 1), L]) :=
    CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact eqv_trans e (mul_respects (eqv_symm (kN_succ (d + 1))) (eqv_refl L))

def kmul0_algL : CE := .add (.mul (.var 0) (.ofQ 0)) (.var 1)
def kmul0_algR : CE := .mul (.ofQ (qn 1)) (.var 1)

theorem kmul0_alg (k L : C) (z : C) (hz : Eqv z (ofR (R.ofQ 0))) : Eqv (k * z + L) (kN 1 * L) := by
  have e : Eqv (kmul0_algL.toC [k, L]) (kmul0_algR.toC [k, L]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact eqv_trans (add_respects (mul_respects (eqv_refl k) hz) (eqv_refl L)) e

/-- **If `Δᵈg ≡ L` then `Δᵈ⁺¹(k·g) ≡ (d+1)L`.** -/
theorem fdn_mulk : ∀ (d : Nat) (g : Nat → C) (L : C), (∀ x, Eqv (fdn d g x) L) →
    ∀ x, Eqv (fdn (d + 1) (fun k => kN k * g k) x) (kN (d + 1) * L)
  | 0, g, L, h, x => by
    show Eqv (fdf (fun k => kN k * g k) x) _
    have hz : Eqv (fdf g x) (ofR (R.ofQ 0)) := eqv_trans (add_respects (h (x + 1)) (neg_respects (h x))) (add_neg L)
    exact eqv_trans (fdf_mulk g x) (eqv_trans (add_respects (eqv_refl _) (h (x + 1))) (kmul0_alg _ _ _ hz))
  | d + 1, g, L, h, x => by
    show Eqv (fdn (d + 1) (fdf (fun k => kN k * g k)) x) _
    have h1 := fdn_congr (d + 1) (fdf_mulk g) x
    have h2 := fdn_add (d + 1) (fun y => kN y * fdf g y) (fun y => g (y + 1)) x
    have h3 := fdn_mulk d (fdf g) L h x
    have h4 : fdn (d + 1) (fun y => g (y + 1)) x = fdn (d + 1) g (x + 1) := fdn_shift _ _ _
    exact eqv_trans h1 (eqv_trans h2 (eqv_trans (add_respects h3 (by rw [h4]; exact h (x + 1))) (kmul_alg d L)))

/-- `k ↦ kᵐ`. -/
abbrev pwk (m : Nat) (k : Nat) : C := pow (kN k) m

theorem fact_alg (m : Nat) : Eqv (kN (m + 1) * ofR (R.ofQ (qn (fact m)))) (ofR (R.ofQ (qn (fact (m + 1))))) :=
  ⟨RE.eqv [] (e1 := .add (.mul (.const (qn (m + 1))) (.const (qn (fact m)))) (.neg (.mul (.const 0) (.const 0))))
      (e2 := .const (qn (fact (m + 1)))) fun _ => by
        show Q.Eqv (qn (m + 1) * qn (fact m) + -(0 * 0)) (qn ((m + 1) * fact m))
        generalize fact m = F; pring,
   RE.eqv [] (e1 := .add (.mul (.const (qn (m + 1))) (.const 0)) (.mul (.const 0) (.const (qn (fact m)))))
      (e2 := .const 0) fun _ => by
        show Q.Eqv (qn (m + 1) * 0 + 0 * qn (fact m)) 0
        generalize fact m = F; pring⟩

/-- **`Δᵐ(kᵐ) = m!`.** -/
theorem fdn_pow_top : ∀ (m x : Nat), Eqv (fdn m (pwk m) x) (ofR (R.ofQ (qn (fact m))))
  | 0, _ => ⟨RE.eqv [] (e1 := .const 1) (e2 := .const (qn 1)) fun _ => show Q.Eqv 1 (qn 1) by decide, R.eqv_refl _⟩
  | m + 1, x => eqv_trans (fdn_congr (m + 1) (fun k => mul_comm' (pow (kN k) m) (kN k)) x)
      (eqv_trans (fdn_mulk m (pwk m) _ (fdn_pow_top m) x) (fact_alg m))

theorem fdn_zero_up {g : Nat → C} {n : Nat} (h : ∀ x, Eqv (fdn n g x) (ofR (R.ofQ 0))) :
    ∀ r x, Eqv (fdn (n + r) g x) (ofR (R.ofQ 0))
  | 0, x => h x
  | r + 1, x => eqv_trans (fdn_succR (n + r) g x) (eqv_trans (add_respects (fdn_zero_up h r (x + 1))
      (neg_respects (fdn_zero_up h r x))) (add_neg _))

/-- **`Δⁿ(kᵐ) = 0` for `n > m`.** -/
theorem fdn_pow_low {m n : Nat} (hmn : m < n) (x : Nat) : Eqv (fdn n (pwk m) x) (ofR (R.ofQ 0)) := by
  have h1 : ∀ x, Eqv (fdn (m + 1) (pwk m) x) (ofR (R.ofQ 0)) := fun x =>
    eqv_trans (fdn_succR m _ x) (eqv_trans (add_respects (fdn_pow_top m (x + 1)) (neg_respects (fdn_pow_top m x)))
      (add_neg _))
  have := fdn_zero_up h1 (n - (m + 1)) x
  rw [TDLean.Factor.Pure.add_sub_of_le' hmn] at this
  exact this

/-- **`|Δⁿg(x)| ≤ 2ⁿ B`** when `|g| ≤ B` on `[x, x+n]`. -/
theorem fdn_bd (g : Nat → C) {B : R} : ∀ (n x : Nat), (∀ k, x ≤ k → k ≤ x + n → R.Le (n1 (g k)) B) →
    R.Le (n1 (fdn n g x)) (R.ofQ (qn (2 ^ n)) * B)
  | 0, x, h => R.le_trans (h x (Nat.le_refl _) (Nat.le_refl _)) (R.le_of_eqv (RE.eqv [B] (e1 := .var 0)
      (e2 := .mul (.const (qn (2 ^ 0))) (.var 0)) fun v => by
        show Q.Eqv (v 0) (qn 1 * v 0)
        generalize v 0 = b; pring))
  | n + 1, x, h => by
    have e : x + 1 + n = x + (n + 1) := by nring
    have a := fdn_bd g n (x + 1) fun k h1 h2 => h k (Nat.le_of_lt h1) (by rw [← e]; exact h2)
    have b := fdn_bd g n x fun k h1 h2 => h k h1 (Nat.le_trans h2 (Nat.le_succ _))
    refine R.le_trans (R.le_of_eqv (n1_respects (fdn_succR n g x))) (R.le_trans (n1_add_le _ _)
      (R.le_trans (R.add_le_add a (R.le_of_eqv_of_le (n1_neg _) b)) (R.le_of_eqv ?_)))
    exact RE.eqv [B] (e1 := .add (.mul (.const (qn (2 ^ n))) (.var 0)) (.mul (.const (qn (2 ^ n))) (.var 0)))
      (e2 := .mul (.const (qn (2 ^ (n + 1)))) (.var 0)) fun v => by
        show Q.Eqv (qn (2 ^ n) * v 0 + qn (2 ^ n) * v 0) (qn (2 ^ n * 2) * v 0)
        generalize v 0 = b; generalize 2 ^ n = P; pring

end C

end TDLean.PureReal

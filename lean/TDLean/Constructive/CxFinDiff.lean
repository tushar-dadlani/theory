/-
  TDLean.Constructive.CxFinDiff -- **finite differences of complex sequences**: `Δg(k) = g(k+1) − g(k)`
  and `Δⁿ` (`Cx.fdn`), linear (`Cx.fdn_add`, `Cx.fdn_cmul`, `Cx.fdn_esum`), commuting with shifts, with
  `|Δⁿg(x)| ≤ 2ⁿ max|g|` on `[x, x+n]` (`Cx.fdn_bd`). On powers, without binomial sums: from
  `Δ(k·g) = k·Δg + g(·+1)`, if `Δᵈg` is a constant `L` then `Δᵈ⁺¹(k·g)` is `(d+1)L` (`Cx.fdn_mulk`),
  so **`Δᵐ(kᵐ) = m!`** and **`Δⁿ(kᵐ) = 0` for `n > m`** (`Cx.fdn_pow_top`, `Cx.fdn_pow_low`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxExactIVT

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `Δg(k) = g(k+1) − g(k)`. -/
def fdf (g : Nat → Cx) : Nat → Cx := fun x => g (x + 1) + -g x

/-- `Δⁿ g`. -/
def fdn : Nat → (Nat → Cx) → Nat → Cx
  | 0, g => g
  | n + 1, g => fdn n (fdf g)

theorem fdn_congr : ∀ (n : Nat) {g g' : Nat → Cx}, (∀ x, Eqv (g x) (g' x)) → ∀ x, Eqv (fdn n g x) (fdn n g' x)
  | 0, _, _, h, x => h x
  | n + 1, _, _, h, x => fdn_congr n (fun y => add_respects (h (y + 1)) (neg_respects (h y))) x

theorem add_neg_alg (a b c d : Cx) : Eqv ((a + c) + -(b + d)) ((a + -b) + (c + -d)) :=
  ⟨RE.eqv [a.re, b.re, c.re, d.re] (e1 := .add (.add (.var 0) (.var 2)) (.neg (.add (.var 1) (.var 3))))
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 2) (.neg (.var 3)))) fun v => by qring,
   RE.eqv [a.im, b.im, c.im, d.im] (e1 := .add (.add (.var 0) (.var 2)) (.neg (.add (.var 1) (.var 3))))
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 2) (.neg (.var 3)))) fun v => by qring⟩

theorem fdn_add : ∀ (n : Nat) (g h : Nat → Cx) (x : Nat),
    Eqv (fdn n (fun y => g y + h y) x) (fdn n g x + fdn n h x)
  | 0, _, _, _ => eqv_refl _
  | n + 1, g, h, x => eqv_trans (fdn_congr n (fun y => add_neg_alg (g (y + 1)) (g y) (h (y + 1)) (h y)) x)
      (fdn_add n (fdf g) (fdf h) x)

theorem cmul_sub_alg (c a b : Cx) : Eqv (c * a + -(c * b)) (c * (a + -b)) :=
  ⟨RE.eqv [c.re, c.im, a.re, a.im, b.re, b.im]
      (e1 := .add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))
        (.neg (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))))
      (e2 := .add (.mul (.var 0) (.add (.var 2) (.neg (.var 4)))) (.neg (.mul (.var 1) (.add (.var 3) (.neg (.var 5))))))
      fun v => by qring,
   RE.eqv [c.re, c.im, a.re, a.im, b.re, b.im]
      (e1 := .add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))
        (.neg (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))))
      (e2 := .add (.mul (.var 0) (.add (.var 3) (.neg (.var 5)))) (.mul (.var 1) (.add (.var 2) (.neg (.var 4)))))
      fun v => by qring⟩

theorem fdn_cmul : ∀ (n : Nat) (c : Cx) (g : Nat → Cx) (x : Nat),
    Eqv (fdn n (fun y => c * g y) x) (c * fdn n g x)
  | 0, _, _, _ => eqv_refl _
  | n + 1, c, g, x => eqv_trans (fdn_congr n (fun y => cmul_sub_alg c (g (y + 1)) (g y)) x) (fdn_cmul n c (fdf g) x)

/-- `Δⁿ` commutes with the shift. -/
theorem fdn_shift : ∀ (n : Nat) (g : Nat → Cx) (x : Nat), fdn n (fun y => g (y + 1)) x = fdn n g (x + 1)
  | 0, _, _ => rfl
  | n + 1, g, x => fdn_shift n (fdf g) x

theorem fdn_zero : ∀ (n : Nat) (x : Nat), Eqv (fdn n (fun _ => ofR (R.ofQ 0)) x) (ofR (R.ofQ 0))
  | 0, _ => eqv_refl _
  | n + 1, x => eqv_trans (fdn_congr n (fun _ => add_neg _) x) (fdn_zero n x)

theorem neg_as_cmul (a : Cx) : Eqv (-a) (-ofR (R.ofQ 1) * a) :=
  ⟨RE.eqv [a.re, a.im] (e1 := .neg (.var 0))
      (e2 := .add (.mul (.neg (.const 1)) (.var 0)) (.neg (.mul (.neg (.const 0)) (.var 1)))) fun v => by qringc,
   RE.eqv [a.re, a.im] (e1 := .neg (.var 1))
      (e2 := .add (.mul (.neg (.const 1)) (.var 1)) (.mul (.neg (.const 0)) (.var 0))) fun v => by qringc⟩

theorem fdn_neg (n : Nat) (g : Nat → Cx) (x : Nat) : Eqv (fdn n (fun y => -g y) x) (-fdn n g x) :=
  eqv_trans (fdn_congr n (fun y => neg_as_cmul (g y)) x)
    (eqv_trans (fdn_cmul n _ g x) (eqv_symm (neg_as_cmul _)))

/-- **`Δⁿ⁺¹g(x) = Δⁿg(x+1) − Δⁿg(x)`.** -/
theorem fdn_succR (n : Nat) (g : Nat → Cx) (x : Nat) :
    Eqv (fdn (n + 1) g x) (fdn n g (x + 1) + -fdn n g x) := by
  show Eqv (fdn n (fun y => g (y + 1) + -g y) x) _
  refine eqv_trans (fdn_add n _ _ x) (add_respects ?_ (fdn_neg n g x))
  rw [fdn_shift]; exact eqv_refl _

theorem fdn_esum (n : Nat) (h : Nat → Nat → Cx) (x : Nat) :
    ∀ N, Eqv (fdn n (fun k => esum (fun m => h m k) N) x) (esum (fun m => fdn n (h m) x) N)
  | 0 => fdn_zero n x
  | N + 1 => eqv_trans (fdn_add n _ _ x) (add_respects (fdn_esum n h x N) (eqv_refl _))

/-! ## On powers -/

/-- `k` as a complex number. -/
abbrev kN (k : Nat) : Cx := ofR (R.ofQ (mq k))

theorem kN_succ (y : Nat) : Eqv (kN (y + 1)) (kN y + ofR (R.ofQ 1)) :=
  ⟨RE.eqv [] (e1 := .const (mq (y + 1))) (e2 := .add (.const (mq y)) (.const 1)) fun v => by qr2,
   RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun v => by qr2⟩

theorem mulk_alg (k a b : Cx) :
    Eqv ((k + ofR (R.ofQ 1)) * a + -(k * b)) (k * (a + -b) + a) :=
  ⟨RE.eqv [k.re, k.im, a.re, a.im, b.re, b.im]
      (e1 := .add (.add (.mul (.add (.var 0) (.const 1)) (.var 2)) (.neg (.mul (.add (.var 1) (.const 0)) (.var 3))))
        (.neg (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5))))))
      (e2 := .add (.add (.mul (.var 0) (.add (.var 2) (.neg (.var 4)))) (.neg (.mul (.var 1) (.add (.var 3) (.neg (.var 5))))))
        (.var 2)) fun v => by qringc,
   RE.eqv [k.re, k.im, a.re, a.im, b.re, b.im]
      (e1 := .add (.add (.mul (.add (.var 0) (.const 1)) (.var 3)) (.mul (.add (.var 1) (.const 0)) (.var 2)))
        (.neg (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))))
      (e2 := .add (.add (.mul (.var 0) (.add (.var 3) (.neg (.var 5)))) (.mul (.var 1) (.add (.var 2) (.neg (.var 4)))))
        (.var 3)) fun v => by qringc⟩

/-- `Δ(k·g)(y) = k·Δg(y) + g(y+1)`. -/
theorem fdf_mulk (g : Nat → Cx) (y : Nat) :
    Eqv (fdf (fun k => kN k * g k) y) (kN y * fdf g y + g (y + 1)) :=
  eqv_trans (add_respects (mul_respects (kN_succ y) (eqv_refl _)) (eqv_refl _)) (mulk_alg _ _ _)

theorem kmul_alg (d : Nat) (L : Cx) : Eqv (kN (d + 1) * L + L) (kN (d + 1 + 1) * L) :=
  ⟨RE.eqv [L.re, L.im] (e1 := .add (.add (.mul (.const (mq (d + 1))) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.var 0))
      (e2 := .add (.mul (.const (mq (d + 1 + 1))) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) fun v => by qr2,
   RE.eqv [L.re, L.im] (e1 := .add (.add (.mul (.const (mq (d + 1))) (.var 1)) (.mul (.const 0) (.var 0))) (.var 1))
      (e2 := .add (.mul (.const (mq (d + 1 + 1))) (.var 1)) (.mul (.const 0) (.var 0))) fun v => by qr2⟩

theorem kmul0_alg (k L : Cx) (z : Cx) (hz : Eqv z (ofR (R.ofQ 0))) : Eqv (k * z + L) (kN 1 * L) :=
  ⟨RE.eqv [k.re, k.im, z.re, z.im, L.re, L.im]
      (e1 := .add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4))
      (e2 := .add (.add (.mul (.const 1) (.var 4)) (.neg (.mul (.const 0) (.var 5))))
        (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))) fun v => by qr2,
   RE.eqv [k.re, k.im, z.re, z.im, L.re, L.im]
      (e1 := .add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5))
      (e2 := .add (.add (.mul (.const 1) (.var 5)) (.mul (.const 0) (.var 4)))
        (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))) fun v => by qr2⟩ |>
  fun e => eqv_trans e (eqv_trans (add_respects (eqv_refl _) (eqv_trans (mul_respects (eqv_refl k) hz)
    (⟨RE.eqv [k.re, k.im] (e1 := .add (.mul (.var 0) (.const 0)) (.neg (.mul (.var 1) (.const 0))))
        (e2 := .const 0) fun v => by qringc,
      RE.eqv [k.re, k.im] (e1 := .add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 0)))
        (e2 := .const 0) fun v => by qringc⟩ : Eqv (k * ofR (R.ofQ 0)) (ofR (R.ofQ 0))))) (cz_eqv _ |> eqv_symm))

/-- **If `Δᵈg ≡ L` then `Δᵈ⁺¹(k·g) ≡ (d+1)L`.** -/
theorem fdn_mulk : ∀ (d : Nat) (g : Nat → Cx) (L : Cx), (∀ x, Eqv (fdn d g x) L) →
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
abbrev pwk (m : Nat) (k : Nat) : Cx := pow (kN k) m

theorem fact_alg (m : Nat) : Eqv (kN (m + 1) * ofR (R.ofQ (mq (fact m)))) (ofR (R.ofQ (mq (fact (m + 1))))) :=
  ⟨RE.eqv [] (e1 := .add (.mul (.const (mq (m + 1))) (.const (mq (fact m)))) (.neg (.mul (.const 0) (.const 0))))
      (e2 := .const (mq (fact (m + 1)))) fun v => by simp only [fact]; qr2,
   RE.eqv [] (e1 := .add (.mul (.const (mq (m + 1))) (.const 0)) (.mul (.const 0) (.const (mq (fact m)))))
      (e2 := .const 0) fun v => by qr2⟩

/-- **`Δᵐ(kᵐ) = m!`.** -/
theorem fdn_pow_top : ∀ (m x : Nat), Eqv (fdn m (pwk m) x) (ofR (R.ofQ (mq (fact m))))
  | 0, _ => ⟨RE.eqv [] (e1 := .const 1) (e2 := .const (mq 1)) fun v => by qr2, R.eqv_refl _⟩
  | m + 1, x => eqv_trans (fdn_congr (m + 1) (fun k => mul_comm' (pow (kN k) m) (kN k)) x)
      (eqv_trans (fdn_mulk m (pwk m) _ (fdn_pow_top m) x) (fact_alg m))

theorem fdn_zero_up {g : Nat → Cx} {n : Nat} (h : ∀ x, Eqv (fdn n g x) (ofR (R.ofQ 0))) :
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
  rwa [show m + 1 + (n - (m + 1)) = n by omega] at this

/-- **`|Δⁿg(x)| ≤ 2ⁿ B`** when `|g| ≤ B` on `[x, x+n]`. -/
theorem fdn_bd (g : Nat → Cx) {B : R} : ∀ (n x : Nat), (∀ k, x ≤ k → k ≤ x + n → R.Le (norm (g k)) B) →
    R.Le (norm (fdn n g x)) (R.ofQ (mq (2 ^ n)) * B)
  | 0, x, h => R.le_trans (h x (Nat.le_refl _) (Nat.le_refl _)) (R.le_of_eqv (RE.eqv [B] (e1 := .var 0)
      (e2 := .mul (.const (mq (2 ^ 0))) (.var 0)) fun v => by simp only [Nat.pow_zero]; qr2))
  | n + 1, x, h => by
    have a := fdn_bd g n (x + 1) fun k h1 h2 => h k (by omega) (by omega)
    have b := fdn_bd g n x fun k h1 h2 => h k h1 (by omega)
    refine R.le_trans (R.le_of_eqv (norm_respects (fdn_succR n g x))) (R.le_trans (norm_add_le _ _)
      (R.le_trans (R.add_le_add a (R.le_of_eqv_of_le (norm_neg _) b)) (R.le_of_eqv ?_)))
    exact RE.eqv [B] (e1 := .add (.mul (.const (mq (2 ^ n))) (.var 0)) (.mul (.const (mq (2 ^ n))) (.var 0)))
      (e2 := .mul (.const (mq (2 ^ (n + 1)))) (.var 0)) fun v => by simp only [Nat.pow_succ]; qr2

end Cx

end TDLean.Constructive

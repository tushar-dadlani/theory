/-
  TDLean.Constructive.CxBSD41Four4 -- **BSD rank 2, `y² = x³ − 1681x`: the Fourier transform of `T41` through the
  small tables, and symmetrisation**, choice-free.

  * **`Cx.That_val41`**: given the table checks mod 41 (`RhOK41`), for all `k, l`
    `T̂(k,l) = Σ_{r,s<164} T41(r,s) e((kr + ls)/164) = Thr41(k,l) + Thi41(k,l)·i`, with
    `Thr41 = P̂re·R̂`, `Thi41 = P̂im·R̂` (`P̂` by fibres mod 4, `R̂ = 41·χ₄₁(k² + l²)` from `Cx.rh41_all`):
    the CRT split `e(n/164) = e(n/4)e(31n/41)` and the product form of `Σ_{r,s<164}` (`Cx.crt_prod41`);
  * **`Cx.symFour41`**: for `O` odd and `E` even on `ℤ/164` (`O(164−k) = −O(k)`, `O(0) = 0`, `E(164−l) = E(l)`),
    `Σ_{k,l<164} A(k,l) O_k E_l = Σ_{k,l<164} B(k,l) O_k E_l` once `A(k,l) − A(−k,l) + A(k,−l) − A(−k,−l) = 4B(k,l)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBSD41Four1

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## `T̂` through the small tables -/

theorem mredA41 (k r : Nat) : (k * r) % 4 = (k * (r % 4)) % 4 := by
  rw [Nat.mul_mod_mod]

theorem mredB41 (k r : Nat) : (31 * (k * r)) % 41 = (31 * (k % 41) * (r % 41)) % 41 := by
  rw [← Nat.mul_mod_mod, Nat.mul_mod k r, Nat.mul_mod_mod, Nat.mul_assoc]

/-- The transposed primary indicator. -/
def P41t (u v : Nat) : Int := P41 v u

/-- A `4 × 4` table read mod 4. -/
def gt41 (L : List (List Int)) (a b : Nat) : Int := (L.getD (a % 4) []).getD (b % 4) 0

/-- `Re Σ p(u,u') i^{ku + lu'}` for `p = P41`, `P41t`, and the imaginary parts. -/
def PreA41 : List (List Int) := [[2, 0, 2, 0], [0, 0, 0, 0], [-2, 0, -2, 0], [0, 0, 0, 0]]
def PimA41 : List (List Int) := [[0, 0, 0, 0], [0, 2, 0, 2], [0, 0, 0, 0], [0, -2, 0, -2]]
def PreB41 : List (List Int) := [[2, 0, -2, 0], [0, 0, 0, 0], [2, 0, -2, 0], [0, 0, 0, 0]]
def PimB41 : List (List Int) := [[0, 0, 0, 0], [0, 2, 0, -2], [0, 0, 0, 0], [0, 2, 0, -2]]

theorem sg4_mod41 (k l : Nat) : sg4_41 k l = sg4_41 (k % 4) (l % 4) := by
  funext n
  unfold sg4_41
  rw [Nat.add_mod, Nat.add_mod ((k % 4) * _), Nat.mod_mul_mod, Nat.mod_mul_mod]

theorem ptab_ok41 : ∀ a, a < 4 → ∀ b, b < 4 →
    (Pre41 P41 a b = gt41 PreA41 a b ∧ Pim41 P41 a b = gt41 PimA41 a b) ∧
      (Pre41 P41t a b = gt41 PreB41 a b ∧ Pim41 P41t a b = gt41 PimB41 a b) := by decide +kernel

theorem ptab41 (k l : Nat) :
    (Pre41 P41 k l = gt41 PreA41 k l ∧ Pim41 P41 k l = gt41 PimA41 k l) ∧
      (Pre41 P41t k l = gt41 PreB41 k l ∧ Pim41 P41t k l = gt41 PimB41 k l) := by
  have h := ptab_ok41 (k % 4) (Nat.mod_lt _ (by decide)) (l % 4) (Nat.mod_lt _ (by decide))
  have e : ∀ L : List (List Int), gt41 L (k % 4) (l % 4) = gt41 L k l := fun L => by
    unfold gt41; rw [Nat.mod_mod, Nat.mod_mod]
  unfold Pre41 Pim41 at h ⊢
  rw [← sg4_mod41] at h
  rw [e, e, e, e] at h
  exact h

/-- `Re T̂(k,l)`. -/
def Thr41 (k l : Nat) : Int := gt41 PreA41 k l * Rh41 (k % 41) (l % 41)

/-- `Im T̂(k,l)`. -/
def Thi41 (k l : Nat) : Int := gt41 PimA41 k l * Rh41 (k % 41) (l % 41)

/-- The mod-4 factor of the summand. -/
abbrev fA41 (p : Nat → Nat → Int) (k l u u' : Nat) : Cx := ofZ (p u u') * (eQ 3 ((k * u) % 4) * eQ 3 ((l * u') % 4))

/-- The mod-41 factor of the summand. -/
abbrev fB41 (q : Nat → Nat → Int) (k l v v' : Nat) : Cx :=
  ofZ (q v v') * (eQ 40 ((31 * (k % 41) * v) % 41) * eQ 40 ((31 * (l % 41) * v') % 41))

theorem summ_alg41 (A1 B1 x1 y1 x2 y2 : Cx) :
    Eqv ((A1 * B1) * ((x1 * y1) * (x2 * y2))) ((A1 * (x1 * x2)) * (B1 * (y1 * y2))) :=
  CE.eqv [A1, B1, x1, y1, x2, y2]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.mul (.var 2) (.var 3)) (.mul (.var 4) (.var 5))))
    (e2 := .mul (.mul (.var 0) (.mul (.var 2) (.var 4))) (.mul (.var 1) (.mul (.var 3) (.var 5))))
    (fun v => by cering) (fun v => by cering)

/-- The summand of `T̂(k,l)` in CRT form. -/
theorem summ41 (k l r s : Nat) :
    Eqv (ofZ (T41 r s) * (eQ 163 (k * r) * eQ 163 (l * s)))
      (fA41 P41 k l (r % 4) (s % 4) * fB41 C41 k l (r % 41) (s % 41)) := by
  have e1 := eQ164_split41 (k * r)
  have e2 := eQ164_split41 (l * s)
  rw [mredA41, mredB41] at e1
  rw [mredA41, mredB41] at e2
  refine eqv_trans (mul_respects ?_ (mul_respects e1 e2)) (summ_alg41 _ _ _ _ _ _)
  unfold T41
  exact ofZ_mul _ _

theorem val_alg41 (pr pi R1 : Int) :
    Eqv ((ofZ pr + ofZ pi * I) * ofZ R1) (ofZ (pr * R1) + ofZ (pi * R1) * I) := by
  refine eqv_trans ?_ (eqv_symm (add_respects (ofZ_mul _ _) (mul_respects (ofZ_mul _ _) (eqv_refl _))))
  exact CE.eqv [ofZ pr, ofZ pi, ofZ R1, I]
    (e1 := .mul (.add (.var 0) (.mul (.var 1) (.var 3))) (.var 2))
    (e2 := .add (.mul (.var 0) (.var 2)) (.mul (.mul (.var 1) (.var 2)) (.var 3)))
    (fun v => by cering) (fun v => by cering)

/-- **`T̂(k,l) = Thr41(k,l) + Thi41(k,l)·i`**, given the fibre checks mod 41. -/
theorem That_val41 (hR : ∀ k, k < 41 → ∀ l, l < 41 → RhOK41 C41 k l) (k l : Nat) :
    Eqv (esum (fun r => esum (fun s => ofZ (T41 r s) * (eQ 163 (k * r) * eQ 163 (l * s))) 164) 164)
      (ofZ (Thr41 k l) + ofZ (Thi41 k l) * I) := by
  have hk : k % 41 < 41 := Nat.mod_lt _ (by decide)
  have hl : l % 41 < 41 := Nat.mod_lt _ (by decide)
  refine eqv_trans (esum_respects' fun r _ => esum_respects' fun s _ => summ41 k l r s) ?_
  refine eqv_trans (crt_prod41 (fA41 P41 k l) (fB41 C41 k l)) ?_
  refine eqv_trans (mul_respects (phat41 P41 k l) (rhat_tab41 C41 _ _ (hR _ hk _ hl))) ?_
  have v := val_alg41 (Pre41 P41 k l) (Pim41 P41 k l) (Rh41 (k % 41) (l % 41))
  have t := ptab41 k l
  rw [t.1.1, t.1.2] at v
  rw [t.1.1, t.1.2]
  exact v

/-! ## Symmetrisation -/

/-- `−k mod 164`. -/
def ng41 (k : Nat) : Nat := (164 - k) % 164

theorem esum_ng41 (f : Nat → Cx) : Eqv (esum f 164) (esum (fun k => f (ng41 k)) 164) := by
  refine eqv_trans (esum_shift1 f 163) (eqv_trans (add_respects (eqv_refl _) (esum_rev 163 (fun i => f (i + 1)))) ?_)
  refine eqv_symm (eqv_trans (esum_shift1 _ 163) (add_respects (eqv_refl _) (esum_respects' fun i hi => ?_)))
  show Eqv (f (ng41 (i + 1))) (f (163 - 1 - i + 1))
  rw [show ng41 (i + 1) = 163 - 1 - i + 1 by unfold ng41; omega]
  exact eqv_refl _

section
variable (O E : Nat → Cx)

/-- `Σ_{k,l<164} A(k,l) O_k E_l`. -/
def Ssum41 (A : Nat → Nat → Int) : Cx := esum (fun k => esum (fun l => ofZ (A k l) * (O k * E l)) 164) 164

theorem Ssum_resp41 {A B : Nat → Nat → Int} (h : ∀ k, k < 164 → ∀ l, l < 164 → A k l = B k l) :
    Eqv (Ssum41 O E A) (Ssum41 O E B) :=
  esum_respects' fun k hk => esum_respects' fun l hl => by rw [h k hk l hl]; exact eqv_refl _

theorem Ssum_add41 (A B : Nat → Nat → Int) :
    Eqv (Ssum41 O E A + Ssum41 O E B) (Ssum41 O E (fun k l => A k l + B k l)) :=
  eqv_symm (eqv_trans (esum_respects' fun k _ => esum_ofZ_add (A k) (B k) (fun l => O k * E l) 164)
    (esum_add2 _ _ 164))

theorem neg_alg41 (a o e o' : Cx) (h : Eqv o' (-o)) : Eqv (a * (o' * e)) (-a * (o * e)) :=
  eqv_trans (mul_respects (eqv_refl _) (mul_respects h (eqv_refl _)))
    (CE.eqv [a, o, e] (e1 := .mul (.var 0) (.mul (.neg (.var 1)) (.var 2))) (e2 := .mul (.neg (.var 0)) (.mul (.var 1) (.var 2)))
      (fun v => by cering) (fun v => by cering))

theorem Ssum_odd41 (hO : ∀ k, k < 164 → Eqv (O (ng41 k)) (-O k)) (A : Nat → Nat → Int) :
    Eqv (Ssum41 O E A) (Ssum41 O E (fun k l => -A (ng41 k) l)) :=
  eqv_trans (esum_ng41 _) (esum_respects' fun k hk => esum_respects' fun l _ =>
    eqv_trans (neg_alg41 _ _ _ _ (hO k hk)) (mul_respects (eqv_symm (ofZ_negE _)) (eqv_refl _)))

theorem Ssum_even41 (hE : ∀ l, l < 164 → Eqv (E (ng41 l)) (E l)) (A : Nat → Nat → Int) :
    Eqv (Ssum41 O E A) (Ssum41 O E (fun k l => A k (ng41 l))) :=
  esum_respects' fun k _ => eqv_trans (esum_ng41 _) (esum_respects' fun l hl =>
    mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (hE l hl)))

theorem quarter_alg41 (x y : Cx) (h : Eqv (((x + x) + x) + x) (((y + y) + y) + y)) : Eqv x y :=
  eqv_trans (CE.eqv [x] (e1 := .var 0) (e2 := .mul (.const (invSucc 3)) (.add (.add (.add (.var 0) (.var 0)) (.var 0)) (.var 0)))
    (fun v => by cering) (fun v => by cering)) (eqv_trans (mul_respects (eqv_refl _) h)
    (CE.eqv [y] (e2 := .var 0) (e1 := .mul (.const (invSucc 3)) (.add (.add (.add (.var 0) (.var 0)) (.var 0)) (.var 0)))
    (fun v => by cering) (fun v => by cering)))

/-- **Symmetrisation**: for `O` odd and `E` even mod 164, `Σ A O E = Σ B O E` when the `(odd, even)` part of `A` is `B`. -/
theorem symFour41 (hO : ∀ k, k < 164 → Eqv (O (ng41 k)) (-O k)) (hE : ∀ l, l < 164 → Eqv (E (ng41 l)) (E l))
    (A B : Nat → Nat → Int)
    (h : ∀ k, k < 164 → ∀ l, l < 164 →
      ((A k l + -A (ng41 k) l) + A k (ng41 l)) + -A (ng41 k) (ng41 l) = ((B k l + B k l) + B k l) + B k l) :
    Eqv (Ssum41 O E A) (Ssum41 O E B) := by
  refine quarter_alg41 _ _ ?_
  have h1 := Ssum_odd41 O E hO A
  have h2 := Ssum_even41 O E hE A
  have h3 := eqv_trans h1 (Ssum_even41 O E hE (fun k l => -A (ng41 k) l))
  refine eqv_trans (add_respects (add_respects (add_respects (eqv_refl _) h1) h2) h3) ?_
  refine eqv_trans (add_respects (add_respects (Ssum_add41 O E _ _) (eqv_refl _)) (eqv_refl _)) ?_
  refine eqv_trans (add_respects (Ssum_add41 O E _ _) (eqv_refl _)) ?_
  refine eqv_trans (Ssum_add41 O E _ _) ?_
  refine eqv_trans (Ssum_resp41 O E h) ?_
  refine eqv_symm (eqv_trans (add_respects (add_respects (Ssum_add41 O E _ _) (eqv_refl _)) (eqv_refl _)) ?_)
  exact eqv_trans (add_respects (Ssum_add41 O E _ _) (eqv_refl _)) (Ssum_add41 O E _ _)

end
end Cx

end TDLean.Constructive

/-
  TDLean.Constructive.CxBSD17Four4 -- **BSD rank 2, `y² = x³ − 17x`: the Fourier transform of `T17` through the
  small tables, and symmetrisation**, choice-free.

  * **`Cx.That_val17`**: given the table checks mod 17 (`RhOK17`), for all `k, l`
    `T̂(k,l) = Σ_{r,s<68} T17(r,s) e((kr + ls)/68) = Thr17(k,l) + Thi17(k,l)·i`, with
    `Thr17 = P̂re·R̂r − P̂re'·R̂i`, `Thi17 = P̂im·R̂r − P̂im'·R̂i` (`P̂` by fibres mod 4, `R̂` from the literal tables):
    the CRT split `e(n/68) = e(n/4)e(13n/17)` and the product form of `Σ_{r,s<68}` (`Cx.crt_prod17`);
  * **`Cx.symFour17`**: for `O` odd and `E` even on `ℤ/68` (`O(68−k) = −O(k)`, `O(0) = 0`, `E(68−l) = E(l)`),
    `Σ_{k,l<68} A(k,l) O_k E_l = Σ_{k,l<68} B(k,l) O_k E_l` once `A(k,l) − A(−k,l) + A(k,−l) − A(−k,−l) = 4B(k,l)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBSD17Four1

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## `T̂` through the small tables -/

theorem mredA17 (k r : Nat) : (k * r) % 4 = (k * (r % 4)) % 4 := by
  rw [Nat.mul_mod_mod]

theorem mredB17 (k r : Nat) : (13 * (k * r)) % 17 = (13 * (k % 17) * (r % 17)) % 17 := by
  rw [← Nat.mul_mod_mod, Nat.mul_mod k r, Nat.mul_mod_mod, Nat.mul_assoc]

/-- The transposed primary indicator. -/
def P17t (u v : Nat) : Int := P17 v u

/-- A `4 × 4` table read mod 4. -/
def gt17 (L : List (List Int)) (a b : Nat) : Int := (L.getD (a % 4) []).getD (b % 4) 0

/-- `Re Σ p(u,u') i^{ku + lu'}` for `p = P17`, `P17t`, and the imaginary parts. -/
def PreA17 : List (List Int) := [[2, 0, 2, 0], [0, 0, 0, 0], [-2, 0, -2, 0], [0, 0, 0, 0]]
def PimA17 : List (List Int) := [[0, 0, 0, 0], [0, 2, 0, 2], [0, 0, 0, 0], [0, -2, 0, -2]]
def PreB17 : List (List Int) := [[2, 0, -2, 0], [0, 0, 0, 0], [2, 0, -2, 0], [0, 0, 0, 0]]
def PimB17 : List (List Int) := [[0, 0, 0, 0], [0, 2, 0, -2], [0, 0, 0, 0], [0, 2, 0, -2]]

theorem sg4_mod17 (k l : Nat) : sg4_17 k l = sg4_17 (k % 4) (l % 4) := by
  funext n
  unfold sg4_17
  rw [Nat.add_mod, Nat.add_mod ((k % 4) * _), Nat.mod_mul_mod, Nat.mod_mul_mod]

theorem ptab_ok17 : ∀ a, a < 4 → ∀ b, b < 4 →
    (Pre17 P17 a b = gt17 PreA17 a b ∧ Pim17 P17 a b = gt17 PimA17 a b) ∧
      (Pre17 P17t a b = gt17 PreB17 a b ∧ Pim17 P17t a b = gt17 PimB17 a b) := by decide +kernel

theorem ptab17 (k l : Nat) :
    (Pre17 P17 k l = gt17 PreA17 k l ∧ Pim17 P17 k l = gt17 PimA17 k l) ∧
      (Pre17 P17t k l = gt17 PreB17 k l ∧ Pim17 P17t k l = gt17 PimB17 k l) := by
  have h := ptab_ok17 (k % 4) (Nat.mod_lt _ (by decide)) (l % 4) (Nat.mod_lt _ (by decide))
  have e : ∀ L : List (List Int), gt17 L (k % 4) (l % 4) = gt17 L k l := fun L => by
    unfold gt17; rw [Nat.mod_mod, Nat.mod_mod]
  unfold Pre17 Pim17 at h ⊢
  rw [← sg4_mod17] at h
  rw [e, e, e, e] at h
  exact h

/-- `Re T̂(k,l)`. -/
def Thr17 (k l : Nat) : Int :=
  gt17 PreA17 k l * Rh17 RhRow17 (k % 17) (l % 17) - gt17 PreB17 k l * Rh17 RhiRow17 (k % 17) (l % 17)

/-- `Im T̂(k,l)`. -/
def Thi17 (k l : Nat) : Int :=
  gt17 PimA17 k l * Rh17 RhRow17 (k % 17) (l % 17) - gt17 PimB17 k l * Rh17 RhiRow17 (k % 17) (l % 17)

/-- The mod-4 factor of the summand. -/
abbrev fA17 (p : Nat → Nat → Int) (k l u u' : Nat) : Cx := ofZ (p u u') * (eQ 3 ((k * u) % 4) * eQ 3 ((l * u') % 4))

/-- The mod-17 factor of the summand. -/
abbrev fB17 (q : Nat → Nat → Int) (k l v v' : Nat) : Cx :=
  ofZ (q v v') * (eQ 16 ((13 * (k % 17) * v) % 17) * eQ 16 ((13 * (l % 17) * v') % 17))

theorem summ_alg17 (A1 B1 A2 B2 x1 y1 x2 y2 : Cx) :
    Eqv ((A1 * B1 + -(A2 * B2)) * ((x1 * y1) * (x2 * y2)))
      ((A1 * (x1 * x2)) * (B1 * (y1 * y2)) + -((A2 * (x1 * x2)) * (B2 * (y1 * y2)))) :=
  CE.eqv [A1, B1, A2, B2, x1, y1, x2, y2]
    (e1 := .mul (.add (.mul (.var 0) (.var 1)) (.neg (.mul (.var 2) (.var 3))))
      (.mul (.mul (.var 4) (.var 5)) (.mul (.var 6) (.var 7))))
    (e2 := .add (.mul (.mul (.var 0) (.mul (.var 4) (.var 6))) (.mul (.var 1) (.mul (.var 5) (.var 7))))
      (.neg (.mul (.mul (.var 2) (.mul (.var 4) (.var 6))) (.mul (.var 3) (.mul (.var 5) (.var 7))))))
    (fun v => by cering) (fun v => by cering)

/-- The summand of `T̂(k,l)` in CRT form. -/
theorem summ17 (k l r s : Nat) :
    Eqv (ofZ (T17 r s) * (eQ 67 (k * r) * eQ 67 (l * s)))
      (fA17 P17 k l (r % 4) (s % 4) * fB17 Rr17 k l (r % 17) (s % 17) +
        -(fA17 P17t k l (r % 4) (s % 4) * fB17 qRi17 k l (r % 17) (s % 17))) := by
  have e1 := eQ68_split17 (k * r)
  have e2 := eQ68_split17 (l * s)
  rw [mredA17, mredB17] at e1
  rw [mredA17, mredB17] at e2
  refine eqv_trans (mul_respects ?_ (mul_respects e1 e2)) (summ_alg17 _ _ _ _ _ _ _ _)
  unfold T17
  exact eqv_trans (ofZ_sub17 _ _) (add_respects (ofZ_mul _ _) (neg_respects (ofZ_mul _ _)))

theorem esum_sub17 (f g : Nat → Cx) : ∀ n, Eqv (esum (fun i => f i + -g i) n) (esum f n + -esum g n)
  | 0 => CE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.neg (.const 0))) (fun v => by first | cering | (simp only [CE.ri, RE.ev]; unfold Q.Eqv; decide)) (fun v => by first | cering | (simp only [CE.ri, RE.ev]; unfold Q.Eqv; decide))
  | n + 1 => eqv_trans (add_respects (esum_sub17 f g n) (eqv_refl _))
      (CE.eqv [esum f n, esum g n, f n, g n] (e1 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 2) (.neg (.var 3))))
        (e2 := .add (.add (.var 0) (.var 2)) (.neg (.add (.var 1) (.var 3)))) (fun v => by cering) (fun v => by cering))

theorem val_alg17 (pr1 pi1 R1 pr2 pi2 R2 : Int) :
    Eqv ((ofZ pr1 + ofZ pi1 * I) * ofZ R1 + -((ofZ pr2 + ofZ pi2 * I) * ofZ R2))
      (ofZ (pr1 * R1 - pr2 * R2) + ofZ (pi1 * R1 - pi2 * R2) * I) := by
  refine eqv_trans ?_ (eqv_symm (add_respects (eqv_trans (ofZ_sub17 _ _) (add_respects (ofZ_mul _ _)
    (neg_respects (ofZ_mul _ _)))) (mul_respects (eqv_trans (ofZ_sub17 _ _) (add_respects (ofZ_mul _ _)
    (neg_respects (ofZ_mul _ _)))) (eqv_refl _))))
  exact CE.eqv [ofZ pr1, ofZ pi1, ofZ R1, ofZ pr2, ofZ pi2, ofZ R2, I]
    (e1 := .add (.mul (.add (.var 0) (.mul (.var 1) (.var 6))) (.var 2))
      (.neg (.mul (.add (.var 3) (.mul (.var 4) (.var 6))) (.var 5))))
    (e2 := .add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 3) (.var 5))))
      (.mul (.add (.mul (.var 1) (.var 2)) (.neg (.mul (.var 4) (.var 5)))) (.var 6)))
    (fun v => by cering) (fun v => by cering)

/-- **`T̂(k,l) = Thr17(k,l) + Thi17(k,l)·i`**, given the table checks mod 17. -/
theorem That_val17 (hR : ∀ k, k < 17 → ∀ l, l < 17 → RhOK17 Rr17 RhRow17 k l)
    (hI : ∀ k, k < 17 → ∀ l, l < 17 → RhOK17 qRi17 RhiRow17 k l) (k l : Nat) :
    Eqv (esum (fun r => esum (fun s => ofZ (T17 r s) * (eQ 67 (k * r) * eQ 67 (l * s))) 68) 68)
      (ofZ (Thr17 k l) + ofZ (Thi17 k l) * I) := by
  have hk : k % 17 < 17 := Nat.mod_lt _ (by decide)
  have hl : l % 17 < 17 := Nat.mod_lt _ (by decide)
  refine eqv_trans (esum_respects' fun r _ => eqv_trans (esum_respects' fun s _ => summ17 k l r s)
    (esum_sub17 _ _ 68)) (eqv_trans (esum_sub17 _ _ 68) ?_)
  refine eqv_trans (add_respects (crt_prod17 (fA17 P17 k l) (fB17 Rr17 k l))
    (neg_respects (crt_prod17 (fA17 P17t k l) (fB17 qRi17 k l)))) ?_
  refine eqv_trans (add_respects (mul_respects (phat17 P17 k l) (rhat_tab17 Rr17 RhRow17 _ _ (hR _ hk _ hl)))
    (neg_respects (mul_respects (phat17 P17t k l) (rhat_tab17 qRi17 RhiRow17 _ _ (hI _ hk _ hl))))) ?_
  have v := val_alg17 (Pre17 P17 k l) (Pim17 P17 k l) (Rh17 RhRow17 (k % 17) (l % 17))
    (Pre17 P17t k l) (Pim17 P17t k l) (Rh17 RhiRow17 (k % 17) (l % 17))
  have t := ptab17 k l
  rw [t.1.1, t.1.2, t.2.1, t.2.2] at v
  rw [t.1.1, t.1.2, t.2.1, t.2.2]
  exact v

/-! ## Symmetrisation -/

/-- `−k mod 68`. -/
def ng17 (k : Nat) : Nat := (68 - k) % 68

theorem esum_ng17 (f : Nat → Cx) : Eqv (esum f 68) (esum (fun k => f (ng17 k)) 68) := by
  refine eqv_trans (esum_shift1 f 67) (eqv_trans (add_respects (eqv_refl _) (esum_rev 67 (fun i => f (i + 1)))) ?_)
  refine eqv_symm (eqv_trans (esum_shift1 _ 67) (add_respects (eqv_refl _) (esum_respects' fun i hi => ?_)))
  show Eqv (f (ng17 (i + 1))) (f (67 - 1 - i + 1))
  rw [show ng17 (i + 1) = 67 - 1 - i + 1 by unfold ng17; omega]
  exact eqv_refl _

section
variable (O E : Nat → Cx)

/-- `Σ_{k,l<68} A(k,l) O_k E_l`. -/
def Ssum17 (A : Nat → Nat → Int) : Cx := esum (fun k => esum (fun l => ofZ (A k l) * (O k * E l)) 68) 68

theorem Ssum_resp17 {A B : Nat → Nat → Int} (h : ∀ k, k < 68 → ∀ l, l < 68 → A k l = B k l) :
    Eqv (Ssum17 O E A) (Ssum17 O E B) :=
  esum_respects' fun k hk => esum_respects' fun l hl => by rw [h k hk l hl]; exact eqv_refl _

theorem Ssum_add17 (A B : Nat → Nat → Int) :
    Eqv (Ssum17 O E A + Ssum17 O E B) (Ssum17 O E (fun k l => A k l + B k l)) :=
  eqv_symm (eqv_trans (esum_respects' fun k _ => esum_ofZ_add (A k) (B k) (fun l => O k * E l) 68)
    (esum_add2 _ _ 68))

theorem neg_alg17 (a o e o' : Cx) (h : Eqv o' (-o)) : Eqv (a * (o' * e)) (-a * (o * e)) :=
  eqv_trans (mul_respects (eqv_refl _) (mul_respects h (eqv_refl _)))
    (CE.eqv [a, o, e] (e1 := .mul (.var 0) (.mul (.neg (.var 1)) (.var 2))) (e2 := .mul (.neg (.var 0)) (.mul (.var 1) (.var 2)))
      (fun v => by cering) (fun v => by cering))

theorem Ssum_odd17 (hO : ∀ k, k < 68 → Eqv (O (ng17 k)) (-O k)) (A : Nat → Nat → Int) :
    Eqv (Ssum17 O E A) (Ssum17 O E (fun k l => -A (ng17 k) l)) :=
  eqv_trans (esum_ng17 _) (esum_respects' fun k hk => esum_respects' fun l _ =>
    eqv_trans (neg_alg17 _ _ _ _ (hO k hk)) (mul_respects (eqv_symm (ofZ_negE _)) (eqv_refl _)))

theorem Ssum_even17 (hE : ∀ l, l < 68 → Eqv (E (ng17 l)) (E l)) (A : Nat → Nat → Int) :
    Eqv (Ssum17 O E A) (Ssum17 O E (fun k l => A k (ng17 l))) :=
  esum_respects' fun k _ => eqv_trans (esum_ng17 _) (esum_respects' fun l hl =>
    mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (hE l hl)))

theorem quarter_alg17 (x y : Cx) (h : Eqv (((x + x) + x) + x) (((y + y) + y) + y)) : Eqv x y :=
  eqv_trans (CE.eqv [x] (e1 := .var 0) (e2 := .mul (.const (invSucc 3)) (.add (.add (.add (.var 0) (.var 0)) (.var 0)) (.var 0)))
    (fun v => by cering) (fun v => by cering)) (eqv_trans (mul_respects (eqv_refl _) h)
    (CE.eqv [y] (e2 := .var 0) (e1 := .mul (.const (invSucc 3)) (.add (.add (.add (.var 0) (.var 0)) (.var 0)) (.var 0)))
    (fun v => by cering) (fun v => by cering)))

/-- **Symmetrisation**: for `O` odd and `E` even mod 68, `Σ A O E = Σ B O E` when the `(odd, even)` part of `A` is `B`. -/
theorem symFour17 (hO : ∀ k, k < 68 → Eqv (O (ng17 k)) (-O k)) (hE : ∀ l, l < 68 → Eqv (E (ng17 l)) (E l))
    (A B : Nat → Nat → Int)
    (h : ∀ k, k < 68 → ∀ l, l < 68 →
      ((A k l + -A (ng17 k) l) + A k (ng17 l)) + -A (ng17 k) (ng17 l) = ((B k l + B k l) + B k l) + B k l) :
    Eqv (Ssum17 O E A) (Ssum17 O E B) := by
  refine quarter_alg17 _ _ ?_
  have h1 := Ssum_odd17 O E hO A
  have h2 := Ssum_even17 O E hE A
  have h3 := eqv_trans h1 (Ssum_even17 O E hE (fun k l => -A (ng17 k) l))
  refine eqv_trans (add_respects (add_respects (add_respects (eqv_refl _) h1) h2) h3) ?_
  refine eqv_trans (add_respects (add_respects (Ssum_add17 O E _ _) (eqv_refl _)) (eqv_refl _)) ?_
  refine eqv_trans (add_respects (Ssum_add17 O E _ _) (eqv_refl _)) ?_
  refine eqv_trans (Ssum_add17 O E _ _) ?_
  refine eqv_trans (Ssum_resp17 O E h) ?_
  refine eqv_symm (eqv_trans (add_respects (add_respects (Ssum_add17 O E _ _) (eqv_refl _)) (eqv_refl _)) ?_)
  exact eqv_trans (add_respects (Ssum_add17 O E _ _) (eqv_refl _)) (Ssum_add17 O E _ _)

end
end Cx

end TDLean.Constructive

/-
  TDLean.Constructive.CxSpecHatDiv -- **W931: dividing out `z⁴`: `H₀ = h`, `H₁ = cos z·h` as entire functions**
  (move 10, family certificates; closes the `z⁴`-gap of W927).

  W927 (`Cx.spH_S0_tfH`, `Cx.spH_S1_cos`, `Cx.admF_closed`) proved the weight identities multiplied by `z⁴`. Here
  the factor is removed, first away from `0` and then everywhere:
  * `Cx.sh_apart4`: `‖z‖ ≥ 1/(k+1)` makes `z⁴` apart from `0` (as data), so `z⁴` cancels (`Cx.cancel_ap`):
    **`Cx.spH_S0_div`**, **`Cx.spH_S1_div`**, **`Cx.admF_div`** (hypothesis `1/(k+1) ≤ ‖z‖`);
  * **`Cx.ent_ext`**: two entire functions (`Ent`) that agree at every point apart from `0` agree everywhere. Near
    `0` we move to `z + 1/(N+1)`, which is apart from `0` (constructive dichotomy on `‖z‖`, `Cx.shDich`), and use the
    uniform continuity of both functions on a disk (`Ent.uc`); **`Cx.ent_div4`**: `z⁴F = z⁴G` for all `z` ⇒ `F = G`;
  * **`Cx.spH_S0_eq`**: `H₀(z) = h(z)`, **`Cx.spH_S1_eq`**: `H₁(z) = cos z·h(z)`, **`Cx.admF_eq`**:
    `(admF c₀ c₁).H(z) = ((c₀² + c₁²) + 2c₀c₁ cos z)·h(z)`, for EVERY `z` (`cos z` through `Cx.cosEnt`, entire via
    `exp = expS`).

  **Why no apartness is needed at the zeros.** The zero side of the explicit formula evaluates `adW A w = A.H(z)`,
  `z = wC·w + wD = −2iw + i/2`, at zeros `w = ¼ + iγ/2` of `Xi` (`z = γ`); `z = 0` is `w = ¼`, i.e. `ξ(½)`, which is
  not a zero, so the `z⁴`-division would work there with an apartness bound. With `Cx.admF_eq` holding at every `z`
  this bound is not needed: **`Cx.adW_admF`**: `adW (admF c₀ c₁) w = ((c₀² + c₁²) + 2c₀c₁ cos z)·tfW w` for all `w`,
  and **`Cx.sumW_cong`** transports it through the zero sums.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSpecHat
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Tools: dichotomy, apartness of a product -/

/-- **The dichotomy** `x ≤ a + 2/(k+1) ∨ a ≤ x` (decided on `x.seq k`; a copy of the Hardy-grid lemma). -/
theorem shDich (x : R) (a : Q) (k : Nat) : R.Le x (R.ofQ (a + invSucc k + invSucc k)) ∨ R.Le (R.ofQ a) x := by
  have A := R.abs_sub_seq x k
  by_cases hq : Q.Le (x.seq k) (a + invSucc k)
  · refine Or.inl (R.le_trans (aux_le (lo_of_abs A)) (R.le_trans (R.add_le_add (R.ofQ_le hq) (R.le_refl _)) (R.le_of_eqv ?_)))
    exact RE.eqv [] (e1 := .add (.const (a + invSucc k)) (.const (invSucc k))) (e2 := .const (a + invSucc k + invSucc k))
      fun v => Q.eqv_refl _
  · have hlt : Q.Le (a + invSucc k) (x.seq k) := Q.le_of_lt (Q.lt_of_not_le hq)
    refine Or.inr (R.le_trans ?_ (hi_of_abs A))
    refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add (R.ofQ_le hlt) (R.le_refl (-R.ofQ (invSucc k))))
    exact RE.eqv [] (e1 := .const a) (e2 := .add (.const (a + invSucc k)) (.neg (.const (invSucc k)))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring

/-- **A product of two numbers apart from `0` is apart from `0`** (as data). -/
def sh_apart_mul {x y : Cx} (a : Apart0 x) (b : Apart0 y) : Apart0 (x * y) where
  k := (1 + 1) * ((a.k + 1) * (b.k + 1) + 1)
  bound := by
    have h1 : R.Le (R.ofQ (invSucc a.k) * R.ofQ (invSucc b.k)) (norm x * norm y) :=
      rmul_le2 a.bound b.bound (norm_nonneg x) (R.ofQ_le (invSucc_nonneg _))
    have h2 : R.Le (R.ofQ (invSucc ((a.k + 1) * (b.k + 1)))) (R.ofQ (invSucc a.k) * R.ofQ (invSucc b.k)) :=
      R.le_trans (R.ofQ_le (invSucc_mul_ge a.k b.k)) (R.le_of_eqv (RE.eqv []
        (e1 := .const (invSucc a.k * invSucc b.k)) (e2 := .mul (.const (invSucc a.k)) (.const (invSucc b.k)))
        fun _ => Q.eqv_refl _))
    have h3 : R.Le (R.ofQ (invSucc ((1 + 1) * ((a.k + 1) * (b.k + 1) + 1))))
        (R.ofQ (invSucc 1) * R.ofQ (invSucc ((a.k + 1) * (b.k + 1)))) :=
      R.le_trans (R.ofQ_le (invSucc_mul_ge 1 ((a.k + 1) * (b.k + 1)))) (R.le_of_eqv (RE.eqv []
        (e1 := .const (invSucc 1 * invSucc ((a.k + 1) * (b.k + 1))))
        (e2 := .mul (.const (invSucc 1)) (.const (invSucc ((a.k + 1) * (b.k + 1))))) fun _ => Q.eqv_refl _))
    exact R.le_trans h3 (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) (R.le_trans h2 h1))
      (norm_mul_ge x y))

/-- `z` apart from `0` ⇒ `z⁴` apart from `0`. -/
def sh_apart4 {z : Cx} (a : Apart0 z) : Apart0 (z * z * z * z) := sh_apart_mul (sh_apart_mul (sh_apart_mul a a) a) a

/-! ## Entire functions agreeing off `0` agree everywhere -/

abbrev shB (N : Nat) : Nat := 2 * N + 1
abbrev shC (N : Nat) : Nat := 2 * shB N + 1
abbrev shQ (N : Nat) : Nat := 2 * shC N + 1

theorem sh_dnorm (N : Nat) : R.Eqv (norm (ofR (R.ofQ (invSucc N)))) (R.ofQ (invSucc N)) :=
  R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg N)))

theorem sh_half (n : Nat) : R.Eqv (R.ofQ (invSucc (2 * n + 1)) + R.ofQ (invSucc (2 * n + 1))) (R.ofQ (invSucc n)) :=
  R.eqv_trans R.ofQ_add (R.ofQ_eqv (Q.invSucc_double n))

/-- Near `0`, the shifted point `z + 1/(N+1)` is apart from `0`. -/
theorem sh_off {z : Cx} {N : Nat}
    (h : R.Le (norm z) (R.ofQ (invSucc (shC N) + invSucc (shQ N) + invSucc (shQ N)))) :
    R.Le (R.ofQ (invSucc (shB N))) (norm (z + ofR (R.ofQ (invSucc N)))) := by
  have t : R.Le (R.ofQ (invSucc N)) (norm (z + ofR (R.ofQ (invSucc N))) + norm z) := by
    refine R.le_trans (R.le_of_eqv (R.eqv_symm (sh_dnorm N))) (R.le_trans (R.le_of_eqv (norm_respects ?_))
      (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_refl _) (R.le_of_eqv (norm_neg z)))))
    generalize ofR (R.ofQ (invSucc N)) = d
    exact CE.eqv [z, d] (e1 := .var 1) (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 0)))
      (fun v => by cering) (fun v => by cering)
  -- `‖z‖ ≤ c + q + q = c + c = b`
  have hz : R.Le (norm z) (R.ofQ (invSucc (shB N))) := by
    refine R.le_trans h (R.le_trans (R.le_of_eqv (R.eqv_symm (R.eqv_trans R.ofQ_add
      (R.ofQ_eqv (Q.eqv_refl _))))) ?_)
    refine R.le_trans (R.add_le_add (R.le_of_eqv (R.eqv_symm R.ofQ_add)) (R.le_refl _)) ?_
    have hq := sh_half (shC N)
    have hc := sh_half (shB N)
    generalize R.ofQ (invSucc (shQ N)) = q at hq ⊢
    generalize R.ofQ (invSucc (shC N)) = c at hq hc ⊢
    generalize R.ofQ (invSucc (2 * shB N + 1)) = c' at hc
    refine R.le_of_eqv (R.eqv_trans (RE.eqv [c, q] (e1 := .add (.add (.var 0) (.var 1)) (.var 1))
      (e2 := .add (.var 0) (.add (.var 1) (.var 1))) fun v => by qrc) (R.eqv_trans (R.add_respects (R.eqv_refl _) hq) ?_))
    exact hc
  have hb := sh_half N
  generalize norm (z + ofR (R.ofQ (invSucc N))) = X at t ⊢
  generalize norm z = nz at t hz
  generalize R.ofQ (invSucc (shB N)) = b at hz hb ⊢
  generalize R.ofQ (invSucc N) = d at t hb
  have t2 : R.Le (b + b) (X + b) :=
    R.le_trans (R.le_of_eqv hb) (R.le_trans t (R.add_le_add (R.le_refl _) hz))
  refine R.le_trans (R.le_of_eqv (RE.eqv [b] (e1 := .var 0) (e2 := .add (.add (.var 0) (.var 0)) (.neg (.var 0)))
    fun v => by qrc)) (R.le_trans (R.add_le_add t2 (R.le_refl _)) (R.le_of_eqv ?_))
  exact RE.eqv [X, b] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 1))) (e2 := .var 0) fun v => by qrc

theorem sh_ball0 (z : Cx) : Ball (cxM z + 1) z :=
  R.le_trans (norm_le_cxM z) (R.ofQ_le (mqw_mono (Nat.le_add_right _ _)))

theorem sh_ball1 (z : Cx) (N : Nat) : Ball (cxM z + 1) (z + ofR (R.ofQ (invSucc N))) :=
  bd_add (norm_le_cxM z) (R.le_trans (R.le_of_eqv (sh_dnorm N))
    (R.ofQ_le (Q.le_trans (invSucc_le_one N) (by unfold Q.Le mq ofInt; decide))))

theorem sh_dist (z : Cx) {N m : Nat} (hm : m ≤ N) :
    R.Le (norm ((z + ofR (R.ofQ (invSucc N))) + -z)) (R.ofQ (invSucc m)) := by
  refine R.le_trans (R.le_of_eqv (norm_respects ?_)) (R.le_trans (R.le_of_eqv (sh_dnorm N)) (R.ofQ_le (invSucc_anti hm)))
  generalize ofR (R.ofQ (invSucc N)) = d
  exact CE.eqv [z, d] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1)
    (fun v => by cering) (fun v => by cering)

theorem sh_tri (a a' b b' : Cx) (e : Eqv a' b') : Eqv (a + -b) (-(a' + -a) + (b' + -b)) := by
  refine eqv_trans ?_ (add_respects (eqv_refl _) (add_respects e (eqv_refl _)))
  exact CE.eqv [a, a', b] (e1 := .add (.var 0) (.neg (.var 2)))
    (e2 := .add (.neg (.add (.var 1) (.neg (.var 0)))) (.add (.var 1) (.neg (.var 2)))) (fun v => by cering) (fun v => by cering)

/-- **Two entire functions that agree at every point apart from `0` agree everywhere.** -/
theorem ent_ext {F F' G G' : Cx → Cx} (E1 : Ent F F') (E2 : Ent G G')
    (h : ∀ z (j : Nat), R.Le (R.ofQ (invSucc j)) (norm z) → Eqv (F z) (G z)) (z : Cx) : Eqv (F z) (G z) := by
  refine conv_eqv (R.ofQ (mq 2)) (fun k => ?_)
  have two : R.Eqv (R.ofQ (invSucc k) + R.ofQ (invSucc k)) (R.ofQ (mq 2) * R.ofQ (invSucc k)) :=
    RE.eqv [R.ofQ (invSucc k)] (e1 := .add (.var 0) (.var 0)) (e2 := .mul (.const (mq 2)) (.var 0)) fun v => by qrc
  rcases shDich (norm z) (invSucc (shC (E1.ωu (cxM z + 1) k + E2.ωu (cxM z + 1) k)))
      (shQ (E1.ωu (cxM z + 1) k + E2.ωu (cxM z + 1) k)) with hs | hap
  · have hz' := sh_off hs
    have e := h _ _ hz'
    have u1 := E1.uc (cxM z + 1) k _ _ (sh_ball1 z (E1.ωu (cxM z + 1) k + E2.ωu (cxM z + 1) k)) (sh_ball0 z)
      (sh_dist z (N := E1.ωu (cxM z + 1) k + E2.ωu (cxM z + 1) k) (Nat.le_add_right _ _))
    have u2 := E2.uc (cxM z + 1) k _ _ (sh_ball1 z (E1.ωu (cxM z + 1) k + E2.ωu (cxM z + 1) k)) (sh_ball0 z)
      (sh_dist z (N := E1.ωu (cxM z + 1) k + E2.ωu (cxM z + 1) k) (Nat.le_add_left _ _))
    refine R.le_trans (R.le_of_eqv (norm_respects (sh_tri _ _ _ _ e))) (R.le_trans (norm_add_le _ _)
      (R.le_trans (R.add_le_add (R.le_trans (R.le_of_eqv (norm_neg _)) u1) u2) (R.le_of_eqv two)))
  · have e := h z _ hap
    refine R.le_trans (R.le_of_eqv (norm_zero_eqv (eqv_trans (add_respects e (eqv_refl _))
      (CE.eqv [G z] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0) (fun v => by cering) (fun v => by cering)))))
      (R.mul_nonneg (R.ofQ_le (by unfold Q.Le mq ofInt; decide)) (R.ofQ_le (invSucc_nonneg k)))

/-- **`z⁴F = z⁴G` everywhere ⇒ `F = G`**, for entire `F`, `G`. -/
theorem ent_div4 {F F' G G' : Cx → Cx} (E1 : Ent F F') (E2 : Ent G G')
    (h : ∀ z, Eqv (z * z * z * z * F z) (z * z * z * z * G z)) (z : Cx) : Eqv (F z) (G z) :=
  ent_ext E1 E2 (fun w j hw => cancel_ap (sh_apart4 ⟨j, hw⟩) (h w)) z

/-! ## `cos z` as an entire function -/

/-- `cos z` through the power series of `exp`. -/
abbrev cosP (z : Cx) : Cx := ofR (R.ofQ (invSucc 1)) * (paE cI z + paE (-cI) z)

def cosEnt := Ent.mul (Ent.cst (ofR (R.ofQ (invSucc 1))) (spq_bd (invSucc 1)))
  (Ent.add (paEEnt cI norm_cI) (paEEnt (-cI) (R.le_trans (R.le_of_eqv (norm_neg cI)) norm_cI)))

theorem sh_paE (c z : Cx) : Eqv (exp (c * z)) (paE c z) :=
  eqv_trans (exp_eqv_expS _) (expS_respects (CE.eqv [c, z] (e1 := .mul (.var 0) (.var 1))
    (e2 := .add (.mul (.var 0) (.var 1)) (.const 0)) (fun v => by cering) (fun v => by cering)))

theorem cosP_eqv (z : Cx) : Eqv (cosP z) (cosW z) :=
  mul_respects (eqv_refl _) (add_respects (eqv_symm (sh_paE _ _)) (eqv_symm (sh_paE _ _)))

def cosHEnt := Ent.mul cosEnt tfHEnt

/-! ## Dividing out `z⁴` -/

theorem sh_z4_alg (z c T : Cx) : Eqv (c * (z * z * z * z * T)) (z * z * z * z * (c * T)) :=
  CE.eqv [z, c, T] (e1 := .mul (.var 1) (.mul (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0)) (.var 2)))
    (e2 := .mul (.mul (.mul (.mul (.var 0) (.var 0)) (.var 0)) (.var 0)) (.mul (.var 1) (.var 2)))
    (fun v => by cering) (fun v => by cering)

theorem spH_S1_cos4 (z : Cx) : Eqv (z * z * z * z * spH S1.L z) (z * z * z * z * (cosW z * tfH z)) :=
  eqv_trans (spH_S1_cos z) (eqv_trans (mul_respects (eqv_refl _) (spH_S0_tfH z)) (sh_z4_alg _ _ _))

/-- **`H₀ = h` away from `0`**: `‖z‖ ≥ 1/(k+1)` ⇒ `spH S0.L z = tfH z`. -/
theorem spH_S0_div {z : Cx} {k : Nat} (hz : R.Le (R.ofQ (invSucc k)) (norm z)) : Eqv (spH S0.L z) (tfH z) :=
  cancel_ap (sh_apart4 ⟨k, hz⟩) (spH_S0_tfH z)

/-- **`H₁ = cos z·h` away from `0`.** -/
theorem spH_S1_div {z : Cx} {k : Nat} (hz : R.Le (R.ofQ (invSucc k)) (norm z)) :
    Eqv (spH S1.L z) (cosW z * tfH z) :=
  cancel_ap (sh_apart4 ⟨k, hz⟩) (spH_S1_cos4 z)

/-- **`H₀ = h` everywhere.** -/
theorem spH_S0_eq (z : Cx) : Eqv (spH S0.L z) (tfH z) :=
  ent_div4 (spHEnt S0.L) tfHEnt spH_S0_tfH z

/-- **`H₁ = cos z·h` everywhere.** -/
theorem spH_S1_eq (z : Cx) : Eqv (spH S1.L z) (cosW z * tfH z) :=
  eqv_trans (ent_div4 (G := fun w => cosP w * tfH w) (spHEnt S1.L) cosHEnt
    (fun w => eqv_trans (spH_S1_cos4 w) (mul_respects (eqv_refl _) (mul_respects (eqv_symm (cosP_eqv w)) (eqv_refl _)))) z)
    (mul_respects (cosP_eqv z) (eqv_refl _))

theorem sh_lin_alg (a b co T : Cx) : Eqv (a * T + b * (co * T)) ((a + b * co) * T) :=
  CE.eqv [a, b, co, T] (e1 := .add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.mul (.var 2) (.var 3))))
    (e2 := .mul (.add (.var 0) (.mul (.var 1) (.var 2))) (.var 3)) (fun v => by cering) (fun v => by cering)

/-- **The weight of `F ∗ F̃`, `F = c₀·hat + c₁·hat(· − 1)`, everywhere**:
  `(admF c₀ c₁).H(z) = ((c₀² + c₁²) + 2c₀c₁ cos z)·h(z)`. -/
theorem admF_eq (c0 c1 : R) (z : Cx) :
    Eqv ((admF c0 c1).H z) ((ofR (c0 * c0 + c1 * c1) + ofR (R.ofQ 2 * (c0 * c1)) * cosW z) * tfH z) :=
  eqv_trans (add_respects (mul_respects (eqv_refl _) (spH_S0_eq z)) (mul_respects (eqv_refl _) (spH_S1_eq z)))
    (sh_lin_alg _ _ _ _)

/-- **The same away from `0`** (cancellation only, no continuity). -/
theorem admF_div (c0 c1 : R) {z : Cx} {k : Nat} (hz : R.Le (R.ofQ (invSucc k)) (norm z)) :
    Eqv ((admF c0 c1).H z) ((ofR (c0 * c0 + c1 * c1) + ofR (R.ofQ 2 * (c0 * c1)) * cosW z) * tfH z) :=
  eqv_trans (add_respects (mul_respects (eqv_refl _) (spH_S0_div hz)) (mul_respects (eqv_refl _) (spH_S1_div hz)))
    (sh_lin_alg _ _ _ _)

/-! ## The zero side -/

/-- **The weight in the `w` coordinate, at every point** (in particular at every zero `w = ¼ + iγ/2` of `Xi`). -/
theorem adW_admF (c0 c1 : R) (w : Cx) :
    Eqv (adW (admF c0 c1) w)
      ((ofR (c0 * c0 + c1 * c1) + ofR (R.ofQ 2 * (c0 * c1)) * cosW (wC * w + wD)) * tfW w) :=
  admF_eq c0 c1 (wC * w + wD)

/-- Zero sums respect pointwise equality of the weight. -/
theorem sumW_cong {f g : Cx → Cx} (h : ∀ w, Eqv (f w) (g w)) {r : Rct} {M : Nat} :
    ∀ (n : Nat) (zs : Nat → ZPt r M), Eqv (sumW f zs n) (sumW g zs n)
  | 0, _ => eqv_refl _
  | n + 1, zs => add_respects (h _) (sumW_cong h n (fun i => zs (i + 1)))

end Cx

end TDLean.Constructive

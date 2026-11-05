/-
  TDLean.PureReal.EulerStage -- **C9: the truncated Euler product on the stages of the factor graph,
  with no axioms at all.**

  The stage `n` of the factor graph is the sub-lattice of exponent vectors supported on the first `n`
  primes; its box `[0, E]ⁿ` (`box n E`, vectors of length `n` with entries `≤ E`) is finite.
  * `chiL s L = exp(−σL) · rot(−tL)`, the character as a function of the log-height:
    **`chiL s (A + B) = chiL s A · chiL s B`** (`chiL_add`); `χ_s(v) = chiL s (ℓ v)`;
  * finite sums of complex numbers over lists (`csum`), with `csum (l ++ l') = csum l + csum l'`;
  * **the truncated Euler product** (`euler_stage`):
    `∏_{i<n} Σ_{e ≤ E} p_{j+i}^{−es} = Σ_{v ∈ [0,E]ⁿ} χ_s(v)` at every offset `j` — the box is a product
    of `n` rays, so the sum over it is the product of the sums along the rays: the Euler product,
    stage by stage. At `j = 0`: `∏_{i<n} (1 + pᵢ^{−s} + … + pᵢ^{−Es}) = Σ_{v ∈ box n E} χ_s(v)`.

  Guards: `TDLean/Audit/PureRealWave17.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.Character

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)
open TDLean.Factor.Pure (Vec)
open Chi

namespace C

/-- **The character as a function of the log-height**: `chiL s L = exp(−σL) · rot(−tL)`. -/
def chiL (s : C) (L : R) : C := ofR (R.exp (-(s.re * L))) * rot (-(s.im * L))

theorem chiL_respects (s : C) {L L' : R} (h : R.Eqv L L') : Eqv (chiL s L) (chiL s L') :=
  mul_respects (ofR_respects (R.exp_respects (R.neg_respects (R.mul_respects (R.eqv_refl _) h))))
    (rot_respects (R.neg_respects (R.mul_respects (R.eqv_refl _) h)))

/-- **`chiL s (A + B) = chiL s A · chiL s B`.** -/
theorem chiL_add (s : C) (A B : R) : Eqv (chiL s (A + B)) (chiL s A * chiL s B) := by
  have hs : ∀ x : R, R.Eqv (-(x * (A + B))) (-(x * A) + -(x * B)) := fun x =>
    RE.eqv [x, A, B] (e1 := .neg (.mul (.var 0) (.add (.var 1) (.var 2))))
      (e2 := .add (.neg (.mul (.var 0) (.var 1))) (.neg (.mul (.var 0) (.var 2)))) fun _ => by pring
  have e1 : Eqv (ofR (R.exp (-(s.re * (A + B))))) (ofR (R.exp (-(s.re * A))) * ofR (R.exp (-(s.re * B)))) :=
    eqv_trans (ofR_respects (R.eqv_trans (R.exp_respects (hs s.re)) (R.exp_add _ _))) (eqv_symm (ofR_mul _ _))
  exact eqv_trans (mul_respects e1 (eqv_trans (rot_respects (hs s.im)) (rot_add _ _))) (four_eqv _ _ _ _)

theorem chiL_zero (s : C) : Eqv (chiL s (R.ofQ 0)) one := by
  have z : ∀ x : R, R.Eqv (-(x * R.ofQ 0)) (R.ofQ 0) := fun x =>
    RE.eqv [x] (e1 := .neg (.mul (.var 0) (.const 0))) (e2 := .const 0) fun _ => by pring
  refine eqv_trans (mul_respects (ofR_respects (R.eqv_trans (R.exp_respects (z s.re)) R.exp_zero))
    (eqv_trans (rot_respects (z s.im)) rot_zero)) ?_
  exact CE.eqv [] (e1 := .mul (.ofQ 1) (.ofQ 1)) (e2 := .ofQ 1) (fun _ => by cpart) (fun _ => by cpart)

/-! ### Finite sums -/

def csum : List C → C
  | [] => zero
  | z :: l => z + csum l

theorem csum_append : ∀ l l' : List C, Eqv (csum (l ++ l')) (csum l + csum l')
  | [], _ => eqv_symm (eqv_trans (add_comm _ _) (add_zero _))
  | z :: l, l' => eqv_trans (add_respects (eqv_refl z) (csum_append l l')) (eqv_symm (add_assoc _ _ _))

/-- `Σ_{e ≤ E} g e`. -/
def sumE (g : Nat → C) : Nat → C
  | 0 => g 0
  | E + 1 => sumE g E + g (E + 1)

theorem add_mul (a b c : C) : Eqv ((a + b) * c) (a * c + b * c) :=
  CE.eqv [a, b, c] (e1 := .mul (.add (.var 0) (.var 1)) (.var 2))
    (e2 := .add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2))) (fun _ => by cpart) (fun _ => by cpart)

/-! ### Boxes of the stages -/

/-- Prepend `e` to every vector. -/
def consAll (e : Nat) : List Vec → List Vec
  | [] => []
  | v :: l => (e :: v) :: consAll e l

/-- The concatenation `f 0 ++ … ++ f E`. -/
def allE (f : Nat → List Vec) : Nat → List Vec
  | 0 => f 0
  | E + 1 => allE f E ++ f (E + 1)

/-- **The box `[0, E]ⁿ` of stage `n`**: the vectors of length `n` with entries `≤ E`. -/
def box (E : Nat) : Nat → List Vec
  | 0 => [[]]
  | n + 1 => allE (fun e => consAll e (box E n)) E

/-- The values of a function of vectors along a list. -/
def mapV (f : Vec → C) : List Vec → List C
  | [] => []
  | v :: l => f v :: mapV f l

theorem mapV_append (f : Vec → C) : ∀ l l' : List Vec, mapV f (l ++ l') = mapV f l ++ mapV f l'
  | [], _ => rfl
  | v :: l, l' => congrArg (f v :: ·) (mapV_append f l l')

/-- `χ` at offset `j`: `p_{j+k}^{−s vₖ}`. -/
def npowF (s : C) (j : Nat) (v : Vec) : C := chiL s (ellFrom j v)

/-- One step along a ray: `χ_j(e :: v) = p_j^{−es} · χ_{j+1}(v)`. -/
theorem npowF_cons (s : C) (j e : Nat) (v : Vec) :
    Eqv (npowF s j (e :: v)) (chiL s (R.ofQ (qn e) * logP j) * npowF s (j + 1) v) :=
  chiL_add s _ _

theorem csum_consAll (s : C) (j e : Nat) : ∀ L : List Vec,
    Eqv (csum (mapV (npowF s j) (consAll e L))) (chiL s (R.ofQ (qn e) * logP j) * csum (mapV (npowF s (j + 1)) L))
  | [] => eqv_symm (CE.eqv [chiL s (R.ofQ (qn e) * logP j)] (e1 := .mul (CE.var 0) (.ofQ 0)) (e2 := .ofQ 0)
      (fun _ => by cpart) (fun _ => by cpart))
  | v :: L => eqv_trans (add_respects (npowF_cons s j e v) (csum_consAll s j e L)) (eqv_symm (mul_add _ _ _))

/-- **The Euler factor** `Σ_{e ≤ E} p_j^{−es}`. -/
def eul (s : C) (j E : Nat) : C := sumE (fun e => chiL s (R.ofQ (qn e) * logP j)) E

theorem csum_allE (s : C) (j : Nat) (L : List Vec) : ∀ E,
    Eqv (csum (mapV (npowF s j) (allE (fun e => consAll e L) E))) (eul s j E * csum (mapV (npowF s (j + 1)) L))
  | 0 => csum_consAll s j 0 L
  | E + 1 => by
    show Eqv (csum (mapV (npowF s j) (allE (fun e => consAll e L) E ++ consAll (E + 1) L))) _
    rw [mapV_append]
    exact eqv_trans (csum_append _ _) (eqv_trans (add_respects (csum_allE s j L E) (csum_consAll s j (E + 1) L))
      (eqv_symm (add_mul _ _ _)))

/-- **The truncated Euler product**: `∏_{i<n} Σ_{e ≤ E} p_{j+i}^{−es}`. -/
def eulProd (s : C) (E : Nat) : Nat → Nat → C
  | 0, _ => one
  | n + 1, j => eul s j E * eulProd s E n (j + 1)

/-- **The Euler product on the stages**: the product over the first `n` rays of the sums along them
is the sum of the character over the box `[0, E]ⁿ`. -/
theorem euler_stage (s : C) (E : Nat) : ∀ n j, Eqv (eulProd s E n j) (csum (mapV (npowF s j) (box E n)))
  | 0, _ => eqv_symm (eqv_trans (add_zero _) (chiL_zero s))
  | n + 1, j => eqv_trans (mul_respects (eqv_refl _) (euler_stage s E n (j + 1))) (eqv_symm (csum_allE s j _ E))

/-- At offset `0` the box terms are `n^{−s}` at the box's graphs: `χ_s(v) = npow s v`. -/
theorem npowF_zero (s : C) (v : Vec) : Eqv (npowF s 0 v) (npow s v) := eqv_refl _

end C

end TDLean.PureReal

/-
  TDLean.Biology.Dirac -- `bio_dirac_proofs.v`: hand-rolled rationals, a gene-interaction
  "commutator", a "risk score", and Gershgorin discs of a tridiagonal "protein Dirac matrix".

  ORACLE: biology/bio_dirac_proofs.v

  WHAT THE ROCQ FILE PROVES. Rationals as `(num : Z, den : positive)` with cross-multiplied
  equality, and their ring laws (true). The "commutator" `[a,b] = w(a→b) − w(b→a)` of a
  list of weighted gene interactions is antisymmetric and `[a,a] = 0` (true; it is a
  difference, not an operator commutator). Nine `Admitted` theorems; SIX ARE FALSE:
  * `commutator_jacobi` (the "Jacobi identity" stated there is not the Jacobi identity; it
    reduces to `2([a,b] − [a,c]) = 0`) -- `commutator_jacobi_false`;
  * `spectral_gap_nonneg` (a lower bound of two non-negatives need not be non-negative) --
    `spectral_gap_nonneg_false`;
  * `risk_le_one`: `risk_rational gap norm` is algebraically equal to `norm`, the gap
    cancels (`risk_eq_norm`), so "risk ≤ 1" fails at `norm = 2` -- `risk_le_one_false`. The
    proved "risk monotone decreasing in gap" is therefore an equality;
  * `connes_bound_exists` (needs a positive folding score; false at score 0) --
    `connes_bound_exists_false`;
  * `high_hydrophobicity_implies_ordered` (an interior residue has two neighbours, so the
    radii add to `3|c|`, not `2|c|`) -- `high_hydrophobicity_implies_ordered_false`;
  * `gap_monotone_in_hydrophobicity` (the perturbed entry is OFF-diagonal, so it widens the
    disc) -- `gap_monotone_in_hydrophobicity_false`.
  The other three are true and proved here: `connes_bound_monotone_in_score`,
  `disc_separation_antisym` (it is a symmetry, not an antisymmetry), and
  `dominant_row_positive_center`.

  The Section variables (`hydrophobicity`, `peptide_coupling`, `coupling_negative`, `plddt`,
  `plddt_bounded`, `spectral_gap`, `gap_nonneg`) are explicit parameters here. The
  evolutionary order (`Primitive < … < Human < CancerState`) is a table of literals, and the
  AlphaFold section restates its hypotheses; neither is ported.
-/
import Mathlib.Data.PNat.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

namespace TDLean.Biology.Dirac

/-! ## Rationals as pairs -/

/-- ORACLE: biology/bio_dirac_proofs.v : Rat -/
structure QRat where
  num : ℤ
  den : ℕ+
  deriving DecidableEq

/-- The denominator as an integer.
  ORACLE: biology/bio_dirac_proofs.v -- auxiliary to this port -/
def QRat.d (r : QRat) : ℤ := ((r.den : ℕ) : ℤ)

/-- ORACLE: biology/bio_dirac_proofs.v -- auxiliary to this port -/
theorem QRat.d_pos (r : QRat) : 0 < r.d := by
  unfold QRat.d; exact Int.natCast_pos.2 r.den.pos

/-- ORACLE: biology/bio_dirac_proofs.v : rat_eq -/
def ratEq (r s : QRat) : Prop := r.num * s.d = s.num * r.d

/-- ORACLE: biology/bio_dirac_proofs.v : rat_lt -/
def ratLt (r s : QRat) : Prop := r.num * s.d < s.num * r.d

/-- ORACLE: biology/bio_dirac_proofs.v : rat_le -/
def ratLe (r s : QRat) : Prop := r.num * s.d ≤ s.num * r.d

/-- ORACLE: biology/bio_dirac_proofs.v -- auxiliary to this port -/
instance (r s : QRat) : Decidable (ratEq r s) := inferInstanceAs (Decidable (_ = _))
/-- ORACLE: biology/bio_dirac_proofs.v -- auxiliary to this port -/
instance (r s : QRat) : Decidable (ratLt r s) := inferInstanceAs (Decidable (_ < _))
/-- ORACLE: biology/bio_dirac_proofs.v -- auxiliary to this port -/
instance (r s : QRat) : Decidable (ratLe r s) := inferInstanceAs (Decidable (_ ≤ _))

/-- ORACLE: biology/bio_dirac_proofs.v : rat_add -/
def add (r s : QRat) : QRat := ⟨r.num * s.d + s.num * r.d, r.den * s.den⟩

/-- ORACLE: biology/bio_dirac_proofs.v : rat_neg -/
def neg (r : QRat) : QRat := ⟨-r.num, r.den⟩

/-- ORACLE: biology/bio_dirac_proofs.v : rat_sub -/
def sub (r s : QRat) : QRat := add r (neg s)

/-- ORACLE: biology/bio_dirac_proofs.v : rat_mul -/
def mul (r s : QRat) : QRat := ⟨r.num * s.num, r.den * s.den⟩

/-- ORACLE: biology/bio_dirac_proofs.v : rat_zero -/
def zero : QRat := ⟨0, 1⟩

/-- ORACLE: biology/bio_dirac_proofs.v : rat_one -/
def one : QRat := ⟨1, 1⟩

/-- ORACLE: biology/bio_dirac_proofs.v : rat_abs -/
def qabs (r : QRat) : QRat := if 0 ≤ r.num then r else ⟨-r.num, r.den⟩

@[simp] theorem d_mul (r s : QRat) : (QRat.d ⟨r.num * s.num, r.den * s.den⟩) = r.d * s.d := by
  simp [QRat.d, PNat.mul_coe]

/-- ORACLE: biology/bio_dirac_proofs.v -- auxiliary to this port -/
theorem d_mk (n : ℤ) (p q : ℕ+) : QRat.d ⟨n, p * q⟩ = (p : ℤ) * (q : ℤ) := by
  simp [QRat.d, PNat.mul_coe]

/-- The field laws, up to `rat_eq`.
  ORACLE: biology/bio_dirac_proofs.v : rat_add_comm, rat_add_assoc, rat_add_zero_l,
  rat_add_zero_r, rat_neg_involution, rat_add_neg, rat_mul_comm, rat_mul_add_distrib_l,
  rat_den_pos, rat_lt_irrefl, rat_le_refl -/
theorem rat_laws (r s t : QRat) :
    ratEq (add r s) (add s r) ∧ ratEq (add (add r s) t) (add r (add s t)) ∧
      ratEq (add zero r) r ∧ ratEq (add r zero) r ∧ ratEq (neg (neg r)) r ∧
      ratEq (add r (neg r)) zero ∧ ratEq (mul r s) (mul s r) ∧
      ratEq (mul r (add s t)) (add (mul r s) (mul r t)) ∧
      0 < r.d ∧ ¬ ratLt r r ∧ ratLe r r := by
  simp only [ratEq, ratLt, ratLe, add, neg, mul, zero, QRat.d, PNat.mul_coe, Nat.cast_mul,
    PNat.one_coe, Nat.cast_one]
  refine ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, by ring,
    Int.natCast_pos.2 r.den.pos, Int.lt_irrefl _, Int.le_refl _⟩

/-! ## The interaction "commutator" -/

/-- ORACLE: biology/bio_dirac_proofs.v : InteractionKind -/
inductive InteractionKind
  | activates | represses | coExpresses | competes
  deriving DecidableEq

/-- ORACLE: biology/bio_dirac_proofs.v : interaction_sign, interaction_sign_abs -/
def interactionSign : InteractionKind → ℤ
  | .activates | .coExpresses => 1
  | .represses | .competes => -1

/-- ORACLE: biology/bio_dirac_proofs.v : GeneInteraction -/
structure GeneInteraction where
  fromGene : ℕ
  toGene : ℕ
  kind : InteractionKind
  wNum : ℤ
  wDen : ℕ+

/-- ORACLE: biology/bio_dirac_proofs.v : find_weight, signed_weight -/
def findWeight (is : List GeneInteraction) (a b : ℕ) : QRat :=
  match is.find? (fun i => i.fromGene == a && i.toGene == b) with
  | some i => ⟨interactionSign i.kind * i.wNum, i.wDen⟩
  | none => zero

/-- ORACLE: biology/bio_dirac_proofs.v : commutator -/
def commutator (is : List GeneInteraction) (a b : ℕ) : QRat :=
  sub (findWeight is a b) (findWeight is b a)

/-- ORACLE: biology/bio_dirac_proofs.v : commutator_antisymmetric, commutator_self_zero,
  commutator_zero_iff_symmetric, self_commutator_not_noncommutative -/
theorem commutator_facts (is : List GeneInteraction) (a b : ℕ) :
    ratEq (commutator is a b) (neg (commutator is b a)) ∧ ratEq (commutator is a a) zero ∧
      (ratEq (commutator is a b) zero ↔ ratEq (findWeight is a b) (findWeight is b a)) := by
  simp only [commutator, ratEq, sub, add, neg, zero, QRat.d, PNat.mul_coe, Nat.cast_mul,
    PNat.one_coe, Nat.cast_one]
  refine ⟨by ring, by ring, ?_⟩
  constructor <;> intro h <;> linear_combination h

/-- The Rocq "Jacobi identity" is false: one interaction `0 → 1` of weight 1 gives `2`.
  ORACLE: biology/bio_dirac_proofs.v:358 commutator_jacobi -/
theorem commutator_jacobi_false :
    ¬ ∀ (is : List GeneInteraction) (a b c : ℕ),
      ratEq (add (add (sub (commutator is a b) (commutator is a c))
          (sub (commutator is b c) (commutator is b a)))
        (sub (commutator is c a) (commutator is c b))) zero := by
  intro h
  have := h [⟨0, 1, .activates, 1, 1⟩] 0 1 2
  revert this; decide

/-! ## Spectral gap and risk -/

/-- ORACLE: biology/bio_dirac_proofs.v : SpectralGap, gap_is_effective -/
def GapIsEffective (above below eff : QRat) : Prop := ratLe eff above ∧ ratLe eff below

/-- ORACLE: biology/bio_dirac_proofs.v:384 spectral_gap_nonneg -/
theorem spectral_gap_nonneg_false :
    ¬ ∀ above below eff : QRat, ratLe zero above → ratLe zero below →
      GapIsEffective above below eff → ratLe zero eff := by
  intro h
  have := h zero zero ⟨-1, 1⟩ (by decide) (by decide) (by unfold GapIsEffective; decide)
  revert this; decide

/-- ORACLE: biology/bio_dirac_proofs.v : larger_gap_harder_to_perturb -/
theorem larger_gap_harder_to_perturb (g1 g2 d : QRat) (h : ratLe g2 g1) :
    ratLe (add g2 d) (add g1 d) := by
  have e1 : (add g2 d).d = g2.d * d.d := by simp only [add, QRat.d, PNat.mul_coe, Nat.cast_mul]
  have e2 : (add g1 d).d = g1.d * d.d := by simp only [add, QRat.d, PNat.mul_coe, Nat.cast_mul]
  show (g2.num * d.d + d.num * g2.d) * (add g1 d).d ≤ (g1.num * d.d + d.num * g1.d) * (add g2 d).d
  rw [e1, e2]
  have hd := d.d_pos
  have key : (g1.num * d.d + d.num * g1.d) * (g2.d * d.d) -
      (g2.num * d.d + d.num * g2.d) * (g1.d * d.d) =
      (d.d * d.d) * (g1.num * g2.d - g2.num * g1.d) := by ring
  have hk : 0 ≤ (d.d * d.d) * (g1.num * g2.d - g2.num * g1.d) :=
    Int.mul_nonneg (Int.mul_nonneg (Int.le_of_lt hd) (Int.le_of_lt hd)) (Int.sub_nonneg.2 h)
  rw [← key] at hk
  exact Int.sub_nonneg.1 hk

/-- ORACLE: biology/bio_dirac_proofs.v : risk_rational -/
def risk (gap norm : QRat) : QRat :=
  ⟨norm.num * ((gap.den * norm.den : ℕ+) : ℕ), norm.den * (gap.den * norm.den)⟩

/-- `risk_rational gap norm` is `norm`: the gap cancels. The intended `norm / (gap + norm)`
  is not what the Rocq definition computes.
  ORACLE: biology/bio_dirac_proofs.v : risk_rational, risk_monotone_in_gap,
  risk_monotone_in_norm, risk_nonneg, risk_zero_when_no_perturbation -/
theorem risk_eq_norm (gap norm : QRat) : ratEq (risk gap norm) norm := by
  simp only [ratEq, risk, QRat.d, PNat.mul_coe, Nat.cast_mul]; ring

/-- ORACLE: biology/bio_dirac_proofs.v:459 risk_le_one -/
theorem risk_le_one_false :
    ¬ ∀ gap norm : QRat, ratLe zero gap → ratLe zero norm → ratLe (risk gap norm) one := by
  intro h
  have := h zero ⟨2, 1⟩ (by decide) (by decide)
  revert this; decide

/-! ## Folding bound -/

/-- ORACLE: biology/bio_dirac_proofs.v : folding_bound -/
def foldingBound (n : ℕ) (fs : ℕ → QRat) (i : ℕ) : QRat := mul ⟨(2 * n : ℕ), 1⟩ (fs i)

/-- ORACLE: biology/bio_dirac_proofs.v:781 connes_bound_exists -/
theorem connes_bound_exists_false :
    ¬ ∀ (n : ℕ) (fs : ℕ → QRat) (i : ℕ), 0 < n → ∃ C, ratLt zero C ∧ C = foldingBound n fs i := by
  intro h
  obtain ⟨C, hC, rfl⟩ := h 1 (fun _ => zero) 0 one_pos
  revert hC; decide

/-- Proved; `Admitted` in Rocq.
  ORACLE: biology/bio_dirac_proofs.v:798 connes_bound_monotone_in_score -/
theorem connes_bound_monotone_in_score (n : ℕ) (fs1 fs2 : ℕ → QRat) (i : ℕ)
    (h : ratLe (fs1 i) (fs2 i)) : ratLe (foldingBound n fs1 i) (foldingBound n fs2 i) := by
  simp only [ratLe, foldingBound, mul, QRat.d, Nat.cast_mul, one_mul] at h ⊢
  have h0 : (0 : ℤ) ≤ 2 * (n : ℤ) := by positivity
  push_cast
  nlinarith [mul_le_mul_of_nonneg_left h h0]

/-! ## Gershgorin discs -/

/-- ORACLE: biology/bio_dirac_proofs.v : row_radius -/
def rowRadiusAux (D : ℕ → ℕ → QRat) (i : ℕ) : ℕ → QRat
  | 0 => zero
  | j + 1 => if i = j then rowRadiusAux D i j else add (rowRadiusAux D i j) (qabs (D i j))

/-- ORACLE: biology/bio_dirac_proofs.v : row_radius -/
def rowRadius (D : ℕ → ℕ → QRat) (n i : ℕ) : QRat := rowRadiusAux D i n

/-- ORACLE: biology/bio_dirac_proofs.v : disc_separation -/
def discSep (D : ℕ → ℕ → QRat) (n i j : ℕ) : QRat :=
  sub (qabs (sub (D i i) (D j j))) (add (rowRadius D n i) (rowRadius D n j))

/-- The separation is SYMMETRIC (literally equal), which is what the Rocq statement says;
  its comment calls it "anti-symmetric". Proved; `Admitted` in Rocq.
  ORACLE: biology/bio_dirac_proofs.v:968 disc_separation_antisym -/
theorem discSep_symm (D : ℕ → ℕ → QRat) (n i j : ℕ) : discSep D n i j = discSep D n j i := by
  have qabs_neg : ∀ r : QRat, qabs ⟨-r.num, r.den⟩ = qabs r := by
    rintro ⟨m, e⟩
    simp only [qabs]
    split_ifs <;> simp only [QRat.mk.injEq, and_true, neg_neg] <;> omega
  have sub_swap : ∀ a b : QRat, sub b a = ⟨-(sub a b).num, (sub a b).den⟩ := by
    intro a b
    simp only [sub, add, neg, QRat.mk.injEq, QRat.d]
    exact ⟨by ring, mul_comm _ _⟩
  have add_comm' : ∀ a b : QRat, add a b = add b a := by
    intro a b
    simp only [add, QRat.mk.injEq]
    exact ⟨by ring, mul_comm _ _⟩
  simp only [discSep]
  rw [sub_swap (D i i) (D j j), qabs_neg, add_comm' (rowRadius D n i)]

/-- ORACLE: biology/bio_dirac_proofs.v -- auxiliary to this port -/
theorem rowRadiusAux_nonneg (D : ℕ → ℕ → QRat) (i : ℕ) : ∀ j, 0 ≤ (rowRadiusAux D i j).num
  | 0 => Int.le_refl 0
  | j + 1 => by
      have ih := rowRadiusAux_nonneg D i j
      unfold rowRadiusAux
      split_ifs
      · exact ih
      · have hR := (rowRadiusAux D i j).d_pos
        show 0 ≤ (rowRadiusAux D i j).num * (qabs (D i j)).d +
          (qabs (D i j)).num * (rowRadiusAux D i j).d
        have hq : 0 ≤ (qabs (D i j)).num := by
          unfold qabs; split_ifs with h
          · exact h
          · show 0 ≤ -(D i j).num; omega
        exact Int.add_nonneg (Int.mul_nonneg ih (Int.le_of_lt (qabs (D i j)).d_pos))
          (Int.mul_nonneg hq (Int.le_of_lt hR))

/-- Proved; `Admitted` in Rocq.
  ORACLE: biology/bio_dirac_proofs.v:996 dominant_row_positive_center -/
theorem dominant_row_positive_center (D : ℕ → ℕ → QRat) (n i : ℕ)
    (h : ratLt (rowRadius D n i) (qabs (D i i))) : ratLt zero (qabs (D i i)) := by
  have h0 : 0 ≤ (rowRadius D n i).num := rowRadiusAux_nonneg D i n
  have hR := (rowRadius D n i).d_pos
  have hQ := (qabs (D i i)).d_pos
  have h1 : 0 ≤ (rowRadius D n i).num * (qabs (D i i)).d := Int.mul_nonneg h0 (Int.le_of_lt hQ)
  have h2 : 0 < (qabs (D i i)).num * (rowRadius D n i).d := Int.lt_of_le_of_lt h1 h
  have h3 : 0 < (qabs (D i i)).num := Int.pos_of_mul_pos_left h2 hR
  show 0 * (qabs (D i i)).d < (qabs (D i i)).num * 1
  rw [Int.zero_mul, Int.mul_one]; exact h3

/-- The tridiagonal "protein Dirac matrix".
  ORACLE: biology/bio_dirac_proofs.v : protein_D -/
def proteinD (hydro : ℕ → QRat) (c : QRat) (_n i j : ℕ) : QRat :=
  if i = j then hydro i else if i + 1 = j ∨ i = j + 1 then c else zero

/-- With coupling `c = −1`, `n = 3`, `i = 1`, `h₁ = 5/2`, `h₀ = h₂ = 0`: the hypothesis
  `2|c| < h₁ − h₂` holds but the separation is `5/2 − 3 < 0` (residue 1 has two neighbours).
  ORACLE: biology/bio_dirac_proofs.v:1046 high_hydrophobicity_implies_ordered -/
theorem high_hydrophobicity_implies_ordered_false :
    ¬ ∀ (hydro : ℕ → QRat) (c : QRat), ratLt c zero → ∀ n i, i < n →
      ratLt (add (qabs c) (qabs c)) (sub (hydro i) (hydro (i + 1))) →
      ratLt zero (discSep (proteinD hydro c n) n i (i + 1)) := by
  intro h
  have := h (fun k => if k = 1 then ⟨5, 2⟩ else zero) ⟨-1, 1⟩ (by decide) 3 1 (by decide)
    (by decide)
  revert this; decide

/-- Adding 1 to an OFF-diagonal entry widens disc `i`: at `n = 3`, `i = 0`, `j = 2` the
  separation drops from `−2` to `−3`.
  ORACLE: biology/bio_dirac_proofs.v:1062 gap_monotone_in_hydrophobicity -/
theorem gap_monotone_in_hydrophobicity_false :
    ¬ ∀ (hydro : ℕ → QRat) (c : QRat), ratLt c zero → ∀ n i j, i < n → j < n → i ≠ j →
      ratLe (discSep (proteinD hydro c n) n i j)
        (discSep (fun i' j' => if i' = i ∧ j' = j then add (proteinD hydro c n i j) one
          else proteinD hydro c n i' j') n i j) := by
  intro h
  have := h (fun _ => zero) ⟨-1, 1⟩ (by decide) 3 0 2 (by decide) (by decide) (by decide)
  revert this; decide

end TDLean.Biology.Dirac

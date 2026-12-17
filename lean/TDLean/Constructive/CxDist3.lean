/-
  TDLean.Constructive.CxDist3 -- **(Dist), part 3: the Gaussian class indicators and the coset count
  `β + g′ℤ[i] = ⊔_{c<p} (β + g′c + gℤ[i])`**, choice-free.

  With `p = a₀² + b₀²`, `u a₀ + w b₀ = 1`, `m = 4p`, `g = (2+2i)p`, `g′ = (2+2i)π`, `π = a₀ + b₀ i`:
  * `Cx.ifc P`: the indicator of a decidable proposition; `Cx.icl_ifc`: the class indicator of
    `CxClassLimit2` as an `Int.emod` condition;
  * **`Cx.cGc m e₁ e₂`** `:= m ∣ e₁ + e₂ ∧ m ∣ e₂ − e₁` (`e₁ + e₂ i ∈ gℤ[i]`) and **`Cx.coset_iff`**: the two
    classes mod `4p` of `Cx.ClsG` (`(b₁, b₂)` and `(b₁ + 2p, b₂ + 2p)`) are exactly `β + gℤ[i]`;
  * **`Cx.coset_count`**: with `s = e₁ + e₂`, `t = e₂ − e₁`,
    `#{c < p : 4p ∣ s − 4ca₀, 4p ∣ t − 4cb₀} = [4p ∣ a₀s + b₀t ∧ 4p ∣ a₀t − b₀s]`, i.e.
    `Σ_{c<p} [α − β − g′c ∈ gℤ[i]] = [π̄(α − β) ∈ gℤ[i]]` (existence by Bézout, uniqueness mod `p`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxDist2
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Indicators of decidable propositions -/

/-- **`[P]`** for a decidable `P`. -/
def ifc (P : Prop) [Decidable P] : Cx := if P then ofR (R.ofQ 1) else ofR (R.ofQ 0)

theorem ifc_pos {P : Prop} [Decidable P] (h : P) : Eqv (ifc P) (ofR (R.ofQ 1)) := by
  unfold ifc; rw [if_pos h]; exact eqv_refl _

theorem ifc_neg {P : Prop} [Decidable P] (h : ¬P) : Eqv (ifc P) (ofR (R.ofQ 0)) := by
  unfold ifc; rw [if_neg h]; exact eqv_refl _

theorem ifc_congr {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) : Eqv (ifc P) (ifc Q) := by
  by_cases hp : P
  · exact eqv_trans (ifc_pos hp) (eqv_symm (ifc_pos (h.1 hp)))
  · exact eqv_trans (ifc_neg hp) (eqv_symm (ifc_neg (fun hq => hp (h.2 hq))))

theorem ifc_and {P Q : Prop} [Decidable P] [Decidable Q] : Eqv (ifc P * ifc Q) (ifc (P ∧ Q)) := by
  by_cases hp : P
  · by_cases hq : Q
    · exact eqv_trans (mul_respects (ifc_pos hp) (ifc_pos hq)) (eqv_trans (one_mul_eqv' _)
        (eqv_symm (ifc_pos ⟨hp, hq⟩)))
    · exact eqv_trans (mul_respects (eqv_refl _) (ifc_neg hq)) (eqv_trans (mul_zero_eqv _)
        (eqv_symm (ifc_neg fun h => hq h.2)))
  · exact eqv_trans (mul_respects (ifc_neg hp) (eqv_refl _)) (eqv_trans (zero_mul_eqv _)
      (eqv_symm (ifc_neg fun h => hp h.1)))

theorem ifc_add {P Q : Prop} [Decidable P] [Decidable Q] (hx : ¬(P ∧ Q)) :
    Eqv (ifc P + ifc Q) (ifc (P ∨ Q)) := by
  by_cases hp : P
  · have hq : ¬Q := fun hq => hx ⟨hp, hq⟩
    exact eqv_trans (add_respects (ifc_pos hp) (ifc_neg hq)) (eqv_trans (eqv_symm (add_zero' _))
      (eqv_symm (ifc_pos (Or.inl hp))))
  · by_cases hq : Q
    · exact eqv_trans (add_respects (ifc_neg hp) (ifc_pos hq)) (eqv_trans (zero_add' _)
        (eqv_symm (ifc_pos (Or.inr hq))))
    · exact eqv_trans (add_respects (ifc_neg hp) (ifc_neg hq)) (eqv_trans (zero_add' _)
        (eqv_symm (ifc_neg fun h => h.elim hp hq)))

theorem ifc_mul_le (P : Prop) [Decidable P] (X : Cx) : R.Le (norm (ifc P * X)) (norm X) := by
  by_cases hp : P
  · exact R.le_of_eqv (norm_respects (eqv_trans (mul_respects (ifc_pos hp) (eqv_refl _)) (one_mul_eqv' X)))
  · exact R.le_trans (R.le_of_eqv (norm_zero_eqv (eqv_trans (mul_respects (ifc_neg hp) (eqv_refl _))
      (zero_mul_eqv X)))) (norm_nonneg X)

/-! ## Class indicators as `emod` conditions -/

theorem ncs1 (P : Nat) : ((P + 1 : Nat) : Int) = (P : Int) + 1 := by omega

theorem imod_cast (P : Nat) (n : Int) : ((imod P n : Nat) : Int) = n % ((P : Int) + 1) := by
  cases n with
  | ofNat m =>
    show (((m % (P + 1) : Nat)) : Int) = ((m : Nat) : Int) % ((P : Int) + 1)
    rw [Int.natCast_emod, ncs1]
  | negSucc m =>
    show (((P + 1 - (m + 1) % (P + 1)) % (P + 1) : Nat) : Int) = Int.negSucc m % ((P : Int) + 1)
    have hq0 := Nat.div_add_mod (m + 1) (P + 1)
    have htlt := Nat.mod_lt (m + 1) (Nat.succ_pos P)
    generalize (m + 1) % (P + 1) = t at hq0 htlt ⊢
    generalize (m + 1) / (P + 1) = q at hq0
    have hqI : ((P : Int) + 1) * (q : Int) + (t : Int) = (m : Int) + 1 := by
      have := congrArg (fun z : Nat => (z : Int)) hq0
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] at this
      exact this
    rcases Nat.eq_zero_or_pos t with h0 | hpos
    · subst h0
      rw [Nat.sub_zero, Nat.mod_self]
      have e : Int.negSucc m = ((P : Int) + 1) * (-(q : Int)) := by
        rw [Int.negSucc_eq]; rw [Int.natCast_zero, Int.add_zero] at hqI; rw [← hqI]; iring
      rw [e, Int.mul_emod_right]; rfl
    · rw [Nat.mod_eq_of_lt (show P + 1 - t < P + 1 by omega)]
      have e1 : ((P + 1 - t : Nat) : Int) = (P : Int) + 1 - t := by omega
      have e : Int.negSucc m = ((P : Int) + 1 - t) + ((P : Int) + 1) * (-(q : Int) - 1) := by
        rw [Int.negSucc_eq, ← hqI]; iring
      rw [e1, e, Int.add_mul_emod_self_left, Int.emod_eq_of_lt (by omega) (by omega)]

theorem icl_ifc (P b : Nat) (a : Int) :
    Eqv (icl P (b % (P + 1)) a) (ifc (a % ((P : Int) + 1) = (b : Int) % ((P : Int) + 1))) := by
  have key : imod P a = b % (P + 1) ↔ a % ((P : Int) + 1) = (b : Int) % ((P : Int) + 1) := by
    rw [← imod_cast, show (b : Int) % ((P : Int) + 1) = ((b % (P + 1) : Nat) : Int) by
      rw [Int.natCast_emod, ncs1]]
    exact Int.ofNat_inj.symm
  unfold icl ifc
  by_cases h : imod P a = b % (P + 1)
  · rw [if_pos h, if_pos (key.1 h)]; exact eqv_refl _
  · rw [if_neg h, if_neg (fun h' => h (key.2 h'))]; exact eqv_refl _

/-! ## Divisibility helpers -/

theorem emz_iff {m x : Int} : x % m = 0 ↔ m ∣ x := Int.dvd_iff_emod_eq_zero.symm

theorem emod_eq_iff_dvd {m x y : Int} : x % m = y % m ↔ m ∣ x - y := by
  rw [Int.emod_eq_emod_iff_emod_sub_eq_zero, emz_iff]

theorem dvd_two_p_false {pN : Int} (h1 : 1 ≤ pN) (h : 4 * pN ∣ 2 * pN) : False := by
  obtain ⟨k, hk⟩ := h
  rcases Int.lt_or_le k 1 with hk1 | hk1
  · have : k ≤ 0 := by omega
    have : (4 * pN) * k ≤ (4 * pN) * 0 := Int.mul_le_mul_of_nonneg_left this (by omega)
    omega
  · have : (4 * pN) * 1 ≤ (4 * pN) * k := Int.mul_le_mul_of_nonneg_left hk1 (by omega)
    omega

/-- **The Gaussian class**: `e₁ + e₂ i ∈ (2+2i)p ℤ[i]` iff `4p ∣ e₁ + e₂` and `4p ∣ e₂ − e₁`. -/
abbrev cGc (m e1 e2 : Int) : Prop := (e1 + e2) % m = 0 ∧ (e2 - e1) % m = 0

/-- **The two classes mod `4p` form one class mod `g = (2+2i)p`.** -/
theorem coset_iff {pN : Int} (_h1 : 1 ≤ pN) (e1 e2 : Int) :
    ((4 * pN ∣ e1 ∧ 4 * pN ∣ e2) ∨ (4 * pN ∣ e1 - 2 * pN ∧ 4 * pN ∣ e2 - 2 * pN)) ↔ cGc (4 * pN) e1 e2 := by
  unfold cGc
  rw [emz_iff, emz_iff]
  constructor
  · rintro (⟨⟨k, hk⟩, ⟨l, hl⟩⟩ | ⟨⟨k, hk⟩, ⟨l, hl⟩⟩)
    · exact ⟨⟨k + l, by ilinear_combination hk + hl⟩, ⟨l - k, by ilinear_combination hl - hk⟩⟩
    · exact ⟨⟨k + l + 1, by ilinear_combination hk + hl⟩, ⟨l - k, by ilinear_combination hl - hk⟩⟩
  · rintro ⟨⟨k, hk⟩, ⟨l, hl⟩⟩
    have hD := Int.emod_two_eq (k - l)
    have hdiv : k - l = 2 * ((k - l) / 2) + (k - l) % 2 := by omega
    generalize (k - l) / 2 = j at hdiv
    rcases hD with h0 | h1'
    · rw [h0] at hdiv
      refine Or.inl ⟨⟨j, ?_⟩, ⟨j + l, ?_⟩⟩
      · have : 2 * e1 = 2 * (4 * pN * j) := by ilinear_combination hk - hl + (4 * pN) * hdiv
        omega
      · have : 2 * e2 = 2 * (4 * pN * (j + l)) := by ilinear_combination hk + hl + (4 * pN) * hdiv
        omega
    · rw [h1'] at hdiv
      refine Or.inr ⟨⟨j, ?_⟩, ⟨j + l, ?_⟩⟩
      · have : 2 * (e1 - 2 * pN) = 2 * (4 * pN * j) := by ilinear_combination hk - hl + (4 * pN) * hdiv
        omega
      · have : 2 * (e2 - 2 * pN) = 2 * (4 * pN * (j + l)) := by ilinear_combination hk + hl + (4 * pN) * hdiv
        omega

theorem coset_excl {pN : Int} (h1 : 1 ≤ pN) (e1 e2 : Int) :
    ¬((4 * pN ∣ e1 ∧ 4 * pN ∣ e2) ∧ (4 * pN ∣ e1 - 2 * pN ∧ 4 * pN ∣ e2 - 2 * pN)) := by
  rintro ⟨⟨h, _⟩, ⟨h', _⟩⟩
  exact dvd_two_p_false h1 (by have := Int.dvd_sub h h'; rwa [show e1 - (e1 - 2 * pN) = 2 * pN by iring] at this)

/-! ## The coset count -/

section Count

variable {a0 b0 u w : Int} {pN : Nat} (hp : (pN : Int) = a0 * a0 + b0 * b0) (hbez : u * a0 + w * b0 = 1)
  (h1 : 1 ≤ pN)

/-- The condition of the class `β + g′c` (in the coordinates `s = e₁ + e₂`, `t = e₂ − e₁`). -/
abbrev Cc (pN : Nat) (a0 b0 s t : Int) (c : Nat) : Prop :=
  (s - 4 * (c : Int) * a0) % (4 * (pN : Int)) = 0 ∧ (t - 4 * (c : Int) * b0) % (4 * (pN : Int)) = 0

/-- The condition `π̄(α − β) ∈ gℤ[i]`. -/
abbrev Qc (pN : Nat) (a0 b0 s t : Int) : Prop :=
  (a0 * s + b0 * t) % (4 * (pN : Int)) = 0 ∧ (a0 * t - b0 * s) % (4 * (pN : Int)) = 0

include hp in
theorem cc_q {s t : Int} {c : Nat} (h : Cc pN a0 b0 s t c) : Qc pN a0 b0 s t := by
  obtain ⟨h1, h2⟩ := h
  rw [emz_iff] at h1 h2
  obtain ⟨k, hk⟩ := h1
  obtain ⟨l, hl⟩ := h2
  exact ⟨emz_iff.2 ⟨(c : Int) + a0 * k + b0 * l, by ilinear_combination a0 * hk + b0 * hl - 4 * (c : Int) * hp⟩,
    emz_iff.2 ⟨a0 * l - b0 * k, by ilinear_combination a0 * hl - b0 * hk⟩⟩

include hp hbez h1 in
/-- **Existence** (Bézout): `π̄(α − β) ∈ gℤ[i]` gives a class `c < p` with `α − β − g′c ∈ gℤ[i]`. -/
theorem q_cc {s t : Int} (h : Qc pN a0 b0 s t) : ∃ c, c < pN ∧ Cc pN a0 b0 s t c := by
  obtain ⟨hq1, hq2⟩ := h
  rw [emz_iff] at hq1 hq2
  obtain ⟨k, hk⟩ := hq1
  obtain ⟨l, hl⟩ := hq2
  have hp0 : (pN : Int) ≠ 0 := by omega
  have hs : s = 4 * (a0 * k - b0 * l) :=
    Int.eq_of_mul_eq_mul_left hp0 (by ilinear_combination a0 * hk - b0 * hl + s * hp)
  have ht : t = 4 * (a0 * l + b0 * k) :=
    Int.eq_of_mul_eq_mul_left hp0 (by ilinear_combination a0 * hl + b0 * hk + t * hp)
  have hC := Int.emod_add_mul_ediv (u * (a0 * k - b0 * l) + w * (a0 * l + b0 * k)) (pN : Int)
  have hnn := Int.emod_nonneg (u * (a0 * k - b0 * l) + w * (a0 * l + b0 * k)) hp0
  have hlt := Int.emod_lt_of_pos (u * (a0 * k - b0 * l) + w * (a0 * l + b0 * k)) (show (0 : Int) < pN by omega)
  generalize (u * (a0 * k - b0 * l) + w * (a0 * l + b0 * k)) / (pN : Int) = qq at hC
  generalize hr : (u * (a0 * k - b0 * l) + w * (a0 * l + b0 * k)) % (pN : Int) = r at hC hnn hlt
  refine ⟨r.toNat, by omega, ?_⟩
  have hc0 : ((r.toNat : Nat) : Int) = (u * (a0 * k - b0 * l) + w * (a0 * l + b0 * k)) - pN * qq := by omega
  refine ⟨emz_iff.2 ⟨a0 * qq - w * l, ?_⟩, emz_iff.2 ⟨b0 * qq + u * l, ?_⟩⟩
  · ilinear_combination hs - 4 * a0 * hc0 - 4 * (a0 * k - b0 * l) * hbez + 4 * w * l * hp
  · ilinear_combination ht - 4 * b0 * hc0 - 4 * (a0 * l + b0 * k) * hbez - 4 * u * l * hp

include hbez in
/-- **Uniqueness** modulo `p`. -/
theorem cc_unique {s t : Int} {c c' : Nat} (hc : Cc pN a0 b0 s t c) (hc' : Cc pN a0 b0 s t c')
    (hlt : c < pN) (hlt' : c' < pN) : c = c' := by
  obtain ⟨h1, h2⟩ := hc
  obtain ⟨h1', h2'⟩ := hc'
  rw [emz_iff] at h1 h2 h1' h2'
  obtain ⟨k, hk⟩ := h1
  obtain ⟨l, hl⟩ := h2
  obtain ⟨k', hk'⟩ := h1'
  obtain ⟨l', hl'⟩ := h2'
  have h4 : 4 * ((c' : Int) - c) = 4 * ((pN : Int) * (u * (k - k') + w * (l - l'))) := by
    ilinear_combination (-4 * ((c' : Int) - c)) * hbez + u * (hk - hk') + w * (hl - hl')
  have h5 : ((c' : Int) - c) = (pN : Int) * (u * (k - k') + w * (l - l')) := by omega
  have h6 : ((c' : Int) - c) % (pN : Int) = 0 := by rw [h5]; exact Int.mul_emod_right _ _
  have := mod_small_zero (show (0 : Int) < pN by omega) (by omega) (by omega) h6
  omega

include hp hbez h1 in
/-- **The coset count** `Σ_{c<p} [α − β − g′c ∈ gℤ[i]] = [π̄(α − β) ∈ gℤ[i]]`. -/
theorem coset_count (s t : Int) :
    Eqv (esum (fun c => ifc (Cc pN a0 b0 s t c)) pN) (ifc (Qc pN a0 b0 s t)) := by
  by_cases hQ : Qc pN a0 b0 s t
  · obtain ⟨c0, hc0lt, hc0⟩ := q_cc hp hbez h1 hQ
    refine eqv_trans (esum_one_term hc0lt fun k hk hne => ifc_neg fun hk' => hne
      (cc_unique hbez hk' hc0 hk hc0lt)) ?_
    exact eqv_trans (ifc_pos hc0) (eqv_symm (ifc_pos hQ))
  · exact eqv_trans (esum_zeroN _ fun c _ => ifc_neg fun h => hQ (cc_q hp h)) (eqv_symm (ifc_neg hQ))

end Count

end Cx

end TDLean.Constructive

/-! ## Axiom audit -/

/-- info: 'TDLean.Constructive.Cx.coset_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.coset_iff

/-- info: 'TDLean.Constructive.Cx.coset_count' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.coset_count

/-- info: 'TDLean.Constructive.Cx.icl_ifc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Constructive.Cx.icl_ifc

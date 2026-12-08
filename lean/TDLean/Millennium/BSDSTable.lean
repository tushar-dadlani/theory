import TDLean.Millennium.BSDSHecke
import TDLean.Millennium.BSDSTheta1
import TDLean.Millennium.BSD41ThetaQ3

/-!
# Sextic twists: the weight table of `ψ_D` on `(ℤ/144|D|)²` in the coordinates of `u² + 3v²`,
choice-free

* `chiD_isU`: `χ_D(α) ∈ {0} ∪ {units}` for every `α` (closure of `{uW k}` under products,
  conjugation and the local factors);
* `kP z`: the index of the primary associate (`kP_spec`, `kP_unique`: exactly one of the six
  associates of `z` with `3 ∤ N z` is primary; `kP` depends on `z` mod 3 only);
* `tabZ D β = 1` iff `β = ψ_D(α)` for the primary associate `α` of `β` (`tabZ_congr`: periodic
  mod `72|D|`);
* `TS D r s = [r ≡ s (2)] tabZ D ⟨(r + s)/2, s⟩` on `(ℤ/NS D)²`, `NS D = 144|D|`, `|TS| ≤ 1`.

For `α ↦ (a, b) = (Tr ψ_D(α), Im ψ_D(α))` one has `a² + 3b² = 4 N α`, so

* **`cUK_TS`**: `cUK 0 2 (NS D) (TS D) (4m) = thetaS D m` (the lattice coefficient of the table is
  the trace Hecke coefficient), and `cUK_TS_off`: it vanishes off `4ℕ`.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.SX

open TDLean.Constructive TDLean.Factor TDLean.Factor.FactorGraph
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF (tcBox tcIn tcBox_congr tcBox_add tcBox_mul tcBox_zero tcBox_one
  tcBox_reindex)
open TDLean.Constructive.Cx (mdP mdP_cast zbx41)
open ZW

set_option linter.unusedSectionVars false
set_option linter.style.show false

/-! ## 1. `χ_D` takes values in `{0} ∪ units` -/

/-- `z = uW k` for some `k` (`uW k = 0` for `k ≥ 6`). -/
def IsUW (z : ZW) : Prop := ∃ k : ℕ, z = uW k

theorem uW_big : ∀ k, 6 ≤ k → uW k = 0
  | _ + 6, _ => rfl

theorem uW_red (a : ℕ) : ∃ a', a' < 7 ∧ uW a = uW a' := by
  rcases Nat.lt_or_ge a 7 with h | h
  · exact ⟨a, h, rfl⟩
  · exact ⟨6, by decide, by rw [uW_big a (by omega), uW_big 6 (by decide)]⟩

theorem uW_mul_fin : ∀ a, a < 7 → ∀ b, b < 7 → ∃ c, c < 7 ∧ uW a * uW b = uW c := by
  decide +kernel

theorem uW_cj_fin : ∀ a, a < 7 → ∃ c, c < 7 ∧ cjW (uW a) = uW c := by decide +kernel

theorem isU_mul {z w : ZW} (hz : IsUW z) (hw : IsUW w) : IsUW (z * w) := by
  obtain ⟨a, rfl⟩ := hz
  obtain ⟨b, rfl⟩ := hw
  obtain ⟨a', ha, ea⟩ := uW_red a
  obtain ⟨b', hb, eb⟩ := uW_red b
  obtain ⟨c, _, ec⟩ := uW_mul_fin a' ha b' hb
  exact ⟨c, by rw [ea, eb, ec]⟩

theorem isU_cj {z : ZW} (hz : IsUW z) : IsUW (cjW z) := by
  obtain ⟨a, rfl⟩ := hz
  obtain ⟨a', ha, ea⟩ := uW_red a
  obtain ⟨c, _, ec⟩ := uW_cj_fin a' ha
  exact ⟨c, by rw [ea, ec]⟩

theorem isU_one : IsUW 1 := ⟨0, rfl⟩

/-- `t ∈ {−1, 0, 1}`. -/
def T3 (t : ℤ) : Prop := t = -1 ∨ t = 0 ∨ t = 1

theorem t3_mul {s t : ℤ} (hs : T3 s) (ht : T3 t) : T3 (s * t) := by
  rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

theorem isU_t3 {t : ℤ} (ht : T3 t) : IsUW (t : ZW) := by
  rcases ht with rfl | rfl | rfl
  · exact ⟨3, rfl⟩
  · exact ⟨6, rfl⟩
  · exact ⟨0, rfl⟩

theorem pf_closed {M : Type*} [CommRing M] (P : M → Prop) (h1 : P 1)
    (hm : ∀ a b, P a → P b → P (a * b)) (g : ℕ → M) (hg : ∀ l, IsPrime l → P (g l)) :
    ∀ f n, P (pf g f n)
  | 0, _ => h1
  | f + 1, n => by
    unfold pf
    by_cases h2 : 2 ≤ n
    · rw [if_pos h2]
      exact hm _ _ (hg _ (TDLean.Millennium.BSD.QT.lf_facts h2).1) (pf_closed P h1 hm g hg f _)
    · rw [if_neg h2]; exact h1

theorem c4r_t3 (r : ℕ) : T3 (c4r r) := by
  unfold c4r
  by_cases h1 : r = 1
  · rw [if_pos h1]; exact Or.inr (Or.inr rfl)
  · rw [if_neg h1]
    by_cases h3 : r = 3
    · rw [if_pos h3]; exact Or.inl rfl
    · rw [if_neg h3]; exact Or.inr (Or.inl rfl)

theorem c8r_t3 (r : ℕ) : T3 (TDLean.Millennium.BSD.BC.c8r r) := by
  unfold TDLean.Millennium.BSD.BC.c8r
  by_cases h1 : r = 1 ∨ r = 7
  · rw [if_pos h1]; exact Or.inr (Or.inr rfl)
  · rw [if_neg h1]
    by_cases h3 : r = 3 ∨ r = 5
    · rw [if_pos h3]; exact Or.inl rfl
    · rw [if_neg h3]; exact Or.inr (Or.inl rfl)

theorem leg_t3 {l : ℕ} (hl : IsPrime l) (t : ℤ) : T3 (TDLean.Millennium.BSD.CF.leg l t) := by
  have h := TDLean.Millennium.BSD.CF.sqc_le_two hl t
  unfold TDLean.Millennium.BSD.CF.leg
  rcases Nat.lt_or_ge (TDLean.Millennium.BSD.CF.sqc l t) 1 with h0 | h0
  · rw [show TDLean.Millennium.BSD.CF.sqc l t = 0 by omega]; exact Or.inl rfl
  · rcases Nat.lt_or_ge (TDLean.Millennium.BSD.CF.sqc l t) 2 with h1 | h1
    · rw [show TDLean.Millennium.BSD.CF.sqc l t = 1 by omega]; exact Or.inr (Or.inl rfl)
    · rw [show TDLean.Millennium.BSD.CF.sqc l t = 2 by omega]; exact Or.inr (Or.inr rfl)

theorem qL_t3 {l : ℕ} (hl : IsPrime l) (t : ℤ) : T3 (qL l t) := by
  unfold qL
  by_cases h2 : l = 2
  · rw [if_pos h2]; exact c8r_t3 _
  · rw [if_neg h2]
    by_cases h4 : l % 4 = 1
    · rw [if_pos h4]; exact leg_t3 hl t
    · rw [if_neg h4]; exact t3_mul (leg_t3 hl t) (c4r_t3 _)

theorem qD_t3 (D t : ℤ) : T3 (qD D t) := by
  unfold qD
  refine t3_mul ?_ (pf_closed T3 (Or.inr (Or.inr rfl)) (fun _ _ => t3_mul) _
    (fun l hl => qL_t3 hl t) _ _)
  by_cases h : D < 0
  · rw [if_pos h]; exact c4r_t3 _
  · rw [if_neg h]; exact Or.inr (Or.inr rfl)

theorem chiL'_isU {l : ℕ} (z : ZW) : IsUW (chiL' l z) := by
  unfold chiL'
  by_cases h3 : l = 3
  · rw [if_pos h3]; exact ⟨_, rfl⟩
  · rw [if_neg h3]
    unfold chiL
    by_cases h1 : l % 3 = 1
    · rw [if_pos h1]
      unfold chiS c3
      exact isU_mul (by rw [pow_two]; exact isU_mul ⟨_, rfl⟩ ⟨_, rfl⟩)
        (isU_cj (by rw [pow_two]; exact isU_mul ⟨_, rfl⟩ ⟨_, rfl⟩))
    · rw [if_neg h1]
      by_cases h2 : l % 3 = 2
      · rw [if_pos h2]; exact ⟨_, rfl⟩
      · rw [if_neg h2]; exact isU_one

/-- **`χ_D(z)` is `0` or a unit**, for every `z`. -/
theorem chiD_isU (D : ℤ) (z : ZW) : IsUW (chiD D z) := by
  unfold chiD cubD
  exact isU_mul (isU_t3 (qD_t3 D _)) (isU_cj (pf_closed IsUW isU_one (fun _ _ => isU_mul) _
    (fun l _ => chiL'_isU z) _ _))

/-! ## 2. The primary associate -/

/-- `uW k · ⟨r, s⟩` is primary (`r, s` residues). -/
def primR (k r s : ℕ) : Prop :=
  (uW k * ⟨(r : ℤ), (s : ℤ)⟩).re % 3 = 1 ∧ (uW k * ⟨(r : ℤ), (s : ℤ)⟩).im % 3 = 0

instance (k r s : ℕ) : Decidable (primR k r s) := inferInstanceAs (Decidable (_ ∧ _))

/-- The first `k < 6` with `uW k · ⟨r, s⟩` primary, else `6`. -/
def kTab (r s : ℕ) : ℕ :=
  if primR 0 r s then 0 else if primR 1 r s then 1 else if primR 2 r s then 2 else
  if primR 3 r s then 3 else if primR 4 r s then 4 else if primR 5 r s then 5 else 6

theorem kTab_spec : ∀ r, r < 3 → ∀ s, s < 3 → kTab r s < 6 → primR (kTab r s) r s := by
  decide +kernel

theorem primR_unique : ∀ j, j < 6 → ∀ k, k < 6 → ∀ r, r < 3 → ∀ s, s < 3 →
    primR j r s ∧ primR k r s → j = k := by decide +kernel

theorem kTab_le : ∀ r, r < 3 → ∀ s, s < 3 → kTab r s ≤ 6 := by decide +kernel

/-- `z.re mod 3`, `z.im mod 3` as naturals. -/
abbrev r3 (t : ℤ) : ℕ := (t % 3).toNat

theorem r3_cast (t : ℤ) : ((r3 t : ℕ) : ℤ) = t % 3 := Int.toNat_of_nonneg (Int.emod_nonneg t (by decide))

theorem r3_lt (t : ℤ) : r3 t < 3 := by
  have h := r3_cast t
  have : t % 3 < 3 := Int.emod_lt_of_pos t (by decide)
  omega

/-- **The index of the primary associate** of `z` (`6` if none). -/
def kP (z : ZW) : ℕ := kTab (r3 z.re) (r3 z.im)

theorem prim_iff (k : ℕ) (z : ZW) : Prim (uW k * z) ↔ primR k (r3 z.re) (r3 z.im) := by
  have ez : z = ⟨((r3 z.re : ℕ) : ℤ), ((r3 z.im : ℕ) : ℤ)⟩ + (⟨z.re / 3, z.im / 3⟩ +
      ⟨z.re / 3, z.im / 3⟩ + ⟨z.re / 3, z.im / 3⟩) := by
    refine ZW.ext ?_ ?_
    · rw [re_add, re_add, re_add, r3_cast z.re]
      show z.re = z.re % 3 + (z.re / 3 + z.re / 3 + z.re / 3)
      have := Int.emod_add_mul_ediv z.re 3; omega
    · rw [im_add, im_add, im_add, r3_cast z.im]
      show z.im = z.im % 3 + (z.im / 3 + z.im / 3 + z.im / 3)
      have := Int.emod_add_mul_ediv z.im 3; omega
  have e : uW k * z = uW k * ⟨((r3 z.re : ℕ) : ℤ), ((r3 z.im : ℕ) : ℤ)⟩ +
      (uW k * ⟨z.re / 3, z.im / 3⟩ + uW k * ⟨z.re / 3, z.im / 3⟩ + uW k * ⟨z.re / 3, z.im / 3⟩) := by
    conv_lhs => rw [ez]
    ring
  unfold Prim primR
  rw [e, re_add, re_add, re_add, im_add, im_add, im_add]
  generalize (uW k * ⟨((r3 z.re : ℕ) : ℤ), ((r3 z.im : ℕ) : ℤ)⟩) = A
  generalize (uW k * ⟨z.re / 3, z.im / 3⟩) = B
  constructor
  · intro h; exact ⟨by have := h.1; omega, by have := h.2; omega⟩
  · intro h; exact ⟨by have := h.1; omega, by have := h.2; omega⟩

theorem kP_spec {z : ZW} (h : kP z < 6) : Prim (uW (kP z) * z) :=
  (prim_iff _ z).mpr (kTab_spec _ (r3_lt _) _ (r3_lt _) h)

theorem kP_unique {z : ZW} {k : ℕ} (hk : k < 6) (h : Prim (uW k * z)) : kP z = k := by
  have hp := (prim_iff k z).mp h
  -- `kTab` finds some index `≤ k`
  have hle : kP z < 6 := by
    unfold kP
    rcases Nat.lt_or_ge (kTab (r3 z.re) (r3 z.im)) 6 with h6 | h6
    · exact h6
    · exfalso
      have e6 : kTab (r3 z.re) (r3 z.im) = 6 := by
        have := kTab_le _ (r3_lt z.re) _ (r3_lt z.im); omega
      have hn : ∀ j, j < 6 → ¬ primR j (r3 z.re) (r3 z.im) := by
        intro j hj hj'
        unfold kTab at e6
        by_cases a0 : primR 0 (r3 z.re) (r3 z.im)
        · rw [if_pos a0] at e6; exact absurd e6 (by decide)
        · rw [if_neg a0] at e6
          by_cases a1 : primR 1 (r3 z.re) (r3 z.im)
          · rw [if_pos a1] at e6; exact absurd e6 (by decide)
          · rw [if_neg a1] at e6
            by_cases a2 : primR 2 (r3 z.re) (r3 z.im)
            · rw [if_pos a2] at e6; exact absurd e6 (by decide)
            · rw [if_neg a2] at e6
              by_cases a3 : primR 3 (r3 z.re) (r3 z.im)
              · rw [if_pos a3] at e6; exact absurd e6 (by decide)
              · rw [if_neg a3] at e6
                by_cases a4 : primR 4 (r3 z.re) (r3 z.im)
                · rw [if_pos a4] at e6; exact absurd e6 (by decide)
                · rw [if_neg a4] at e6
                  by_cases a5 : primR 5 (r3 z.re) (r3 z.im)
                  · rw [if_pos a5] at e6; exact absurd e6 (by decide)
                  · have hj6 : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by
                      rcases Nat.lt_or_ge j 1 with c | c
                      · exact Or.inl (by omega)
                      rcases Nat.lt_or_ge j 2 with c | c
                      · exact Or.inr (Or.inl (by omega))
                      rcases Nat.lt_or_ge j 3 with c | c
                      · exact Or.inr (Or.inr (Or.inl (by omega)))
                      rcases Nat.lt_or_ge j 4 with c | c
                      · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
                      rcases Nat.lt_or_ge j 5 with c | c
                      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
                      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))
                    rcases hj6 with rfl | rfl | rfl | rfl | rfl | rfl
                    · exact a0 hj'
                    · exact a1 hj'
                    · exact a2 hj'
                    · exact a3 hj'
                    · exact a4 hj'
                    · exact a5 hj'
      exact hn k hk hp
  exact primR_unique _ hle _ hk _ (r3_lt _) _ (r3_lt _) ⟨(prim_iff _ z).mp (kP_spec hle), hp⟩

theorem kP_congr {z z' : ZW} (h1 : z.re % 3 = z'.re % 3) (h2 : z.im % 3 = z'.im % 3) :
    kP z = kP z' := by
  unfold kP r3; rw [h1, h2]

/-! ## 3. The table -/

theorem uW_inv_fin : ∀ k, k < 6 → uW k * cjW (uW k) = 1 := by decide +kernel

/-- **`tabZ D β = 1` iff `β = ψ_D(α)` for the primary associate `α = uW (kP β) β`.** -/
def tabZ (D : ℤ) (z : ZW) : ℤ :=
  if kP z < 6 ∧ cjW (chiD D (uW (kP z) * z)) * uW (kP z) = 1 then 1 else 0

theorem tabZ_congr (D : ℤ) {z z' : ZW} (h : WDvd (72 * D) (z - z')) : tabZ D z = tabZ D z' := by
  obtain ⟨⟨c1, hc1⟩, ⟨c2, hc2⟩⟩ := wdvd_iff.mp h
  rw [re_sub] at hc1
  rw [im_sub] at hc2
  have hk : kP z = kP z' := kP_congr (by
      have : z.re = z'.re + 3 * (24 * D * c1) := by rw [← Int.sub_add_cancel z.re z'.re, hc1]; ring
      rw [this]; omega) (by
      have : z.im = z'.im + 3 * (24 * D * c2) := by rw [← Int.sub_add_cancel z.im z'.im, hc2]; ring
      rw [this]; omega)
  have hc : chiD D (uW (kP z) * z) = chiD D (uW (kP z) * z') := by
    refine chiD_congr D ?_
    rw [show uW (kP z) * z - uW (kP z) * z' = uW (kP z) * (z - z') by ring]
    exact wdvd_mul_left _ h
  unfold tabZ
  rw [hc, hk]

/-- The modulus `NS D = 144|D|` (`= 8M`, `M = 18|D|`). -/
abbrev MS (D : ℤ) : ℕ := 18 * D.natAbs
abbrev NS (D : ℤ) : ℕ := 8 * MS D

/-- **The weight table** `TS D r s = [r ≡ s (2)] tabZ D ⟨(r + s)/2, s⟩`. -/
def TS (D : ℤ) (r s : ℕ) : ℤ := if (r + s) % 2 = 0 then tabZ D ⟨((r : ℤ) + s) / 2, s⟩ else 0

theorem tabZ_01 (D : ℤ) (z : ZW) : tabZ D z = 0 ∨ tabZ D z = 1 := by
  unfold tabZ
  by_cases h : kP z < 6 ∧ cjW (chiD D (uW (kP z) * z)) * uW (kP z) = 1
  · rw [if_pos h]; exact Or.inr rfl
  · rw [if_neg h]; exact Or.inl rfl

theorem TS_bd (D : ℤ) (r s : ℕ) : (TS D r s).natAbs ≤ 1 := by
  unfold TS
  by_cases h : (r + s) % 2 = 0
  · rw [if_pos h]
    rcases tabZ_01 D ⟨((r : ℤ) + s) / 2, s⟩ with e | e <;> rw [e] <;> decide
  · rw [if_neg h]; decide

/-! ## 4. The lattice coefficient of the table -/

theorem cUK_box (K L N : ℕ) (U : ℕ → ℕ → ℤ) (n : ℕ) :
    SXT.cUK K L N U n = tcBox n (fun a b => if ((K + 1 : ℕ) : ℤ) * (a * a) + ((L + 1 : ℕ) : ℤ) * (b * b)
      = (n : ℤ) then U (mdP N a) (mdP N b) * a else 0) := by
  unfold SXT.cUK zbx41 tcBox
  rw [MCx.cs_tcS41]
  exact TDLean.Millennium.BSD.CF.tcS_congr _ fun i _ => MCx.cs_tcS41 _ _

theorem NS_pos {D : ℤ} (hD0 : D ≠ 0) : 0 < NS D := by
  have := Int.natAbs_pos.mpr hD0; show 0 < 8 * (18 * D.natAbs); omega

theorem NS_eq (D : ℤ) : ((NS D : ℕ) : ℤ) = 2 * (72 * (D.natAbs : ℤ)) := by
  rw [show NS D = 8 * (18 * D.natAbs) from rfl, Int.natCast_mul, Int.natCast_mul]
  show (8 : ℤ) * (18 * (D.natAbs : ℤ)) = _
  ring

theorem dvd_72A (D : ℤ) : 72 * D ∣ 72 * (D.natAbs : ℤ) :=
  Int.mul_dvd_mul_left 72 (Int.dvd_natAbs.mpr (dvd_refl D))

/-- The `(a, b)`-entry of the table is `tabZ` at `⟨(a + b)/2, b⟩` when `a ≡ b (2)`. -/
theorem TS_md {D : ℤ} (hD0 : D ≠ 0) (a b : ℤ) :
    TS D (mdP (NS D) a) (mdP (NS D) b) = if (a + b) % 2 = 0 then tabZ D ⟨(a + b) / 2, b⟩ else 0 := by
  have hN := NS_pos hD0
  have ha := mdP_cast hN a
  have hb := mdP_cast hN b
  rw [NS_eq] at ha hb
  have hA := dvd_72A D
  generalize (D.natAbs : ℤ) = A at ha hb hA
  have qa := Int.emod_add_mul_ediv a (2 * (72 * A))
  have qb := Int.emod_add_mul_ediv b (2 * (72 * A))
  generalize a / (2 * (72 * A)) = qa' at qa
  generalize b / (2 * (72 * A)) = qb' at qb
  unfold TS
  generalize mdP (NS D) a = ma at ha ⊢
  generalize mdP (NS D) b = mb at hb ⊢
  generalize a % (2 * (72 * A)) = ra at qa ha
  generalize b % (2 * (72 * A)) = rb at qb hb
  have par : ((ma : ℤ) + (mb : ℤ)) % 2 = 0 ↔ (a + b) % 2 = 0 := by
    rw [ha, hb]
    have e : a + b = ra + rb + 2 * (72 * A * qa' + 72 * A * qb') := by rw [← qa, ← qb]; ring
    rw [e]; constructor <;> intro h0 <;> omega
  have par' : (ma + mb) % 2 = 0 ↔ ((ma : ℤ) + (mb : ℤ)) % 2 = 0 := by
    constructor <;> intro h0 <;> omega
  by_cases h : (a + b) % 2 = 0
  · rw [if_pos (par'.mpr (par.mpr h)), if_pos h]
    refine tabZ_congr D (wdvd_iff.mpr ⟨?_, ?_⟩)
    · show 72 * D ∣ ((ma : ℤ) + (mb : ℤ)) / 2 - (a + b) / 2
      have hab := par.mpr h
      rw [ha, hb] at hab ⊢
      obtain ⟨t, ht⟩ : (2 : ℤ) ∣ ra + rb := Int.dvd_of_emod_eq_zero hab
      have e1 : (ra + rb) / 2 = t := by rw [ht]; exact Int.mul_ediv_cancel_left t (by decide)
      have e2 : (a + b) / 2 = t + (72 * A) * (qa' + qb') := by
        rw [← qa, ← qb, show ra + 2 * (72 * A) * qa' + (rb + 2 * (72 * A) * qb') =
          2 * (t + (72 * A) * (qa' + qb')) by linear_combination ht]
        exact Int.mul_ediv_cancel_left _ (by decide)
      rw [e1, e2, show t - (t + 72 * A * (qa' + qb')) = 72 * A * (-(qa' + qb')) by ring]
      exact Int.dvd_trans hA (Int.dvd_mul_right _ _)
    · show 72 * D ∣ (mb : ℤ) - b
      rw [hb, show rb - b = 72 * A * (-(2 * qb')) by rw [← qb]; ring]
      exact Int.dvd_trans hA (Int.dvd_mul_right _ _)
  · rw [if_neg (fun h' => h (par.mp (par'.mp h'))), if_neg h]

/-- The form `u² + 3v²` at `(Tr β, Im β)` is `4 N β`. -/
theorem form_tr (z : ZW) :
    ((0 + 1 : ℕ) : ℤ) * (trW z * trW z) + ((2 + 1 : ℕ) : ℤ) * (z.im * z.im) = 4 * nW z := by
  unfold trW nW; show (1 : ℤ) * _ + 3 * _ = _; ring

theorem cast4 (m : ℕ) : (((4 * m : ℕ)) : ℤ) = 4 * (m : ℤ) := by rw [Int.natCast_mul]; rfl

/-- **The table's lattice coefficient vanishes off `4ℕ`.** -/
theorem cUK_TS_off {D : ℤ} (hD0 : D ≠ 0) (n : ℕ) (hn : n % 4 ≠ 0) :
    SXT.cUK 0 2 (NS D) (TS D) n = 0 := by
  rw [cUK_box]
  refine tcBox_zero fun a b _ _ => ?_
  rw [TS_md hD0]
  by_cases h : ((0 + 1 : ℕ) : ℤ) * (a * a) + ((2 + 1 : ℕ) : ℤ) * (b * b) = (n : ℤ)
  · rw [if_pos h]
    by_cases hp : (a + b) % 2 = 0
    · exfalso
      obtain ⟨t, ht⟩ := Int.dvd_of_emod_eq_zero hp
      have e : (n : ℤ) = 4 * (t * t - t * b + b * b) := by
        rw [← h]
        show (1 : ℤ) * (a * a) + 3 * (b * b) = _
        have ea : a = 2 * t - b := by linear_combination ht
        rw [ea]; ring
      have : (n : ℤ) % 4 = 0 := by rw [e]; exact Int.mul_emod_right _ _
      omega
    · rw [if_neg hp, Int.zero_mul]
  · rw [if_neg h]

theorem tabZ_eq_one {D : ℤ} {z : ZW} {k : ℕ} (hk6 : k < 6) (hkP : kP z = k)
    (hc : cjW (chiD D (uW k * z)) * uW k = 1) : tabZ D z = 1 := by
  unfold tabZ
  rw [if_pos ⟨by rw [hkP]; exact hk6, by rw [hkP]; exact hc⟩]

theorem tabZ_ne {D : ℤ} {z : ZW} (h : tabZ D z ≠ 0) :
    kP z < 6 ∧ cjW (chiD D (uW (kP z) * z)) * uW (kP z) = 1 := by
  unfold tabZ at h
  by_cases hc : kP z < 6 ∧ cjW (chiD D (uW (kP z) * z)) * uW (kP z) = 1
  · exact hc
  · rw [if_neg hc] at h; exact absurd rfl h

/-- **The lattice coefficient of the table is the trace Hecke coefficient**:
`Σ_{a² + 3b² = 4m} TS D(a, b)·a = Σ_{α primary, N α = m} Tr ψ_D(α)`. -/
theorem cUK_TS {D : ℤ} (hD0 : D ≠ 0) (m : ℕ) :
    SXT.cUK 0 2 (NS D) (TS D) (4 * m) = thetaS D m := by
  rw [cUK_box]
  unfold thetaS
  symm
  refine tcBox_reindex
    (fun x y => trW (psiS D ⟨x, y⟩)) (fun x y => (psiS D ⟨x, y⟩).im)
    (fun a b => (uW (kP ⟨(a + b) / 2, b⟩) * ⟨(a + b) / 2, b⟩).re)
    (fun a b => (uW (kP ⟨(a + b) / 2, b⟩) * ⟨(a + b) / 2, b⟩).im) ?_ ?_
  · intro x y hF
    beta_reduce
    have hc : x % 3 = 1 ∧ y % 3 = 0 ∧ x ^ 2 - x * y + y ^ 2 = (m : ℤ) := by
      unfold tsW at hF
      by_cases h : x % 3 = 1 ∧ y % 3 = 0 ∧ x ^ 2 - x * y + y ^ 2 = (m : ℤ)
      · exact h
      · rw [if_neg h] at hF; exact absurd rfl hF
    have hFe : tsW m (wT D) x y = trW (psiS D ⟨x, y⟩) := by unfold tsW; rw [if_pos hc]
    rw [hFe] at hF
    obtain ⟨k, hk⟩ := chiD_isU D ⟨x, y⟩
    have hk6 : k < 6 := by
      rcases Nat.lt_or_ge k 6 with h | h
      · exact h
      · exfalso; apply hF
        unfold psiS
        rw [hk, uW_big k h, show cjW 0 = 0 from rfl, zero_mul]; rfl
    have hβ : psiS D ⟨x, y⟩ = cjW (uW k) * ⟨x, y⟩ := by unfold psiS; rw [hk]
    have hα : uW k * psiS D ⟨x, y⟩ = ⟨x, y⟩ := by
      rw [hβ, ← mul_assoc, uW_inv_fin k hk6, one_mul]
    have hkP : kP (psiS D ⟨x, y⟩) = k := kP_unique hk6 (by rw [hα]; exact ⟨hc.1, hc.2.1⟩)
    have hn : nW (psiS D ⟨x, y⟩) = m := by rw [hβ, nW_unit_mul hk6]; exact hc.2.2
    generalize psiS D ⟨x, y⟩ = β at hα hkP hn hβ hF ⊢
    have hb := nbox (n := m) (x := β.re) (y := β.im) hn
    have eh : (trW β + β.im) / 2 = β.re := by
      unfold trW
      rw [show 2 * β.re - β.im + β.im = 2 * β.re by ring]
      exact Int.mul_ediv_cancel_left _ (by decide)
    have eβ : (⟨(trW β + β.im) / 2, β.im⟩ : ZW) = β := ZW.ext eh rfl
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · unfold tcIn at hb ⊢; unfold trW; rw [cast4]
      obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hb
      exact ⟨by omega, by omega⟩
    · unfold tcIn at hb ⊢; rw [cast4]
      obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hb
      exact ⟨by omega, by omega⟩
    · show (uW (kP ⟨(trW β + β.im) / 2, β.im⟩) * ⟨(trW β + β.im) / 2, β.im⟩).re = x
      rw [eβ, hkP, hα]
    · show (uW (kP ⟨(trW β + β.im) / 2, β.im⟩) * ⟨(trW β + β.im) / 2, β.im⟩).im = y
      rw [eβ, hkP, hα]
    · show (if ((0 + 1 : ℕ) : ℤ) * (trW β * trW β) + ((2 + 1 : ℕ) : ℤ) * (β.im * β.im) =
          ((4 * m : ℕ) : ℤ) then TS D (mdP (NS D) (trW β)) (mdP (NS D) β.im) * trW β else 0) =
          tsW m (wT D) x y
      rw [hFe, if_pos (by rw [form_tr, hn, cast4]), TS_md hD0,
        if_pos (by unfold trW; rw [show 2 * β.re - β.im + β.im = 2 * β.re by ring]; omega), eβ,
        tabZ_eq_one hk6 hkP (by rw [hα, hk, mul_comm]; exact uW_inv_fin k hk6), Int.one_mul, hβ]
      unfold psiS; rw [hk]
  · intro a b hG
    have hform : ((0 + 1 : ℕ) : ℤ) * (a * a) + ((2 + 1 : ℕ) : ℤ) * (b * b) = ((4 * m : ℕ) : ℤ) := by
      by_cases h : ((0 + 1 : ℕ) : ℤ) * (a * a) + ((2 + 1 : ℕ) : ℤ) * (b * b) = ((4 * m : ℕ) : ℤ)
      · exact h
      · exfalso; apply hG; show (if _ then _ else _) = _; rw [if_neg h]
    have hG' : TS D (mdP (NS D) a) (mdP (NS D) b) * a ≠ 0 := by
      intro h0; apply hG; show (if _ then _ else _) = _; rw [if_pos hform]; exact h0
    rw [TS_md hD0] at hG'
    have hp : (a + b) % 2 = 0 := by
      by_cases h : (a + b) % 2 = 0
      · exact h
      · exfalso; apply hG'; rw [if_neg h, Int.zero_mul]
    rw [if_pos hp] at hG'
    have hT0 : tabZ D ⟨(a + b) / 2, b⟩ ≠ 0 := fun h0 => hG' (by rw [h0, Int.zero_mul])
    have hT1 : tabZ D ⟨(a + b) / 2, b⟩ = 1 := by
      rcases tabZ_01 D ⟨(a + b) / 2, b⟩ with e | e
      · exact absurd e hT0
      · exact e
    have hc := tabZ_ne hT0
    obtain ⟨t, ht⟩ := Int.dvd_of_emod_eq_zero hp
    have et : (a + b) / 2 = t := by rw [ht]; exact Int.mul_ediv_cancel_left t (by decide)
    have hGe : (if ((0 + 1 : ℕ) : ℤ) * (a * a) + ((2 + 1 : ℕ) : ℤ) * (b * b) = ((4 * m : ℕ) : ℤ) then
        TS D (mdP (NS D) a) (mdP (NS D) b) * a else 0) = a := by
      rw [if_pos hform, TS_md hD0, if_pos hp, hT1, Int.one_mul]
    generalize hβ' : (⟨(a + b) / 2, b⟩ : ZW) = β' at hc hT1
    generalize hk : kP β' = k at hc
    have hnβ : nW β' = m := by
      rw [← hβ']
      show ((a + b) / 2) ^ 2 - (a + b) / 2 * b + b ^ 2 = (m : ℤ)
      rw [et]
      have h4 := hform
      rw [cast4] at h4
      have ea : a = 2 * t - b := by linear_combination ht
      rw [ea] at h4
      have h4' : (4 : ℤ) * (t ^ 2 - t * b + b ^ 2) = 4 * (m : ℤ) := by
        rw [← h4]; show _ = (1 : ℤ) * _ + 3 * _; ring
      exact Int.eq_of_mul_eq_mul_left (by decide) h4'
    have hPr := kP_spec (z := β') (by rw [hk]; exact hc.1)
    rw [hk] at hPr
    have hnα : nW (uW k * β') = m := by rw [nW_mul, uW_norm k hc.1, one_mul, hnβ]
    have hψ : psiS D (uW k * β') = β' := by
      unfold psiS
      rw [← mul_assoc, hc.2, one_mul]
    have hbox := nbox (n := m) (x := (uW k * β').re) (y := (uW k * β').im) hnα
    have hre : (β'.re + β'.re - β'.im) = a := by
      rw [← hβ']; show (a + b) / 2 + (a + b) / 2 - b = a; rw [et]; linear_combination -ht
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · show tcIn m (uW (kP ⟨(a + b) / 2, b⟩) * ⟨(a + b) / 2, b⟩).re
      rw [hβ', hk]; exact hbox.1
    · show tcIn m (uW (kP ⟨(a + b) / 2, b⟩) * ⟨(a + b) / 2, b⟩).im
      rw [hβ', hk]; exact hbox.2
    · show trW (psiS D ⟨(uW (kP ⟨(a + b) / 2, b⟩) * ⟨(a + b) / 2, b⟩).re,
        (uW (kP ⟨(a + b) / 2, b⟩) * ⟨(a + b) / 2, b⟩).im⟩) = a
      rw [hβ', hk]
      show trW (psiS D (uW k * β')) = a
      rw [hψ]; unfold trW; rw [← hre]; ring
    · show (psiS D ⟨(uW (kP ⟨(a + b) / 2, b⟩) * ⟨(a + b) / 2, b⟩).re,
        (uW (kP ⟨(a + b) / 2, b⟩) * ⟨(a + b) / 2, b⟩).im⟩).im = b
      rw [hβ', hk]
      show (psiS D (uW k * β')).im = b
      rw [hψ, ← hβ']
    · show tsW m (wT D) (uW (kP ⟨(a + b) / 2, b⟩) * ⟨(a + b) / 2, b⟩).re
        (uW (kP ⟨(a + b) / 2, b⟩) * ⟨(a + b) / 2, b⟩).im = _
      rw [hGe, hβ', hk]
      unfold tsW
      rw [if_pos ⟨hPr.1, hPr.2, hnα⟩]
      show trW (psiS D (uW k * β')) = a
      rw [hψ]; unfold trW; rw [← hre]; ring

end TDLean.Millennium.BSD.SX

/-- info: 'TDLean.Millennium.BSD.SX.chiD_isU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.chiD_isU

/-- info: 'TDLean.Millennium.BSD.SX.kP_unique' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.kP_unique

/-- info: 'TDLean.Millennium.BSD.SX.tabZ_congr' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.tabZ_congr

/-- info: 'TDLean.Millennium.BSD.SX.TS_md' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.TS_md

/-- info: 'TDLean.Millennium.BSD.SX.cUK_TS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.cUK_TS

/-- info: 'TDLean.Millennium.BSD.SX.cUK_TS_off' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.SX.cUK_TS_off

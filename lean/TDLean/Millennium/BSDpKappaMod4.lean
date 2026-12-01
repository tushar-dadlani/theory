/-
  TDLean.Millennium.BSDpKappaMod4 -- **the cusp values `κ(x)` of the Eichler integral of `32a2` modulo 4**,
  and their symmetries, choice-free.

  `κ = K41.kapO` is the recursion `κ(k) = iᵏ`, `κ(x) = iᵏ (1 − κ(−1/(2y)))` (`x = k + y`, `|y| ≤ 1/2`).
  * `kap_scale2`: `kapO f (2P) (2Q) = kapO f P Q` (the recursion only sees the rational `P/Q`);
  * `kap_shift`: `κ(x + m) = iᵐ κ(x)` (`kapO f (P + mQ) Q = iᵐ · kapO f P Q`);
  * `kap_neg`: `κ(−x) = conj κ(x)` (including the tie-break `|y| = 1/2`);
  * **`kap_mod4`**: for a reduced fraction `P/Q` (`sP + tQ = 1`), `κ(P/Q) ≡ tabI P Q (mod 4)`, where the table
    `tabI` depends only on `(P mod 8, Q mod 8)`. Proof: induction along the recursion; the table is checked
    against one step of the recursion on all residues `(P mod 8, Q mod 16, k mod 8)` by `decide +kernel`
    (`chk_odd`, `chk_even`, `chk_base`).
  * **`kappa_mod4_p3`**: for `p ≡ 3 (mod 8)` prime and `0 < a < p`, `κ(4a/p) ≡ 3 + 2i (mod 4)`;
  * **`kappa_conj`**: `κ(4(p − a)/p) = conj κ(4a/p)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDpZeroCx4

namespace TDLean.Millennium.BSD.KM8

open TDLean.Millennium.BSD.K41
open TDLean.Factor.EuclidLoop (IsPrime)

/-- Complex conjugation on `ℤ[i]`. -/
def gconj (z : GI) : GI := (z.1, -z.2)

/-- One step of the recursion. -/
def stepV (k : Int) (w : GI) : GI := gmul (ipow k) (1 - w.1, -w.2)

theorem kapO_succ (f : Nat) (P Q : Int) : kapO (f + 1) P Q =
    if P - rnd P Q * Q = 0 then some (ipow (rnd P Q)) else
      (if 0 < P - rnd P Q * Q then kapO f (-Q) (2 * (P - rnd P Q * Q))
        else kapO f Q (-2 * (P - rnd P Q * Q))).map (stepV (rnd P Q)) := rfl

/-! ## `iᵏ` -/

theorem ipow_cases (k : Int) :
    k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega

theorem ipow_congr {k m : Int} (h : k % 4 = m % 4) : ipow k = ipow m := by
  unfold ipow; rw [h]

theorem ipow_add (k m : Int) : ipow (k + m) = gmul (ipow m) (ipow k) := by
  have e : (k + m) % 4 = ((k % 4) + (m % 4)) % 4 := Int.add_emod k m 4
  unfold ipow
  rw [e]
  rcases ipow_cases k with h | h | h | h <;> rcases ipow_cases m with h' | h' | h' | h' <;>
    rw [h, h'] <;> decide

theorem gconj_ipow (k : Int) : gconj (ipow k) = ipow (-k) := by
  unfold ipow
  rcases ipow_cases k with h | h | h | h
  · rw [h, show (-k) % 4 = 0 by omega]; decide
  · rw [h, show (-k) % 4 = 3 by omega]; decide
  · rw [h, show (-k) % 4 = 2 by omega]; decide
  · rw [h, show (-k) % 4 = 1 by omega]; decide

theorem gmul_assoc (a b c : GI) : gmul (gmul a b) c = gmul a (gmul b c) := by
  unfold gmul; congr 1 <;> ring

theorem gconj_gmul (a b : GI) : gconj (gmul a b) = gmul (gconj a) (gconj b) := by
  unfold gconj gmul; congr 1 <;> ring

theorem gmul_one (w : GI) : gmul (1, 0) w = w := by
  unfold gmul; congr 1 <;> ring

/-! ## `rnd` -/

theorem rnd_eq (P Q k : Int) (hQ : 0 < Q) (h1 : -Q ≤ 2 * (P - k * Q)) (h2 : 2 * (P - k * Q) < Q) :
    rnd P Q = k := by
  unfold rnd
  rw [show 2 * P + Q = (2 * (P - k * Q) + Q) + k * (2 * Q) by ring, Int.add_mul_ediv_right _ _ (by omega),
    Int.ediv_eq_zero_of_lt (by omega) (by omega), Int.zero_add]

/-! ## Scaling, shift, conjugation -/

theorem kap_scale2 : ∀ (f : Nat) (P Q : Int), 0 < Q → kapO f (2 * P) (2 * Q) = kapO f P Q
  | 0, _, _, _ => rfl
  | f + 1, P, Q, hQ => by
    rw [kapO_succ, kapO_succ]
    have hr : rnd (2 * P) (2 * Q) = rnd P Q := by
      unfold rnd
      rw [show 2 * (2 * P) + 2 * Q = 2 * (2 * P + Q) by ring, show 2 * (2 * Q) = 2 * (2 * Q) from rfl,
        Int.mul_ediv_mul_of_pos _ _ (by decide : (0 : Int) < 2)]
    rw [hr]
    generalize rnd P Q = k
    rw [show 2 * P - k * (2 * Q) = 2 * (P - k * Q) by ring]
    generalize P - k * Q = r
    by_cases h0 : r = 0
    · rw [if_pos (show 2 * r = 0 by omega), if_pos h0]
    · rw [if_neg (show ¬ 2 * r = 0 by omega), if_neg h0]
      by_cases hp : 0 < r
      · rw [if_pos (show 0 < 2 * r by omega), if_pos hp, show -(2 * Q) = 2 * -Q by ring,
          kap_scale2 f (-Q) (2 * r) (by omega)]
      · rw [if_neg (show ¬ 0 < 2 * r by omega), if_neg hp, show -2 * (2 * r) = 2 * (-2 * r) by ring,
          kap_scale2 f Q (-2 * r) (by omega)]

theorem kap_shift (f : Nat) (P Q m : Int) (hQ : 0 < Q) :
    kapO f (P + m * Q) Q = (kapO f P Q).map (gmul (ipow m)) := by
  cases f with
  | zero => rfl
  | succ f =>
    rw [kapO_succ, kapO_succ]
    have hr : rnd (P + m * Q) Q = rnd P Q + m := by
      unfold rnd
      rw [show 2 * (P + m * Q) + Q = (2 * P + Q) + m * (2 * Q) by ring, Int.add_mul_ediv_right _ _ (by omega)]
    rw [hr, show P + m * Q - (rnd P Q + m) * Q = P - rnd P Q * Q by ring]
    generalize rnd P Q = k
    generalize P - k * Q = r
    by_cases h0 : r = 0
    · rw [if_pos h0, if_pos h0, ipow_add]; rfl
    · rw [if_neg h0, if_neg h0]
      generalize (if 0 < r then kapO f (-Q) (2 * r) else kapO f Q (-2 * r)) = z
      cases z with
      | none => rfl
      | some w =>
        show some (stepV (k + m) w) = some (gmul (ipow m) (stepV k w))
        unfold stepV; rw [ipow_add, gmul_assoc]

theorem tie_val (k : Int) : gconj (stepV k (0, 1)) = stepV (1 - k) (0, 1) := by
  unfold stepV ipow
  rcases ipow_cases k with h | h | h | h
  · rw [h, show (1 - k) % 4 = 1 by omega]; decide
  · rw [h, show (1 - k) % 4 = 0 by omega]; decide
  · rw [h, show (1 - k) % 4 = 3 by omega]; decide
  · rw [h, show (1 - k) % 4 = 2 by omega]; decide

theorem step_conj (k : Int) (w : GI) : gconj (stepV k w) = stepV (-k) (gconj w) := by
  unfold stepV
  rw [gconj_gmul, gconj_ipow]
  unfold gconj; rfl

theorem kap_self (f : Nat) (Q : Int) (hQ : 0 < Q) : kapO (f + 1) Q Q = some (0, 1) := by
  rw [kapO_succ, TDLean.Millennium.BSD.MCx.rnd_selfP Q hQ, show Q - 1 * Q = 0 by ring, if_pos rfl]; rfl

theorem kap_neg : ∀ (f : Nat) (P Q : Int), 0 < Q → kapO f (-P) Q = (kapO f P Q).map gconj
  | 0, _, _, _ => rfl
  | f + 1, P, Q, hQ => by
    have hb := TDLean.Millennium.BSD.MCx.rnd_boundsP P Q hQ
    rw [kapO_succ, kapO_succ]
    generalize hk : rnd P Q = k at hb ⊢
    by_cases ht : 2 * (P - k * Q) = -Q
    · -- the tie `y = −1/2`
      have hk' : rnd (-P) Q = 1 - k :=
        rnd_eq _ _ _ hQ (by rw [show -P - (1 - k) * Q = -(P - k * Q) - Q by ring]; omega)
          (by rw [show -P - (1 - k) * Q = -(P - k * Q) - Q by ring]; omega)
      rw [hk', show -P - (1 - k) * Q = P - k * Q by
        rw [show -P - (1 - k) * Q = -(P - k * Q) - Q by ring]; omega]
      generalize P - k * Q = r at ht ⊢
      rw [if_neg (show ¬ r = 0 by omega), if_neg (show ¬ r = 0 by omega), if_neg (show ¬ 0 < r by omega),
        show -2 * r = Q by omega]
      cases f with
      | zero => rfl
      | succ f =>
        rw [kap_self f Q hQ]
        show some (stepV (1 - k) (0, 1)) = some (gconj (stepV k (0, 1)))
        rw [tie_val]
    · have hk' : rnd (-P) Q = -k :=
        rnd_eq _ _ _ hQ (by rw [show -P - -k * Q = -(P - k * Q) by ring]; omega)
          (by rw [show -P - -k * Q = -(P - k * Q) by ring]; omega)
      rw [hk', show -P - -k * Q = -(P - k * Q) by ring]
      generalize P - k * Q = r at ht hb ⊢
      by_cases h0 : r = 0
      · rw [if_pos (show -r = 0 by omega), if_pos h0]
        show some (ipow (-k)) = some (gconj (ipow k))
        rw [gconj_ipow]
      · rw [if_neg (show ¬ -r = 0 by omega), if_neg h0]
        by_cases hp : 0 < r
        · rw [if_neg (show ¬ 0 < -r by omega), if_pos hp, show -2 * -r = 2 * r by ring,
            show Q = -(-Q) by ring, kap_neg f (-Q) (2 * r) (by omega), show -(-Q) = Q by ring]
          generalize kapO f (-Q) (2 * r) = z
          cases z with
          | none => rfl
          | some w =>
            show some (stepV (-k) (gconj w)) = some (gconj (stepV k w))
            rw [step_conj]
        · rw [if_pos (show 0 < -r by omega), if_neg hp, show 2 * -r = -2 * r by ring,
            kap_neg f Q (-2 * r) (by omega)]
          generalize kapO f Q (-2 * r) = z
          cases z with
          | none => rfl
          | some w =>
            show some (stepV (-k) (gconj w)) = some (gconj (stepV k w))
            rw [step_conj]

/-! ## The table mod 4 -/

/-- `κ(x) mod 4` on reduced `x = P/Q`, indexed by `(P mod 8, Q mod 8)` (`(0, 0)` on the unused classes with
`P, Q` both even). -/
def tabL : List (List GI) :=
  [[(0, 0), (1, 0), (0, 0), (3, 2), (0, 0), (3, 2), (0, 0), (1, 0)],
   [(0, 0), (0, 1), (1, 1), (2, 1), (2, 0), (2, 3), (1, 3), (0, 3)],
   [(0, 0), (3, 0), (0, 0), (1, 2), (0, 0), (1, 2), (0, 0), (3, 0)],
   [(2, 2), (0, 3), (3, 1), (2, 3), (0, 2), (2, 1), (3, 3), (0, 1)],
   [(0, 0), (1, 0), (0, 0), (3, 2), (0, 0), (3, 2), (0, 0), (1, 0)],
   [(2, 2), (0, 1), (3, 3), (2, 1), (0, 2), (2, 3), (3, 1), (0, 3)],
   [(0, 0), (3, 0), (0, 0), (1, 2), (0, 0), (1, 2), (0, 0), (3, 0)],
   [(0, 0), (0, 3), (1, 3), (2, 3), (2, 0), (2, 1), (1, 1), (0, 1)]]

def tabI (x y : Int) : GI := ((tabL.getD (x % 8).toNat []).getD (y % 8).toNat (0, 0))

theorem tabI_congr {x y x' y' : Int} (hx : x % 8 = x' % 8) (hy : y % 8 = y' % 8) : tabI x y = tabI x' y' := by
  unfold tabI; rw [hx, hy]

/-- Congruence mod 4 in `ℤ[i]`. -/
def cong4 (z w : GI) : Prop := (4 : Int) ∣ z.1 - w.1 ∧ (4 : Int) ∣ z.2 - w.2

def c4 (z w : GI) : Bool := (z.1 - w.1) % 4 == 0 && (z.2 - w.2) % 4 == 0

theorem cong4_of_c4 {z w : GI} (h : c4 z w = true) : cong4 z w := by
  unfold c4 at h
  rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at h
  exact ⟨Int.dvd_of_emod_eq_zero h.1, Int.dvd_of_emod_eq_zero h.2⟩

theorem cong4_trans {a b c : GI} (h1 : cong4 a b) (h2 : cong4 b c) : cong4 a c := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := h1
  obtain ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ := h2
  exact ⟨⟨x + u, by linear_combination hx + hu⟩, ⟨y + v, by linear_combination hy + hv⟩⟩

theorem stepV_cong (k : Int) {z w : GI} (h : cong4 z w) : cong4 (stepV k z) (stepV k w) := by
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := h
  unfold stepV gmul
  refine ⟨⟨-(ipow k).1 * x + (ipow k).2 * y, ?_⟩, ⟨-(ipow k).1 * y - (ipow k).2 * x, ?_⟩⟩
  · show (ipow k).1 * (1 - z.1) - (ipow k).2 * -z.2 - ((ipow k).1 * (1 - w.1) - (ipow k).2 * -w.2) = _
    linear_combination (-(ipow k).1) * hx + (ipow k).2 * hy
  · show (ipow k).1 * -z.2 + (ipow k).2 * (1 - z.1) - ((ipow k).1 * -w.2 + (ipow k).2 * (1 - w.1)) = _
    linear_combination (-(ipow k).1) * hy - (ipow k).2 * hx

/-! ## The finite check -/

def okOP (P8 Q16 k8 : Nat) : Bool :=
  c4 (stepV k8 (tabI (-(Q16 : Int)) (2 * ((P8 : Int) - (k8 : Int) * (Q16 : Int))))) (tabI P8 Q16)
def okON (P8 Q16 k8 : Nat) : Bool :=
  c4 (stepV k8 (tabI (Q16 : Int) (-2 * ((P8 : Int) - (k8 : Int) * (Q16 : Int))))) (tabI P8 Q16)
def okEP (P8 Q16 k8 : Nat) : Bool :=
  c4 (stepV k8 (tabI (-((Q16 : Int) / 2)) ((P8 : Int) - (k8 : Int) * (Q16 : Int)))) (tabI P8 Q16)
def okEN (P8 Q16 k8 : Nat) : Bool :=
  c4 (stepV k8 (tabI ((Q16 : Int) / 2) (-((P8 : Int) - (k8 : Int) * (Q16 : Int))))) (tabI P8 Q16)

theorem chk_odd : ∀ P8, P8 < 8 → ∀ Q16, Q16 < 16 → ∀ k8, k8 < 8 → Q16 % 2 = 1 →
    okOP P8 Q16 k8 = true ∧ okON P8 Q16 k8 = true := by decide +kernel

theorem chk_even' : ∀ P8, P8 < 8 → ∀ Q16, Q16 < 16 → ∀ k8, k8 < 8 →
    (Q16 % 2 = 1 ∨ P8 % 2 = 0 ∨ (okEP P8 Q16 k8 = true ∧ okEN P8 Q16 k8 = true)) := by decide +kernel

theorem chk_even (P8 : Nat) (h1 : P8 < 8) (Q16 : Nat) (h2 : Q16 < 16) (k8 : Nat) (h3 : k8 < 8)
    (h4 : Q16 % 2 = 0) (h5 : P8 % 2 = 1) : okEP P8 Q16 k8 = true ∧ okEN P8 Q16 k8 = true := by
  rcases chk_even' P8 h1 Q16 h2 k8 h3 with h | h | h
  · exact absurd h (by omega)
  · exact absurd h (by omega)
  · exact h

theorem chk_base : ∀ P8 : Nat, P8 < 8 → c4 (ipow P8) (tabI P8 1) = true := by decide +kernel

/-- `P − kQ ≡ P − (k mod 8)(Q mod 16) (mod 8)`. -/
theorem resid (P Q k : Int) : (P - k * Q) % 8 = (P % 8 - (k % 8) * (Q % 16)) % 8 := by
  have h1 := Int.emod_add_mul_ediv k 8
  have h2 := Int.emod_add_mul_ediv Q 16
  have e : P - k * Q = (P - (k % 8) * (Q % 16)) + 8 * (-(16 * (k / 8) * (Q / 16) + (k / 8) * (Q % 16)
      + 2 * (k % 8) * (Q / 16))) := by
    linear_combination (Q % 16 + 16 * (Q / 16)) * h1 + k * h2
  rw [e, Int.add_mul_emod_self_left]
  generalize (k % 8) * (Q % 16) = X
  omega

theorem option_map_some {f : GI → GI} {o : Option GI} {z : GI} (h : o.map f = some z) :
    ∃ w, o = some w ∧ f w = z := by
  cases o with
  | none => exact absurd h (by intro h; cases h)
  | some w => exact ⟨w, rfl, Option.some.inj h⟩

theorem toNat_mod (x : Int) (m : Int) (hm : 0 < m) : (((x % m).toNat : Nat) : Int) = x % m :=
  Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))

/-- **`κ(P/Q) ≡ tabI P Q (mod 4)`** for every reduced fraction `P/Q` (`Q > 0`, `sP + tQ = 1`). -/
theorem kap_mod4 : ∀ (f : Nat) (P Q : Int) (z : GI), 0 < Q → (∃ s t : Int, s * P + t * Q = 1) →
    kapO f P Q = some z → cong4 z (tabI P Q)
  | 0, _, _, _, _, _, h => absurd h (by intro h; cases h)
  | f + 1, P, Q, z, hQ, ⟨s, t, hst⟩, h => by
    rw [kapO_succ] at h
    have hb := TDLean.Millennium.BSD.MCx.rnd_boundsP P Q hQ
    generalize rnd P Q = k at h hb
    have hres := resid P Q k
    generalize hr : P - k * Q = r at h hb hres
    -- residues
    have hP8 := toNat_mod P 8 (by decide)
    have hQ16 := toNat_mod Q 16 (by decide)
    have hk8 := toNat_mod k 8 (by decide)
    have hP8l : (P % 8).toNat < 8 := by omega
    have hQ16l : (Q % 16).toNat < 16 := by omega
    have hk8l : (k % 8).toNat < 8 := by omega
    have hstep : ∀ w, stepV k w = stepV ((k % 8).toNat : Int) w := fun w => by
      unfold stepV; rw [ipow_congr (k := k) (m := (((k % 8).toNat : Nat) : Int)) (by omega)]
    have htgt : tabI P Q = tabI (((P % 8).toNat : Nat) : Int) (((Q % 16).toNat : Nat) : Int) :=
      tabI_congr (by omega) (by omega)
    rw [htgt]
    rw [← hP8, ← hQ16, ← hk8] at hres
    generalize (P % 8).toNat = P8 at *
    generalize (Q % 16).toNat = Q16 at *
    generalize (k % 8).toNat = k8 at *
    have hu : s * r + (s * k + t) * Q = 1 := by linear_combination hst - s * hr
    generalize hu' : s * k + t = u at hu
    by_cases h0 : r = 0
    · -- `Q ∣ P`, hence `Q = 1`
      rw [if_pos h0] at h
      have hz := Option.some.inj h
      rw [h0, Int.mul_zero, Int.zero_add] at hu
      have hQ1 : Q = 1 := Int.eq_one_of_mul_eq_one_left (by omega) hu
      subst hQ1
      have hkP : k = P := by rw [Int.mul_one] at hr; omega
      rw [← hz, hkP]
      have e1 : ipow P = ipow (P8 : Int) := ipow_congr (by omega)
      rw [e1, show (Q16 : Int) = 1 by omega]
      exact cong4_of_c4 (chk_base P8 hP8l)
    · rw [if_neg h0] at h
      obtain ⟨w, hw, hzw⟩ := option_map_some h
      rw [← hzw, hstep]
      by_cases hQo : Q % 2 = 1
      · -- `Q` odd: the next fraction is already reduced
        have hm := Int.emod_add_mul_ediv Q 2
        rw [hQo] at hm
        generalize Q / 2 = m at hm
        have hQ16o : Q16 % 2 = 1 := by omega
        obtain ⟨c1, c2⟩ := chk_odd P8 hP8l Q16 hQ16l k8 hk8l hQ16o
        by_cases hp : 0 < r
        · rw [if_pos hp] at hw
          have ih := kap_mod4 f (-Q) (2 * r) w (by omega)
            ⟨-(1 - 2 * m * u), -(m * s), by linear_combination -(2 * m) * hu - hm⟩ hw
          refine cong4_trans (stepV_cong _ ih) ?_
          rw [tabI_congr (x' := -(Q16 : Int)) (y' := 2 * ((P8 : Int) - (k8 : Int) * (Q16 : Int)))
            (by omega) (by omega)]
          exact cong4_of_c4 c1
        · rw [if_neg hp] at hw
          have ih := kap_mod4 f Q (-2 * r) w (by omega)
            ⟨1 - 2 * m * u, m * s, by linear_combination -(2 * m) * hu - hm⟩ hw
          refine cong4_trans (stepV_cong _ ih) ?_
          rw [tabI_congr (x' := (Q16 : Int)) (y' := -2 * ((P8 : Int) - (k8 : Int) * (Q16 : Int)))
            (by omega) (by omega)]
          exact cong4_of_c4 c2
      · -- `Q` even: `P` is odd and the next fraction has a factor `2`
        have hm := Int.emod_add_mul_ediv Q 2
        rw [show Q % 2 = 0 by omega, Int.zero_add] at hm
        generalize hQ' : Q / 2 = m at hm
        have hPo : P % 2 = 1 := by
          rcases Int.emod_two_eq P with he | he
          · exfalso
            have hp2 := Int.emod_add_mul_ediv P 2
            rw [he, Int.zero_add] at hp2
            have : (2 : Int) ∣ 1 := ⟨s * (P / 2) + t * m, by linear_combination -hst - s * hp2 - t * hm⟩
            exact absurd this (by decide)
          · exact he
        obtain ⟨c1, c2⟩ := chk_even P8 hP8l Q16 hQ16l k8 hk8l (by omega) (by omega)
        by_cases hp : 0 < r
        · rw [if_pos hp, ← hm, show -(2 * m) = 2 * -m by ring, kap_scale2 f (-m) r hp] at hw
          have ih := kap_mod4 f (-m) r w hp ⟨-2 * u, s, by linear_combination hu + u * hm⟩ hw
          refine cong4_trans (stepV_cong _ ih) ?_
          rw [tabI_congr (x' := -((Q16 : Int) / 2)) (y' := (P8 : Int) - (k8 : Int) * (Q16 : Int))
            (by omega) (by omega)]
          exact cong4_of_c4 c1
        · rw [if_neg hp, ← hm, show -2 * r = 2 * -r by ring, kap_scale2 f m (-r) (by omega)] at hw
          have ih := kap_mod4 f m (-r) w (by omega) ⟨2 * u, -s, by linear_combination hu + u * hm⟩ hw
          refine cong4_trans (stepV_cong _ ih) ?_
          rw [tabI_congr (x' := (Q16 : Int) / 2) (y' := -((P8 : Int) - (k8 : Int) * (Q16 : Int)))
            (by omega) (by omega)]
          exact cong4_of_c4 c2

/-! ## The cusps `4a/p` -/

theorem not_dvd_4a {q a : Nat} (hp : IsPrime (q + 1)) (h3 : 3 ≤ q + 1) (ha0 : 0 < a) (ha : a < q + 1) :
    ¬ (((q + 1 : Nat)) : Int) ∣ (((4 * a : Nat)) : Int) := by
  intro hd
  rw [show (((4 * a : Nat)) : Int) = ((2 : Nat) : Int) * ((2 * a : Nat) : Int) by push_cast; ring] at hd
  rcases CF.zdvd_mul hp _ _ hd with h | h
  · exact CF.not_dvd_of_lt (by decide) (by omega) h
  · rw [show (((2 * a : Nat)) : Int) = ((2 : Nat) : Int) * ((a : Nat) : Int) by push_cast; ring] at h
    rcases CF.zdvd_mul hp _ _ h with h' | h'
    · exact CF.not_dvd_of_lt (by decide) (by omega) h'
    · exact CF.not_dvd_of_lt ha0 ha h'

theorem succ_posI (q : Nat) : (0 : Int) < (q : Int) + 1 := by omega

theorem three_le_of8 {q : Nat} (h8 : (q + 1) % 8 = 3) : 3 ≤ q + 1 := by omega

theorem tab_4a_p3 {q a : Nat} (h8 : (q + 1) % 8 = 3) :
    tabI (((4 * a : Nat)) : Int) ((q : Int) + 1) = (3, 2) := by
  unfold tabI
  rw [show ((q : Int) + 1) % 8 = 3 by omega]
  rcases Nat.mod_two_eq_zero_or_one a with h2 | h2
  · rw [show (((4 * a : Nat)) : Int) % 8 = 0 by omega]; rfl
  · rw [show (((4 * a : Nat)) : Int) % 8 = 4 by omega]; rfl

theorem bez_4a {q a : Nat} (hp : IsPrime (q + 1)) (h3 : 3 ≤ q + 1) (ha0 : 0 < a) (ha : a < q + 1) :
    ∃ s t : Int, s * (((4 * a : Nat)) : Int) + t * ((q : Int) + 1) = 1 := by
  obtain ⟨c, hc⟩ := CF.invp_mul hp (4 * a) (not_dvd_4a hp h3 ha0 ha)
  have e : (((q + 1 : Nat)) : Int) = (q : Int) + 1 := by omega
  rw [e] at hc
  exact ⟨(CF.invp (q + 1) (4 * a) : Int), -c, by linear_combination hc⟩

/-- **`κ(4a/p) ≡ 3 + 2i (mod 4)`** for a prime `p ≡ 3 (mod 8)` and `0 < a < p`. -/
theorem kappa_mod4_p3 {q a : Nat} (hp : IsPrime (q + 1)) (h8 : (q + 1) % 8 = 3) (ha0 : 0 < a) (ha : a < q + 1) :
    cong4 (kappa a (q + 1)) (3, 2) := by
  have h := kap_mod4 _ _ _ _ (succ_posI q) (bez_4a hp (three_le_of8 h8) ha0 ha)
    (TDLean.Millennium.BSD.MCx.kappa_specP a q)
  rw [tab_4a_p3 h8] at h
  exact h

/-- **`κ(4(p − a)/p) = conj κ(4a/p)`**. -/
theorem kappa_conj {q a : Nat} (ha : a ≤ q + 1) :
    kappa (q + 1 - a) (q + 1) = gconj (kappa a (q + 1)) := by
  have hs1 := TDLean.Millennium.BSD.MCx.kappa_specP (q + 1 - a) q
  have hs2 := TDLean.Millennium.BSD.MCx.kappa_specP a q
  have e : (((4 * (q + 1 - a) : Nat)) : Int) = -(((4 * a : Nat)) : Int) + 4 * ((q : Int) + 1) := by
    push_cast; omega
  rw [e, kap_shift _ _ _ _ (by omega), kap_neg _ _ _ (by omega), hs2] at hs1
  have h := Option.some.inj hs1
  rw [← h, show ipow 4 = (1, 0) from rfl, gmul_one]

end TDLean.Millennium.BSD.KM8

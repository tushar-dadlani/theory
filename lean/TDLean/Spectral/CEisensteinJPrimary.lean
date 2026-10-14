/-
  TDLean.Spectral.CEisensteinJPrimary

  ORACLE: spectral-theory/CEisensteinJPrimary.v

  WHAT IS PROVED. For `N(π) = p` prime, `3 ∣ p − 1`, `π ∣ t₀ − ω` and the cubic character
  `χ = chn p π`, the Jacobi sum `J = Σ_{t=2}^{p−1} χ(t) χ(1 − t)` (`CEisensteinJacobi.Jsum`) is
  **primary**, `J ≡ −1 (mod 3)` (`Jsum_primary`), and is an associate of `π` or of `conj π`
  (`Jsum_assoc`); once `π ∣ J` and `π u` is primary, `J = π u` (`Jsum_eq_primary`).
  All 32 Rocq results are ported:
  * `Esum_free3`: a sum over a list carrying a fixed-point-free order-3 action `ρ` with an
    invariant summand is `3 q` in `ℤ[ω]` (peeling orbits, strong induction on the length);
  * the substitution `rr t = 1/(1 − t)` on `{2, …, p−1}`: inverse characterisation (`rr_inv`,
    `rr_unique`, `rr_step`), range, order three (`rr_cycle`), fixed points are the roots of
    `x² − x + 1` (`rr_fix_iff`), and there are exactly two such roots (`roots_exist`);
  * the summand `χ(t)χ(1 − t)` is `rr`-invariant (`FJ_inv`, via `χ(−1) = 1`, `ch_neg`, and
    `conj(z)² = z` on cube roots), and equals `1` at the two fixed points.

  TRANSCRIPTION. Rocq `prime (Z.of_nat p)` is `p.Prime`; `(P | z)` is `(p : ℤ) ∣ z`; the
  section hypotheses become arguments, taken only where used. The congruence arithmetic is
  done in the field `ZMod p` (`cast_dd : dd t = 1 − t`, `cast_rr : rr t = (1 − t)⁻¹`).

  MATHLIB IDENTIFICATIONS (beyond Rocq). Through `Jsum_eq_jacobiSum` (`CEisensteinNormJ`),
  `Jsum_primary` and `Jsum_assoc` are statements about mathlib's `jacobiSum χ χ` for the
  `MulChar` `chnMC`: `primaryQA (jacobiSum χ χ)` (`jacobiSum_primary`) and
  `Associated (toQA π) (jacobiSum χ χ) ∨ Associated (star (toQA π)) (jacobiSum χ χ)`
  (`jacobiSum_associated`).

  FINDINGS. All true as stated, nothing vacuous. `unit_of_same_norm` is stated in Rocq inside
  the section and silently uses `p ≠ 0` from it (it is false for `p = 0`); here it takes
  `7 ≤ p`. `Hp7` is implied by `Hp`, `Hdiv` (`CEisensteinSplit.seven_le`). `econj_invol`
  duplicates `CEisensteinCyc.econj_invol`. As the Rocq header says, which of `π`, `conj π`
  divides `J` is not decided here (nor in Rocq).

  AXIOMS: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.CEisensteinNormJ
import TDLean.Spectral.CEisensteinPrimary
import TDLean.Spectral.CycIndex

namespace TDLean.Spectral.CEisensteinJPrimary

open TDLean.Spectral.CEisenstein TDLean.Spectral.CEisensteinDiv
  TDLean.Spectral.CEisensteinResidue TDLean.Spectral.CEisensteinFermat
  TDLean.Spectral.CEisensteinCubicMul TDLean.Spectral.CEisensteinSum TDLean.Spectral.FpField
  TDLean.Spectral.CEisensteinJacobi TDLean.Spectral.CEisensteinGcd
open TDLean.Spectral.CEisensteinUnits (edvd econj emul_econj enorm_econj eunit norm_eunit
  eunit_iff_isUnit toQA_econj)
open TDLean.Spectral.CEisensteinNormJ (del In_del NoDup_del Esum_del length_del cuberoot_sq
  econj_mul cg_chn chn_eq_of_cast norm_Jsum Jsum_eq_jacobiSum)
open TDLean.Spectral.CEisensteinPrimary (primary primaryQA primary_iff primary_unique
  eunit_econj)

/-- ORACLE: spectral-theory/CEisensteinJPrimary.v : emul_eZ3. -/
theorem emul_eZ3 (z : Eis) : emul (eZ 3) z = eadd z (eadd z z) := by
  ext <;> simp [emul, eZ, eadd] <;> ring

/-! ## A. a free `ℤ/3` action makes an invariant sum divisible by `3` -/

section Free3

variable (rho : ℕ → ℕ) (F : ℕ → Eis)

/-- ORACLE: spectral-theory/CEisensteinJPrimary.v : good. -/
def good (L : List ℕ) : Prop :=
  L.Nodup ∧ (∀ x ∈ L, rho x ∈ L) ∧ (∀ x ∈ L, rho (rho (rho x)) = x) ∧ (∀ x ∈ L, rho x ≠ x) ∧
    (∀ x ∈ L, F (rho x) = F x)

/-- ORACLE: spectral-theory/CEisensteinJPrimary.v : good_inj. -/
theorem good_inj (L : List ℕ) (hG : good rho F L) (x y : ℕ) (hx : x ∈ L) (hy : y ∈ L)
    (h : rho x = rho y) : x = y := by
  obtain ⟨-, -, hc, -, -⟩ := hG
  rw [← hc x hx, ← hc y hy, h]

theorem eZ3_zero : emul (eZ 3) ezero = ezero := by ext <;> simp [emul, eZ, ezero]

/-- ORACLE: spectral-theory/CEisensteinJPrimary.v : Esum_free3_aux. -/
theorem Esum_free3_aux (n : ℕ) (L : List ℕ) (hlen : L.length ≤ n) (hG : good rho F L) :
    ∃ q, Esum F L = emul (eZ 3) q := by
  induction n generalizing L with
  | zero =>
    rw [List.length_eq_zero_iff.1 (show L.length = 0 by omega)]
    exact ⟨ezero, eZ3_zero.symm⟩
  | succ n ih =>
    rcases L with _ | ⟨t, L0⟩
    · exact ⟨ezero, eZ3_zero.symm⟩
    set L := t :: L0 with hL
    obtain ⟨hnd, hstab, hcyc, hnf, hinv⟩ := id hG
    have ht : t ∈ L := by simp [L]
    have hr1 : rho t ∈ L := hstab t ht
    have hr2 : rho (rho t) ∈ L := hstab _ hr1
    have hback : rho (rho (rho t)) = t := hcyc t ht
    have D2 : rho t ≠ rho (rho t) := fun h => hnf _ hr1 h.symm
    have D3 : t ≠ rho (rho t) := by
      intro h; apply hnf t ht
      calc rho t = rho (rho (rho t)) := by rw [← h]
        _ = t := hback
    have E1 := Esum_del F t L hnd ht
    have hnd1 := NoDup_del t L hnd
    have hin1 : rho t ∈ del t L := (In_del _ _ _).2 ⟨hr1, hnf t ht⟩
    have E2 := Esum_del F (rho t) _ hnd1 hin1
    have hnd2 := NoDup_del (rho t) _ hnd1
    have hin2 : rho (rho t) ∈ del (rho t) (del t L) :=
      (In_del _ _ _).2 ⟨(In_del _ _ _).2 ⟨hr2, fun h => D3 h.symm⟩, fun h => D2 h.symm⟩
    have E3 := Esum_del F (rho (rho t)) _ hnd2 hin2
    have F1 : F (rho t) = F t := hinv t ht
    have F2 : F (rho (rho t)) = F t := (hinv _ hr1).trans F1
    have hmem : ∀ x ∈ del (rho (rho t)) (del (rho t) (del t L)),
        x ∈ L ∧ x ≠ t ∧ x ≠ rho t ∧ x ≠ rho (rho t) := by
      intro x hx
      simp only [In_del] at hx
      exact ⟨hx.1.1.1, hx.1.1.2, hx.1.2, hx.2⟩
    have hG' : good rho F (del (rho (rho t)) (del (rho t) (del t L))) := by
      refine ⟨NoDup_del _ _ hnd2, fun x hx => ?_, fun x hx => hcyc x (hmem x hx).1,
        fun x hx => hnf x (hmem x hx).1, fun x hx => hinv x (hmem x hx).1⟩
      obtain ⟨hxL, h0, h1, h2⟩ := hmem x hx
      have N0 : rho x ≠ t := by
        intro h; apply h2; apply good_inj rho F L hG x _ hxL hr2; rw [h, hback]
      have N1 : rho x ≠ rho t := fun h => h0 (good_inj rho F L hG x t hxL ht h)
      have N2 : rho x ≠ rho (rho t) := fun h => h1 (good_inj rho F L hG x _ hxL hr1 h)
      simp only [In_del]
      exact ⟨⟨⟨hstab x hxL, N0⟩, N1⟩, N2⟩
    have hlen' : (del (rho (rho t)) (del (rho t) (del t L))).length ≤ n := by
      have A1 := length_del t L hnd ht
      have A2 := length_del _ _ hnd1 hin1
      have A3 := length_del _ _ hnd2 hin2
      omega
    obtain ⟨q', hq'⟩ := ih _ hlen' hG'
    refine ⟨eadd (F t) q', ?_⟩
    rw [E1, E2, E3, F1, F2, hq']
    apply toQA_injective
    simp only [toQA_eadd, toQA_emul, toQA_eZ]
    push_cast; ring

/-- ORACLE: spectral-theory/CEisensteinJPrimary.v : Esum_free3. -/
theorem Esum_free3 (L : List ℕ) (hG : good rho F L) : ∃ q, Esum F L = emul (eZ 3) q :=
  Esum_free3_aux rho F L.length L le_rfl hG

end Free3

/-! ## B. the action `t ↦ 1/(1 − t)` on `F_p ∖ {0, 1}` -/

/-- ORACLE: spectral-theory/CEisensteinJPrimary.v : dd. `1 − t` as a representative. -/
def dd (p t : ℕ) : ℕ := 1 + p - t

/-- ORACLE: spectral-theory/CEisensteinJPrimary.v : rr. `1/(1 − t)`. -/
def rr (p t : ℕ) : ℕ := finv p (dd p t)

/-- ORACLE: spectral-theory/CEisensteinJPrimary.v : FJ. The Jacobi summand `χ(t) χ(1 − t)`. -/
def FJ (p : ℕ) (π : Eis) (t : ℕ) : Eis := emul (chn p π t) (chn p π (dd p t))

section JPrimary

variable {p : ℕ} {π : Eis} {t0 : ℤ}

theorem dvd_iff_zmod (z : ℤ) : (p : ℤ) ∣ z ↔ (z : ZMod p) = 0 :=
  (ZMod.intCast_zmod_eq_zero_iff_dvd z p).symm

/-- ORACLE: spectral-theory/CEisensteinJPrimary.v : ndvdP. -/
theorem ndvdP (z : ℤ) (hz : 0 < z ∧ z < p) : ¬ (p : ℤ) ∣ z :=
  CEisensteinNormJ.P_ndvd_small z hz

/-- ORACLE: spectral-theory/CEisensteinJPrimary.v : eqP. -/
theorem eqP (a b : ℕ) (ha : a < p) (hb : b < p) (h : (p : ℤ) ∣ (a : ℤ) - b) : a = b :=
  CycIndex.cgp_eq p a b ha hb h

/-- ORACLE: spectral-theory/CEisensteinJPrimary.v : cancelP. -/
theorem cancelP (Hp : p.Prime) (X Y : ℤ) (b : ℕ) (hb : 1 ≤ b ∧ b ≤ p - 1)
    (h : (p : ℤ) ∣ (X - Y) * b) : (p : ℤ) ∣ X - Y := by
  have := Hp.two_le
  rcases (Nat.prime_iff_prime_int.1 Hp).dvd_or_dvd h with h | h
  · exact h
  · exact absurd h (ndvdP (b : ℤ) ⟨by omega, by omega⟩)

/-- ORACLE: spectral-theory/CEisensteinJPrimary.v : chP. -/
theorem chP (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t0) eom)) (a b : ℕ) (h : (p : ℤ) ∣ (a : ℤ) - b) :
    chn p π a = chn p π b :=
  cg_chn Hp Hp7 Hdiv Hn Ht a b h

/-- ORACLE: spectral-theory/CEisensteinJPrimary.v : dd_range. -/
theorem dd_range (t : ℕ) (h : 2 ≤ t ∧ t ≤ p - 1) : 2 ≤ dd p t ∧ dd p t ≤ p - 1 := by
  unfold dd; omega

/-- ORACLE: spectral-theory/CEisensteinJPrimary.v : cg_dd. -/
theorem cg_dd (t : ℕ) (h : t ≤ p) : (p : ℤ) ∣ (dd p t : ℤ) - (1 - t) :=
  ⟨1, by unfold dd; omega⟩

theorem cast_dd (t : ℕ) (h : t ≤ p) : ((dd p t : ℕ) : ZMod p) = 1 - t := cast_one_add_sub t h

theorem cast_rr (Hp : p.Prime) (t : ℕ) (h : 2 ≤ t ∧ t ≤ p - 1) :
    ((rr p t : ℕ) : ZMod p) = (1 - (t : ZMod p))⁻¹ := by
  have hd := dd_range t h
  rw [rr, finv_eq_inv p _ Hp ⟨by omega, hd.2⟩, cast_dd t (by omega)]

/-- ORACLE: spectral-theory/CEisensteinJPrimary.v : rr_inv. -/
theorem rr_inv (Hp : p.Prime) (t : ℕ) (h : 2 ≤ t ∧ t ≤ p - 1) :
    (p : ℤ) ∣ (dd p t : ℤ) * (rr p t : ℤ) - 1 := by
  haveI := Fact.mk Hp
  rw [dvd_iff_zmod]; push_cast
  rw [cast_dd t (by omega), cast_rr Hp t h, mul_inv_cancel₀ (one_sub_ne_zero t h), sub_self]

/-- ORACLE: spectral-theory/CEisensteinJPrimary.v : rr_lt. -/
theorem rr_lt (Hp : p.Prime) (t : ℕ) (h : 2 ≤ t ∧ t ≤ p - 1) : 1 ≤ rr p t ∧ rr p t ≤ p - 1 :=
  finv_unit p _ Hp (by have := dd_range t h; omega)

/-- ORACLE: spectral-theory/CEisensteinJPrimary.v : rr_range. -/
theorem rr_range (Hp : p.Prime) (t : ℕ) (h : 2 ≤ t ∧ t ≤ p - 1) :
    2 ≤ rr p t ∧ rr p t ≤ p - 1 := by
  haveI := Fact.mk Hp
  have hl := rr_lt Hp t h
  refine ⟨?_, hl.2⟩
  by_contra hc
  have h1 : rr p t = 1 := by omega
  have e := cast_rr Hp t h
  rw [h1, Nat.cast_one] at e
  have h2 : 1 - (t : ZMod p) = 1 := by rw [← inv_inv (1 - (t : ZMod p)), ← e, inv_one]
  exact natCast_ne_zero_of t ⟨by omega, h.2⟩ (by linear_combination -h2)

/-- ORACLE: spectral-theory/CEisensteinJPrimary.v : rr_unique. -/
theorem rr_unique (Hp : p.Prime) (t x : ℕ) (h : 2 ≤ t ∧ t ≤ p - 1) (hx : x < p)
    (hinv : (p : ℤ) ∣ (dd p t : ℤ) * x - 1) : x = rr p t := by
  haveI := Fact.mk Hp
  rw [dvd_iff_zmod] at hinv; push_cast at hinv
  rw [cast_dd t (by omega)] at hinv
  apply CycIndex.eq_of_cast_eq (b := rr p t) hx (by have := rr_lt Hp t h; omega)
  rw [cast_rr Hp t h]
  exact eq_inv_of_mul_eq_one_left (by linear_combination hinv)

/-- ORACLE: spectral-theory/CEisensteinJPrimary.v : rr_step. -/
theorem rr_step (Hp : p.Prime) (t : ℕ) (h : 2 ≤ t ∧ t ≤ p - 1) :
    (p : ℤ) ∣ (1 - (t : ℤ)) * (rr p t : ℤ) - 1 := by
  haveI := Fact.mk Hp
  rw [dvd_iff_zmod]; push_cast
  rw [cast_rr Hp t h, mul_inv_cancel₀ (one_sub_ne_zero t h), sub_self]

/-- ORACLE: spectral-theory/CEisensteinJPrimary.v : rr_cycle. `t ↦ 1/(1 − t)` has order 3. -/
theorem rr_cycle (Hp : p.Prime) (t : ℕ) (h : 2 ≤ t ∧ t ≤ p - 1) : rr p (rr p (rr p t)) = t := by
  haveI := Fact.mk Hp
  have hu := rr_range Hp t h
  have hv := rr_range Hp _ hu
  apply CycIndex.eq_of_cast_eq (p := p) (b := t) (by have := rr_lt Hp _ hv; omega)
    (by omega)
  rw [cast_rr Hp _ hv, cast_rr Hp _ hu, cast_rr Hp t h]
  have h0 : (t : ZMod p) ≠ 0 := natCast_ne_zero_of t ⟨by omega, h.2⟩
  have h1 : 1 - (t : ZMod p) ≠ 0 := one_sub_ne_zero t h
  have e1 : 1 - (1 - (t : ZMod p))⁻¹ = -(t : ZMod p) * (1 - (t : ZMod p))⁻¹ := by
    field_simp; ring
  have h2 : -(t : ZMod p) * (1 - (t : ZMod p))⁻¹ ≠ 0 :=
    mul_ne_zero (neg_ne_zero.2 h0) (inv_ne_zero h1)
  rw [e1]
  have e2 : 1 - (-(t : ZMod p) * (1 - (t : ZMod p))⁻¹)⁻¹ = (t : ZMod p)⁻¹ := by
    field_simp; ring
  rw [e2, inv_inv]

/-- ORACLE: spectral-theory/CEisensteinJPrimary.v : rr_fix_iff. -/
theorem rr_fix_iff (Hp : p.Prime) (t : ℕ) (h : 2 ≤ t ∧ t ≤ p - 1) :
    rr p t = t ↔ (p : ℤ) ∣ (t : ℤ) * t - t + 1 := by
  haveI := Fact.mk Hp
  have h1 : 1 - (t : ZMod p) ≠ 0 := one_sub_ne_zero t h
  constructor
  · intro hf
    have e := cast_rr Hp t h
    rw [hf] at e
    have e2 : (t : ZMod p) * (1 - t) = 1 := (mul_eq_one_iff_eq_inv₀ h1).2 e
    rw [dvd_iff_zmod]; push_cast
    linear_combination -e2
  · intro hq
    rw [dvd_iff_zmod] at hq; push_cast at hq
    refine (rr_unique Hp t t h (by omega) ?_).symm
    rw [dvd_iff_zmod]; push_cast
    rw [cast_dd t (by omega)]
    linear_combination -hq

/-- ORACLE: spectral-theory/CEisensteinJPrimary.v : cgmod. -/
theorem cgmod (a : ℕ) : (p : ℤ) ∣ ((a % p : ℕ) : ℤ) - a := CEisensteinNormJ.cg_mod a

/-- ORACLE: spectral-theory/CEisensteinJPrimary.v : root_neg. -/
theorem root_neg (z : ℤ) (h : (p : ℤ) ∣ z * z + z + 1) :
    (p : ℤ) ∣ (p - z) * (p - z) - (p - z) + 1 := by
  obtain ⟨c, hc⟩ := h
  exact ⟨c + p - 2 * z - 1, by linear_combination hc⟩

/-- `p − y` represents `−y`, and lies in `[2, p − 1]` when `y ≢ 0, −1`. -/
theorem neg_rep (y : ℕ) (hy : y < p) (h0 : (y : ZMod p) ≠ 0) (h1 : (y : ZMod p) ≠ -1) :
    (2 ≤ p - y ∧ p - y ≤ p - 1) ∧ ((p - y : ℕ) : ZMod p) = -(y : ZMod p) := by
  have hy0 : y ≠ 0 := by rintro rfl; exact h0 Nat.cast_zero
  have hy1 : y ≠ p - 1 := by
    rintro rfl
    apply h1
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
  refine ⟨⟨by omega, by omega⟩, ?_⟩
  rw [Nat.cast_sub hy.le, ZMod.natCast_self, zero_sub]

/-- ORACLE: spectral-theory/CEisensteinJPrimary.v : roots_exist.
`x² − x + 1` has exactly two roots mod `p`, both in `[2, p − 1]`. -/
theorem roots_exist (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) :
    ∃ a b : ℕ, (2 ≤ a ∧ a ≤ p - 1) ∧ (2 ≤ b ∧ b ≤ p - 1) ∧ a ≠ b ∧
      (p : ℤ) ∣ (a : ℤ) * a - a + 1 ∧ (p : ℤ) ∣ (b : ℤ) * b - b + 1 ∧
      ∀ x : ℕ, x < p → (p : ℤ) ∣ (x : ℤ) * x - x + 1 → x = a ∨ x = b := by
  haveI := Fact.mk Hp
  obtain ⟨s, hs, hs3⟩ := CEisensteinSplit.order3_elt p Hp Hdiv Hp7
  have hq := CEisensteinSplit.p_dvd_quad p s Hp hs hs3
  rw [dvd_iff_zmod] at hq; push_cast at hq
  have hS0 : (s : ZMod p) ≠ 0 := natCast_ne_zero_of s ⟨by omega, hs.2⟩
  have hS1 : (s : ZMod p) ≠ 1 := by
    intro h
    have := CycIndex.eq_of_cast_eq (p := p) (a := s) (b := 1) (by omega) (by omega)
      (by rw [h, Nat.cast_one])
    omega
  have hcube : (s : ZMod p) ^ 3 = 1 := by linear_combination ((s : ZMod p) - 1) * hq
  have hs2 : (((s * s) % p : ℕ) : ZMod p) = (s : ZMod p) ^ 2 := by
    rw [ZMod.natCast_mod, Nat.cast_mul, sq]
  have hs2lt : (s * s) % p < p := Nat.mod_lt _ (by omega)
  obtain ⟨ha, hac⟩ := neg_rep s (by omega) hS0 (fun h => by
    rw [h] at hq; exact one_ne_zero (by linear_combination hq))
  obtain ⟨hb, hbc⟩ := neg_rep ((s * s) % p) hs2lt (by rw [hs2]; exact pow_ne_zero 2 hS0)
    (fun h => by rw [hs2] at h; exact hS0 (by linear_combination hq - h))
  rw [hs2] at hbc
  refine ⟨p - s, p - (s * s) % p, ha, hb, fun hab => ?_, ?_, ?_, fun x hx hx2 => ?_⟩
  · have e := congrArg (fun n : ℕ => (n : ZMod p)) hab
    simp only [hac, hbc, neg_inj] at e
    have : (s : ZMod p) * ((s : ZMod p) - 1) = 0 := by linear_combination -e
    rcases mul_eq_zero.1 this with h | h
    · exact hS0 h
    · exact hS1 (by linear_combination h)
  · rw [dvd_iff_zmod]; push_cast; rw [hac]; linear_combination hq
  · rw [dvd_iff_zmod]; push_cast; rw [hbc]
    linear_combination hq + (s : ZMod p) * hcube
  · rw [dvd_iff_zmod] at hx2; push_cast at hx2
    have hf : ((x : ZMod p) - -(s : ZMod p)) * ((x : ZMod p) - -(s : ZMod p) ^ 2) = 0 := by
      linear_combination hx2 + (x : ZMod p) * hq + hcube
    rcases mul_eq_zero.1 hf with h | h
    · left
      exact CycIndex.eq_of_cast_eq hx (by omega) (by rw [hac]; linear_combination h)
    · right
      exact CycIndex.eq_of_cast_eq hx (by omega) (by rw [hbc]; linear_combination h)

/-! ## C. the summand is invariant under the action -/

/-- ORACLE: spectral-theory/CEisensteinJPrimary.v : econj_invol. -/
theorem econj_invol (z : Eis) : econj (econj z) = z := by
  ext <;> simp [econj]

/-- ORACLE: spectral-theory/CEisensteinJPrimary.v : cuberoot_conj. -/
theorem cuberoot_conj (z : Eis) (h : cuberoot z) : cuberoot (econj z) := by
  rcases h with rfl | rfl | rfl <;> unfold cuberoot <;> decide

/-- ORACLE: spectral-theory/CEisensteinJPrimary.v : ch_neg. `χ(−t) = χ(t)`. -/
theorem ch_neg (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t0) eom)) (t : ℕ) (h : 1 ≤ t ∧ t ≤ p - 1) :
    chn p π (p - t) = chn p π t := by
  have e : chn p π (p - t) = chn p π (((p - 1) * t) % p) :=
    chn_eq_of_cast Hp Hp7 Hdiv Hn Ht _ _ (by
      rw [ZMod.natCast_mod, Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub (by omega),
        ZMod.natCast_self, Nat.cast_one]
      ring)
  rw [e, chn_mul Hp Hp7 Hdiv Hn Ht, chn_minus_one Hp Hp7 Hdiv Hn Ht, emul_1]

/-- ORACLE: spectral-theory/CEisensteinJPrimary.v : ch_rr. -/
theorem ch_rr (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t0) eom)) (t : ℕ) (h : 2 ≤ t ∧ t ≤ p - 1) :
    chn p π (rr p t) = econj (chn p π (dd p t)) := by
  have hd := dd_range t h
  exact (chn_conj Hp Hp7 Hdiv Hn Ht (dd p t) ⟨by omega, hd.2⟩).symm

/-- ORACLE: spectral-theory/CEisensteinJPrimary.v : ch_dd_rr. -/
theorem ch_dd_rr (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t0) eom)) (t : ℕ) (h : 2 ≤ t ∧ t ≤ p - 1) :
    chn p π (dd p (rr p t)) = emul (chn p π t) (econj (chn p π (dd p t))) := by
  haveI := Fact.mk Hp
  have hu := rr_range Hp t h
  have h1 : 1 - (t : ZMod p) ≠ 0 := one_sub_ne_zero t h
  have e : chn p π (dd p (rr p t)) = chn p π (((p - t) * rr p t) % p) :=
    chn_eq_of_cast Hp Hp7 Hdiv Hn Ht _ _ (by
      rw [cast_dd _ (by omega), ZMod.natCast_mod, Nat.cast_mul, Nat.cast_sub (by omega),
        ZMod.natCast_self, cast_rr Hp t h]
      field_simp; ring)
  rw [e, chn_mul Hp Hp7 Hdiv Hn Ht, ch_neg Hp Hp7 Hdiv Hn Ht t ⟨by omega, h.2⟩,
    ch_rr Hp Hp7 Hdiv Hn Ht t h]

/-- ORACLE: spectral-theory/CEisensteinJPrimary.v : FJ_inv. The summand is `rr`-invariant. -/
theorem FJ_inv (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t0) eom)) (t : ℕ) (h : 2 ≤ t ∧ t ≤ p - 1) :
    FJ p π (rr p t) = FJ p π t := by
  have hd := dd_range t h
  unfold FJ
  rw [ch_rr Hp Hp7 Hdiv Hn Ht t h, ch_dd_rr Hp Hp7 Hdiv Hn Ht t h]
  have hcr : cuberoot (chn p π (dd p t)) := chn_cuberoot Hp Hn _ ⟨by omega, hd.2⟩
  have hsq : emul (econj (chn p π (dd p t))) (econj (chn p π (dd p t))) = chn p π (dd p t) := by
    rw [cuberoot_sq _ (cuberoot_conj _ hcr), econj_invol]
  apply toQA_injective
  have e := congrArg toQA hsq
  simp only [toQA_emul] at e ⊢
  rw [← e]; ring

/-! ## D. assembling -/

/-- ORACLE: spectral-theory/CEisensteinJPrimary.v : eone_plus_eone. -/
theorem eone_plus_eone : eadd eone eone = eZ 2 := rfl

/-- ORACLE: spectral-theory/CEisensteinJPrimary.v : primary_of_form. -/
theorem primary_of_form (q : Eis) : primary (eadd (eZ 2) (emul (eZ 3) q)) := by
  obtain ⟨a, b⟩ := q
  simp only [primary, eadd, emul, eZ]
  omega

/-- ORACLE: spectral-theory/CEisensteinJPrimary.v : Jsum_primary. **`J ≡ −1 (mod 3)`.** -/
theorem Jsum_primary (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t0) eom)) : primary (Jsum p π) := by
  obtain ⟨a, b, ha, hb, hab, hra, hrb, honly⟩ := roots_exist Hp Hp7 Hdiv
  have hinXL : ∀ x, x ∈ List.range' 2 (p - 2) ↔ 2 ≤ x ∧ x ≤ p - 1 := by
    intro x; simp only [List.mem_range'_1]; omega
  have hfix : ∀ x, 2 ≤ x ∧ x ≤ p - 1 → (p : ℤ) ∣ (x : ℤ) * x - x + 1 → FJ p π x = eone := by
    intro x hx hr
    have hrx := (rr_fix_iff Hp x hx).2 hr
    have hc : econj (chn p π (dd p x)) = chn p π x := by
      rw [← ch_rr Hp Hp7 Hdiv Hn Ht x hx, hrx]
    have hd2 : chn p π (dd p x) = econj (chn p π x) := by rw [← hc, econj_invol]
    unfold FJ
    rw [hd2, emul_econj]
    rcases chn_cuberoot Hp Hn x ⟨by omega, hx.2⟩ with E | E | E <;> rw [E] <;> decide
  have hndXL : (List.range' 2 (p - 2)).Nodup := List.nodup_range'
  have hinB : b ∈ List.range' 2 (p - 2) := (hinXL b).2 hb
  have hinA : a ∈ del b (List.range' 2 (p - 2)) := (In_del _ _ _).2 ⟨(hinXL a).2 ha, hab⟩
  have hnd1 := NoDup_del b _ hndXL
  have hsplit : Esum (FJ p π) (List.range' 2 (p - 2)) = eadd (FJ p π b)
      (eadd (FJ p π a) (Esum (FJ p π) (del a (del b (List.range' 2 (p - 2)))))) := by
    rw [Esum_del _ b _ hndXL hinB, Esum_del _ a _ hnd1 hinA]
  have hmemL : ∀ x ∈ del a (del b (List.range' 2 (p - 2))),
      (2 ≤ x ∧ x ≤ p - 1) ∧ x ≠ a ∧ x ≠ b := by
    intro x hx
    simp only [In_del] at hx
    exact ⟨(hinXL x).1 hx.1.1, hx.2, hx.1.2⟩
  have hfa : rr p a = a := (rr_fix_iff Hp a ha).2 hra
  have hfb : rr p b = b := (rr_fix_iff Hp b hb).2 hrb
  have hG : good (rr p) (FJ p π) (del a (del b (List.range' 2 (p - 2)))) := by
    refine ⟨NoDup_del _ _ hnd1, fun x hx => ?_, fun x hx => rr_cycle Hp x (hmemL x hx).1,
      fun x hx hc => ?_, fun x hx => FJ_inv Hp Hp7 Hdiv Hn Ht x (hmemL x hx).1⟩
    · obtain ⟨hxr, hxa, hxb⟩ := hmemL x hx
      have hrx := rr_range Hp x hxr
      simp only [In_del]
      refine ⟨⟨(hinXL _).2 hrx, fun hc => hxb ?_⟩, fun hc => hxa ?_⟩
      · rw [← rr_cycle Hp x hxr, hc, hfb, hfb]
      · rw [← rr_cycle Hp x hxr, hc, hfa, hfa]
    · obtain ⟨hxr, hxa, hxb⟩ := hmemL x hx
      rcases honly x (by omega) ((rr_fix_iff Hp x hxr).1 hc) with h | h
      · exact hxa h
      · exact hxb h
  obtain ⟨q, hq⟩ := Esum_free3 (rr p) (FJ p π) _ hG
  have hJ : Jsum p π = eadd (eZ 2) (emul (eZ 3) q) := by
    change Esum (FJ p π) (List.range' 2 (p - 2)) = _
    rw [hsplit, hfix a ha hra, hfix b hb hrb, hq]
    apply toQA_injective
    simp only [toQA_eadd, toQA_emul, toQA_eZ, toQA_eone]
    push_cast; ring
  rw [hJ]
  exact primary_of_form q

/-! ## E. `J` is an associate of `π` or of `conj π` -/

/-- ORACLE: spectral-theory/CEisensteinJPrimary.v : unit_of_same_norm.
(Rocq uses `p ≠ 0` from its section context; here `7 ≤ p`.) -/
theorem unit_of_same_norm (Hp7 : 7 ≤ p) (Hn : enorm π = p) (z q : Eis) (hz : enorm z = p)
    (hq : z = emul π q) : eunit q := by
  apply norm_eunit
  have E : enorm z = enorm π * enorm q := by rw [hq, enorm_mul]
  rw [hz, Hn] at E
  have h : (p : ℤ) * (enorm q - 1) = 0 := by linear_combination -E
  rcases mul_eq_zero.1 h with h | h
  · omega
  · linarith

/-- ORACLE: spectral-theory/CEisensteinJPrimary.v : Jsum_assoc. -/
theorem Jsum_assoc (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t0) eom)) :
    (∃ u, eunit u ∧ Jsum p π = emul π u) ∨ (∃ u, eunit u ∧ Jsum p π = emul (econj π) u) := by
  have hirr : eirred π :=
    norm_prime_eirred π p ((EuclidPrimes.zprime_natCast_iff p).2 Hp) Hn
  have hN : enorm (Jsum p π) = p := norm_Jsum Hp Hp7 Hdiv Hn Ht
  have hdvd : edvd π (emul (Jsum p π) (econj (Jsum p π))) := by
    rw [emul_econj, hN]; exact pi_dvd_p π p Hn
  rcases irred_prime π _ _ hirr hdvd with ⟨q, hq⟩ | ⟨q, hq⟩
  · exact Or.inl ⟨q, unit_of_same_norm Hp7 Hn _ q hN hq, hq⟩
  · refine Or.inr ⟨econj q, eunit_econj q
      (unit_of_same_norm Hp7 Hn _ q (by rw [enorm_econj, hN]) hq), ?_⟩
    rw [← econj_invol (Jsum p π), hq, econj_mul]

/-- ORACLE: spectral-theory/CEisensteinJPrimary.v : Jsum_eq_primary. -/
theorem Jsum_eq_primary (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1) (Hn : enorm π = p)
    (Ht : edvd π (esub (eZ t0) eom)) (u : Eis) (hu : eunit u) (hpr : primary (emul π u))
    (hd : edvd π (Jsum p π)) : Jsum p π = emul π u := by
  obtain ⟨q, hq⟩ := hd
  have hqu := unit_of_same_norm Hp7 Hn _ q (norm_Jsum Hp Hp7 Hdiv Hn Ht) hq
  rw [hq]
  exact primary_unique π q u hqu hu (by rw [← hq]; exact Jsum_primary Hp Hp7 Hdiv Hn Ht) hpr

/-! ## mathlib: the statements for `jacobiSum χ χ` -/

/-- mathlib's Jacobi sum `J(χ, χ)` of the cubic character is primary. -/
theorem jacobiSum_primary [NeZero p] (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1)
    (Hn : enorm π = p) (Ht : edvd π (esub (eZ t0) eom)) :
    primaryQA (jacobiSum (chnMC Hp Hp7 Hdiv Hn Ht) (chnMC Hp Hp7 Hdiv Hn Ht)) := by
  rw [← Jsum_eq_jacobiSum Hp Hp7 Hdiv Hn Ht, ← primary_iff]
  exact Jsum_primary Hp Hp7 Hdiv Hn Ht

/-- mathlib's `J(χ, χ)` is associated to `π` or to `star π`. -/
theorem jacobiSum_associated [NeZero p] (Hp : p.Prime) (Hp7 : 7 ≤ p) (Hdiv : 3 ∣ p - 1)
    (Hn : enorm π = p) (Ht : edvd π (esub (eZ t0) eom)) :
    Associated (toQA π) (jacobiSum (chnMC Hp Hp7 Hdiv Hn Ht) (chnMC Hp Hp7 Hdiv Hn Ht)) ∨
      Associated (star (toQA π))
        (jacobiSum (chnMC Hp Hp7 Hdiv Hn Ht) (chnMC Hp Hp7 Hdiv Hn Ht)) := by
  rw [← Jsum_eq_jacobiSum Hp Hp7 Hdiv Hn Ht]
  rcases Jsum_assoc Hp Hp7 Hdiv Hn Ht with ⟨u, hu, h⟩ | ⟨u, hu, h⟩
  · exact Or.inl ⟨((eunit_iff_isUnit u).1 hu).unit, by rw [h, toQA_emul, IsUnit.unit_spec]⟩
  · exact Or.inr ⟨((eunit_iff_isUnit u).1 hu).unit,
      by rw [h, toQA_emul, toQA_econj, IsUnit.unit_spec]⟩

end JPrimary

end TDLean.Spectral.CEisensteinJPrimary

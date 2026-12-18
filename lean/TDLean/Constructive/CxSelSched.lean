/-
  TDLean.Constructive.CxSelSched -- **H5a (Selberg): the parameter schedule** (W710).

  The parameters of `selberg_wired` as explicit functions of two naturals: the height parameter `s` (written `a` in
  the arguments; W715, it was `2^a r` in W710–W714) and the window `r`, with `i = 3s`: the height `T + 1 = 2^{40i}`, the
  mollifier length `N + 1 = 2^i` with `η = 1/(2s+1)`, the strip `K = 2T + 1` (`C₀ + 1 = 2^{40i+4}`), `R_b = 48i + 4`,
  the dyadic inner scale `N₀′ + 1 = 24r·2^A`, `A = ⌊log₂(s/r)⌋` (so `4i < N₀′ + 1 ≤ 8i`), the window `1/(24r)`, the
  cut-off `S′ = 256(N₀′+1)` (`1024i < S′ ≤ 2048i`), the ζ-head `M_z + 1 = 2^{36i}`, the lower-bound range `[2^{40i−1}, 2^{40i−1} + 2^{40i−2}]`,
  and the boxes and meshes built from them. Here: the natural-number side conditions of `selberg_wired`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxSelInst
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

namespace Cx

/-! ## The schedule -/

/-- The height parameter `s` itself (W715: formerly `2^a r`; the first schedule argument is now `s`). -/
abbrev schS (a r : Nat) : Nat := a
/-- The dyadic exponent `A = ⌊log₂(s/r)⌋`, so `r 2^A ≤ s < r 2^{A+1}` (W715). -/
def schA (a r : Nat) : Nat := Nat.log2 (a / r)
abbrev schI (a r : Nat) : Nat := 3 * schS a r
abbrev schT (a r : Nat) : Nat := 2 ^ (40 * schI a r) - 1
abbrev schK (a r : Nat) : Nat := 2 * schT a r + 1
abbrev schC0 (a r : Nat) : Nat := 8 * schK a r + 7
abbrev schN (a r : Nat) : Nat := 2 ^ schI a r - 1
abbrev schmη (a r : Nat) : Nat := 2 * schS a r
abbrev schkc (a r : Nat) : Nat := 40 * schI a r + 4
abbrev schRb (a r : Nat) : Nat := 48 * schI a r + 4
abbrev schjj (a r : Nat) : Nat := 2 * schI a r + 1
abbrev schN0p (a r : Nat) : Nat := 24 * r * 2 ^ schA a r - 1
abbrev schn1 (r : Nat) : Nat := 24 * r - 1
abbrev schS' (a r : Nat) : Nat := 6144 * (r * 2 ^ schA a r)
abbrev schS0 (a r : Nat) : Nat := schS' a r + 2 * schRb a r + 1
abbrev schL4 (a r : Nat) : Nat := schS0 a r + 2 * schRb a r + 1
abbrev schMz (a r : Nat) : Nat := 2 ^ (36 * schI a r) - 1
abbrev schN0 (a r : Nat) : Nat := schMz a r * schMz a r + 2 * schMz a r - 1
abbrev schTl (a r : Nat) : Nat := 2 ^ (40 * schI a r - 1) - 1
abbrev schΛ (a r : Nat) : Nat := 2 ^ (40 * schI a r - 2)

/-! ## The derived parameters -/

abbrev schu (a r V : Nat) : Nat := 6 * schT a r + V + schS' a r
abbrev schU (a r V : Nat) : Nat := 4 * schu a r V - 1
abbrev schD (a r : Nat) : Nat := 2 * schRb a r + 1
abbrev schDt (a r V : Nat) : Nat := schU a r V + 1 + schD a r - schS' a r
abbrev schc0 (a r : Nat) : Nat := schS' a r - schRb a r
abbrev schqq (a r : Nat) : Nat := 512 * E1 * schS' a r + schT a r
abbrev schM (a r : Nat) : Nat := (schqq a r + 1) * (schT a r + 1) + schS' a r + schT a r
abbrev schA' (a r V : Nat) : Nat := schM a r + schU a r V + schD a r + 3 * schRb a r + 2
abbrev schAD' (a r : Nat) : Nat := 4 * (schL4 a r + 1) + schRb a r + schS' a r + schRb a r
abbrev schWv (a r : Nat) : Nat :=
  5 ^ (2 * schRb a r) * (schS0 a r + schN0p a r + 1) * (2 * 5 ^ (schS0 a r + schRb a r)) * (bK (schAD' a r + 1) (schC0 a r) + 1)
abbrev schN1 (a r : Nat) : Nat := (schN a r + 1) * (schN a r + 1) * schWv a r - 1
abbrev schhd (r : Nat) : Nat := 24 * r - 1
/-- The strip height `y_q = p − 1/(K+1)` for `p ≈ π/2`. -/
abbrev schyq (p : Q) (a r : Nat) : Q := p + -invSucc (schK a r)

section Sch
variable {a r : Nat} (ha : 1 ≤ a) (hr : 1 ≤ r)

include ha hr in
theorem schI_pos : 3 ≤ schI a r := by
  unfold schI schS; omega

include hr in
/-- **The dyadic exponent**: `A ≥ 1`, `r 2^A ≤ s < 2 r 2^A`, `N₀′ + 1 = 24 r 2^A`. -/
theorem sch_key (hs : 15 * r ≤ schS a r) :
    1 ≤ schA a r ∧ r * 2 ^ schA a r ≤ a ∧ a < 2 * (r * 2 ^ schA a r) ∧ schN0p a r + 1 = 24 * (r * 2 ^ schA a r) := by
  unfold schS at hs
  have hq2 : 2 ≤ a / r := (Nat.le_div_iff_mul_le hr).mpr (by omega)
  have hq0 : a / r ≠ 0 := by omega
  have h1 := Nat.log2_self_le hq0
  have h2 := Nat.lt_log2_self (n := a / r)
  have h3 := Nat.div_mul_le_self a r
  have h4 := Nat.lt_div_mul_add (a := a) hr
  have hA : 1 ≤ schA a r := by
    unfold schA
    rcases Nat.eq_zero_or_pos (Nat.log2 (a / r)) with h | h
    · rw [h] at h2; omega
    · exact h
  refine ⟨hA, ?_, ?_, ?_⟩
  · unfold schA
    calc r * 2 ^ Nat.log2 (a / r) ≤ r * (a / r) := Nat.mul_le_mul_left _ h1
      _ = a / r * r := Nat.mul_comm _ _
      _ ≤ a := h3
  · unfold schA
    have h5 : a / r + 1 ≤ 2 ^ (Nat.log2 (a / r) + 1) := h2
    have e : 2 ^ (Nat.log2 (a / r) + 1) = 2 * 2 ^ Nat.log2 (a / r) := by rw [Nat.pow_succ]; iring
    rw [e] at h5
    have h6 : (a / r + 1) * r ≤ 2 * 2 ^ Nat.log2 (a / r) * r := Nat.mul_le_mul_right _ h5
    have e2 : (a / r + 1) * r = a / r * r + r := by iring
    have e3 : 2 * 2 ^ Nat.log2 (a / r) * r = 2 * (r * 2 ^ Nat.log2 (a / r)) := by iring
    omega
  · unfold schN0p
    have : 1 ≤ 24 * r * 2 ^ schA a r := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
    have e : 24 * r * 2 ^ schA a r = 24 * (r * 2 ^ schA a r) := by iring
    omega

include ha hr in
/-- **`4i < N₀′ + 1 ≤ 8i`** and **`1024 i < S′ ≤ 2048 i`**, `S′ = 4(64(N₀′+1))`. -/
theorem sch_bd (hs : 15 * r ≤ schS a r) :
    4 * schI a r < schN0p a r + 1 ∧ schN0p a r + 1 ≤ 8 * schI a r ∧ 1024 * schI a r < schS' a r ∧
      schS' a r ≤ 2048 * schI a r ∧ schS' a r = 256 * (schN0p a r + 1) := by
  obtain ⟨_, k1, k2, k3⟩ := sch_key hr hs
  have eI : schI a r = 3 * a := rfl
  have eS : schS' a r = 6144 * (r * 2 ^ schA a r) := rfl
  rw [eI, eS, k3]
  generalize r * 2 ^ schA a r = X at k1 k2
  -- one `omega` per conjunct: `omega` on a conjunction pulls `Classical.choice`
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem two_pow_sub_one_add (n : Nat) : 2 ^ n - 1 + 1 = 2 ^ n := by
  have := Nat.one_le_two_pow (n := n); omega

theorem schT_succ (a r : Nat) : schT a r + 1 = 2 ^ (40 * schI a r) := two_pow_sub_one_add _
theorem schN_succ (a r : Nat) : schN a r + 1 = 2 ^ schI a r := two_pow_sub_one_add _

include ha hr in
theorem schC0_succ : schC0 a r + 1 = 2 ^ schkc a r := by
  unfold schC0 schK schkc
  have h := schT_succ a r
  have e : 2 ^ (40 * schI a r + 4) = 16 * 2 ^ (40 * schI a r) := by rw [Nat.pow_add]; iring
  rw [e]; omega

include ha hr in
theorem sNT8 : 2 * (schN a r + 1) ^ 8 ≤ schT a r + 1 := by
  rw [schN_succ, schT_succ, ← Nat.pow_mul]
  have hi := schI_pos ha hr
  calc 2 * 2 ^ (schI a r * 8) = 2 ^ (schI a r * 8 + 1) := by rw [Nat.pow_succ]; iring
    _ ≤ 2 ^ (40 * schI a r) := Nat.pow_le_pow_right (by decide) (by omega)

include ha hr in
theorem sNj : (schN a r + 1) * (schN a r + 1) + 1 ≤ 2 ^ schjj a r := by
  rw [schN_succ]; unfold schjj
  have e : 2 ^ (2 * schI a r + 1) = 2 ^ schI a r * 2 ^ schI a r + 2 ^ schI a r * 2 ^ schI a r := by
    rw [Nat.pow_succ, Nat.mul_comm 2 (schI a r), Nat.pow_mul]; iring
  rw [e]; have := Nat.one_le_two_pow (n := schI a r); have := Nat.mul_le_mul this this; omega

theorem sj_le (a r : Nat) : schjj a r ≤ 3 * (schmη a r + 1) := by unfold schjj schmη schI; omega

include ha hr in
theorem schN0p_eq (hs : 15 * r ≤ schS a r) : (schn1 r + 1) * 2 ^ ((schA a r - 1) + 1) = schN0p a r + 1 := by
  obtain ⟨k0, _, _, k3⟩ := sch_key hr hs
  have e1 : schA a r - 1 + 1 = schA a r := by omega
  rw [e1, k3]; unfold schn1
  have h2 : 24 * r - 1 + 1 = 24 * r := by omega
  rw [h2]; iring

include ha hr in
theorem sN0m (hs : 15 * r ≤ schS a r) : 2 * schmη a r + 1 ≤ schN0p a r := by
  have hb := sch_bd ha hr hs
  unfold schmη schI at *; omega

include ha hr in
theorem sNTp (hs : 15 * r ≤ schS a r) : 2 * (schN a r + 1) ^ 8 * E1 ^ (schN0p a r + 1) ≤ schT a r + 1 := by
  have hi := schI_pos ha hr
  have hb := sch_bd ha hr hs
  rw [schN_succ, schT_succ, ← Nat.pow_mul]
  refine Nat.le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hb.2.1)) ?_
  have h6 : E1 ^ (8 * schI a r) ≤ 2 ^ (3 * (8 * schI a r)) := by
    rw [show 2 ^ (3 * (8 * schI a r)) = (2 ^ 3) ^ (8 * schI a r) from Nat.pow_mul 2 3 _]
    exact Nat.pow_le_pow_left (show E1 ≤ 2 ^ 3 by decide) (8 * schI a r)
  calc 2 * 2 ^ (schI a r * 8) * E1 ^ (8 * schI a r) ≤ 2 * 2 ^ (schI a r * 8) * 2 ^ (3 * (8 * schI a r)) :=
        Nat.mul_le_mul_left _ h6
    _ = 2 ^ (schI a r * 8 + 3 * (8 * schI a r) + 1) := by rw [Nat.pow_succ, Nat.pow_add]; iring
    _ ≤ 2 ^ (40 * schI a r) := Nat.pow_le_pow_right (by decide) (by omega)

theorem schS'E (a r : Nat) (hr : 1 ≤ r) : schS' a r = Pmd (schN0p a r) (7 + 1) + 1 := by
  unfold Pmd schS' schN0p
  have h0 : 1 ≤ r * 2 ^ schA a r := Nat.mul_pos hr (Nat.two_pow_pos _)
  have e0 : 24 * r * 2 ^ schA a r = 24 * (r * 2 ^ schA a r) := by iring
  rw [e0]
  generalize r * 2 ^ schA a r = X at *
  have e1 : 24 * X - 1 + 1 = 24 * X := by omega
  rw [e1]
  have h : 1 ≤ 24 * X * 2 ^ (7 + 1) := Nat.mul_pos (by omega) (Nat.two_pow_pos _)
  have e2 : 24 * X * 2 ^ (7 + 1) = 6144 * X := by iring
  omega

include ha hr in
theorem schN0_ge : schT a r + 1 ≤ schN0 a r := by
  have hi := schI_pos ha hr
  have hM := two_pow_sub_one_add (36 * schI a r)
  rw [schT_succ]; unfold schN0
  have e : schMz a r * schMz a r + 2 * schMz a r + 1 = 2 ^ (36 * schI a r) * 2 ^ (36 * schI a r) := by
    unfold schMz
    generalize 2 ^ (36 * schI a r) = X at hM ⊢
    obtain ⟨Y, rfl⟩ : ∃ Y, X = Y + 1 := ⟨X - 1, by omega⟩
    simp only [Nat.add_sub_cancel]; iring
  have h1 : 2 ^ (40 * schI a r) * 2 ≤ 2 ^ (36 * schI a r) * 2 ^ (36 * schI a r) := by
    rw [← Nat.pow_succ, ← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  have h2 := Nat.one_le_two_pow (n := 40 * schI a r)
  have h3 : 2 ≤ 2 ^ (40 * schI a r) := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ (40 * schI a r) := Nat.pow_le_pow_right (by decide) (by omega)
  generalize schMz a r * schMz a r = P at e ⊢
  generalize 2 ^ (36 * schI a r) * 2 ^ (36 * schI a r) = Q at e h1
  omega

/-- `1/(K+1) + 1/(8K+8) ≤ 1/(T+1)` for `K = 2T + 1`. -/
theorem strip_gap (T : Nat) : Q.Le (invSucc (2 * T + 1) + invSucc (8 * (2 * T + 1) + 7)) (invSucc T) := by
  unfold Q.Le invSucc; simp only [add_num, add_den]; push_cast
  have h : (0 : Int) ≤ ((T : Int) + 1) * ((T : Int) + 1) := Int.mul_nonneg (by omega) (by omega)
  have e1 : (1 * (8 * (2 * (T : Int) + 1) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1) + 1 * (2 * (T : Int) + 1 + 1)) * ((T : Int) + 1) =
      18 * (((T : Int) + 1) * ((T : Int) + 1)) := by iring
  have e2 : 1 * ((2 * (T : Int) + 1 + 1) * (8 * (2 * (T : Int) + 1) + 1 + 1 + 1 + 1 + 1 + 1 + 1 + 1)) = 32 * (((T : Int) + 1) * ((T : Int) + 1)) := by iring
  rw [e1, e2]; omega

theorem nat_le4 {x y y' w v : Nat} (hy : y ≤ y') (hw : 1 ≤ w) (hv : 1 ≤ v) : x * y ≤ x * y' * w * v :=
  Nat.le_trans (Nat.mul_le_mul_left x hy) (Nat.le_trans (Nat.le_mul_of_pos_right _ hw) (Nat.le_mul_of_pos_right _ hv))

theorem ln2_ge : R.Le (R.ofQ ⟨69, 100, by decide⟩) (R.lnat 1) :=
  R.le_of_exp_le (R.le_trans (R.exp_ofQ_le _ (K := 30) (by decide)) (R.le_trans (R.ofQ_le (by decide +kernel))
    (R.le_of_eqv (R.eqv_symm (R.exp_lnat 1)))))

/-- The two sides of `p ≈ π/2`. -/
theorem pi_seq_bounds {p ε : Q} (hp : R.Le (R.abs (R.piHalf + -R.ofQ p)) (R.ofQ ε)) :
    R.Le (R.ofQ p) (R.piHalf + R.ofQ ε) ∧ R.Le R.piHalf (R.ofQ p + R.ofQ ε) := by
  have up : R.Le (R.piHalf + -R.ofQ p) (R.ofQ ε) := R.le_trans (R.le_abs_self' _) hp
  have dn : R.Le (-(R.piHalf + -R.ofQ p)) (R.ofQ ε) := R.le_trans (R.neg_le_abs _) hp
  constructor
  · refine R.le_trans (R.le_of_eqv (RE.eqv [R.piHalf, R.ofQ p] (e1 := .var 1)
      (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1))))) fun v => by qringc)) (R.add_le_add (R.le_refl _) dn)
  · refine R.le_trans (R.le_of_eqv (RE.eqv [R.piHalf, R.ofQ p] (e1 := .var 0)
      (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) fun v => by qringc)) (R.add_le_add (R.le_refl _) up)

set_option maxHeartbeats 4000000 in
/-- **Selberg's count on the schedule**: everything but the analytic race conditions discharged. -/
theorem selberg_sched {a r : Nat} (ha : 1 ≤ a) (hr : 1 ≤ r) (hs : 15 * r ≤ schS a r) (V : Nat) {p : Q}
    (hp : R.Le (R.abs (R.piHalf + -R.ofQ p)) (R.ofQ (invSucc (8 * schK a r + 7))))
    (kk n kq Kq : Nat) {θ δl : Q} (hδl : Q.Lt 0 δl) (hθ0 : Q.Lt 0 θ)
    (hη : R.Le (ptE1 (schA' a r V + 1) (schC0 a r) (schU a r V) (schD a r) (schRb a r) (schc0 a r) (schDt a r V) (cMol (betaM (invSucc (schmη a r)) (schN a r))) (schN a r) +
      R.ofQ (mq (2 * (schN a r + 1))) * R.ofQ (mq (2 * (schN a r + 1))) * R.exp (R.ofQ (mq (schT a r))) * ptE2 (schA' a r V + 1) (schC0 a r) (schT a r) (schU a r V) (schyq p a r) + R.ofQ δl) (R.ofQ θ))
    {Eb : R} (hEb : R.Le (ptE1 (schA' a r V + 1) (schC0 a r) (schU a r V) (schD a r) (schRb a r) (schc0 a r) (schDt a r V) (cMol (betaM (invSucc (schmη a r)) (schN a r))) (schN a r) +
      R.ofQ (mq (2 * (schN a r + 1))) * R.ofQ (mq (2 * (schN a r + 1))) * R.exp (R.ofQ (mq (schT a r))) * ptE2 (schA' a r V + 1) (schC0 a r) (schT a r) (schU a r V) (schyq p a r) +
      R.ofQ (invSucc 1) * kap0 (schT a r) * (R.ofQ (mq (2 * (schN a r + 1))) * R.ofQ (mq (2 * (schN a r + 1))) * zhE (schTl a r) (schT a r) (schN0 a r) (schMz a r))) Eb)
    -- the race
    {ν lam : Q} {cnu clam : Nat} (hνc : Q.Le (invSucc cnu) ν) (hlamc : Q.Le (invSucc clam) lam)
    (h1 : R.Le (R.ofQ lam * R.ofQ (mq (1 + schΛ a r * (schhd r + 1)))) (R.ofQ (invSucc 3) * selLo (schT a r) (schN0 a r) (schN a r) (schΛ a r) Eb))
    (h2 : R.Le ((q2E (schS' a r) Kq (schT a r + 1) (pKB (invSucc (schhd r)) (selBb (schN a r)) (SbE (schmη a r)) (schC0 a r) (schN a r) (schN1 a r) (schn1 r) (schN0p a r) (schS0 a r) (schL4 a r)) +
      R.ofQ (invSucc kq * (mq (schΛ a r) + 1))) * R.ofQ (mq (schhd r + 1))) (R.ofQ (invSucc 3) * (R.ofQ lam * selLo (schT a r) (schN0 a r) (schN a r) (schΛ a r) Eb)))
    (h3 : R.Le (R.ofQ (mq (1 + schΛ a r * (schhd r + 1))) * R.ofQ (selτ θ δl kk n (schhd r))) (R.ofQ (invSucc 7) * selLo (schT a r) (schN0 a r) (schN a r) (schΛ a r) Eb))
    (h4 : R.Le (q2E (schS' a r) Kq (schT a r + 1) (q2B (schS' a r) (schC0 a r) (schN a r) (schN1 a r) (schS0 a r) (schL4 a r) (selBb (schN a r)) (SbE (schmη a r))))
      (R.ofQ (invSucc 1) * (R.ofQ ν * selLo (schT a r) (schN0 a r) (schN a r) (schΛ a r) Eb))) :
    ∃ l : List R, (∀ γ ∈ l, Eqv (zLine γ) (ofR (R.ofQ 0)) ∧ R.Le (R.ofQ 0) γ ∧ R.Le γ (R.ofQ (mq (schT a r)))) ∧
      (∃ δ : Q, Q.Lt 0 δ ∧ gapsDesc (R.ofQ δ) l) ∧
      R.Le (R.ofQ ⟨3, 4, by decide⟩ * selLo (schT a r) (schN0 a r) (schN a r) (schΛ a r) Eb) (R.ofQ ν * (R.ofQ (mq 2 * invSucc (schhd r)) * R.ofQ (mq l.length)))  := by
  have hi := schI_pos ha hr
  have hb := sch_bd ha hr hs
  -- the strip
  obtain ⟨hy1', hcos', hy0', hy', hy10'⟩ := strip_par hp
  obtain ⟨hp1, hp2⟩ := p_bounds hp
  obtain ⟨hpu, hpl⟩ := pi_seq_bounds hp
  have hK1 : 1 ≤ schK a r := by unfold schK; omega
  have hiK : Q.Le (invSucc (schK a r)) (invSucc 1) := invSucc_anti hK1
  have hyq0 : Q.Le 0 (schyq p a r) := hy10'
  have hyp : Q.Lt 0 (schyq p a r) := by
    unfold schyq
    have h12 : Q.Lt (invSucc 1) 1 := by decide
    exact Q.lt_of_lt_of_le (by
      have := Q.add_lt_add_of_lt_of_le (Q.lt_of_lt_of_le h12 hp1) (Q.neg_le_neg' hiK)
      exact Q.lt_of_le_of_lt (by decide : Q.Le 0 (invSucc 1 + -invSucc 1)) this) (Q.le_refl _)
  have hyq : Q.Le (Q.abs (schyq p a r)) (schyq p a r) := Q.le_of_eqv (Q.abs_of_nonneg hyq0)
  have hy2 : Q.Le (schyq p a r) 2 := Q.le_trans (Q.add_le_add hp2 (Q.neg_le_neg' (invSucc_nonneg _)))
    (by decide : Q.Le (2 + -0) 2)
  have hyπ : R.Le (R.ofQ (schyq p a r)) R.piHalf := by
    have hε : Q.Le (invSucc (8 * schK a r + 7)) (invSucc (schK a r)) := invSucc_anti (by omega)
    refine R.le_trans (R.le_of_eqv (ofQ_add' _ _)) (R.le_trans (R.add_le_add hpu (R.le_refl _)) ?_)
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.piHalf] (e1 := .add (.add (.var 0) (.const (invSucc (8 * schK a r + 7))))
      (.const (-invSucc (schK a r)))) (e2 := .add (.var 0) (.const (invSucc (8 * schK a r + 7) + -invSucc (schK a r))))
      fun v => by qfm)) (R.le_trans (R.add_le_add (R.le_refl _) (R.ofQ_le (Q.le_trans (Q.add_le_add hε (Q.le_refl _))
        (Q.le_of_eqv (Q.add_neg_self _))))) (R.le_of_eqv (RE.eqv [R.piHalf] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0)
          fun v => by qfm)))
  have hpi : R.Le R.piHalf (R.ofQ (schyq p a r) + R.ofQ (invSucc (schT a r))) := by
    refine R.le_trans hpl (R.le_trans (R.le_of_eqv ?_) (R.add_le_add (R.le_refl _) (R.ofQ_le (strip_gap (schT a r)))))
    exact RE.eqv [] (e1 := .add (.const p) (.const (invSucc (8 * schK a r + 7))))
      (e2 := .add (.const (schyq p a r)) (.const (invSucc (2 * schT a r + 1) + invSucc (8 * (2 * schT a r + 1) + 7))))
      fun _ => by unfold schyq schK; qfm
  -- the mollifier length
  have hηN : R.Le (R.ofQ 1) (R.ofQ (invSucc (schmη a r)) * R.lnat (schN a r)) := by
    have hl : R.Eqv (R.lnat (schN a r)) (R.ofQ (mq (schI a r)) * R.lnat 1) := lnat_pow2 _
    have hq : Q.Le 1 (invSucc (schmη a r) * (mq (schI a r) * ⟨69, 100, by decide⟩)) := by
      unfold schmη schI Q.Le invSucc mq ofInt
      simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
      have hs' := Int.ofNat_le.mpr hs
      have hr' := Int.ofNat_le.mpr hr
      unfold schS at hs'; push_cast at hs' hr' ⊢; omega
    have e : R.Eqv (R.ofQ (invSucc (schmη a r) * (mq (schI a r) * ⟨69, 100, by decide⟩)))
        (R.ofQ (invSucc (schmη a r)) * (R.ofQ (mq (schI a r)) * R.ofQ ⟨69, 100, by decide⟩)) :=
      R.eqv_symm (R.eqv_trans (R.mul_respects (R.eqv_refl _) (ofQ_mulE _ _)) (ofQ_mulE _ _))
    have m : R.Le (R.ofQ (invSucc (schmη a r)) * (R.ofQ (mq (schI a r)) * R.ofQ ⟨69, 100, by decide⟩))
        (R.ofQ (invSucc (schmη a r)) * R.lnat (schN a r)) :=
      R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg _)) (R.le_of_le_of_eqv
        (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) ln2_ge) (R.eqv_symm hl))
    exact R.le_trans (R.ofQ_le hq) (R.le_trans (R.le_of_eqv e) m)
  -- the cut-offs of the pair errors
  have hW : (schN1 a r + 1) / ((schN a r + 1) * (schN a r + 1)) = schWv a r := by
    have h1 : 1 ≤ (schN a r + 1) * (schN a r + 1) * schWv a r := Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
      (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos _))
        (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))) (Nat.succ_pos _))
    unfold schN1; rw [Nat.sub_add_cancel h1]; exact Nat.mul_div_cancel_left _ (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  have hWv1 : 1 ≤ schWv a r := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos _))
    (Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))) (Nat.succ_pos _)
  have hN1 : (schN a r + 1) * (schN a r + 1) ≤ schN1 a r + 1 := by
    have := Nat.mul_le_mul_left ((schN a r + 1) * (schN a r + 1)) hWv1
    unfold schN1; omega
  have hW1 : 1 ≤ (schN1 a r + 1) / ((schN a r + 1) * (schN a r + 1)) := by rw [hW]; exact hWv1
  have hX2 : R.Le (R.exp (R.ofQ (mq (2 * schRb a r)))) (R.ofQ (mq (5 ^ (2 * schRb a r)))) := exp_nat_le _
  have hWS : R.Le (R.exp (R.ofQ (mq (2 * schRb a r))) * R.ofQ (Q.abs (mq (schS0 a r) - mq 0)))
      (R.ofQ (mq ((schN1 a r + 1) / ((schN a r + 1) * (schN a r + 1))))) := by
    rw [hW]
    refine R.le_trans (R.mul_le_mul_nonneg hX2 (R.ofQ_le (Q.abs_nonneg _))) (R.le_trans (R.le_of_eqv (R.mul_respects
      (R.eqv_refl _) (abs_eq_mq (mq_sub_zero _)))) (R.le_trans (R.le_of_eqv (mq_mulR _ _)) (R.ofQ_le (ofInt_le
      (Int.ofNat_le.mpr ?_)))))
    unfold schWv
    exact nat_le4 (by omega) (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (Nat.succ_pos _)
  have hWN : R.Le (R.exp (R.ofQ (mq (2 * schRb a r))) * R.ofQ (mq (schN0p a r + 1)))
      (R.ofQ (mq ((schN1 a r + 1) / ((schN a r + 1) * (schN a r + 1))))) := by
    rw [hW]
    refine R.le_trans (R.mul_le_mul_nonneg hX2 (R.ofQ_le (ofInt_nonneg _))) (R.le_trans (R.le_of_eqv (mq_mulR _ _))
      (R.ofQ_le (ofInt_le (Int.ofNat_le.mpr ?_))))
    unfold schWv
    exact nat_le4 (by omega) (Nat.mul_pos (by decide) (Nat.pow_pos (by decide))) (Nat.succ_pos _)
  have hBkN1 : R.Le (R.ofQ (mq 2) * R.exp (R.ofQ (invSucc 3) * R.ofQ (mq (schS0 a r + schRb a r))) *
      R.ofQ (mq (bK (schAD' a r + 1) (schC0 a r) + 1))) (R.ofQ (mq (schN1 a r + 1))) := by
    have he : R.Le (R.exp (R.ofQ (invSucc 3) * R.ofQ (mq (schS0 a r + schRb a r)))) (R.ofQ (mq (5 ^ (schS0 a r + schRb a r)))) := by
      refine R.le_trans (R.exp_mono ?_) (exp_nat_le _)
      refine R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le (show Q.Le (invSucc 3) 1 by decide)) (R.ofQ_le (ofInt_nonneg _)))
        (R.le_of_eqv (RE.eqv [R.ofQ (mq (schS0 a r + schRb a r))] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0)
          fun v => by qringc))
    refine R.le_trans (R.mul_le_mul_nonneg (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) he) (R.ofQ_le (ofInt_nonneg _)))
      (R.le_trans (R.le_of_eqv (R.eqv_trans (R.mul_respects (mq_mulR _ _) (R.eqv_refl _)) (mq_mulR _ _)))
        (R.ofQ_le (ofInt_le (Int.ofNat_le.mpr ?_))))
    have h1 : 1 ≤ (schN a r + 1) * (schN a r + 1) := Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
    have h2 : 2 * 5 ^ (schS0 a r + schRb a r) * (bK (schAD' a r + 1) (schC0 a r) + 1) ≤ schWv a r := by
      unfold schWv
      have h3 : 1 ≤ 5 ^ (2 * schRb a r) * (schS0 a r + schN0p a r + 1) := Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.succ_pos _)
      calc 2 * 5 ^ (schS0 a r + schRb a r) * (bK (schAD' a r + 1) (schC0 a r) + 1)
          ≤ 5 ^ (2 * schRb a r) * (schS0 a r + schN0p a r + 1) * (2 * 5 ^ (schS0 a r + schRb a r) *
            (bK (schAD' a r + 1) (schC0 a r) + 1)) := Nat.le_mul_of_pos_left _ h3
        _ = _ := by iring
    have := Nat.le_trans h2 (Nat.le_mul_of_pos_left (schWv a r) h1)
    unfold schN1; omega
  -- the ζ-head
  have hZT : R.Le (R.ofQ (mq Z0)) (R.ofQ (invSucc 3) + R.ofQ (invSucc 1) * R.ofQ (mq (schTl a r + 1))) := by
    refine R.le_trans (R.ofQ_le ?_) (R.le_of_eqv (R.eqv_symm (R.eqv_trans (R.add_respects (R.eqv_refl _) (ofQ_mulE _ _))
      R.ofQ_add)))
    have e : schTl a r + 1 = 2 ^ (40 * schI a r - 1) := two_pow_sub_one_add _
    rw [e]
    have h96 : 96 ≤ 2 ^ (40 * schI a r - 1) :=
      Nat.le_trans (by decide : 96 ≤ 2 ^ 7) (Nat.pow_le_pow_right (by decide) (by omega))
    have h48 : Z0 = 48 := by decide
    rw [h48]
    unfold Q.Le invSucc mq ofInt; simp only [add_num, add_den, mul_num, mul_den]; push_cast
    have := Int.ofNat_le.mpr h96; push_cast at this; omega
  -- the natural-number side conditions
  have hT1 : 1 ≤ schT a r := by
    have := Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ 40 * schI a r by omega)
    have h2 := schT_succ a r; simp only [Nat.pow_one] at this; omega
  have hTb : 8 ≤ schT a r + 1 := by
    rw [schT_succ]; exact Nat.le_trans (by decide : 8 ≤ 2 ^ 3) (Nat.pow_le_pow_right (by decide) (by omega))
  have hRbS : schRb a r ≤ schS' a r := by have := hb.2.2.1; unfold schRb; omega
  have hu : 4 * schu a r V ≥ 1 := by unfold schu; omega
  have hU1 : schU a r V + 1 = 4 * schu a r V := by unfold schU; omega
  have hΛ : schTl a r + 1 + schΛ a r + 1 ≤ schT a r := by
    have e1 : schTl a r + 1 = 2 ^ (40 * schI a r - 1) := two_pow_sub_one_add _
    have e2 := schT_succ a r
    have e3 : 2 ^ (40 * schI a r) = 2 ^ (40 * schI a r - 2) * 4 := by
      have h := Nat.pow_add 2 (40 * schI a r - 2) 2
      rw [show 40 * schI a r - 2 + 2 = 40 * schI a r by omega] at h
      rw [h]
    have e4 : 2 ^ (40 * schI a r - 1) = 2 ^ (40 * schI a r - 2) * 2 := by
      have h := Nat.pow_add 2 (40 * schI a r - 2) 1
      rw [show 40 * schI a r - 2 + 1 = 40 * schI a r - 1 by omega] at h
      rw [h]
    have h4 : 1 ≤ 2 ^ (40 * schI a r - 2) := Nat.one_le_two_pow
    have h5 : 2 ≤ 2 ^ (40 * schI a r - 2) := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (by decide) (by omega))
    unfold schΛ; omega
  have hΛ1 : 1 ≤ schΛ a r := Nat.one_le_two_pow
  have hMz1 : 1 ≤ schMz a r := by
    have := Nat.le_trans (by decide : 2 ≤ 2 ^ 1) (Nat.pow_le_pow_right (show 0 < 2 by decide) (show 1 ≤ 36 * schI a r by omega))
    unfold schMz; omega
  have hN0 : schN0 a r + 1 = schMz a r * schMz a r + 2 * schMz a r := by unfold schN0; have := Nat.mul_pos hMz1 hMz1; omega
  have hbS : Q.Le (Q.abs (invSucc (schhd r))) (mq (schS' a r)) :=
    Q.le_trans (Q.le_of_eqv (Q.abs_of_nonneg (invSucc_nonneg _))) (Q.le_trans (Q.le_trans (invSucc_anti (Nat.zero_le _))
      (by decide : Q.Le (invSucc 0) (mq 1))) (ofInt_le (Int.ofNat_le.mpr (by have := hb.2.2.1; omega))))
  have hqP : 512 * E1 * schS' a r ≤ (schqq a r + 1) * (schqq a r + 1) := by
    have h1 : 512 * E1 * schS' a r ≤ schqq a r + 1 := by unfold schqq; omega
    exact Nat.le_trans h1 (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  have hmS : 2 * schmη a r + 2 ≤ schS' a r := by have := hb.2.2.1; unfold schmη; unfold schI at this; omega
  clear hb
  exact selberg_wired (schA' a r V + 1) (schAD' a r + 1) hy0' hcos' hy' (A' := schA' a r V) (AD' := schAD' a r)
    (m := 8 * schK a r + 7) (by omega) (Nat.le_refl _) (Nat.le_refl _) hy1' (schyq p a r) hyq hyq0 hyp (Q.le_refl _) hy10'
    hy2 hyπ (N := schN a r) (mη := schmη a r) (k := schI a r) (kc := schkc a r) (Rb := schRb a r) (jj := schjj a r)
    (N1 := schN1 a r) (by rw [schN_succ]) (by rw [schC0_succ ha hr]) (by unfold schkc schRb; omega) hηN (sNj ha hr)
    (sj_le a r) hN1 hW1 (T := schT a r) hT1 hpi (sNT8 ha hr)
    (S' := schS' a r) (M := schM a r) (U := schU a r V) (D := schD a r) (Dt := schDt a r V) (c0 := schc0 a r) (qq := schqq a r)
    (by unfold schM; omega) (by unfold schA'; omega) (by unfold schD; omega) (by rw [hU1]; unfold schD; omega)
    (by unfold schA'; omega) (by omega) (by unfold schDt; rw [hU1]; unfold schu; omega)
    (by unfold schDt; rw [hU1]; unfold schu; omega) (by unfold schc0; omega) (by rw [hU1]; unfold schu; omega)
    (by unfold schM; omega) (by unfold schqq; omega) (by unfold schqq; omega) hqP
    (by unfold schM; rw [Nat.succ_mul]; omega)
    (by unfold schAD'; omega) (S0 := schS0 a r) (L4 := schL4 a r) (e := schS' a r) (by unfold schS0; omega)
    (by unfold schL4; omega) (by unfold schS0; omega) (by unfold schL4 schS0; omega) (by unfold schAD'; omega)
    (by omega) (by omega) hWS hBkN1 (n1 := schn1 r) (I := schA a r - 1)
    (N0p := schN0p a r) (J := 7) (schN0p_eq ha hr hs) (sN0m ha hr hs) (sNTp ha hr hs) (schS'E a r hr) hWN (hd := schhd r) hbS
    (Tl := schTl a r) (N0 := schN0 a r) (Mz := schMz a r) (Λ := schΛ a r) hN0 (schN0_ge ha hr) hZT hΛ1 hΛ
    kk n kq Kq hδl hθ0 hη hEb hνc hlamc h1 h2 h3 h4

end Sch

end Cx

end TDLean.Constructive

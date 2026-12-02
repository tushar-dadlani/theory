import TDLean.Constructive.CxBSDeFour1
import TDLean.Millennium.BSDnTheta2
import TDLean.Millennium.BSDeMellin3

/-!
# The theta functional equation of `E_{2m} : y² = x³ − (2m)²x` for a general character table mod `M`,
conditional on the lattice Poisson identity, choice-free

For `E_{2m}` (conductor `64m²`) the lattice table `T2GN M χ` (`CxBSDeFour1`) is self-dual: there is no
rotation by `1 + i` (as for `E_p`, conductor `32p²`, `BSDnTheta2.LatRotN`), and the scale is
`ℓ = log M + (1/2) log 2` (**`sc2 M`**, a `ScaleE`), not `log` of an integer.

* `T2GN_bd`, `Tq2GN_bd`: the tables are bounded by `1`;
* **`LatDual2`**: `LatP M (Tq2GN M χ) t = 2 · LatP M (T2GN M χ) t` (`symFourP`: the reflected combination of
  `2·T2GN` is `4·Tq2GN`, a mod-4 table identity);
* **`Phi_lat2`**: for `c(m+1) = cUP (4M) (T2GN M χ) (m+1)`, `Phi c hc v = LatP M (T2GN M χ) (tU41 v)`;
* **`Phi2_feq`**: from the lattice Poisson identity `LatPoisson2N M χ s`, `ThetaFEPE (sc2 M) s c hc`, i.e.
  `Φ(−u − ℓ) = s e^{2u} Φ(u − ℓ)` (the constant `e^{2(u − log 4M)} · 8M² · 2 = e^{2u}`, `feq_const2`).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false

theorem P2E_abs (r s : Nat) : (P2E r s).natAbs ≤ 1 := by
  unfold P2E
  by_cases h : r % 2 = 1 ∧ s % 2 = 0 ∧ (r + s) % 4 = 1
  · rw [if_pos h]
    by_cases h4 : s % 4 = 0
    · rw [if_pos h4]; decide
    · rw [if_neg h4]; decide
  · rw [if_neg h]; decide

theorem gq2E_abs (a b : Nat) : (gq2E a b).natAbs ≤ 1 := by
  unfold gq2E
  by_cases h : b % 2 = 0
  · rw [if_pos h]
    by_cases h1 : a = 1
    · rw [if_pos h1]; decide
    · rw [if_neg h1]
      by_cases h3 : a = 3
      · rw [if_pos h3]; decide
      · rw [if_neg h3]; decide
  · rw [if_neg h]; decide

theorem T2GN_bd (M : Nat) (χ : Nat → Int) (hχ : ∀ x, (χ x).natAbs ≤ 1) (r s : Nat) :
    (T2GN M χ r s).natAbs ≤ 1 := by
  unfold T2GN CGN
  rw [Int.natAbs_mul]
  exact Nat.le_trans (Nat.mul_le_mul (P2E_abs _ _) (hχ _)) (by decide)

theorem Tq2GN_bd (M : Nat) (χ : Nat → Int) (hχ : ∀ x, (χ x).natAbs ≤ 1) (r s : Nat) :
    (Tq2GN M χ r s).natAbs ≤ 1 := by
  unfold Tq2GN
  rw [Int.natAbs_mul]
  exact Nat.le_trans (Nat.mul_le_mul (gq2E_abs _ _) (hχ _)) (by decide)

/-! ## Self-duality -/

theorem tab_dual2 : ∀ x, x < 4 → ∀ y, y < 4 →
    ((2 * P2E x y + -(2 * P2E ((3 * x) % 4) y)) + 2 * P2E x ((3 * y) % 4)) +
      -(2 * P2E ((3 * x) % 4) ((3 * y) % 4)) = ((gq2E x y + gq2E x y) + gq2E x y) + gq2E x y := by
  decide

theorem ng_mod4E (q k : Nat) (hk : k < 4 * q + 3 + 1) : (ngP (4 * q + 3) k) % 4 = (3 * (k % 4)) % 4 := by
  rcases Nat.eq_zero_or_pos k with h | h
  · subst h; rw [ngP_zero]
  · rw [ngP_pos h hk]; omega

theorem T2GN_eq (q : Nat) (χ : Nat → Int) (r s : Nat) :
    T2GN (q + 1) χ r s = P2E (r % 4) (s % 4) * χ ((r * r + s * s) % (q + 1)) := by
  unfold T2GN CGN; rw [sq_modN]

/-- **Self-duality**: `LatP M (Tq2GN M χ) t = 2 · LatP M (T2GN M χ) t`. -/
theorem LatDual2 (M : Nat) (χ : Nat → Int) (hM : 0 < M) (t : R) :
    Eqv (LatP M (Tq2GN M χ) t) (ofZ 2 * LatP M (T2GN M χ) t) := by
  obtain ⟨q, rfl⟩ : ∃ q, M = q + 1 := ⟨M - 1, by omega⟩
  unfold LatP
  rw [show 4 * (q + 1) - 1 = 4 * q + 3 by omega, show 4 * (q + 1) = 4 * q + 3 + 1 by omega]
  set O : Nat → Cx := fun r => Ocl41 (4 * q + 3) r t
  set E : Nat → Cx := fun s => Ecl41 (4 * q + 3) s t
  have hOng : ∀ k, k < 4 * q + 3 + 1 → Eqv (O (ngP (4 * q + 3) k)) (-O k) := fun k hk => by
    rcases Nat.eq_zero_or_pos k with h | h
    · subst h
      rw [ngP_zero]
      exact eqv_trans (Ocl_zeroP _ _) (eqv_symm (eqv_trans (neg_respects (Ocl_zeroP _ _)) negzP))
    · rw [ngP_pos h hk]; exact Ocl_reflP _ k h hk _
  have hEng : ∀ l, l < 4 * q + 3 + 1 → Eqv (E (ngP (4 * q + 3) l)) (E l) := fun l hl => by
    rcases Nat.eq_zero_or_pos l with h | h
    · subst h; rw [ngP_zero]; exact eqv_refl _
    · rw [ngP_pos h hl]; exact Ecl_reflP _ l h hl _
  have hS := symFourP (4 * q + 3) O E hOng hEng (fun k l => 2 * T2GN (q + 1) χ k l) (Tq2GN (q + 1) χ)
    fun k hk l hl => by
      show ((2 * T2GN (q + 1) χ k l + -(2 * T2GN (q + 1) χ (ngP (4 * q + 3) k) l)) +
        2 * T2GN (q + 1) χ k (ngP (4 * q + 3) l)) + -(2 * T2GN (q + 1) χ (ngP (4 * q + 3) k) (ngP (4 * q + 3) l)) = _
      rw [T2GN_eq, T2GN_eq, T2GN_eq, T2GN_eq, ng_sqP q k l hk]
      have c2 : (k * k + ngP (4 * q + 3) l * ngP (4 * q + 3) l) % (q + 1) = (k * k + l * l) % (q + 1) := by
        rw [Nat.add_comm (k * k), ng_sqP q l k hl, Nat.add_comm (l * l)]
      have c3 : (ngP (4 * q + 3) k * ngP (4 * q + 3) k + ngP (4 * q + 3) l * ngP (4 * q + 3) l) % (q + 1) =
          (k * k + l * l) % (q + 1) := by rw [ng_sqP q k _ hk]; exact c2
      rw [c2, c3, ng_mod4E q k hk, ng_mod4E q l hl]
      unfold Tq2GN
      have t := tab_dual2 (k % 4) (Nat.mod_lt _ (by decide)) (l % 4) (Nat.mod_lt _ (by decide))
      generalize χ ((k * k + l * l) % (q + 1)) = X
      generalize P2E (k % 4) (l % 4) = a1 at t
      generalize P2E ((3 * (k % 4)) % 4) (l % 4) = a2 at t
      generalize P2E (k % 4) ((3 * (l % 4)) % 4) = a3 at t
      generalize P2E ((3 * (k % 4)) % 4) ((3 * (l % 4)) % 4) = a4 at t
      generalize gq2E (k % 4) (l % 4) = g at t
      have e : ((2 * (a1 * X) + -(2 * (a2 * X))) + 2 * (a3 * X)) + -(2 * (a4 * X)) =
          (((2 * a1 + -(2 * a2)) + 2 * a3) + -(2 * a4)) * X := by ring
      rw [e, t]; ring
  refine eqv_trans (eqv_symm hS) ?_
  unfold SsumP
  refine eqv_trans (esum_respects' fun r _ => esum_respects' fun s _ =>
    eqv_trans (mul_respects (ofZ_mul _ _) (eqv_refl _)) (Cx.mul_assoc _ _ _)) ?_
  refine eqv_symm (eqv_trans (mul_esum' _ _ _) (esum_respects' fun r _ => mul_esum' _ _ _))

/-! ## The Mellin-side theta function is the lattice sum -/

/-- **`Phi c hc v = LatP M (T2GN M χ) (v − (3/2) log 2)`** for `c(m+1) = cUP (4M) (T2GN M χ) (m+1)`. -/
theorem Phi_lat2 {M : Nat} {χ : Nat → Int} (hp0 : 0 < M) (hχ : ∀ x, (χ x).natAbs ≤ 1) {c : Nat → Int}
    (hcc : ∀ m, c (m + 1) = cUP (4 * M) (T2GN M χ) (m + 1)) {B : Nat}
    (hc : CBd c B) (v : R) : Eqv (Phi c hc v) (LatP M (T2GN M χ) (tU41 v)) := by
  have hN : 0 < 4 * M := by omega
  have bT : ∀ r, r < 4 * M → ∀ s, s < 4 * M → (T2GN M χ r s).natAbs ≤ 1 := fun r _ s _ => T2GN_bd M χ hχ r s
  have hT := dUP hN (T2GN M χ) bT v
  have hT1 : DBound (fun m => g41 (cUP (4 * M) (T2GN M χ)) (lamU v) (m + 1)) _ 0 := dbound_succ hT
  rw [LatP_N]
  refine eqv_trans ?_ (eqv_symm (Lat_qP hN (T2GN M χ) bT v hT))
  refine eqv_trans (dLim_congr _ hT1 fun m => ?_) ?_
  · show Eqv (ofZ (c (m + 1)) * exp (-ofR (R.exp (Lb m) * R.exp v)))
      (ofZ (cUP (4 * M) (T2GN M χ) (m + 1)) * ofR (R.exp (-(R.ofQ (mq (m + 1)) * lamU v))))
    rw [hcc]
    refine mul_respects (eqv_refl _) (eqv_trans (exp_respects (neg_ofR_eqv _)) (eqv_trans (exp_ofR _)
      (ofR_respects' (R.exp_respects (R.neg_respects ?_)))))
    refine R.eqv_trans (R.mul_respects (expLb m) (R.eqv_refl _)) ?_
    exact RE.eqv [R.exp lB, R.exp v] (e1 := .mul (.mul (.var 0) (.const (mq (m + 1)))) (.var 1))
      (e2 := .mul (.const (mq (m + 1))) (.mul (.var 0) (.var 1))) fun v => by qring
  · refine eqv_symm (eqv_trans (dLim_succ hT hT1) (eqv_trans (add_respects ?_ (eqv_refl _)) (zero_add' _)))
    show Eqv (ofZ (cUP (4 * M) (T2GN M χ) 0) * _) _
    rw [cUP_zero]; exact CF.ofZ_zero_mul _

/-- **The lattice Poisson identity** for the table `T2GN M χ` (a hypothesis here), sign `s`. -/
abbrev LatPoisson2N (M : Nat) (χ : Nat → Int) (s : Int) : Prop :=
  ∀ u : R, Eqv (LatP M (T2GN M χ) (-u + -R.lnat (4 * M - 1)))
    ((ofR (R.exp (R.ofQ (mq 3 * invSucc 1) * (u + -R.lnat (4 * M - 1)))) *
      ofR (R.exp (R.ofQ (invSucc 1) * (u + -R.lnat (4 * M - 1))))) * ofZ (s * (8 * M * M)) *
      LatP M (Tq2GN M χ) (u + -R.lnat (4 * M - 1)))

/-! ## The scale `log M + (1/2) log 2` -/

theorem half_lnat1_nonneg : R.Le (R.ofQ 0) (R.ofQ (invSucc 1) * R.lnat 1) :=
  R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1)) (R.lnat_nonneg 1)

theorem le_add_nnE {x y : R} (h : R.Le (R.ofQ 0) y) : R.Le x (x + y) :=
  R.le_of_eqv_of_le (RE.eqv [x] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qrv)
    (R.add_le_add (R.le_refl x) h)

theorem half_leE {x : R} (hx : R.Le (R.ofQ 0) x) : R.Le (R.ofQ (invSucc 1) * x) x :=
  R.le_trans (le_add_nnE (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1)) hx))
    (R.le_of_eqv (RE.eqv [x] (e1 := .add (.mul (.const (invSucc 1)) (.var 0)) (.mul (.const (invSucc 1)) (.var 0)))
      (e2 := .var 0) fun v => by qrv))

/-- **The scale of `E_{2M}`**: `ℓ = log M + (1/2) log 2`, so that `β e^{−ℓ} = 2π/(8M)` (`β = 2π/√32`). -/
def sc2 (M : Nat) (h1 : 1 ≤ M) : ScaleE where
  ℓ := R.lnat (M - 1) + R.ofQ (invSucc 1) * R.lnat 1
  J := M + 1
  K := 2 * M
  h0 := R.le_trans (R.lnat_nonneg _) (le_add_nnE half_lnat1_nonneg)
  hJ := by
    refine R.le_trans (R.add_le_add (lnat_le_pow (M - 1)) (R.le_trans (half_leE (R.lnat_nonneg 1))
      (lnat_le_pow 1))) (R.le_trans (R.le_of_eqv (mq_add _ _)) (R.ofQ_le (ofInt_le (Int.ofNat_le.2 ?_))))
    have : 2 ^ (M + 1) = 2 * 2 ^ M := by rw [Nat.pow_succ, Nat.mul_comm]
    have h2 : 2 ^ (M - 1) ≤ 2 ^ M := Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : 2 ≤ 2 ^ M := by
      have := Nat.pow_le_pow_right (show 0 < 2 by decide) h1; simpa using this
    omega
  hK := by
    refine R.le_trans (R.le_of_eqv (R.exp_add _ _)) ?_
    refine R.le_trans (rmul_le2 (R.le_of_eqv (R.exp_lnat (M - 1)))
      (R.le_trans (R.exp_mono (half_leE (R.lnat_nonneg 1))) (R.le_of_eqv (R.exp_lnat 1)))
      (R.ofQ_le (ofInt_nonneg _)) (R.exp_nonneg _)) (R.le_of_eqv ?_)
    exact RE.eqv [] (e1 := .mul (.const (mq (M - 1 + 1))) (.const (mq (1 + 1)))) (e2 := .const (mq (2 * M)))
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast
        rw [show ((M - 1 : ℕ) : ℤ) + 1 = (M : ℤ) by omega]; ring

/-! ## The constant -/

theorem exp16E {M : Nat} (hM : 1 ≤ M) :
    R.Eqv (R.exp (R.lnat (4 * M - 1) + R.lnat (4 * M - 1))) (R.ofQ (mq (4 * M)) * R.ofQ (mq (4 * M))) := by
  have h4 := R.exp_lnat (4 * M - 1)
  rw [show 4 * M - 1 + 1 = 4 * M by omega] at h4
  exact R.eqv_trans (R.exp_add _ _) (R.mul_respects h4 h4)

/-- **The constant**: `e^{(3/2)t} e^{(1/2)t} · s8M² · 2 = s e^{2u}` at `t = u − log 4M`. -/
theorem feq_const2 {M : Nat} (hM : 1 ≤ M) (s : Int) (u : R) (X : Cx) :
    Eqv ((ofR (R.exp (R.ofQ (mq 3 * invSucc 1) * (u + -R.lnat (4 * M - 1)))) *
        ofR (R.exp (R.ofQ (invSucc 1) * (u + -R.lnat (4 * M - 1))))) *
        ofZ (s * (8 * M * M)) * (ofZ 2 * X))
      (ofZ s * (exp (ofR (R.ofQ (mq 2) * u)) * X)) := by
  have e1 : R.Eqv (R.exp (R.ofQ (mq 3 * invSucc 1) * (u + -R.lnat (4 * M - 1))) *
      R.exp (R.ofQ (invSucc 1) * (u + -R.lnat (4 * M - 1))))
      (R.exp (R.ofQ (mq 2) * u) * R.exp (-(R.lnat (4 * M - 1) + R.lnat (4 * M - 1)))) := by
    refine R.eqv_trans (R.eqv_symm (R.exp_add _ _)) (R.eqv_trans (R.exp_respects ?_) (R.exp_add _ _))
    exact RE.eqv [u, R.lnat (4 * M - 1)]
      (e1 := .add (.mul (.const (mq 3 * invSucc 1)) (.add (.var 0) (.neg (.var 1))))
        (.mul (.const (invSucc 1)) (.add (.var 0) (.neg (.var 1)))))
      (e2 := .add (.mul (.const (mq 2)) (.var 0)) (.neg (.add (.var 1) (.var 1)))) fun v => by qrc
  generalize hZ0 : R.lnat (4 * M - 1) + R.lnat (4 * M - 1) = Z0 at e1
  have eW := exp16E hM
  rw [hZ0] at eW
  have eZW : R.Eqv (R.exp (-Z0) * R.exp Z0) (R.ofQ 1) := R.eqv_trans (R.mul_comm _ _) (R.exp_mul_exp_neg _)
  have hK : Eqv (ofZ (s * (8 * M * M)) * ofZ 2) (ofZ s * ofR (R.exp Z0)) := by
    refine eqv_trans (eqv_symm (ofZ_mul _ _)) ?_
    rw [show s * (8 * (M : Int) * M) * 2 = s * (((4 * M : Nat) : Int) * ((4 * M : Nat) : Int)) by
      push_cast; ring]
    refine eqv_trans (ofZ_mul _ _) (mul_respects (eqv_refl _) ?_)
    refine eqv_trans (ofZ_mul _ _) ?_
    refine eqv_trans ?_ (ofR_respects' (R.eqv_symm eW))
    exact eqv_symm (ofR_mul' _ _)
  refine eqv_trans ?_ (mul_respects (eqv_refl _) (mul_respects (eqv_symm (exp_ofR _)) (eqv_refl _)))
  refine eqv_trans (mul_respects (mul_respects (eqv_trans (eqv_symm (ofR_mul' _ _)) (ofR_respects' e1))
    (eqv_refl _)) (eqv_refl _)) ?_
  refine eqv_trans (mul_respects (mul_respects (ofR_mul' _ _) (eqv_refl _)) (eqv_refl _)) ?_
  generalize R.exp (R.ofQ (mq 2) * u) = Y
  have e3 : Eqv ((ofR Y * ofR (R.exp (-Z0))) * ofZ (s * (8 * M * M)) * (ofZ 2 * X))
      ((ofR (R.exp (-Z0)) * (ofZ (s * (8 * M * M)) * ofZ 2)) * (ofR Y * X)) :=
    CE.eqv [ofR Y, ofR (R.exp (-Z0)), ofZ (s * (8 * M * M)), ofZ 2, X]
      (e1 := .mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.mul (.var 3) (.var 4)))
      (e2 := .mul (.mul (.var 1) (.mul (.var 2) (.var 3))) (.mul (.var 0) (.var 4)))
      (fun v => by cering) (fun v => by cering)
  refine eqv_trans e3 (eqv_trans (mul_respects (mul_respects (eqv_refl _) hK) (eqv_refl _)) ?_)
  have e4 : Eqv ((ofR (R.exp (-Z0)) * (ofZ s * ofR (R.exp Z0))) * (ofR Y * X))
      (ofZ s * (ofR Y * ((ofR (R.exp (-Z0)) * ofR (R.exp Z0)) * X))) :=
    CE.eqv [ofR (R.exp (-Z0)), ofZ s, ofR (R.exp Z0), ofR Y, X]
      (e1 := .mul (.mul (.var 0) (.mul (.var 1) (.var 2))) (.mul (.var 3) (.var 4)))
      (e2 := .mul (.var 1) (.mul (.var 3) (.mul (.mul (.var 0) (.var 2)) (.var 4))))
      (fun v => by cering) (fun v => by cering)
  refine eqv_trans e4 (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) ?_))
  refine eqv_trans (mul_respects (eqv_trans (eqv_symm (ofR_mul' _ _)) (ofR_respects' eZW)) (eqv_refl _)) ?_
  exact CE.eqv [X] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) (fun v => by cering) (fun v => by cering)

/-! ## The functional equation -/

/-- **The theta functional equation of `y² = x³ − (2M)²x`, root number `s`**, from the lattice Poisson
identity: `Φ(−u − ℓ) = s e^{2u} Φ(u − ℓ)`, `ℓ = log M + (1/2) log 2`, for every `c` with
`c(m+1) = cUP (4M) (T2GN M χ) (m+1)`. -/
theorem Phi2_feq {M : Nat} (h3 : 3 ≤ M) {χ : Nat → Int} (hχ : ∀ x, (χ x).natAbs ≤ 1)
    {s : Int} (hF : LatPoisson2N M χ s) {c : Nat → Int}
    (hcc : ∀ m, c (m + 1) = cUP (4 * M) (T2GN M χ) (m + 1)) {B : Nat} (hc : CBd c B) :
    ThetaFEPE (sc2 M (by omega)) s c hc := fun u => by
  have hp1 : 1 ≤ M := by omega
  have hp0 : 0 < M := by omega
  have L4 := l4pP hp1
  have a1 : R.Eqv (tU41 (-u + -(R.lnat (M - 1) + R.ofQ (invSucc 1) * R.lnat 1))) (-u + -R.lnat (4 * M - 1)) := by
    refine R.eqv_trans ?_ (R.add_respects (R.eqv_refl _) (R.neg_respects (R.eqv_symm L4)))
    exact RE.eqv [u, R.lnat 1, R.lnat (M - 1)]
      (e1 := .add (.add (.add (.neg (.var 0)) (.neg (.add (.var 2) (.mul (.const (invSucc 1)) (.var 1)))))
        (.neg (.mul (.const (mq 5 * invSucc 1)) (.var 1)))) (.var 1))
      (e2 := .add (.neg (.var 0)) (.neg (.add (.add (.var 1) (.var 1)) (.var 2))))
      fun v => by qrc
  have a2 : R.Eqv (u + -R.lnat (4 * M - 1)) (tU41 (u + -(R.lnat (M - 1) + R.ofQ (invSucc 1) * R.lnat 1))) := by
    refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects L4)) ?_
    exact RE.eqv [u, R.lnat 1, R.lnat (M - 1)]
      (e1 := .add (.var 0) (.neg (.add (.add (.var 1) (.var 1)) (.var 2))))
      (e2 := .add (.add (.add (.var 0) (.neg (.add (.var 2) (.mul (.const (invSucc 1)) (.var 1)))))
        (.neg (.mul (.const (mq 5 * invSucc 1)) (.var 1)))) (.var 1))
      fun v => by qrc
  refine eqv_trans (Phi_lat2 hp0 hχ hcc hc _) (eqv_trans (LatP_resp M (T2GN M χ) a1) ?_)
  refine eqv_trans (hF u) ?_
  refine eqv_trans (mul_respects (eqv_refl _) (LatDual2 M χ hp0 _)) ?_
  refine eqv_trans (feq_const2 hp1 s u _) (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) ?_))
  exact eqv_trans (LatP_resp M (T2GN M χ) a2) (eqv_symm (Phi_lat2 hp0 hχ hcc hc _))

end TDLean.Millennium.BSD.MCx

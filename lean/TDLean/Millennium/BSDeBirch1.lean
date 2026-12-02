import TDLean.Millennium.BSDnBirch2
import TDLean.Millennium.BSDeZeroCx2
import TDLean.Millennium.BSDeTheta2

/-!
# Birch's formula for the even family `E_{2m}`: the Gauss sum of `χ₈χ_m` mod `8m`, the shift of `P`, and
Birch's formula with a shifted fold, choice-free

`E_{2m}` is the twist of `32a2` by the primitive character `χ₈χ_m` of conductor `N = 8m`, but its conductor
is `64m²`, not `32N²`: the theta function `P` of `birchG` (at the scale `log N`) satisfies the fold about
`d = log N − ℓ` (`ℓ = log m + (1/2) log 2`, the self-dual scale, `sc2`), not about `0`.

* `fib8`, **`gauss8`**: `Σ_{u<8} χ₈(u) e(ku/8) = χ₈(k) τ₈` for every `k` (`gauss_table`, by `decide`);
* `perm8`, **`crt8`**: `Σ_{r<8m} F(r mod 8, r mod m) = Σ_{u<8} Σ_{v<m} F(u, v)` for odd `m`;
* `bez8`: `m·x + 8·y ≡ 1 (mod 8m)` with `x = 7(m² + 3m + 3)`, `y = ((m+1)/2)³`;
* **`gauss8m`**: for any table `χ_m` mod `m` with `G_m(j) = χ_m(j) τ_m` and `χ_m` multiplicative, the twist
  identity `Σ_{r<8m} χ₈(r) χ_m(r) e(kr/8m) = χ₈(k) χ_m(k) τ` for every `k`;
* **`PZ41_shift`**: `P_{L + D}(u) = e^D P_L(u − D)`, `PZ41_respL`;
* **`birchGs`**: `birchG` with the fold `P(−u) + P(u + D) = 2P(d)`, `D ≥ 0`.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false

/-! ## The Gauss sum of `χ₈` -/

theorem fib8 : ∀ m, m < 8 → ∀ t, t < 8 →
    fibZ CF.chi8 (fun r => (m * r) % (7 + 1)) (7 + 1) t = CF.chi8 m * CF.chi8 t := by decide

/-- **`Σ_{u<8} χ₈(u) e(ku/8) = χ₈(k) τ₈`.** -/
theorem gauss8 (k : Nat) : Eqv (gaussG 7 CF.chi8 k) (ofZ (CF.chi8 k) * tauGc 7 CF.chi8) := by
  have h := gauss_table 7 CF.chi8 fib8 k
  rw [show CF.chi8 (k % (7 + 1)) = CF.chi8 k by unfold CF.chi8; rw [Nat.mod_mod]] at h
  exact h

/-! ## CRT for `8m` -/

theorem mod8_red (m a b : Nat) : (m * a + b) % 8 = ((m % 8) * a + b % 8) % 8 := by
  conv_lhs => rw [← Nat.div_add_mod m 8, ← Nat.div_add_mod b 8]
  rw [show (8 * (m / 8) + m % 8) * a + (8 * (b / 8) + b % 8) = ((m % 8) * a + b % 8) + 8 * ((m / 8) * a + b / 8) by
    ring, Nat.add_mul_mod_self_left]

theorem fib8_tab : ∀ M, M < 8 → M % 2 = 1 → ∀ B, B < 8 → ∀ t, t < 8 →
    fibZ (fun _ => 1) (fun a => (M * a + B) % 8) 8 t = 1 := by decide

/-- `a ↦ ma + b mod 8` permutes `ℤ/8` for `m` odd. -/
theorem perm8 (H : Nat → Cx) (m b : Nat) (hm : m % 2 = 1) :
    Eqv (esum (fun a => H ((m * a + b) % 8)) 8) (esum H 8) := by
  have hf : ∀ t, t < 8 → fibZ (fun _ => 1) (fun a => (m * a + b) % 8) 8 t = 1 := by
    intro t ht
    have e : (fun a => (m * a + b) % 8) = (fun a => ((m % 8) * a + b % 8) % 8) := funext fun a => mod8_red m a b
    rw [e]
    exact fib8_tab (m % 8) (Nat.mod_lt _ (by decide)) (by omega) (b % 8) (Nat.mod_lt _ (by decide)) t ht
  have h1 := esum_fiber (fun _ => 1) (fun a => (m * a + b) % 8) H 8 8 (fun r _ => Nat.mod_lt _ (by decide))
  refine eqv_trans ?_ (eqv_trans h1 ?_)
  · exact esum_respects' fun a _ => eqv_symm (one_mul41 _)
  · refine esum_respects' fun t ht => ?_
    show Eqv (ofZ (fibZ _ _ 8 t) * H t) _
    rw [hf t ht]; exact one_mul41 _

/-- **CRT**: `Σ_{r<8m} F(r mod 8, r mod m) = Σ_{u<8} Σ_{v<m} F(u, v)` for odd `m`. -/
theorem crt8 {m : Nat} (hm : m % 2 = 1) (F : Nat → Nat → Cx) :
    Eqv (esum (fun r => F (r % 8) (r % m)) (8 * m)) (esum (fun u => esum (fun v => F u v) m) 8) := by
  have h2 := esum_blk41 (fun r => F (r % 8) (r % m)) m 8
  rw [Nat.mul_comm m 8] at h2
  refine eqv_trans (eqv_symm h2) ?_
  refine eqv_trans (esum_respects' (g := fun a => esum (fun b => F ((m * a + b) % 8) b) m)
    fun a _ => esum_respects' fun b hb => ?_) ?_
  · show Eqv (F ((m * a + b) % 8) ((m * a + b) % m)) _
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
    exact eqv_refl _
  · refine eqv_trans (esum_swap _ m 8) ?_
    refine eqv_trans (esum_respects' fun b _ => perm8 (fun u => F u b) m b hm) ?_
    exact esum_swap (fun b u => F u b) 8 m

/-! ## The twist identity mod `8m` -/

theorem bez8 {m : Nat} (hm : m % 2 = 1) :
    (((7 + 1) * (m - 1 + 1) : Nat) : Int) ∣
      (((m - 1 + 1) * (7 * (m * m + 3 * m + 3)) + (7 + 1) * (((m + 1) / 2) ^ 3) : Nat) : Int) - 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
  rw [show 2 * k + 1 - 1 + 1 = 2 * k + 1 by omega, show (2 * k + 1 + 1) / 2 = k + 1 by omega]
  refine ⟨(2 * (k : Int) + 1) ^ 2 + 3 * (2 * (k : Int) + 1) + 3, ?_⟩
  push_cast; ring

theorem x8_odd {m : Nat} (hm : m % 2 = 1) : (7 * (m * m + 3 * m + 3)) % 2 = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 2 * k + 1 := ⟨m / 2, by omega⟩
  rw [show 7 * ((2 * k + 1) * (2 * k + 1) + 3 * (2 * k + 1) + 3) = 2 * (14 * k * k + 35 * k + 24) + 1 by ring]
  omega

/-- The twist identity for `χ₈ χ_m` mod `8m`, given a CRT pair `m x + 8 y ≡ 1 (mod 8m)`. -/
theorem gauss8m_xy {M n x y : Nat} (hm : (M + 1) % 2 = 1) (h0 : n + 1 = (7 + 1) * (M + 1))
    (hb : (((7 + 1) * (M + 1) : Nat) : Int) ∣ (((M + 1) * x + (7 + 1) * y : Nat) : Int) - 1) (χ : Nat → Int)
    (hper : ∀ a, χ (a % (M + 1)) = χ a) (hmul : ∀ a b, χ (a * b) = χ a * χ b) (τm : Cx)
    (hg : ∀ j, Eqv (gaussG M χ j) (ofZ (χ j) * τm)) (k : Nat) :
    Eqv (gaussG n (fun a => CF.chi8 a * χ a) k)
      (ofZ (CF.chi8 k * χ k) * (ofZ (CF.chi8 x * χ y) * (tauGc 7 CF.chi8 * τm))) := by
  have hsp : ∀ r, Eqv (eQ n (k * r)) (eQ 7 ((x * (k * r)) % (7 + 1)) * eQ M ((y * (k * r)) % (M + 1))) :=
    fun r => Cx.eQ_splitN 7 M n x y h0 hb (k * r)
  have h8 : n + 1 = 8 * (M + 1) := h0
  unfold gaussG
  have e1 : Eqv (esum (fun r => ofZ (CF.chi8 r * χ r) * eQ n (k * r)) (n + 1))
      (esum (fun r => (fun u v => (ofZ (CF.chi8 u) * eQ 7 ((x * k) * u % 8)) *
        (ofZ (χ v) * eQ M ((y * k) * v % (M + 1)))) (r % 8) (r % (M + 1))) (8 * (M + 1))) := by
    rw [h8]
    refine esum_respects' fun r _ => ?_
    refine eqv_trans (mul_respects (eqv_refl _) (hsp r)) ?_
    have c8 : CF.chi8 r = CF.chi8 (r % 8) := by unfold CF.chi8; rw [Nat.mod_mod]
    have i1 : (x * (k * r)) % (7 + 1) = (x * k) * (r % 8) % 8 := by
      rw [show 7 + 1 = 8 from rfl, ← Nat.mul_assoc, Nat.mul_mod, Nat.mul_mod (x * k) (r % 8), Nat.mod_mod]
    have i2 : (y * (k * r)) % (M + 1) = (y * k) * (r % (M + 1)) % (M + 1) := by
      rw [← Nat.mul_assoc, Nat.mul_mod, Nat.mul_mod (y * k) (r % (M + 1)), Nat.mod_mod]
    show Eqv (ofZ (CF.chi8 r * χ r) * (eQ 7 ((x * (k * r)) % (7 + 1)) * eQ M ((y * (k * r)) % (M + 1))))
      ((ofZ (CF.chi8 (r % 8)) * eQ 7 ((x * k) * (r % 8) % 8)) *
        (ofZ (χ (r % (M + 1))) * eQ M ((y * k) * (r % (M + 1)) % (M + 1))))
    rw [c8, ← hper r, i1, i2]
    refine eqv_trans (mul_respects (ofZ_mul _ _) (eqv_refl _)) ?_
    exact CE.eqv [ofZ (CF.chi8 (r % 8)), ofZ (χ (r % (M + 1))), eQ 7 ((x * k) * (r % 8) % 8),
      eQ M ((y * k) * (r % (M + 1)) % (M + 1))]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
      (e2 := .mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3))) (fun v => by cering) (fun v => by cering)
  have hc := crt8 hm (fun u v => (ofZ (CF.chi8 u) * eQ 7 ((x * k) * u % 8)) *
    (ofZ (χ v) * eQ M ((y * k) * v % (M + 1))))
  have hm2 := esum_mul_esum (fun u => ofZ (CF.chi8 u) * eQ 7 ((x * k) * u % 8))
    (fun v => ofZ (χ v) * eQ M ((y * k) * v % (M + 1))) (M + 1) 8
  refine eqv_trans e1 (eqv_trans hc ?_)
  refine eqv_trans (eqv_symm hm2) ?_
  have g1 : Eqv (esum (fun u => ofZ (CF.chi8 u) * eQ 7 ((x * k) * u % 8)) 8)
      (ofZ (CF.chi8 (x * k)) * tauGc 7 CF.chi8) :=
    eqv_trans (esum_respects' fun u _ => mul_respects (eqv_refl _) (eqv_symm (eQ_mod 7 _))) (gauss8 (x * k))
  have g2 : Eqv (esum (fun v => ofZ (χ v) * eQ M ((y * k) * v % (M + 1))) (M + 1))
      (ofZ (χ (y * k)) * τm) :=
    eqv_trans (esum_respects' fun v _ => mul_respects (eqv_refl _) (eqv_symm (eQ_mod M _))) (hg (y * k))
  refine eqv_trans (mul_respects g1 g2) ?_
  rw [CF.chi8_mul, hmul]
  refine eqv_trans (mul_respects (mul_respects (ofZ_mul _ _) (eqv_refl _)) (mul_respects (ofZ_mul _ _) (eqv_refl _))) ?_
  refine eqv_trans ?_ (mul_respects (eqv_symm (ofZ_mul _ _)) (mul_respects (eqv_symm (ofZ_mul _ _)) (eqv_refl _)))
  exact CE.eqv [ofZ (CF.chi8 x), ofZ (CF.chi8 k), ofZ (χ y), ofZ (χ k), tauGc 7 CF.chi8, τm]
    (e1 := .mul (.mul (.mul (.var 0) (.var 1)) (.var 4)) (.mul (.mul (.var 2) (.var 3)) (.var 5)))
    (e2 := .mul (.mul (.var 1) (.var 3)) (.mul (.mul (.var 0) (.var 2)) (.mul (.var 4) (.var 5))))
    (fun v => by cering) (fun v => by cering)

/-! ## The shift of `P` -/

theorem qB_resp (c : Nat → Int) {u u' : R} (h : R.Eqv u u') (m : Nat) : Eqv (qB c u m) (qB c u' m) :=
  mul_respects (eqv_refl _) (exp_respects (neg_respects (ofR_respects' (R.mul_respects (R.eqv_refl _)
    (R.exp_respects h)))))

/-- `P_L(u)` depends on `L` only up to `≈`. -/
theorem PZ41_respL (c : Nat → Int) {B : Nat} (hc : CBd c B) {L L' : R} (hL : R.Eqv L L') (u : R) :
    Eqv (PZ41 c hc L u) (PZ41 c hc L' u) :=
  dLim_congr _ _ fun m => mul_respects (ofR_respects' (R.exp_respects (R.add_respects hL (R.eqv_refl _))))
    (qB_resp c (R.add_respects (R.eqv_refl _) (R.neg_respects hL)) m)

/-- **`P_{L + D}(u) = e^D P_L(u − D)`.** -/
theorem PZ41_shift (c : Nat → Int) {B : Nat} (hc : CBd c B) (L D u : R) :
    Eqv (PZ41 c hc (L + D) u) (ofR (R.exp D) * PZ41 c hc L (u + -D)) := by
  have h1 := PZ41_dbound hc L (u + -D)
  have h2 := DBound_cmul (ofR (R.exp D)) h1
  refine eqv_trans ?_ (dLim_cmul _ h1 h2)
  refine dLim_congr _ _ fun m => ?_
  show Eqv (wPZ41 (L + D) m * qB c (u + -(L + D)) m) (ofR (R.exp D) * (wPZ41 L m * qB c (u + -D + -L) m))
  have ew : Eqv (wPZ41 (L + D) m) (ofR (R.exp D) * wPZ41 L m) := by
    refine eqv_trans (ofR_respects' (R.eqv_trans (R.exp_respects (RE.eqv [L, D, Lb m]
      (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 2))) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 2))))
      fun v => by qrc)) (R.exp_add _ _))) (ofR_mul' _ _)
  refine eqv_trans (mul_respects ew (qB_resp c (RE.eqv [u, L, D]
    (e1 := .add (.var 0) (.neg (.add (.var 1) (.var 2)))) (e2 := .add (.add (.var 0) (.neg (.var 2))) (.neg (.var 1)))
    fun v => by qrc) m)) (mul_assoc _ _ _)

/-! ## Birch's formula with a shifted fold -/

/-- **Birch's formula** (general character mod `N = n + 1`) **with the fold about `d`**:
  given `P(−u) + P(u + D) = 2P(d)` with `D ≥ 0`, `τ · e^{lB − log N} · 2P(d) = S Φ̂` for
  `S = Σ_{a<N} χ(a) κ(4a/N)`. -/
theorem birchGs {n : Nat} (χ : Nat → Int) (hχ : ∀ a, -1 ≤ χ a ∧ χ a ≤ 1) (hχ0 : χ 0 = 0) (τ : Cx)
    (hg : ∀ m, Eqv (gaussG n χ m) (ofZ (χ m) * τ)) (c : Nat → Int) {B : Nat} (hcb : CBd c B)
    (hca : ∀ m, c (m + 1) = χ (m + 1) * CF.aN CF.W32 (m + 1)) (S : K41.GI)
    (hS : Eqv (gZ41 S) (esum (fun a => ofZ (χ a) * gZ41 (K41.kappa a (n + 1))) (n + 1)))
    (D d : R) (hD : R.Le (R.ofQ 0) D)
    (hfold : ∀ u, Eqv (PZ41 c hcb (R.lnat n) (-u) + PZ41 c hcb (R.lnat n) (u + D))
      (PZ41 c hcb (R.lnat n) d + PZ41 c hcb (R.lnat n) d)) :
    Eqv (τ * (ofR (R.exp (lB + -R.lnat n)) * (PZ41 c hcb (R.lnat n) d + PZ41 c hcb (R.lnat n) d)))
      (gZ41 S * PhZ41) := by
  have hsmall := PZ_smallP (n + 1) c hcb
  rw [Nat.add_sub_cancel] at hsmall
  generalize hc : ofR (R.exp (lB + -R.lnat n)) = cc
  suffices h : Eqv (τ * (cc * (PZ41 c hcb (R.lnat n) d + PZ41 c hcb (R.lnat n) d)) +
      -(gZ41 S * PhZ41)) (ofR (R.ofQ 0)) by
    generalize τ * (cc * (PZ41 c hcb (R.lnat n) d + PZ41 c hcb (R.lnat n) d)) = X at h
    generalize gZ41 S * PhZ41 = Y at h
    refine eqv_trans (CE.eqv [X, Y] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1))
      (fun v => by cering) (fun v => by cering)) ?_
    exact eqv_trans (add_respects h (eqv_refl _)) (zero_add' _)
  refine eqv_zero_of_smallZ41 fun e => ?_
  obtain ⟨T, hT⟩ := cusp_unifP n ((n + 1) * (2 * e + 2)) (n + 1)
  obtain ⟨N, hN⟩ := hsmall (cxM (τ * cc) * (2 * e + 2))
  have hPu := hN (R.ofQ (mq (T + N)) + D) (R.le_trans (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (Nat.le_add_left N T))))
    (le_add_nnE hD))
  obtain ⟨hup, hlo⟩ := heightsP n T N
  have tw := twistG χ hχ τ hg c hcb hca (-R.ofQ (mq (T + N))) (eB (T + N + n + 2)) hlo
  rw [hc] at tw
  have hS' := es_smallG χ hχ hχ0 hT hlo hup
  have hsp := esum_splitZ41 (fun a => ofZ (χ a))
    (fun a => RZ41 (CF.aN CF.W32) aN_W32_bd (eB (T + N + n + 2))
      ⟨tZp n (-R.ofQ (mq (T + N))), R.ofQ (-(mq (4 * a) * invSucc n))⟩)
    (fun a => gZ41 (K41.kappa a (n + 1))) PhZ41 (n + 1)
  have hY : Eqv (gZ41 S * PhZ41) (esum (fun a => ofZ (χ a) * gZ41 (K41.kappa a (n + 1))) (n + 1) * PhZ41) :=
    mul_respects hS (eqv_refl _)
  have hal := lim_algP (hfold (R.ofQ (mq (T + N)))) tw hsp hY
  refine R.le_trans (R.le_of_eqv (norm_respects hal)) (R.le_trans (norm_add_le _ _) ?_)
  refine R.le_trans (R.add_le_add hS' (R.le_trans (norm_mul_le _ _) (rmul_le2 (norm_le_cxM _) hPu
    (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)))) (R.le_trans (R.le_of_eqv ?_) (R.le_trans (R.add_le_add
      (R.ofQ_le (qfinP (n + 1) e)) (R.ofQ_le (qfinP (cxM (τ * cc)) e))) (R.le_of_eqv ?_)))
  · exact RE.eqv [] (e1 := .add (.mul (.const (mq (n + 1))) (.const (invSucc ((n + 1) * (2 * e + 2)))))
        (.mul (.const (mq (cxM (τ * cc)))) (.const (invSucc (cxM (τ * cc) * (2 * e + 2))))))
      (e2 := .add (.const (mq (n + 1) * invSucc ((n + 1) * (2 * e + 2))))
        (.const (mq (cxM (τ * cc)) * invSucc (cxM (τ * cc) * (2 * e + 2))))) fun _ => Q.eqv_refl _
  · exact RE.eqv [] (e1 := .add (.const (invSucc (2 * e + 1))) (.const (invSucc (2 * e + 1))))
      (e2 := .const (invSucc e)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [add_num, add_den]; push_cast; ring

end TDLean.Millennium.BSD.MCx

import TDLean.Millennium.BSDRVZA4
import TDLean.Millennium.BSDRVZP4
import TDLean.Millennium.BSDRVZC2

/-!
# Route T, M1 (non-real classes), part 1: the class Mellin integrand as a sum of rows, choice-free

For a class `g = a + bω mod Q` (`a, b < Q`) the trace-weighted class theta, at modulus `N = 2Q`, is the lattice
sum `Σ_{(u,v) ∈ ℤ²} T(u, v) u e^{−π(u² + 3v²)eᵗ}` (`SXT.LatS (2Q) 0 2 T`, `T = AD.TL (lamI Q a b)`), the row
`v` (`v ≡ b mod Q`) carrying the `u`-class `u ≡ 2a − v (mod 2Q)` only (**`jTL`**):

* **`jPhi_lat`**: `Φ_{c_g}(w + log 4) = LatS (2Q) 0 2 T (tU41 w)` (the class table vanishes off `4ℕ` at
  modulus `2Q`, `jcUK_off`);
* **`jrow_split`**: for `b ≠ 0`, `eᵗ LatS(t) = Σ_{v ≥ 1} ρ⁺_v rpE(√3 v, t) Ocl(r⁺_v, t)
  + Σ_{v ≥ 1} ρ⁻_v rpE(√3 v, t) Ocl(r⁻_v, t)`, the rows `y = +v` (`v ≡ b`) and `y = −v` (`−v ≡ b`), with
  `ρ^±_v = [±v ≡ b (Q)]` (`jInd`), `r^±_v ≡ 2a ∓ v (2Q)` (`jR0`) and `rpE(α, t) = eᵗ e^{−πα²eᵗ}`.

The row heights are `α_j = √3 (j + 1)` (`jα`, with `√3 = s3 = 2 Im ω`, `s3_sq`).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.RVZ

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Millennium.BSD.SX TDLean.Millennium.BSD.SX.CS

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false

/-! ## 1. The rows of a class at modulus `2Q` -/

/-- The `u`-class `r₀ ≡ 2a − s (mod 2Q)` of the row `v ≡ s (mod 2Q)`. -/
def jR0 (Q a s : ℕ) : ℕ := if s ≤ 2 * a then 2 * a - s else 2 * a + Q * 2 * 1 - s

/-- The row indicator `[s ≡ b (mod Q)]`. -/
def jInd (Q b s : ℕ) : ℤ := if ((s : ℤ) - b) % (Q : ℤ) = 0 then 1 else 0

theorem jR0_lt {Q a s : ℕ} (ha : a < Q) (hs : s < Q * 2 * 1) : jR0 Q a s < Q * 2 * 1 := by
  unfold jR0
  by_cases h : s ≤ 2 * a
  · rw [if_pos h]; omega
  · rw [if_neg h]; omega

theorem jInd_bd (Q b s : ℕ) : -1 ≤ jInd Q b s ∧ jInd Q b s ≤ 1 := by
  unfold jInd
  by_cases h : ((s : ℤ) - b) % (Q : ℤ) = 0
  · rw [if_pos h]; exact ⟨by decide, by decide⟩
  · rw [if_neg h]; exact ⟨by decide, by decide⟩

theorem jwin_lo {Q q : ℤ} (hQ : 0 < Q) (h1 : -Q < Q * q) : 0 ≤ q := by
  by_cases h : 0 ≤ q
  · exact h
  · exfalso
    have := Int.mul_le_mul_of_nonneg_left (show q ≤ -1 by omega) (show 0 ≤ Q by omega)
    omega

theorem jwin_hi {Q q : ℤ} (hQ : 0 < Q) (h2 : Q * q < 2 * Q) : q ≤ 1 := by
  by_cases h : q ≤ 1
  · exact h
  · exfalso
    have := Int.mul_le_mul_of_nonneg_left (show 2 ≤ q by omega) (show 0 ≤ Q by omega)
    omega

theorem jR0_par {Q a r s : ℕ} (hs' : s < Q * 2 * 1) (h : r = jR0 Q a s) : (r + s) % 2 = 0 := by
  unfold jR0 at h
  by_cases hs : s ≤ 2 * a
  · rw [if_pos hs] at h; omega
  · rw [if_neg hs] at h; omega

theorem jR0_half {Q a r s : ℕ} (hs' : s < Q * 2 * 1) (h : r = jR0 Q a s) :
    ((r : ℤ) + s) / 2 - a = 0 ∨ ((r : ℤ) + s) / 2 - a = Q := by
  unfold jR0 at h
  by_cases hs : s ≤ 2 * a
  · rw [if_pos hs] at h; exact Or.inl (by omega)
  · rw [if_neg hs] at h; exact Or.inr (by omega)

theorem jR0_of {Q a r s : ℕ} (hr : r < Q * 2 * 1) (h : (r : ℤ) + s = 2 * a ∨ (r : ℤ) + s = 2 * a + 2 * Q) :
    r = jR0 Q a s := by
  unfold jR0
  rcases h with h | h
  · rw [if_pos (by omega)]; omega
  · rw [if_neg (by omega)]; omega

/-- **The class table at modulus `2Q`, row by row**: `T(r, s) = [r = r₀(s)] [s ≡ b (Q)]` for `r, s < 2Q`. -/
theorem jTL {Q a b r s : ℕ} (hQ : 0 < Q) (ha : a < Q) (hr : r < Q * 2 * 1) (hs : s < Q * 2 * 1) :
    AD.TL (lamI Q a b) r s = if r = jR0 Q a s then jInd Q b s else 0 := by
  unfold AD.TL lamI jInd
  by_cases hr0 : r = jR0 Q a s
  · rw [if_pos hr0, if_pos (jR0_par hs hr0)]
    have hx : ((((r : ℤ) + s) / 2) - a) % (Q : ℤ) = 0 := by
      rcases jR0_half hs hr0 with h | h
      · rw [h]; exact Int.zero_emod _
      · rw [h]; exact Int.emod_self
    by_cases hb : ((s : ℤ) - b) % (Q : ℤ) = 0
    · rw [if_pos (show _ ∧ _ from ⟨hx, hb⟩), if_pos hb]; rfl
    · rw [if_neg (fun h : _ ∧ _ => hb h.2), if_neg hb]; rfl
  · rw [if_neg hr0]
    by_cases hpar : (r + s) % 2 = 0
    · rw [if_pos hpar]
      by_cases hx : ((((r : ℤ) + s) / 2) - a) % (Q : ℤ) = 0
      · exfalso
        have e := Int.ediv_add_emod ((((r : ℤ) + s) / 2) - a) (Q : ℤ)
        rw [hx] at e
        generalize ((((r : ℤ) + s) / 2) - a) / (Q : ℤ) = q at e
        have h0 := jwin_lo (Q := (Q : ℤ)) (q := q) (by omega) (by omega)
        have h1 := jwin_hi (Q := (Q : ℤ)) (q := q) (by omega) (by omega)
        by_cases hq : q = 0
        · subst hq
          exact hr0 (jR0_of hr (Or.inl (by omega)))
        · have hq1 : q = 1 := by omega
          subst hq1
          exact hr0 (jR0_of hr (Or.inr (by omega)))
      · rw [if_neg (fun h : _ ∧ _ => hx h.1)]; rfl
    · rw [if_neg hpar]

/-! ## 2. The class theta function at modulus `2Q` -/

/-- The class table vanishes off `4ℕ` (modulus `2Q`). -/
theorem jcUK_off {Q a b : ℕ} (hQ : 0 < Q) (n : ℕ) (hn : n % 4 ≠ 0) :
    SXT.cUK 0 2 (Q * 2 * 1) (AD.TL (lamI Q a b)) n = 0 := by
  rw [cUK_box]
  refine CF.tcBox_zero fun x y _ _ => ?_
  by_cases hG : (if ((0 + 1 : ℕ) : ℤ) * (x * x) + ((2 + 1 : ℕ) : ℤ) * (y * y) = (n : ℤ) then
      AD.TL (lamI Q a b) (mdP (Q * 2 * 1) x) (mdP (Q * 2 * 1) y) * x else 0) = 0
  · exact hG
  · exfalso
    obtain ⟨hcond, hX⟩ := AD.cond_abL hG
    rw [AD.TL_md (Q := Q) (lam := lamI Q a b) hQ (fun hz => lamI_per Q a b hz) (by decide)] at hX
    have hpar : (x + y) % 2 = 0 := by
      by_cases h : (x + y) % 2 = 0
      · exact h
      · rw [if_neg h, Int.zero_mul] at hX; exact absurd rfl hX
    have hx : x = 2 * ((x + y) / 2) - y := by omega
    generalize (x + y) / 2 = w at hx
    have h4 : (n : ℤ) = 4 * (w ^ 2 - w * y + y ^ 2) := by rw [← hcond, hx]; ring
    generalize w ^ 2 - w * y + y ^ 2 = K at h4
    omega

/-- **The class theta function as a lattice sum at modulus `2Q`**: `Φ_{c_g}(w + log 4) = LatS (2Q) 0 2 T (tU41 w)`. -/
theorem jPhi_lat {Q : ℕ} (hQ : 0 < Q) (a b : ℕ) (w : R) :
    Eqv (MCx.Phi (clsT Q a b) (clsT_bd hQ a b) (w + R.lnat 3))
      (SXT.LatS (Q * 2 * 1) 0 2 (AD.TL (lamI Q a b)) (tU41 w)) :=
  SXT.Phi_latS (N := Q * 2 * 1) (by omega) 0 2 (fun r _ s _ => TLI_bd Q a b r s)
    (fun m => by
      rw [AD.cUK_TL_circ (Q := Q) (lam := lamI Q a b) hQ (fun hz => lamI_per Q a b hz) (by decide) (m + 1),
        clsT_circ])
    (fun n hn => jcUK_off hQ n hn) (clsT_bd hQ a b) w

/-! ## 3. `√3` and the row heights -/

theorem s3_sq3 : R.Eqv s3 sq3 := by
  have h := Zc.1
  have e : R.Eqv (I * (ofR (R.ofQ 1) + ofZ 2 * Wc)).re (-s3) :=
    RE.eqv [Wc.re, Wc.im] (e1 := .add (.mul (.const 0) (.add (.const 1) (.add (.mul (.const (ofInt 2)) (.var 0))
      (.neg (.mul (.const 0) (.var 1)))))) (.neg (.mul (.const 1) (.add (.const 0) (.add (.mul (.const (ofInt 2)) (.var 1))
        (.mul (.const 0) (.var 0)))))))
      (e2 := .neg (.mul (.const (mq 2)) (.var 1))) fun _ => by hkq
  exact R.eqv_trans (RE.eqv [s3] (e1 := .var 0) (e2 := .neg (.neg (.var 0))) fun _ => by hkq)
    (R.eqv_trans (R.neg_respects (R.eqv_trans (R.eqv_symm e) h))
      (RE.eqv [sq3] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun _ => by hkq))

/-- `(√3)² = 3`. -/
theorem s3_sq : R.Eqv (s3 * s3) (R.ofQ (mq 3)) := R.eqv_trans (R.mul_respects s3_sq3 s3_sq3) sq3_sq

theorem s3_nn : R.Le (R.ofQ 0) s3 := R.le_of_le_of_eqv (R.exp_nonneg _) (R.eqv_symm s3_sq3)

theorem s3_ge : R.Le (R.ofQ (mq 2 * qthird)) s3 :=
  R.le_trans (R.le_of_eqv (rk_ofQ_mul _ _)) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) hk_Wc_im)

theorem s3_le : R.Le s3 (R.ofQ (mq 3)) := by
  refine R.le_of_eqv_of_le s3_sq3 (R.le_trans (R.exp_mono ?_) (R.le_of_eqv (R.exp_lnat 2)))
  have h := R.lnat_nonneg 2
  refine R.le_of_sub_nonneg (R.le_of_le_of_eqv (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1)) h) ?_)
  exact RE.eqv [R.lnat 2] (e1 := .mul (.const (invSucc 1)) (.var 0))
    (e2 := .add (.var 0) (.neg (.mul (.const (invSucc 1)) (.var 0)))) fun _ => by hkq

/-- **The row heights** `α_j = √3 (j + 1)`. -/
abbrev jα (j : ℕ) : R := s3 * R.ofQ (mq (j + 1))

theorem jα_nn (j : ℕ) : R.Le (R.ofQ 0) (jα j) := R.mul_nonneg s3_nn (R.ofQ_le (ofInt_nonneg _))

theorem jα0 (j : ℕ) : R.Le (R.ofQ (mq (j + 1) * invSucc 1)) (jα j) := by
  refine R.le_trans ?_ (R.mul_le_mul_nonneg s3_ge (R.ofQ_le (ofInt_nonneg _)))
  exact R.le_trans (R.ofQ_le (show Q.Le (mq (j + 1) * invSucc 1) (mq 2 * qthird * mq (j + 1)) by
    unfold Q.Le mq ofInt invSucc qthird; simp only [mul_num, mul_den]; push_cast; omega))
    (R.le_of_eqv (rk_ofQ_mul _ _))

theorem jα1 (j : ℕ) : R.Le (R.abs (jα j)) (R.ofQ (mq (3 * (j + 1)))) := by
  refine R.le_of_eqv_of_le (R.abs_of_nonneg (jα_nn j)) ?_
  refine R.le_trans (R.mul_le_mul_nonneg s3_le (R.ofQ_le (ofInt_nonneg _))) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .mul (.const (mq 3)) (.const (mq (j + 1)))) (e2 := .const (mq (3 * (j + 1)))) fun _ => by hkq

/-- `eᵗ e^{−π(j+1)² e^{t + log 3}} = rpE(α_j, t)`. -/
theorem jqt_rpE (t : R) (j : ℕ) : Eqv (ofR (R.exp t) * qt (t + R.lnat 2) j) (ofR (rpE (jα j) t)) := by
  refine eqv_trans (eqv_symm (ofR_mul' _ _)) (ofR_respects' ?_)
  unfold rpE
  refine R.mul_respects (R.eqv_refl _) (R.exp_respects (R.neg_respects ?_))
  refine R.eqv_trans (R.mul_respects (R.exp_Lm j) (R.eqv_trans (R.exp_add _ _) (R.mul_respects (R.eqv_refl _)
    (R.exp_lnat 2)))) ?_
  refine R.eqv_trans ?_ (R.eqv_symm (R.eqv_trans (RE.eqv [R.pi, R.exp t, s3]
    (e1 := .mul (.mul (.var 0) (.mul (.mul (.var 2) (.const (mq (j + 1)))) (.mul (.var 2) (.const (mq (j + 1)))))) (.var 1))
    (e2 := .mul (.mul (.mul (.var 0) (.mul (.var 2) (.var 2))) (.mul (.const (mq (j + 1))) (.const (mq (j + 1))))) (.var 1))
    fun _ => by hkq) (R.mul_respects (R.mul_respects (R.mul_respects (R.eqv_refl _) s3_sq) (R.eqv_refl _)) (R.eqv_refl _))))
  exact RE.eqv [R.pi, R.exp t] (e1 := .mul (.mul (.var 0) (.mul (.const (mq (j + 1))) (.const (mq (j + 1)))))
      (.mul (.var 1) (.const (mq (2 + 1)))))
    (e2 := .mul (.mul (.mul (.var 0) (.const (mq 3))) (.mul (.const (mq (j + 1))) (.const (mq (j + 1))))) (.var 1))
    fun _ => by hkq

/-! ## 4. Summing the class table row by row -/

/-- A finite sum of dominated series is summed termwise (unit weights). -/
theorem jesum_dLim {f : ℕ → ℕ → Cx} {Kf : ℕ → ℕ} {j : ℕ} (hf : ∀ r, DBound (f r) (Kf r) j) (N : ℕ)
    {K' j' : ℕ} (h : DBound (fun m => esum (fun r => f r m) N) K' j') :
    Eqv (dLim _ h) (esum (fun r => dLim (f r) (hf r)) N) := by
  have h1 := lw_dbound hf (fun _ => ofR (R.ofQ 1)) N
  refine eqv_trans (dLim_congr h h1 fun m => esum_respects' fun r _ => eqv_symm (one_mul_eqv _)) ?_
  exact eqv_trans (dLim_wesum hf _ N h1) (esum_respects' fun r _ => one_mul_eqv _)

/-- The two row weights: `[v ≡ s (2Q)]` (sign `+`) and `[v ≡ −s (2Q)]` (sign `−`). -/
def jW (Q : ℕ) (sg : Bool) (s : ℕ) : ℕ → ℤ :=
  if sg then wcl41 (Q * 2 * 1 - 1) s else wcl41 (Q * 2 * 1 - 1) (cng41 (Q * 2 * 1 - 1) s)

theorem jW_bd (Q : ℕ) (sg : Bool) (s i : ℕ) : -1 ≤ jW Q sg s i ∧ jW Q sg s i ≤ 1 := by
  unfold jW; cases sg
  · exact wcl41_bd _ _ i
  · exact wcl41_bd _ _ i

/-- The row class of `v`: `σ⁺(v) = v mod 2Q`, `σ⁻(v) = −v mod 2Q`. -/
def jS (Q : ℕ) (sg : Bool) (v : ℕ) : ℕ :=
  if sg then v % (Q * 2 * 1) else (Q * 2 * 1 - v % (Q * 2 * 1)) % (Q * 2 * 1)

theorem jmod_sub {M x : ℕ} (hx : x < M) : (M - x) % M = if x = 0 then 0 else M - x := by
  by_cases h : x = 0
  · rw [if_pos h, h, Nat.sub_zero, Nat.mod_self]
  · rw [if_neg h]; exact Nat.mod_eq_of_lt (by omega)

theorem jS_lt {Q : ℕ} (hQ : 0 < Q) (sg : Bool) (v : ℕ) : jS Q sg v < Q * 2 * 1 := by
  unfold jS; cases sg
  · exact Nat.mod_lt _ (by omega)
  · exact Nat.mod_lt _ (by omega)

theorem jcng {M s w : ℕ} (hs : s < M) (hw : w < M) (h : w = (if s = 0 then 0 else M - s)) :
    s = (if w = 0 then 0 else M - w) := by
  by_cases h1 : s = 0
  · rw [if_pos h1] at h; rw [if_pos h]; exact h1
  · rw [if_neg h1] at h; rw [if_neg (by omega)]; omega

theorem jW_eq {Q : ℕ} (hQ : 0 < Q) (sg : Bool) {s : ℕ} (hs : s < Q * 2 * 1) (v : ℕ) :
    jW Q sg s v = if s = jS Q sg v then 1 else 0 := by
  have hN : Q * 2 * 1 - 1 + 1 = Q * 2 * 1 := by omega
  have hv := Nat.mod_lt v (show 0 < Q * 2 * 1 by omega)
  unfold jW jS wcl41 cng41
  rw [hN]
  cases sg
  · simp only [Bool.false_eq_true, ↓reduceIte]
    rw [jmod_sub hs, jmod_sub hv]
    generalize v % (Q * 2 * 1) = w at hv ⊢
    by_cases hc : w = (if s = 0 then 0 else Q * 2 * 1 - s)
    · rw [if_pos hc, if_pos (jcng hs hv hc)]
    · rw [if_neg hc, if_neg (fun h => hc (jcng hv hs h))]
  · simp only [↓reduceIte]
    by_cases h : v % (Q * 2 * 1) = s
    · rw [if_pos h, if_pos h.symm]
    · rw [if_neg h, if_neg (fun e => h e.symm)]

/-- **The combinatorial core**: in `Σ_{r,s<2Q} T(r,s) O_r W_s(v) X` only `s = σ(v)`, `r = r₀(σ(v))` survive. -/
theorem jcomb {Q a b : ℕ} (hQ : 0 < Q) (ha : a < Q) (sg : Bool) (v : ℕ) (O : ℕ → Cx) (X : Cx) :
    Eqv (esum (fun r => esum (fun s => ofZ (AD.TL (lamI Q a b) r s) * (O r * (ofZ (jW Q sg s v) * X)))
        (Q * 2 * 1)) (Q * 2 * 1))
      (ofZ (jInd Q b (jS Q sg v)) * (O (jR0 Q a (jS Q sg v)) * X)) := by
  have hσ := jS_lt hQ sg v
  have hW : ∀ s, s < Q * 2 * 1 → jW Q sg s v = if s = jS Q sg v then 1 else 0 := fun s hs => jW_eq hQ sg hs v
  generalize jS Q sg v = σ at hσ hW ⊢
  have hin : ∀ r, r < Q * 2 * 1 → Eqv (esum (fun s => ofZ (AD.TL (lamI Q a b) r s) * (O r * (ofZ (jW Q sg s v) * X)))
      (Q * 2 * 1)) (ofZ (AD.TL (lamI Q a b) r σ) * (O r * X)) := fun r _ => by
    refine eqv_trans (QTh.esum_one_at hσ fun s hs hne => ?_) ?_
    · rw [hW s hs, if_neg hne]
      exact eqv_trans (mul_respects (eqv_refl _) (eqv_trans (mul_respects (eqv_refl _) (CF.ofZ_zero_mul _))
        (mul_zero_eqv _))) (mul_zero_eqv _)
    · rw [hW σ hσ, if_pos rfl]
      exact mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (ofZ_one_mul41 _))
  refine eqv_trans (esum_respects' hin) ?_
  refine eqv_trans (QTh.esum_one_at (jR0_lt ha hσ) fun r hr hne => ?_) ?_
  · rw [jTL hQ ha hr hσ, if_neg hne]; exact CF.ofZ_zero_mul _
  · rw [jTL hQ ha (jR0_lt ha hσ) hσ, if_pos rfl]; exact eqv_refl _

end TDLean.Millennium.BSD.RVZ

-- guards --

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jR0_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jR0_lt

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jInd_bd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms jInd_bd

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jwin_lo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jwin_lo

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jwin_hi' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jwin_hi

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jR0_par' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jR0_par

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jR0_half' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jR0_half

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jR0_of' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jR0_of

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jTL' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jTL

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jcUK_off' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jcUK_off

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jPhi_lat' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jPhi_lat

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.s3_sq3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms s3_sq3

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.s3_sq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms s3_sq

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.s3_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms s3_nn

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.s3_ge' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms s3_ge

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.s3_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms s3_le

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jα_nn' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jα_nn

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jα0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jα0

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jα1' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jα1

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jqt_rpE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jqt_rpE

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jesum_dLim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jesum_dLim

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jW_bd' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms jW_bd

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jmod_sub' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jmod_sub

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jS_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jS_lt

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jcng' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jcng

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jW_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jW_eq

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jcomb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jcomb

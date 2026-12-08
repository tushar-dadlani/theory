import TDLean.Millennium.BSDQFE1

/-!
# Quartic twists, functional equation II: the dual coefficients as Gaussian circle sums, choice-free

For `D ≠ 0` fourth-power-free let `N = NQ D = M₀ r` (`BSDQGauss4`), `e = v₂(D)`, `a = aD D`,
`Λ = LD D`, `ω = Λ(i)`, and `c` with `c r ≡ 1 (mod M₀)` (from `gaussD`). The Gauss-sum identity gives
the transform of `P_D` as the Gaussian integer

    gN(k, l) = Q_{e,a}(ck, cl) · r · ω · Λ(k, l)          (`gN`, used in `BSDQFE3`),

and the finite Fourier transform `Û` of the theta table `TQ D` (taken mod `N`) satisfies
`2 Û(k, l) = u2N(k, l) = gN(k, l) + gN(k, −l) + i(gN(l, k) − gN(l, −k))` (`BSDQFE3`). Here, purely in
`ℤ[i]`:

* `TQ_PD`: `TQ D r s = Re P_D(r, s) − Im P_D(s, r)`; `PD_per`: `P_D` is periodic mod `N`;
  **`tc_NQ`**: `thetaCoeffQ D n = cUP N (TQ D) n` (the theta series can be read at the modulus `N`);
* `cUP_ind_lin`: `Σ_{k,l<N} w(k, l) · cUP N 1_{(k,l)} n = cUP N w n` (linearity of the lattice
  coefficient in the table);
* **`dual_main`**: `(cUP N (Re u2N) n, cUP N (Im u2N) n) = 2 r i ε_D K M₀ c_K(n)` with `K = 2`,
  `c_K(n) = [2 ∣ n] a_{n/2}` when `K2 D`, and `K = 1`, `c_K = a_n` otherwise, from the shell
  symmetries and the orbit identities `orb_main1`, `orb_main2` (`BSDQFE1`).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.QG

open TDLean.Constructive TDLean.Constructive.Cx
open TDLean.Millennium.BSD.CF
open TDLean.Millennium.BSD.QT
open TDLean.Millennium.BSD.QTh (indT)

set_option linter.unusedSectionVars false
set_option linter.style.longLine false

/-! ## 1. The theta table through `P_D` -/

theorem TQ_PD (D : ℤ) (r s : ℕ) : TQ D r s = (PD D r s).re - (PD D s r).im := by
  unfold TQ PD cj17
  simp only [Zsqrtd.re_mul, Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast]
  ring

theorem per_mono {M M' : ℕ} {F : ℤ → ℤ → GaussianInt} (h : Per M F) (hd : M ∣ M') : Per M' F := by
  intro x y x' y' hx hy
  obtain ⟨t, ht⟩ := hd
  have hd' : (M : ℤ) ∣ (M' : ℤ) := ⟨t, by rw [ht]; push_cast; ring⟩
  exact h x y x' y' (dvd_trans hd' hx) (dvd_trans hd' hy)

theorem PD_per {D : ℤ} (hD0 : D ≠ 0) (hfree : ∀ m : ℕ, 2 ≤ m → ¬ m ^ 4 ∣ D.natAbs) :
    Per (NQ D) (PD D) := by
  intro x y x' y' hx hy
  rw [PD_dec, PD_dec]
  unfold NQ at hx hy
  rw [per_mono (P2_per hD0 hfree) ⟨rD D, rfl⟩ x y x' y' hx hy,
    per_mono (LD_per hD0 hfree) ⟨M0D D, Nat.mul_comm _ _⟩ x y x' y' hx hy]

theorem primI_per4 {x y x' y' : ℤ} (hx : (4 : ℤ) ∣ x - x') (hy : (4 : ℤ) ∣ y - y') :
    primI x y = primI x' y' := by
  unfold primI
  rw [show y % 2 = y' % 2 by omega, show (x + y) % 4 = (x' + y') % 4 by omega]

theorem PD_per8 (D : ℤ) : Per (8 * D.natAbs) (PD D) := by
  intro x y x' y' hx hy
  have h4 : (4 : ℤ) ∣ ((8 * D.natAbs : ℕ) : ℤ) := ⟨2 * (D.natAbs : ℤ), by rw [Nat.cast_mul]; ring⟩
  unfold PD
  rw [primI_per4 (dvd_trans h4 hx) (dvd_trans h4 hy), chiD_congr D hx hy]

theorem TQ_md (D : ℤ) {N : ℕ} (hN : 0 < N) (hP : Per N (PD D)) (x y : ℤ) :
    TQ D (mdP N x) (mdP N y) = (PD D x y).re - (PD D y x).im := by
  rw [TQ_PD, hP _ _ x y (md_dvd hN x) (md_dvd hN y), hP _ _ y x (md_dvd hN y) (md_dvd hN x)]

theorem NQ_pos {D : ℤ} (hD0 : D ≠ 0) (hfree : ∀ m : ℕ, 2 ≤ m → ¬ m ^ 4 ∣ D.natAbs) : 0 < NQ D :=
  Nat.mul_pos (M0D_pos D) (rD_pos hD0 hfree)

theorem cUP_TQ_S41 (D : ℤ) {N : ℕ} (hN : 0 < N) (hP : Per N (PD D)) (n : ℕ) :
    cUP N (TQ D) n = S41 n (fun x y => ((PD D x y).re - (PD D y x).im) * x) :=
  S41_congr n fun x y => by rw [TQ_md D hN hP]

/-- **The theta coefficients read at the modulus `N = NQ D`.** -/
theorem tc_NQ {D : ℤ} (hD0 : D ≠ 0) (hfree : ∀ m : ℕ, 2 ≤ m → ¬ m ^ 4 ∣ D.natAbs) (n : ℕ) :
    thetaCoeffQ D n = cUP (NQ D) (TQ D) n := by
  have h8 : 0 < 4 * pQ D := by have := Int.natAbs_pos.mpr hD0; show 0 < 4 * (2 * D.natAbs); omega
  have hP8 : Per (4 * pQ D) (PD D) := by
    rw [show 4 * pQ D = 8 * D.natAbs by unfold pQ; ring]; exact PD_per8 D
  rw [← cUP_TQ D hD0 n, cUP_TQ_S41 D h8 hP8, cUP_TQ_S41 D (NQ_pos hD0 hfree) (PD_per hD0 hfree)]

/-- **The theta coefficient as a Gaussian circle sum**: `(a_n, 0) = Σ_{Nα=n} P_D(α) α`. -/
theorem tc_gS {D : ℤ} (hD0 : D ≠ 0) (hfree : ∀ m : ℕ, 2 ≤ m → ¬ m ^ 4 ∣ D.natAbs) (n : ℕ) :
    ((thetaCoeffQ D n : ℤ) : GaussianInt) = gS n (fun x y => PD D x y * gpt x y) := by
  rw [tc_NQ hD0 hfree, cUP_TQ_S41 D (NQ_pos hD0 hfree) (PD_per hD0 hfree)]
  unfold gS
  refine Zsqrtd.ext ?_ ?_
  · simp only [Zsqrtd.re_intCast, Zsqrtd.re_mul]
    have A : S41 n (fun x y => (PD D y x).im * x) = S41 n (fun x y => (PD D x y).im * y) :=
      S41_swap n (fun x y => (PD D y x).im * x)
    have B : S41 n (fun x y => (PD D x y).re * (gpt x y).re + -1 * (PD D x y).im * (gpt x y).im) =
        S41 n (fun x y => (PD D x y).re * x) + -S41 n (fun x y => (PD D x y).im * y) := by
      rw [S41_congr n (f := fun x y => (PD D x y).re * (gpt x y).re + -1 * (PD D x y).im * (gpt x y).im)
        (g := fun x y => (PD D x y).re * x + -((PD D x y).im * y)) (fun x y => by
          show (PD D x y).re * x + -1 * (PD D x y).im * y = _; ring), S41_add, S41_neg']
    rw [S41_congr n (g := fun x y => (PD D x y).re * x + -((PD D y x).im * x)) (fun x y => by ring),
      S41_add, S41_neg', A, B]
  · simp only [Zsqrtd.im_intCast, Zsqrtd.im_mul]
    have h := S41_negB n (fun x y => (PD D x y).re * y + (PD D x y).im * x)
    have h2 : S41 n (fun x y => (PD D x (-y)).re * (-y) + (PD D x (-y)).im * x) =
        -S41 n (fun x y => (PD D x y).re * y + (PD D x y).im * x) := by
      rw [S41_congr n (f := fun x y => (PD D x (-y)).re * (-y) + (PD D x (-y)).im * x)
        (g := fun x y => -((PD D x y).re * y + (PD D x y).im * x)) (fun x y => by
          beta_reduce; rw [PD_conj hD0 hfree]; unfold cj17; ring), S41_neg']
    rw [h2] at h
    have h3 : S41 n (fun x y => (PD D x y).re * (gpt x y).im + (PD D x y).im * (gpt x y).re) =
        S41 n (fun x y => (PD D x y).re * y + (PD D x y).im * x) := rfl
    rw [h3]
    omega

/-! ## 2. Linearity of the lattice coefficient in the table -/

theorem ind_pick {N : ℕ} (w : ℕ → ℕ → ℤ) {s t : ℕ} (hs : s < N) (ht : t < N) (A : ℤ) :
    chIsum (fun k => chIsum (fun l => w k l * (indT k l s t * A)) N) N = w s t * A := by
  rw [cs41_congr (g := fun k => if k = s then w k t * A else 0) fun k _ => by
    beta_reduce
    by_cases hk : k = s
    · rw [if_pos hk]
      rw [cs41_congr (g := fun l => if l = t then w k t * A else 0) fun l _ => by
        beta_reduce
        by_cases hl : l = t
        · rw [if_pos hl, hl]; unfold indT; rw [if_pos ⟨hk.symm, rfl⟩]; ring
        · rw [if_neg hl]; unfold indT; rw [if_neg (fun h => hl h.2.symm)]; ring]
      exact cs41_pick (fun _ => w k t * A) ht
    · rw [if_neg hk]
      exact cs41_zero fun l _ => by unfold indT; rw [if_neg (fun h => hk h.1.symm)]; ring]
  exact cs41_pick (fun k => w k t * A) hs

/-- **`Σ_{k,l<N} w(k, l) cUP N 1_{(k,l)} n = cUP N w n`.** -/
theorem cUP_ind_lin {N : ℕ} (hN : 0 < N) (w : ℕ → ℕ → ℤ) (n : ℕ) :
    chIsum (fun k => chIsum (fun l => w k l * cUP N (indT k l) n) N) N = cUP N w n := by
  unfold cUP
  have e1 : ∀ k l, w k l * zbx41 (fun x => zbx41 (fun y => if x * x + y * y = (n : ℤ) then
      indT k l (mdP N x) (mdP N y) * x else 0) n) n = zbx41 (fun x => zbx41 (fun y =>
      w k l * (if x * x + y * y = (n : ℤ) then indT k l (mdP N x) (mdP N y) * x else 0)) n) n := by
    intro k l
    rw [← zbx41_mul]
    exact zbx41_congr fun x _ _ => (zbx41_mul _ _ _).symm
  simp only [e1]
  rw [cs41_congr (g := fun k => zbx41 (fun x => chIsum (fun l => zbx41 (fun y =>
      w k l * (if x * x + y * y = (n : ℤ) then indT k l (mdP N x) (mdP N y) * x else 0)) n) N) n)
    fun k _ => zbx41_cs _ _ _]
  rw [zbx41_cs]
  refine zbx41_congr fun x _ _ => ?_
  rw [cs41_congr (g := fun k => zbx41 (fun y => chIsum (fun l =>
      w k l * (if x * x + y * y = (n : ℤ) then indT k l (mdP N x) (mdP N y) * x else 0)) N) n)
    fun k _ => zbx41_cs _ _ _]
  rw [zbx41_cs]
  refine zbx41_congr fun y _ _ => ?_
  by_cases h : x * x + y * y = (n : ℤ)
  · simp only [if_pos h]
    exact ind_pick w (mdP_lt hN x) (mdP_lt hN y) x
  · simp only [if_neg h, Int.mul_zero]
    exact cs41_zero fun k _ => cs41_zero fun l _ => rfl

/-! ## 3. The dual weight -/

section Dual

variable (D : ℤ) (c : ℕ)

/-- The Gauss sum of `P_D` at an integer point, as a Gaussian integer:
`Q(cx, cy) · r · ω · Λ(x, y)`. -/
def gZ (x y : ℤ) : GaussianInt :=
  QXz (eD D) (aD D) (c * x) (c * y) * (rD D : GaussianInt) * LD D 0 1 * LD D x y

/-- The same at residues. -/
abbrev gN (k l : ℕ) : GaussianInt := gZ D c k l

/-- **The doubled transform of the theta table**: `gN(k, l) + gN(k, −l) + i(gN(l, k) − gN(l, −k))`. -/
def u2N (k l : ℕ) : GaussianInt :=
  gN D c k l + gN D c k ((NQ D - l) % NQ D) + gI * (gN D c l k - gN D c l ((NQ D - k) % NQ D))

end Dual

theorem gpt_eq (x y : ℤ) : (x : GaussianInt) + gI * (y : GaussianInt) = gpt x y :=
  Zsqrtd.ext (by simp) (by simp)

section DualP

variable {D : ℤ} (hD0 : D ≠ 0) (hfree : ∀ m : ℕ, 2 ≤ m → ¬ m ^ 4 ∣ D.natAbs)
include hD0 hfree

theorem M0D_eq : M0D D = M0e (eD D) := by
  unfold M0D tD M0e; split <;> rfl

theorem gZ_md (c : ℕ) (x y : ℤ) : gZ D c (mdP (NQ D) x) (mdP (NQ D) y) = gZ D c x y := by
  have hN := NQ_pos hD0 hfree
  unfold gZ
  have hM : (M0e (eD D) : ℤ) ∣ (NQ D : ℤ) := ⟨rD D, by rw [← M0D_eq hD0 hfree]; unfold NQ; push_cast; ring⟩
  have hr : (rD D : ℤ) ∣ (NQ D : ℤ) := ⟨M0D D, by unfold NQ; push_cast; ring⟩
  obtain ⟨u, hu⟩ := md_dvd hN x
  obtain ⟨v, hv⟩ := md_dvd hN y
  obtain ⟨m, hm⟩ := hM
  rw [QXz_cong (eD D) (aD D) (k' := c * x) (l' := c * y) ⟨c * u * m, by linear_combination (c : ℤ) * hu + (c : ℤ) * u * hm⟩
      ⟨c * v * m, by linear_combination (c : ℤ) * hv + (c : ℤ) * v * hm⟩,
    LD_per hD0 hfree _ _ x y (dvd_trans hr (md_dvd hN x)) (dvd_trans hr (md_dvd hN y))]

theorem u2N_md (c : ℕ) (x y : ℤ) : u2N D c (mdP (NQ D) x) (mdP (NQ D) y) =
    gZ D c x y + gZ D c x (-y) + gI * (gZ D c y x - gZ D c y (-x)) := by
  have hN := NQ_pos hD0 hfree
  unfold u2N gN
  rw [← mdP_neg hN, ← mdP_neg hN, gZ_md hD0 hfree, gZ_md hD0 hfree, gZ_md hD0 hfree, gZ_md hD0 hfree]

/-- **The shell symmetries**: `Σ u2N(β)·Re β = 2 Σ gZ(β) β`. -/
theorem dual_gS (c : ℕ) (n : ℕ) :
    gS n (fun x y => u2N D c (mdP (NQ D) x) (mdP (NQ D) y) * (x : GaussianInt)) =
      2 * gS n (fun x y => gZ D c x y * gpt x y) := by
  rw [gS_congr n (fun x y => by rw [u2N_md hD0 hfree])]
  rw [gS_congr n (G := fun x y => (gZ D c x y * x + gZ D c x (-y) * x) +
      (gI * (gZ D c y x * x) + (-1) * (gI * (gZ D c y (-x) * x)))) (fun x y => by ring)]
  rw [gS_add, gS_add, gS_add, gS_mulc, gS_mulc, gS_mulc]
  rw [← gS_negB n (fun x y => gZ D c x y * x)]
  rw [gS_swap n (fun x y => gZ D c y x * x), gS_swap n (fun x y => gZ D c y (-x) * x)]
  rw [gS_negB n (fun x y => gZ D c x (-y) * y)]
  simp only [neg_neg]
  rw [gS_congr n (F := fun x y => gZ D c x y * ((-y : ℤ) : GaussianInt))
      (G := fun x y => (-1) * (gZ D c x y * (y : GaussianInt))) (fun x y => by push_cast; ring), gS_mulc]
  rw [gS_congr n (F := fun x y => gZ D c x y * gpt x y)
      (G := fun x y => gZ D c x y * (x : GaussianInt) + gI * (gZ D c x y * (y : GaussianInt)))
      (fun x y => by beta_reduce; rw [← gpt_eq]; ring), gS_add, gS_mulc]
  ring

end DualP

/-! ## 4. The root numbers -/

theorem mod4_match : ∀ u, u < 4 → ∀ v, v < 4 → (u * v) % 4 = 1 → u = v := by decide

theorem sgn_match {c r : ℕ} (h : (4 : ℤ) ∣ (c : ℤ) * r - 1) : c % 4 = r % 4 := by
  have h1 : (c * r) % 4 = 1 := by
    have : ((c * r : ℕ) : ℤ) = (c : ℤ) * r := by push_cast; ring
    generalize c * r = X at *
    omega
  rw [Nat.mul_mod] at h1
  exact mod4_match _ (Nat.mod_lt _ (by decide)) _ (Nat.mod_lt _ (by decide)) h1

theorem dvd4_of_M0 {D : ℤ} {c : ℕ} (h : (M0D D : ℤ) ∣ (c : ℤ) * (rD D : ℤ) - 1) :
    (4 : ℤ) ∣ (c : ℤ) * (rD D : ℤ) - 1 := by
  have h4 : (4 : ℤ) ∣ (M0D D : ℤ) := by
    unfold M0D tD; split
    · exact ⟨2, by norm_num⟩
    · exact ⟨1, by norm_num⟩
  exact dvd_trans h4 h

theorem sgn4_c {D : ℤ} {c : ℕ} (h : (M0D D : ℤ) ∣ (c : ℤ) * (rD D : ℤ) - 1) :
    (if c % 8 % 4 = 1 then (1 : ℤ) else -1) = sgn4 (rD D) := by
  have e := sgn_match (dvd4_of_M0 h)
  unfold sgn4
  rw [show c % 8 % 4 = c % 4 by omega, e]

theorem epsT_eq {D : ℤ} (hD0 : D ≠ 0) (hfree : ∀ m : ℕ, 2 ≤ m → ¬ m ^ 4 ∣ D.natAbs) {c : ℕ}
    (h : (M0D D : ℤ) ∣ (c : ℤ) * (rD D : ℤ) - 1) (hK : K2 D = false) {w : ℕ} (hw : LD D 0 1 = omT w) :
    epsT (eD D) (aD D) w (c % 8) = epsD D := by
  have hs := sgn4_c h
  unfold epsT epsD
  simp only [hK, Bool.false_eq_true, if_false]
  rw [hs]
  split
  · rw [hw]; unfold omT; split <;> rfl
  · rfl

theorem eps2T_eq {D : ℤ} {c : ℕ} (h : (M0D D : ℤ) ∣ (c : ℤ) * (rD D : ℤ) - 1) (hK : K2 D = true) :
    eps2T (c % 8) (LD D 1 1) = epsD D := by
  have hs := sgn4_c h
  unfold eps2T epsD
  simp only [hK, if_true]
  rw [hs]

/-! ## 5. The dual coefficients -/

/-- `K = 2` or `1`. -/
def KD (D : ℤ) : ℤ := if K2 D then 2 else 1

/-- `c_K(n)`: `[2 ∣ n] a_{n/2}` for `K = 2`, `a_n` for `K = 1`. -/
def cKD (D : ℤ) (n : ℕ) : ℤ :=
  if K2 D then (if n % 2 = 0 then thetaCoeffQ D (n / 2) else 0) else thetaCoeffQ D n

theorem omT_of {D : ℤ} (hD0 : D ≠ 0) (hfree : ∀ m : ℕ, 2 ≤ m → ¬ m ^ 4 ∣ D.natAbs) :
    ∃ w, w < 2 ∧ LD D 0 1 = omT w := by
  rcases LD_i hD0 hfree with h | h
  · exact ⟨0, by decide, h⟩
  · exact ⟨1, by decide, h⟩

theorem W_of {D : ℤ} (hD0 : D ≠ 0) (hfree : ∀ m : ℕ, 2 ≤ m → ¬ m ^ 4 ∣ D.natAbs) :
    ∃ cw, cw < 4 ∧ LD D 1 1 = iU17 cw := by
  obtain ⟨c, hc⟩ := LD_unit D 1 1
  obtain ⟨c', hc', ec⟩ := iU_red c
  have hw := LD_W1 hD0 hfree
  rw [hc, ec] at hw
  rcases Nat.lt_or_ge c' 4 with h | h
  · exact ⟨c', h, hc.trans ec⟩
  · exfalso
    have e4 : c' = 4 := by omega
    rw [e4] at hw
    rcases LD_i hD0 hfree with h1 | h1 <;> rw [h1] at hw <;> exact absurd hw (by decide)

/-- **The dual coefficients, in `ℤ[i]`**: for every `c` with `c r ≡ 1 (mod M₀)`,
`(cUP N (Re u2N) n, cUP N (Im u2N) n) = 2 r i ε_D K M₀ c_K(n)`. -/
theorem dual_main {D : ℤ} (hD0 : D ≠ 0) (hfree : ∀ m : ℕ, 2 ≤ m → ¬ m ^ 4 ∣ D.natAbs) {c : ℕ}
    (hc : (M0D D : ℤ) ∣ (c : ℤ) * (rD D : ℤ) - 1) (n : ℕ) :
    (⟨cUP (NQ D) (fun k l => (u2N D c k l).re) n, cUP (NQ D) (fun k l => (u2N D c k l).im) n⟩ : GaussianInt) =
      2 * (rD D : GaussianInt) * gI * (epsD D : GaussianInt) * (KD D : GaussianInt) * (M0D D : GaussianInt) *
        (cKD D n : GaussianInt) := by
  have he := eD_le hD0 hfree
  have ha := aD_lt D
  have hΛ : ∀ x y u v : ℤ, LD D (x * u - y * v) (x * v + y * u) = LD D x y * LD D u v := LD_mul D
  have hcodd : c % 2 = 1 := by
    have h4 := sgn_match (dvd4_of_M0 hc)
    have hr := rD_odd D
    omega
  have e0 : (⟨cUP (NQ D) (fun k l => (u2N D c k l).re) n, cUP (NQ D) (fun k l => (u2N D c k l).im) n⟩ :
      GaussianInt) = gS n (fun x y => u2N D c (mdP (NQ D) x) (mdP (NQ D) y) * (x : GaussianInt)) := by
    unfold gS
    refine Zsqrtd.ext ?_ ?_
    · exact S41_congr n (f := fun x y => (u2N D c (mdP (NQ D) x) (mdP (NQ D) y)).re * x)
        (g := fun x y => (u2N D c (mdP (NQ D) x) (mdP (NQ D) y) * (x : GaussianInt)).re) fun x y => by
          simp only [Zsqrtd.re_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast]; ring
    · exact S41_congr n (f := fun x y => (u2N D c (mdP (NQ D) x) (mdP (NQ D) y)).im * x)
        (g := fun x y => (u2N D c (mdP (NQ D) x) (mdP (NQ D) y) * (x : GaussianInt)).im) fun x y => by
          simp only [Zsqrtd.im_mul, Zsqrtd.re_intCast, Zsqrtd.im_intCast]; ring
  rw [e0, dual_gS hD0 hfree]
  have e1 : gS n (fun x y => gZ D c x y * gpt x y) = (rD D : GaussianInt) *
      (LD D 0 1 * gS n (fun x y => QXz (eD D) (aD D) (c * x) (c * y) * LD D x y * gpt x y)) := by
    rw [← gS_mulc, ← gS_mulc]
    exact gS_congr n fun x y => by unfold gZ; ring
  have hP : ∀ m, gS m (fun x y => P2 (eD D) (aD D) x y * LD D x y * gpt x y) = ((thetaCoeffQ D m : ℤ) : GaussianInt) := by
    intro m
    rw [tc_gS hD0 hfree]
    exact gS_congr m fun x y => by rw [PD_dec]
  rw [e1]
  rw [M0D_eq hD0 hfree]
  unfold KD cKD
  cases hK : K2 D
  · obtain ⟨w, hw, hω⟩ := omT_of hD0 hfree
    rw [orb_main1 hΛ he ha hK hw hω hcodd n, hP, epsT_eq hD0 hfree hc hK hω]
    simp only [Bool.false_eq_true, if_false]
    push_cast; ring
  · obtain ⟨cw, hcw, hW⟩ := W_of hD0 hfree
    have hω : LD D 0 1 = LD D 1 1 * LD D 1 1 := (LD_W1 hD0 hfree).symm
    have hM : M0e (eD D) = 4 := by
      unfold K2 at hK; unfold M0e
      have : eD D % 2 = 0 := by
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hK
        rcases hK with ⟨h1, _⟩ | ⟨h1, _⟩ <;> rw [h1]
      rw [if_neg (by omega)]
    simp only [if_true]
    rcases Nat.mod_two_eq_zero_or_one n with h2 | h2
    · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
      rw [if_pos h2, show 2 * k / 2 = k by omega, orb_main2 hΛ he ha hK hcw hW hω hcodd k, hP]
      rw [← hW, eps2T_eq hc hK, hM]
      push_cast; ring
    · obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
      rw [if_neg (by omega)]
      have h0 := orb_main2_odd hΛ he ha hK hcw hW hω hcodd k
      rw [h0]
      push_cast; ring

end TDLean.Millennium.BSD.QG

/-- info: 'TDLean.Millennium.BSD.QG.tc_NQ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.QG.tc_NQ

/-- info: 'TDLean.Millennium.BSD.QG.tc_gS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.QG.tc_gS

/-- info: 'TDLean.Millennium.BSD.QG.cUP_ind_lin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.QG.cUP_ind_lin

/-- info: 'TDLean.Millennium.BSD.QG.dual_main' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms TDLean.Millennium.BSD.QG.dual_main

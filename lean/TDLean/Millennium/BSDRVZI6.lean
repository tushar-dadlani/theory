import TDLean.Millennium.BSDRVZI5

/-!
# Route T, M1 (piece J4), part 6: **the value identity `π (V⁺ + V⁻) = Re 𝓔(z_{ab})`** for the non-real classes,
choice-free

For `0 < b < Q`, `a < Q` and any `E` with `IsEcal Q a b E`:

    **`π (rsVal⁺ + rsVal⁻) = Re E`**        (`ie_value`, the hypothesis `hV` of `BSDRVZB3.jl_hJ_of`).

The rows of `jV` come in blocks of `Q` (`ie_blocks`), one row per block and sign. With `b = b' + 1`,
`Q = b' + c' + 2`:

* `b̄ = b > 0` (`b' ≤ c'`, `ie_rows_pos`): the `+` row of block `0` is `π cot π z` (`hkCotU`); the `+` row of block
  `n + 1` and the `−` row of block `n` are the Hecke rows `z ± (n+1)ω` (`hkRow z n`);
* `b̄ = b − Q < 0` (`ie_rows_neg`): mirrored, the `−` row of block `0` is `π cot π z` (`hkCotL`).

The limits are `ie_tail` (the `q`-series clause of `IsEcal` with `hk_lambert_lim`) and `rc_cot_unique` (any two
cotangent witnesses agree), assembled in `ie_finish`.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.RVZ

open TDLean.Constructive TDLean.Constructive.Cx Q
open TDLean.Millennium.BSD.SX TDLean.Millennium.BSD.SX.CS

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false

theorem ie_esum_add2 (g h : Nat → Cx) : ∀ N, Eqv (esum (fun n => g n + h n) N) (esum g N + esum h N)
  | 0 => CE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) (fun _ => by hkce) (fun _ => by hkce)
  | N + 1 => eqv_trans (add_respects (ie_esum_add2 g h N) (eqv_refl _)) (CE.eqv [esum g N, esum h N, g N, h N]
      (e1 := .add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3))) (e2 := .add (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3)))
      (fun _ => by hkce) (fun _ => by hkce))

/-- The Hecke side as a sum of real parts: `Σ_{n<N} Re(−2πi Row_n) = Re(−2πi Σ_{n<N} Row_n)`. -/
theorem ie_rows_re {z : Cx} (hz : hkStrip z) (N : Nat) :
    Eqv (esum (fun n => ofR (-c2pi * hkRow z hz n).re) N) (ofR (-c2pi * esum (hkRow z hz) N).re) :=
  eqv_trans (ie_esum_re _ N) (ofR_respects' (esum_smul _ _ N).1)

/-- **Assembly**: the value identity from the row identity on truncations. -/
theorem ie_finish {Q a b : Nat} {E C' S0 : Cx} (hz : hkStrip (zAB Q a b)) (hE : IsEcal Q a b E)
    (hS0 : Eqv ((ofR (R.ofQ 1) + -exp (c2pi * zAB Q a b)) * S0) (ofR (R.ofQ 1)))
    (hC' : Eqv (C' * sin (piC * zAB Q a b)) (piC * cos (piC * zAB Q a b)))
    (Jp Jm : Nat → Nat) (hJp : ∀ N, N ≤ Jp N) (hJm : ∀ N, N ≤ Jm N)
    (hrows : ∀ N, Eqv (piC * (esum (rsV (jP Q) jα0 (jφ_bd Q a b true)) (Jp N) + esum (rsV (jP Q) jα0 (jφ_bd Q a b false)) (Jm N)))
      (ofR C'.re + ofR (-c2pi * esum (hkRow _ hz) N).re)) :
    Eqv (piC * (rsVal (jP Q) jα0 (jφ_bd Q a b true) + rsVal (jP Q) jα0 (jφ_bd Q a b false))) (ofR E.re) := by
  obtain ⟨C, hC, hq⟩ := hE
  have hCC : Eqv C C' := rc_cot_unique hS0 hC hC'
  have h1 : CvTo (fun N => piC * (esum (rsV (jP Q) jα0 (jφ_bd Q a b true)) (Jp N) + esum (rsV (jP Q) jα0 (jφ_bd Q a b false)) (Jm N)))
      (piC * (rsVal (jP Q) jα0 (jφ_bd Q a b true) + rsVal (jP Q) jα0 (jφ_bd Q a b false))) :=
    cv_mul _ ie_norm_pi (cv_add (cv_comp (cv_dLim (rsV_db (jP Q) jα0 (jφ_bd Q a b true))) Jp hJp)
      (cv_comp (cv_dLim (rsV_db (jP Q) jα0 (jφ_bd Q a b false))) Jm hJm))
  have h2 := cv_re (ie_tail hz E _ C hq)
  exact cv_unique h1 (cv_congr h2 (fun N => ie_re_split _ hCC _) (eqv_refl _)) hrows

/-- The `+` rows off the class vanish. -/
theorem ie_h0p {Q a b' : Nat} (hQ : b' + 1 < Q) (n i : Nat) (hi : i < Q) (hne : i ≠ b') :
    Eqv (rsV (jP Q) jα0 (jφ_bd Q a (b' + 1) true) (n * Q + i)) (ofR (R.ofQ 0)) := by
  refine ie_row0 Q a (b' + 1) true _ ?_
  rw [ie_ind_pos (by omega) (by omega) hQ n i hi, if_neg (by omega)]

/-- The `−` rows off the class vanish. -/
theorem ie_h0m {Q a b' c' : Nat} (hQ : Q = b' + c' + 1 + 1) (n i : Nat) (hi : i < Q) (hne : i ≠ c') :
    Eqv (rsV (jP Q) jα0 (jφ_bd Q a (b' + 1) false) (n * Q + i)) (ofR (R.ofQ 0)) := by
  refine ie_row0 Q a (b' + 1) false _ ?_
  rw [ie_ind_neg (by omega) (by omega) (by omega) n i hi, if_neg (by omega)]

theorem ie_h1p {Q b' : Nat} (hQ : b' + 1 < Q) (n : Nat) : jInd Q (b' + 1) (jS Q true (n * Q + b' + 1)) = 1 := by
  rw [ie_ind_pos (by omega) (by omega) hQ n b' (by omega), if_pos (by omega)]

theorem ie_h1m {Q b' c' : Nat} (hQ : Q = b' + c' + 1 + 1) (n : Nat) :
    jInd Q (b' + 1) (jS Q false (n * Q + c' + 1)) = 1 := by
  rw [ie_ind_neg (by omega) (by omega) (by omega) n c' (by omega), if_pos (by omega)]

theorem ie_rT {Q r a j : Nat} {T : Int} (h : (r : Int) = 2 * a - ((j + 1 : Nat) : Int) + (Q : Int) * 2 * T) (q : Nat)
    (hq : Q = q + 1) : (r : Int) = 2 * a - (j + 1) + (q + 1) * 2 * T := by
  subst hq; rw [h]; push_cast; ring

theorem ie_rT' {Q r a j : Nat} {T : Int} (h : (r : Int) = 2 * a + ((j + 1 : Nat) : Int) + (Q : Int) * 2 * T) (q : Nat)
    (hq : Q = q + 1) : (r : Int) = 2 * a + (j + 1) + (q + 1) * 2 * T := by
  subst hq; rw [h]; push_cast; ring

/-- The algebra of the block regrouping. -/
theorem ie_regroup (A S1 S2 : Cx) (g1 g2 : Nat → Cx) (N : Nat) (h1 : Eqv S1 (esum g1 N)) (h2 : Eqv S2 (esum g2 N)) :
    Eqv (piC * ((A + S1) + S2)) (piC * A + esum (fun n => piC * (g1 n + g2 n)) N) := by
  refine eqv_trans (mul_respects (eqv_refl _) (add_respects (add_respects (eqv_refl _) h1) h2)) ?_
  refine eqv_trans ?_ (add_respects (eqv_refl _) (eqv_symm (eqv_trans (esum_smul _ _ N)
    (mul_respects (eqv_refl _) (ie_esum_add2 g1 g2 N)))))
  exact CE.eqv [piC, A, esum g1 N, esum g2 N] (e1 := .mul (.var 0) (.add (.add (.var 1) (.var 2)) (.var 3)))
    (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.add (.var 2) (.var 3)))) (fun _ => by hkce) (fun _ => by hkce)

/-- **The row identity, `b̄ = b > 0`**: `π (Σ_{j < NQ + b} V⁺_j + Σ_{j < NQ} V⁻_j) = Re(π cot πz) + Re(−2πi Σ_{n<N} Row_n)`. -/
theorem ie_rows_pos {Q a b' c' : Nat} (hQ : Q = b' + c' + 1 + 1) (hbc : b' ≤ c') (hz : hkStrip (zAB Q a (b' + 1)))
    {j0 : Nat} (hw0 : R.Le (R.ofQ (invSucc j0)) (zAB Q a (b' + 1)).im) (N : Nat) :
    Eqv (piC * (esum (rsV (jP Q) jα0 (jφ_bd Q a (b' + 1) true)) (N * Q + (b' + 1)) +
        esum (rsV (jP Q) jα0 (jφ_bd Q a (b' + 1) false)) (N * Q)))
      (ofR (hkCotU _ hw0).re + ofR (-c2pi * esum (hkRow _ hz) N).re) := by
  subst hQ
  obtain ⟨e, he⟩ := ie_repa (b' + c' + 1 + 1) a
  have hrb : repZ (b' + c' + 1 + 1) (b' + 1) = ((b' + 1 : Nat) : Int) := by
    unfold repZ; rw [if_pos (by omega)]
  have hb := ie_blocks' (rsV (jP (b' + c' + 1 + 1)) jα0 (jφ_bd (b' + c' + 1 + 1) a (b' + 1) true)) (b' + c' + 1 + 1) b' (by omega)
    (fun n i hi hne => ie_h0p (by omega) n i hi hne) N
  have hm := ie_blocks (rsV (jP (b' + c' + 1 + 1)) jα0 (jφ_bd (b' + c' + 1 + 1) a (b' + 1) false)) (b' + c' + 1 + 1) c' (by omega)
    (fun n i hi hne => ie_h0m rfl n i hi hne) N
  have hs := ie_esum_shift (fun n => rsV (jP (b' + c' + 1 + 1)) jα0 (jφ_bd (b' + c' + 1 + 1) a (b' + 1) true) (n * (b' + c' + 1 + 1) + b')) N
  -- the cotangent row
  have hC : Eqv (rsV (jP (b' + c' + 1 + 1)) jα0 (jφ_bd (b' + c' + 1 + 1) a (b' + 1) true) (0 * (b' + c' + 1 + 1) + b'))
      (ρY (exp (c2pi * zAB (b' + c' + 1 + 1) a (b' + 1)) * hkS _ (hkGeoH_up hw0))) := by
    obtain ⟨T, hT⟩ := ie_r0_pos (Q := b' + c' + 1 + 1) (by omega) a (0 * (b' + c' + 1 + 1) + b' + 1)
    refine ie_rowU (b' + c' + 1 + 1) a (b' + 1) true _ (ie_h1p (by omega) 0) (hkGeoH_up hw0)
      (ie_ptU (q := b' + c' + 1) true (repZ (b' + c' + 1 + 1) a) e T he (ie_rT hT _ rfl) ?_)
    unfold zAB
    rw [hrb]
    exact CE.eqv [Wc] (e1 := .add (.const (qOver (b' + c' + 1 + 1) (repZ (b' + c' + 1 + 1) a)))
        (.mul (.const (qOver (b' + c' + 1 + 1) ((b' + 1 : Nat) : Int))) (.var 0)))
      (e2 := .add (.const (qOver (b' + c' + 1 + 1) (repZ (b' + c' + 1 + 1) a)))
        (.mul (.const (mq (0 * (b' + c' + 1 + 1) + b' + 1) * invSucc (b' + c' + 1))) (.var 0)))
      (fun _ => by simp only [qOver, Nat.add_sub_cancel]; hkce) (fun _ => by simp only [qOver, Nat.add_sub_cancel]; hkce)
  -- the Hecke rows
  have hU : ∀ n, Eqv (rsV (jP (b' + c' + 1 + 1)) jα0 (jφ_bd (b' + c' + 1 + 1) a (b' + 1) true) ((n + 1) * (b' + c' + 1 + 1) + b'))
      (ρY (hkU (zAB (b' + c' + 1 + 1) a (b' + 1)) n * hkS _ (hkGeoH_U hz.1 n))) := fun n => by
    obtain ⟨T, hT⟩ := ie_r0_pos (Q := b' + c' + 1 + 1) (by omega) a ((n + 1) * (b' + c' + 1 + 1) + b' + 1)
    refine ie_rowU (b' + c' + 1 + 1) a (b' + 1) true _ (ie_h1p (by omega) (n + 1)) (hkGeoH_U hz.1 n)
      (ie_ptU (q := b' + c' + 1) true (repZ (b' + c' + 1 + 1) a) e T he (ie_rT hT _ rfl) ?_)
    unfold zAB
    rw [hrb]
    exact CE.eqv [Wc] (e1 := .add (.add (.const (qOver (b' + c' + 1 + 1) (repZ (b' + c' + 1 + 1) a)))
        (.mul (.const (qOver (b' + c' + 1 + 1) ((b' + 1 : Nat) : Int))) (.var 0))) (.mul (.const (mq (n + 1))) (.var 0)))
      (e2 := .add (.const (qOver (b' + c' + 1 + 1) (repZ (b' + c' + 1 + 1) a)))
        (.mul (.const (mq ((n + 1) * (b' + c' + 1 + 1) + b' + 1) * invSucc (b' + c' + 1))) (.var 0)))
      (fun _ => by simp only [qOver, Nat.add_sub_cancel]; hkce) (fun _ => by simp only [qOver, Nat.add_sub_cancel]; hkce)
  have hV : ∀ n, Eqv (rsV (jP (b' + c' + 1 + 1)) jα0 (jφ_bd (b' + c' + 1 + 1) a (b' + 1) false) (n * (b' + c' + 1 + 1) + c'))
      (-ρY (hkU (-zAB (b' + c' + 1 + 1) a (b' + 1)) n * hkS _ (hkGeoH_U (hk_low_neg hz.2) n))) := fun n => by
    obtain ⟨T, hT⟩ := ie_r0_neg (Q := b' + c' + 1 + 1) (by omega) a (n * (b' + c' + 1 + 1) + c' + 1)
    refine ie_rowV (b' + c' + 1 + 1) a (b' + 1) false _ (ie_h1m rfl n) (hkGeoH_U (hk_low_neg hz.2) n)
      (ie_ptV (q := b' + c' + 1) false (repZ (b' + c' + 1 + 1) a) e T he (ie_rT' hT _ rfl) ?_)
    unfold zAB
    rw [hrb]
    exact CE.eqv [Wc] (e1 := .add (.neg (.add (.const (qOver (b' + c' + 1 + 1) (repZ (b' + c' + 1 + 1) a)))
        (.mul (.const (qOver (b' + c' + 1 + 1) ((b' + 1 : Nat) : Int))) (.var 0)))) (.mul (.const (mq (n + 1))) (.var 0)))
      (e2 := .add (.const (qOver (b' + c' + 1 + 1) (-repZ (b' + c' + 1 + 1) a)))
        (.mul (.const (mq (n * (b' + c' + 1 + 1) + c' + 1) * invSucc (b' + c' + 1))) (.var 0)))
      (fun _ => by simp only [qOver, Nat.add_sub_cancel]; hkce) (fun _ => by simp only [qOver, Nat.add_sub_cancel]; hkce)
  -- assemble
  have h1 : Eqv (esum (rsV (jP (b' + c' + 1 + 1)) jα0 (jφ_bd (b' + c' + 1 + 1) a (b' + 1) true)) (N * (b' + c' + 1 + 1) + (b' + 1)))
      (rsV (jP (b' + c' + 1 + 1)) jα0 (jφ_bd (b' + c' + 1 + 1) a (b' + 1) true) (0 * (b' + c' + 1 + 1) + b') + esum (fun n => rsV (jP (b' + c' + 1 + 1)) jα0 (jφ_bd (b' + c' + 1 + 1) a (b' + 1) true) ((n + 1) * (b' + c' + 1 + 1) + b')) N) := eqv_trans hb hs
  refine eqv_trans (mul_respects (eqv_refl _) (add_respects h1 hm)) ?_
  refine eqv_trans (ie_regroup (rsV (jP (b' + c' + 1 + 1)) jα0 (jφ_bd (b' + c' + 1 + 1) a (b' + 1) true) (0 * (b' + c' + 1 + 1) + b')) _ _ (fun n => rsV (jP (b' + c' + 1 + 1)) jα0 (jφ_bd (b' + c' + 1 + 1) a (b' + 1) true) ((n + 1) * (b' + c' + 1 + 1) + b'))
    (fun n => rsV (jP (b' + c' + 1 + 1)) jα0 (jφ_bd (b' + c' + 1 + 1) a (b' + 1) false) (n * (b' + c' + 1 + 1) + c')) N (eqv_refl _) (eqv_refl _)) ?_
  refine add_respects (eqv_trans (mul_respects (eqv_refl _) hC) (eqv_symm (ie_re_cotU _))) ?_
  refine eqv_trans (esum_respects' fun n _ => ?_) (ie_rows_re hz N)
  refine eqv_trans (mul_respects (eqv_refl _) (add_respects (hU n) (hV n))) ?_
  exact eqv_symm (ie_re_row _ _)

/-- **The row identity, `b̄ = b − Q < 0`**: `π (Σ_{j < NQ} V⁺_j + Σ_{j < NQ + Q − b} V⁻_j) = Re(π cot πz) + Re(−2πi Σ_{n<N} Row_n)`. -/
theorem ie_rows_neg {Q a b' c' : Nat} (hQ : Q = b' + c' + 1 + 1) (hbc : c' < b') (hz : hkStrip (zAB Q a (b' + 1)))
    {j0 : Nat} (hw0 : R.Le (R.ofQ (invSucc j0)) (-zAB Q a (b' + 1)).im) (N : Nat) :
    Eqv (piC * (esum (rsV (jP Q) jα0 (jφ_bd Q a (b' + 1) true)) (N * Q) +
        esum (rsV (jP Q) jα0 (jφ_bd Q a (b' + 1) false)) (N * Q + (c' + 1))))
      (ofR (hkCotL _ hw0).re + ofR (-c2pi * esum (hkRow _ hz) N).re) := by
  subst hQ
  obtain ⟨e, he⟩ := ie_repa (b' + c' + 1 + 1) a
  have hrb : repZ (b' + c' + 1 + 1) (b' + 1) = ((b' + 1 : Nat) : Int) - (((b' + c' + 1 + 1) : Nat) : Int) := by
    unfold repZ; rw [if_neg (by omega)]
  have hb := ie_blocks (rsV (jP (b' + c' + 1 + 1)) jα0 (jφ_bd (b' + c' + 1 + 1) a (b' + 1) true)) (b' + c' + 1 + 1) b' (by omega)
    (fun n i hi hne => ie_h0p (by omega) n i hi hne) N
  have hm := ie_blocks' (rsV (jP (b' + c' + 1 + 1)) jα0 (jφ_bd (b' + c' + 1 + 1) a (b' + 1) false)) (b' + c' + 1 + 1) c' (by omega)
    (fun n i hi hne => ie_h0m rfl n i hi hne) N
  have hs := ie_esum_shift (fun n => rsV (jP (b' + c' + 1 + 1)) jα0 (jφ_bd (b' + c' + 1 + 1) a (b' + 1) false) (n * (b' + c' + 1 + 1) + c')) N
  -- the cotangent row
  have hC : Eqv (rsV (jP (b' + c' + 1 + 1)) jα0 (jφ_bd (b' + c' + 1 + 1) a (b' + 1) false) (0 * (b' + c' + 1 + 1) + c'))
      (-ρY (exp (c2pi * -zAB (b' + c' + 1 + 1) a (b' + 1)) * hkS _ (hkGeoH_up hw0))) := by
    obtain ⟨T, hT⟩ := ie_r0_neg (Q := (b' + c' + 1 + 1)) (by omega) a (0 * (b' + c' + 1 + 1) + c' + 1)
    refine ie_rowV (b' + c' + 1 + 1) a (b' + 1) false _ (ie_h1m rfl 0) (hkGeoH_up hw0)
      (ie_ptV (q := b' + c' + 1) false (repZ (b' + c' + 1 + 1) a) e T he (ie_rT' hT _ rfl) ?_)
    unfold zAB
    rw [hrb]
    exact CE.eqv [Wc] (e1 := .neg (.add (.const (qOver (b' + c' + 1 + 1) (repZ (b' + c' + 1 + 1) a)))
        (.mul (.const (qOver (b' + c' + 1 + 1) (((b' + 1 : Nat) : Int) - (((b' + c' + 1 + 1) : Nat) : Int)))) (.var 0))))
      (e2 := .add (.const (qOver (b' + c' + 1 + 1) (-repZ (b' + c' + 1 + 1) a)))
        (.mul (.const (mq (0 * (b' + c' + 1 + 1) + c' + 1) * invSucc (b' + c' + 1))) (.var 0)))
      (fun _ => by simp only [qOver, Nat.add_sub_cancel]; hkce) (fun _ => by simp only [qOver, Nat.add_sub_cancel]; hkce)
  -- the Hecke rows
  have hU : ∀ n, Eqv (rsV (jP (b' + c' + 1 + 1)) jα0 (jφ_bd (b' + c' + 1 + 1) a (b' + 1) true) (n * (b' + c' + 1 + 1) + b'))
      (ρY (hkU (zAB (b' + c' + 1 + 1) a (b' + 1)) n * hkS _ (hkGeoH_U hz.1 n))) := fun n => by
    obtain ⟨T, hT⟩ := ie_r0_pos (Q := (b' + c' + 1 + 1)) (by omega) a (n * (b' + c' + 1 + 1) + b' + 1)
    refine ie_rowU (b' + c' + 1 + 1) a (b' + 1) true _ (ie_h1p (by omega) n) (hkGeoH_U hz.1 n)
      (ie_ptU (q := b' + c' + 1) true (repZ (b' + c' + 1 + 1) a) e T he (ie_rT hT _ rfl) ?_)
    unfold zAB
    rw [hrb]
    exact CE.eqv [Wc] (e1 := .add (.add (.const (qOver (b' + c' + 1 + 1) (repZ (b' + c' + 1 + 1) a)))
        (.mul (.const (qOver (b' + c' + 1 + 1) (((b' + 1 : Nat) : Int) - (((b' + c' + 1 + 1) : Nat) : Int)))) (.var 0))) (.mul (.const (mq (n + 1))) (.var 0)))
      (e2 := .add (.const (qOver (b' + c' + 1 + 1) (repZ (b' + c' + 1 + 1) a)))
        (.mul (.const (mq (n * (b' + c' + 1 + 1) + b' + 1) * invSucc (b' + c' + 1))) (.var 0)))
      (fun _ => by simp only [qOver, Nat.add_sub_cancel]; hkce) (fun _ => by simp only [qOver, Nat.add_sub_cancel]; hkce)
  have hV : ∀ n, Eqv (rsV (jP (b' + c' + 1 + 1)) jα0 (jφ_bd (b' + c' + 1 + 1) a (b' + 1) false) ((n + 1) * (b' + c' + 1 + 1) + c'))
      (-ρY (hkU (-zAB (b' + c' + 1 + 1) a (b' + 1)) n * hkS _ (hkGeoH_U (hk_low_neg hz.2) n))) := fun n => by
    obtain ⟨T, hT⟩ := ie_r0_neg (Q := (b' + c' + 1 + 1)) (by omega) a ((n + 1) * (b' + c' + 1 + 1) + c' + 1)
    refine ie_rowV (b' + c' + 1 + 1) a (b' + 1) false _ (ie_h1m rfl (n + 1)) (hkGeoH_U (hk_low_neg hz.2) n)
      (ie_ptV (q := b' + c' + 1) false (repZ (b' + c' + 1 + 1) a) e T he (ie_rT' hT _ rfl) ?_)
    unfold zAB
    rw [hrb]
    exact CE.eqv [Wc] (e1 := .add (.neg (.add (.const (qOver (b' + c' + 1 + 1) (repZ (b' + c' + 1 + 1) a)))
        (.mul (.const (qOver (b' + c' + 1 + 1) (((b' + 1 : Nat) : Int) - (((b' + c' + 1 + 1) : Nat) : Int)))) (.var 0)))) (.mul (.const (mq (n + 1))) (.var 0)))
      (e2 := .add (.const (qOver (b' + c' + 1 + 1) (-repZ (b' + c' + 1 + 1) a)))
        (.mul (.const (mq ((n + 1) * (b' + c' + 1 + 1) + c' + 1) * invSucc (b' + c' + 1))) (.var 0)))
      (fun _ => by simp only [qOver, Nat.add_sub_cancel]; hkce) (fun _ => by simp only [qOver, Nat.add_sub_cancel]; hkce)
  -- assemble
  have h2 : Eqv (esum (rsV (jP (b' + c' + 1 + 1)) jα0 (jφ_bd (b' + c' + 1 + 1) a (b' + 1) false)) (N * (b' + c' + 1 + 1) + (c' + 1)))
      (rsV (jP (b' + c' + 1 + 1)) jα0 (jφ_bd (b' + c' + 1 + 1) a (b' + 1) false) (0 * (b' + c' + 1 + 1) + c') + esum (fun n => rsV (jP (b' + c' + 1 + 1)) jα0 (jφ_bd (b' + c' + 1 + 1) a (b' + 1) false) ((n + 1) * (b' + c' + 1 + 1) + c')) N) := eqv_trans hm hs
  refine eqv_trans (mul_respects (eqv_refl _) (add_respects hb h2)) ?_
  refine eqv_trans (CE.eqv [piC, rsV (jP (b' + c' + 1 + 1)) jα0 (jφ_bd (b' + c' + 1 + 1) a (b' + 1) false) (0 * (b' + c' + 1 + 1) + c'), esum (fun n => rsV (jP (b' + c' + 1 + 1)) jα0 (jφ_bd (b' + c' + 1 + 1) a (b' + 1) true) (n * (b' + c' + 1 + 1) + b')) N,
      esum (fun n => rsV (jP (b' + c' + 1 + 1)) jα0 (jφ_bd (b' + c' + 1 + 1) a (b' + 1) false) ((n + 1) * (b' + c' + 1 + 1) + c')) N]
    (e1 := .mul (.var 0) (.add (.var 2) (.add (.var 1) (.var 3)))) (e2 := .mul (.var 0) (.add (.add (.var 1) (.var 2)) (.var 3)))
    (fun _ => by hkce) (fun _ => by hkce)) ?_
  refine eqv_trans (ie_regroup (rsV (jP (b' + c' + 1 + 1)) jα0 (jφ_bd (b' + c' + 1 + 1) a (b' + 1) false) (0 * (b' + c' + 1 + 1) + c')) _ _ (fun n => rsV (jP (b' + c' + 1 + 1)) jα0 (jφ_bd (b' + c' + 1 + 1) a (b' + 1) true) (n * (b' + c' + 1 + 1) + b'))
    (fun n => rsV (jP (b' + c' + 1 + 1)) jα0 (jφ_bd (b' + c' + 1 + 1) a (b' + 1) false) ((n + 1) * (b' + c' + 1 + 1) + c')) N (eqv_refl _) (eqv_refl _)) ?_
  refine add_respects (eqv_trans (mul_respects (eqv_refl _) hC) (eqv_symm (ie_re_cotL _))) ?_
  refine eqv_trans (esum_respects' fun n _ => ?_) (ie_rows_re hz N)
  refine eqv_trans (mul_respects (eqv_refl _) (add_respects (hU n) (hV n))) ?_
  exact eqv_symm (ie_re_row _ _)

/-- **The value identity for the non-real classes**: for `0 < b < Q`, `a < Q` and every `E` with `IsEcal Q a b E`,
`π (V⁺ + V⁻) = Re E` — the hypothesis `hV` of `BSDRVZB3.jl_hJ_of`. -/
theorem ie_value {Q a b : Nat} (hb0 : 0 < b) (hbQ : b < Q) {E : Cx} (hE : IsEcal Q a b E) :
    Eqv (piC * (rsVal (jP Q) jα0 (jφ_bd Q a b true) + rsVal (jP Q) jα0 (jφ_bd Q a b false))) (ofR E.re) := by
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  obtain ⟨c', rfl⟩ : ∃ c', Q = b' + c' + 1 + 1 := ⟨Q - b' - 2, by omega⟩
  have hz := ie_strip (a := a) hbQ
  by_cases hbc : b' ≤ c'
  · have h1 : 1 ≤ repZ (b' + c' + 1 + 1) (b' + 1) := by unfold repZ; rw [if_pos (by omega)]; omega
    have hw0 := hk_zAB_up (P := b' + c' + 1) (a := a) h1
    exact ie_finish hz hE (hkS_inv (hkGeoH_up hw0)) (hk_cotU _ hw0) (fun N => N * (b' + c' + 1 + 1) + (b' + 1)) (fun N => N * (b' + c' + 1 + 1))
      (fun N => by have := Nat.le_mul_of_pos_right N (show 0 < (b' + c' + 1 + 1) by omega); show N ≤ N * (b' + c' + 1 + 1) + (b' + 1); omega)
      (fun N => Nat.le_mul_of_pos_right N (show 0 < (b' + c' + 1 + 1) by omega))
      (ie_rows_pos rfl hbc hz hw0)
  · have h1 : repZ (b' + c' + 1 + 1) (b' + 1) ≤ -1 := by unfold repZ; rw [if_neg (by omega)]; omega
    have hw0 := hk_zAB_dn (P := b' + c' + 1) (a := a) h1
    exact ie_finish hz hE (ie_cotS_dn (hkGeoH_up hw0)) (hk_cotL _ hw0) (fun N => N * (b' + c' + 1 + 1)) (fun N => N * (b' + c' + 1 + 1) + (c' + 1))
      (fun N => Nat.le_mul_of_pos_right N (show 0 < (b' + c' + 1 + 1) by omega))
      (fun N => by have := Nat.le_mul_of_pos_right N (show 0 < (b' + c' + 1 + 1) by omega); show N ≤ N * (b' + c' + 1 + 1) + (c' + 1); omega)
      (ie_rows_neg rfl (by omega) hz hw0)

end TDLean.Millennium.BSD.RVZ
-- guards --

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_esum_add2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_esum_add2

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_rows_re' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_rows_re

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_finish' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_finish

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_h0p' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_h0p

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_h0m' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_h0m

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_h1p' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_h1p

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_h1m' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_h1m

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_rT' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_rT

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_rT'' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_rT'

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_regroup' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_regroup

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_rows_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_rows_pos

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_rows_neg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_rows_neg

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_value' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_value

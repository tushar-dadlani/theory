/-
  TDLean.Spectral.MajorantSum

  ORACLE: spectral-theory/MajorantSum.v

  WHAT IS PROVED. With `φ(t) = (log t + 1)/t²` and `G(t) = (log t + 2)/t`: `G' = −φ`
  (`dG`, written `Gp`) and `φ' = (−1 − 2 log t)/t³ ≤ 0` on `t ≥ 1` (`dphi`, `phip_nonpos`), so
  `φ` is nonincreasing on `[1, ∞)` (`phi_dec`); the mean value theorem gives the termwise
  domination `φ(m) ≤ G(m−1) − G(m)` for `m ≥ 2` (`majorant_step`); telescoping,
  `Σ_{m=2}^{k+1} φ(m) ≤ G(1) − G(k+1) ≤ 2` (`Bsum_tele`, `Bsum_bound`); with
  `|b(m)| ≤ 16 φ(m)` (`EulerMaclaurin.b_bound`), the Euler–Maclaurin defects satisfy
  `Σ_{m=2}^{y+1} |b(m)| ≤ 32` uniformly in `y` (`bdefect_sum_bound`). All 8 Rocq results and
  the definitions `phi`, `Gfun`, `Gp`, `phip`, `Bsum` are ported.

  TRANSCRIPTION. Rocq `ln` is `Real.log` (they agree on the arguments `t > 0` where the
  theorems use them; the definitions differ for `t ≤ 0`, where nothing is claimed);
  `derivable_pt_lim f t l` is `HasDerivAt f l t` (`CoqReals.derivable_pt_lim_iff`, exact);
  `MVT_cor2` is `exists_hasDerivAt_eq_slope`; `seq 2 k` is `List.range' 2 k` (the integers
  `2, …, k+1`); `Rls` is `RealMobius.Rls`.

  MATHLIB IDENTIFICATIONS. `phi_antitoneOn : AntitoneOn phi (Set.Ici 1)`; `Bsum_eq_sum`:
  `Bsum k = ∑ m ∈ Finset.Ico 2 (k + 2), φ(m)`. Beyond Rocq (which has "no limits"): the
  series converge, with `∑_{m≥2} φ(m) ≤ 2` (`tsum_phi_le`) and
  `∑_{m≥2} |b(m)| ≤ 32` (`tsum_abs_bdefect_le`, with wave 4's
  `EulerMaclaurin.summable_bdefect`).

  FINDINGS. True as stated; the constants are not sharp (the telescoping bound is
  `2 − G(k+1) < 2`, and `b_bound`'s `16` is loose, see EulerMaclaurin). Rocq "axiom-clean";
  Lean `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.EulerMaclaurin
import TDLean.Spectral.RealMobius
import TDLean.Spectral.MobiusOverD
import TDLean.Spectral.CoqReals

namespace TDLean.Spectral.MajorantSum

open Real Set
open TDLean.Spectral.RealMobius (Rls Rls_cons Rls_app Rls_scal Rls_ext Rls_eq_finset_sum)
open TDLean.Spectral.MobiusOverD (Rls_nil2 Rls_le)
open TDLean.Spectral.EulerMaclaurin (bdefect b_bound summable_bdefect)

/-- ORACLE (definition): spectral-theory/MajorantSum.v : phi. `(log t + 1)/t²`. -/
noncomputable def phi (t : ℝ) : ℝ := (log t + 1) / (t * t)

/-- ORACLE (definition): spectral-theory/MajorantSum.v : Gfun. `(log t + 2)/t`. -/
noncomputable def Gfun (t : ℝ) : ℝ := (log t + 2) / t

/-- ORACLE (definition): spectral-theory/MajorantSum.v : Gp. `−(log t + 1)/t²`. -/
noncomputable def Gp (t : ℝ) : ℝ := -(log t + 1) / (t * t)

/-- ORACLE (definition): spectral-theory/MajorantSum.v : phip. `(−1 − 2 log t)/t³`. -/
noncomputable def phip (t : ℝ) : ℝ := (-1 - 2 * log t) / (t * t * t)

/-- ORACLE: spectral-theory/MajorantSum.v : dG. `G'(t) = −φ(t)` for `t > 0`. -/
theorem dG (t : ℝ) (ht : 0 < t) : HasDerivAt Gfun (Gp t) t := by
  have h := ((Real.hasDerivAt_log ht.ne').add_const 2).div (hasDerivAt_id t) ht.ne'
  convert h using 1
  simp only [Gp, id]; field_simp; ring

/-- ORACLE: spectral-theory/MajorantSum.v : dphi. `φ'(t) = (−1 − 2 log t)/t³` for `t > 0`. -/
theorem dphi (t : ℝ) (ht : 0 < t) : HasDerivAt phi (phip t) t := by
  have h := ((Real.hasDerivAt_log ht.ne').add_const 1).div ((hasDerivAt_id t).mul
    (hasDerivAt_id t)) (mul_pos ht ht).ne'
  convert h using 1
  simp only [phip, id, Pi.mul_apply]; field_simp; ring

/-- `dG` in Rocq's vocabulary (`derivable_pt_lim`). -/
theorem dG_coq (t : ℝ) (ht : 0 < t) : CoqReals.derivable_pt_lim Gfun t (Gp t) :=
  (CoqReals.derivable_pt_lim_iff _ _ _).2 (dG t ht)

/-- ORACLE: spectral-theory/MajorantSum.v : phip_nonpos. -/
theorem phip_nonpos (t : ℝ) (ht : 1 ≤ t) : phip t ≤ 0 := by
  have hl : 0 ≤ log t := Real.log_nonneg ht
  unfold phip
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)

/-- ORACLE: spectral-theory/MajorantSum.v : phi_dec. `φ` is nonincreasing on `[1, ∞)`. -/
theorem phi_dec (x y : ℝ) (hx : 1 ≤ x) (hxy : x ≤ y) : phi y ≤ phi x := by
  rcases hxy.lt_or_eq with hlt | rfl
  · obtain ⟨c, hc, hcd⟩ := exists_hasDerivAt_eq_slope phi phip hlt
      (fun z hz => (dphi z (by linarith [hz.1])).continuousAt.continuousWithinAt)
      (fun z hz => dphi z (by linarith [hz.1]))
    have hnp := phip_nonpos c (by linarith [hc.1])
    rw [hcd, div_le_iff₀ (by linarith)] at hnp
    linarith
  · exact le_rfl

/-- mathlib form of `phi_dec`. -/
theorem phi_antitoneOn : AntitoneOn phi (Ici 1) := fun x hx _ _ hxy => phi_dec x _ hx hxy

/-- ORACLE: spectral-theory/MajorantSum.v : majorant_step. `φ(m) ≤ G(m−1) − G(m)`, `m ≥ 2`. -/
theorem majorant_step (m : ℕ) (hm : 2 ≤ m) :
    phi m ≤ Gfun ((m - 1 : ℕ) : ℝ) - Gfun m := by
  set a : ℝ := ((m - 1 : ℕ) : ℝ)
  set c : ℝ := (m : ℝ)
  have ha1 : 1 ≤ a := by simp only [a]; exact_mod_cast (by omega : 1 ≤ m - 1)
  have hca : c = a + 1 := by simp only [a, c]; rw [Nat.cast_sub (by omega)]; ring
  have hac : a < c := by linarith
  obtain ⟨xi, hxi, hG⟩ := exists_hasDerivAt_eq_slope Gfun Gp hac
    (fun z hz => (dG z (by linarith [hz.1])).continuousAt.continuousWithinAt)
    (fun z hz => dG z (by linarith [hz.1]))
  rw [show c - a = 1 by linarith, div_one] at hG
  have hxpos : 0 < xi := by linarith [hxi.1]
  have hgp : Gp xi = -phi xi := by simp only [Gp, phi]; ring
  have := phi_dec xi c (by linarith [hxi.1]) hxi.2.le
  linarith

/-- ORACLE (definition): spectral-theory/MajorantSum.v : Bsum. `Σ_{m=2}^{k+1} φ(m)`. -/
noncomputable def Bsum (k : ℕ) : ℝ := Rls (List.range' 2 k) (fun m => phi m)

theorem Bsum_eq_sum (k : ℕ) : Bsum k = ∑ m ∈ Finset.Ico 2 (k + 2), phi m := by
  rw [Bsum, Rls_eq_finset_sum _ _ (List.nodup_range' ..)]
  congr 1; ext m; simp only [List.mem_toFinset, List.mem_range'_1, Finset.mem_Ico]; omega

/-- ORACLE: spectral-theory/MajorantSum.v : Bsum_tele. `Bsum k ≤ G(1) − G(k+1)`. -/
theorem Bsum_tele (k : ℕ) : Bsum k ≤ Gfun 1 - Gfun ((k + 1 : ℕ) : ℝ) := by
  induction k with
  | zero => simp [Bsum, Rls]
  | succ k ih =>
    have hs : Bsum (k + 1) = Bsum k + phi ((2 + k : ℕ) : ℝ) := by
      rw [Bsum, Bsum, List.range'_concat, Rls_app, Rls_cons, Rls_nil2]
      push_cast; ring_nf
    have hstep := majorant_step (2 + k) (by omega)
    rw [show 2 + k - 1 = k + 1 by omega] at hstep
    rw [hs, show k + 1 + 1 = 2 + k by omega]
    linarith

/-- ORACLE: spectral-theory/MajorantSum.v : Bsum_bound. `Σ_{m=2}^{k+1} φ(m) ≤ 2`. -/
theorem Bsum_bound (k : ℕ) : Bsum k ≤ 2 := by
  have hG1 : Gfun 1 = 2 := by simp [Gfun]
  have hGk : 0 ≤ Gfun ((k + 1 : ℕ) : ℝ) := by
    have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
    unfold Gfun
    exact div_nonneg (by linarith [Real.log_nonneg h1]) (by linarith)
  linarith [Bsum_tele k]

/-- ORACLE: spectral-theory/MajorantSum.v : bdefect_sum_bound.
`Σ_{m=2}^{y+1} |b(m)| ≤ 32`, uniformly in `y`. -/
theorem bdefect_sum_bound (y : ℕ) : Rls (List.range' 2 y) (fun m => |bdefect m|) ≤ 32 := by
  calc Rls (List.range' 2 y) (fun m => |bdefect m|)
      ≤ Rls (List.range' 2 y) (fun m => 16 * phi m) := by
        refine Rls_le _ _ _ fun m hm => ?_
        rw [List.mem_range'_1] at hm
        have := b_bound m (by omega)
        simpa [phi, mul_div_assoc] using this
    _ = 16 * Bsum y := by rw [Bsum, Rls_scal]
    _ ≤ 32 := by linarith [Bsum_bound y]

/-! ## Beyond Rocq: the series -/

theorem phi_nonneg (t : ℝ) (ht : 1 ≤ t) : 0 ≤ phi t := by
  unfold phi
  exact div_nonneg (by linarith [Real.log_nonneg ht]) (by positivity)

/-- `∑_{m ≥ 2} φ(m) ≤ 2` (summable, nonnegative). -/
theorem tsum_phi_le : Summable (fun m : ℕ => phi (m + 2)) ∧ ∑' m : ℕ, phi (m + 2) ≤ 2 := by
  have hnn : ∀ m : ℕ, 0 ≤ phi (m + 2) := fun m =>
    phi_nonneg _ (by linarith [(m.cast_nonneg : (0 : ℝ) ≤ m)])
  have hpart : ∀ k, ∑ m ∈ Finset.range k, phi (m + 2) ≤ 2 := fun k => by
    have h := Bsum_bound k
    rw [Bsum_eq_sum, Finset.sum_Ico_eq_sum_range] at h
    simpa [add_comm] using h
  have hs : Summable (fun m : ℕ => phi (m + 2)) := summable_of_sum_range_le hnn hpart
  exact ⟨hs, hs.tsum_le_of_sum_range_le hpart⟩

/-- `∑_{m ≥ 2} |b(m)| ≤ 32`. -/
theorem tsum_abs_bdefect_le : ∑' m : ℕ, |bdefect (m + 2)| ≤ 32 := by
  refine summable_bdefect.tsum_le_of_sum_range_le fun k => ?_
  have h := bdefect_sum_bound k
  rw [Rls_eq_finset_sum _ _ (List.nodup_range' ..)] at h
  have he : (List.range' 2 k).toFinset = (Finset.range k).map (addRightEmbedding 2) := by
    ext m; simp only [List.mem_toFinset, List.mem_range'_1, Finset.mem_map, Finset.mem_range,
      addRightEmbedding_apply]
    constructor
    · intro h; exact ⟨m - 2, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩; omega
  rw [he, Finset.sum_map] at h
  simpa using h

end TDLean.Spectral.MajorantSum

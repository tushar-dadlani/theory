/-
  TDLean.Spectral.FourierMode

  ORACLE: spectral-theory/FourierMode.v

  WHAT IS PROVED. For every mode `m ∈ ℕ` and every `x`, the Fourier partial sums converge:
  `S_N cos(m·)(x) → cos(mx)` (`fourier_cos_mode`) and `S_N sin(m·)(x) → sin(mx)`
  (`fourier_sin_mode`), as instances of `FourierConverge.fourier_pointwise`. The C¹ localiser
  is a telescoping finite sum: with `φ(k) = k y + (m − k) x` (`phi`) and the midpoint
  `mid(k) = ½(φ(k) + φ(k−1))` (`midf`), `g(y) = Σ_{k=1}^{m} 2 sin(mid k)` (`Gcos`, packaged
  as `gcosC`) satisfies `g(y) sin((x−y)/2) = cos(my) − cos(mx)` for all `y` (`Hg_cos_mode`),
  and `Σ −2 cos(mid k)` (`Gsin`, `gsinC`) does the same for `sin` (`Hg_sin_mode`). All Rocq
  results are ported: 23 lemmas/theorems and the 12 definitions `phi`, `midf`, `cterm`,
  `cterm'`, `Gcos`, `Gcos'`, `gcosC`, `sterm`, `sterm'`, `Gsin`, `Gsin'`, `gsinC`.

  TRANSCRIPTION. `derivable_pt_lim f y l` is `HasDerivAt f l y`, `continuity` is
  `Continuous` (`CoqReals`); `Un_cv` is `Tendsto · atTop (𝓝 ·)`; `INR` is the cast, `pred k`
  is `k - 1` on `ℕ`; `Rsum` is `DirichletKernel.Rsum` (`= Σ_{k ∈ [1, n]}`, `Rsum_eq`); `mkC1`
  builds a `C1_fun` from `Gcos_derivable` and `Gcos'_cont`.

  BEYOND ROCQ. With the orthogonality relations of `FourierCosSin`, the exact partial sums
  `SN_cos_mode : S_N cos(m·) = cos(m·)` and `SN_sin_mode : S_N sin(m·) = sin(m·)` for every
  `N ≥ m`.

  FINDINGS. True as stated and not vacuous, but — as for `FourierCosSin` — the convergence is
  trivial: a single mode is its own Fourier series, so the partial sums are eventually
  constant (`SN_cos_mode`, `SN_sin_mode`). The `m = 0` sine case is `0 → 0`.
  Axioms: `[propext, Classical.choice, Quot.sound]`.
-/
import TDLean.Spectral.FourierCosSin
import TDLean.Spectral.FourierRsum

namespace TDLean.Spectral.FourierMode

open Real Filter Topology
open TDLean.Spectral.FourierRL (C1_fun cos_lam_cont sin_lam_cont)
open TDLean.Spectral.FourierKernelRep (SN acoef bcoef acoef_eq bcoef_eq)
open TDLean.Spectral.DirichletKernel (Rsum Rsum_eq)
open TDLean.Spectral.FourierRsum (Rsum_mult_r Rsum_ext_from1 Rsum_telescope Rsum_hasDerivAt
  Rsum_continuous)
open TDLean.Spectral.FourierConverge (fourier_pointwise)

/-- ORACLE: spectral-theory/FourierMode.v : two_sin_sin.
`2 sin A sin B = cos(A − B) − cos(A + B)`. -/
theorem two_sin_sin (A B : ℝ) : 2 * sin A * sin B = cos (A - B) - cos (A + B) :=
  FourierCosSin.two_sin_sin A B

/-- ORACLE: spectral-theory/FourierMode.v : two_cos_sin.
`2 cos A sin B = sin(A + B) − sin(A − B)`. -/
theorem two_cos_sin (A B : ℝ) : 2 * cos A * sin B = sin (A + B) - sin (A - B) :=
  FourierCosSin.two_cos_sin A B

/-! ## The affine phases and the midpoint -/

/-- ORACLE (definition): spectral-theory/FourierMode.v : phi. `φ(n) = n t + (m − n) x`. -/
noncomputable def phi (m n : ℕ) (x t : ℝ) : ℝ := (n : ℝ) * t + ((m : ℝ) - n) * x

/-- ORACLE (definition): spectral-theory/FourierMode.v : midf. `½(φ(k) + φ(k−1))`. -/
noncomputable def midf (m k : ℕ) (x t : ℝ) : ℝ := 2⁻¹ * (phi m k x t + phi m (k - 1) x t)

/-- ORACLE: spectral-theory/FourierMode.v : phi_deriv. -/
theorem phi_deriv (m n : ℕ) (x y : ℝ) : HasDerivAt (phi m n x) (n : ℝ) y := by
  unfold phi
  simpa using ((hasDerivAt_id y).const_mul (n : ℝ)).add_const (((m : ℝ) - n) * x)

/-- ORACLE: spectral-theory/FourierMode.v : phi_cont. -/
theorem phi_cont (m n : ℕ) (x : ℝ) : Continuous (phi m n x) := by unfold phi; fun_prop

/-- ORACLE: spectral-theory/FourierMode.v : midf_deriv. -/
theorem midf_deriv (m k : ℕ) (x y : ℝ) :
    HasDerivAt (midf m k x) (2⁻¹ * ((k : ℝ) + ((k - 1 : ℕ) : ℝ))) y :=
  ((phi_deriv m k x y).add (phi_deriv m (k - 1) x y)).const_mul _

/-- ORACLE: spectral-theory/FourierMode.v : midf_cont. -/
theorem midf_cont (m k : ℕ) (x : ℝ) : Continuous (midf m k x) := by
  unfold midf
  exact continuous_const.mul ((phi_cont m k x).add (phi_cont m (k - 1) x))

/-- ORACLE: spectral-theory/FourierMode.v : midf_bridge.
`mid(k+1) − (x−y)/2 = φ(k+1)` and `mid(k+1) + (x−y)/2 = φ(k)`. -/
theorem midf_bridge (m k : ℕ) (x y : ℝ) :
    midf m (k + 1) x y - (x - y) / 2 = phi m (k + 1) x y ∧
      midf m (k + 1) x y + (x - y) / 2 = phi m k x y := by
  unfold midf phi
  rw [Nat.add_sub_cancel]
  push_cast
  constructor <;> ring

/-! ## 1. The cosine mode -/

/-- ORACLE (definition): spectral-theory/FourierMode.v : cterm. `2 sin(mid k)`. -/
noncomputable def cterm (m k : ℕ) (x t : ℝ) : ℝ := 2 * sin (midf m k x t)

/-- ORACLE (definition): spectral-theory/FourierMode.v : cterm'. Its derivative. -/
noncomputable def cterm' (m k : ℕ) (x t : ℝ) : ℝ :=
  2 * (cos (midf m k x t) * (2⁻¹ * ((k : ℝ) + ((k - 1 : ℕ) : ℝ))))

/-- ORACLE (definition): spectral-theory/FourierMode.v : Gcos. `Σ_{k=1}^{m} 2 sin(mid k)`. -/
noncomputable def Gcos (m : ℕ) (x t : ℝ) : ℝ := Rsum (fun k => cterm m k x t) m

/-- ORACLE (definition): spectral-theory/FourierMode.v : Gcos'. -/
noncomputable def Gcos' (m : ℕ) (x t : ℝ) : ℝ := Rsum (fun k => cterm' m k x t) m

/-- ORACLE: spectral-theory/FourierMode.v : cterm_deriv. -/
theorem cterm_deriv (m k : ℕ) (x y : ℝ) : HasDerivAt (cterm m k x) (cterm' m k x y) y :=
  ((midf_deriv m k x y).sin).const_mul 2

/-- ORACLE: spectral-theory/FourierMode.v : cterm'_cont. -/
theorem cterm'_cont (m k : ℕ) (x : ℝ) : Continuous (cterm' m k x) := by
  unfold cterm'
  exact continuous_const.mul ((Real.continuous_cos.comp (midf_cont m k x)).mul continuous_const)

/-- ORACLE: spectral-theory/FourierMode.v : Gcos_derivable. -/
theorem Gcos_derivable (m : ℕ) (x y : ℝ) : HasDerivAt (Gcos m x) (Gcos' m x y) y :=
  Rsum_hasDerivAt (fun k => cterm m k x) (fun k => cterm' m k x) m y
    fun k => cterm_deriv m k x y

/-- ORACLE: spectral-theory/FourierMode.v : Gcos'_cont. -/
theorem Gcos'_cont (m : ℕ) (x : ℝ) : Continuous (Gcos' m x) :=
  Rsum_continuous (fun k => cterm' m k x) m fun k => cterm'_cont m k x

/-- ORACLE (definition): spectral-theory/FourierMode.v : gcosC. `Gcos` as a `C1_fun`. -/
noncomputable def gcosC (m : ℕ) (x : ℝ) : C1_fun where
  c1 := Gcos m x
  diff0 := fun t => (Gcos_derivable m x t).differentiableAt
  cont1 := by
    rw [show deriv (Gcos m x) = Gcos' m x from funext fun t => (Gcos_derivable m x t).deriv]
    exact Gcos'_cont m x

/-- ORACLE: spectral-theory/FourierMode.v : gcosC_val. -/
theorem gcosC_val (m : ℕ) (x y : ℝ) : (gcosC m x).c1 y = Gcos m x y := rfl

/-- ORACLE: spectral-theory/FourierMode.v : cterm_identity.
`2 sin(mid(k+1)) · sin((x−y)/2) = cos φ(k+1) − cos φ(k)`. -/
theorem cterm_identity (m k : ℕ) (x y : ℝ) :
    cterm m (k + 1) x y * sin ((x - y) / 2) = cos (phi m (k + 1) x y) - cos (phi m k x y) := by
  obtain ⟨E1, E2⟩ := midf_bridge m k x y
  unfold cterm
  rw [two_sin_sin, E1, E2]

theorem phi_self (m : ℕ) (x y : ℝ) : phi m m x y = (m : ℝ) * y := by unfold phi; ring

theorem phi_zero (m : ℕ) (x y : ℝ) : phi m 0 x y = (m : ℝ) * x := by unfold phi; simp

/-- ORACLE: spectral-theory/FourierMode.v : Hg_cos_mode.
The localiser identity for `cos(m·)`, for all `y`. -/
theorem Hg_cos_mode (m : ℕ) (x y : ℝ) :
    (gcosC m x).c1 y * sin ((x - y) / 2) = cos ((m : ℝ) * y) - cos ((m : ℝ) * x) := by
  rw [gcosC_val, Gcos, Rsum_mult_r,
    Rsum_ext_from1 _ (fun k => cos (phi m k x y) - cos (phi m (k - 1) x y)) m
      (fun k => by simp only [cterm_identity, Nat.add_sub_cancel]),
    Rsum_telescope (fun k => cos (phi m k x y)) m, phi_self, phi_zero]

/-- ORACLE: spectral-theory/FourierMode.v : fourier_cos_mode. **`S_N cos(m·)(x) → cos(mx)`.** -/
theorem fourier_cos_mode (m : ℕ) (x : ℝ) :
    Tendsto (fun N => SN (fun y => cos ((m : ℝ) * y)) (cos_lam_cont m) N x) atTop
      (𝓝 (cos ((m : ℝ) * x))) :=
  fourier_pointwise (fun y => cos ((m : ℝ) * y)) (cos_lam_cont m) x (gcosC m x)
    (Hg_cos_mode m x)

/-! ## 2. The sine mode -/

/-- ORACLE (definition): spectral-theory/FourierMode.v : sterm. `−2 cos(mid k)`. -/
noncomputable def sterm (m k : ℕ) (x t : ℝ) : ℝ := -2 * cos (midf m k x t)

/-- ORACLE (definition): spectral-theory/FourierMode.v : sterm'. Its derivative. -/
noncomputable def sterm' (m k : ℕ) (x t : ℝ) : ℝ :=
  -2 * ((-sin (midf m k x t)) * (2⁻¹ * ((k : ℝ) + ((k - 1 : ℕ) : ℝ))))

/-- ORACLE (definition): spectral-theory/FourierMode.v : Gsin. `Σ_{k=1}^{m} −2 cos(mid k)`. -/
noncomputable def Gsin (m : ℕ) (x t : ℝ) : ℝ := Rsum (fun k => sterm m k x t) m

/-- ORACLE (definition): spectral-theory/FourierMode.v : Gsin'. -/
noncomputable def Gsin' (m : ℕ) (x t : ℝ) : ℝ := Rsum (fun k => sterm' m k x t) m

/-- ORACLE: spectral-theory/FourierMode.v : sterm_deriv. -/
theorem sterm_deriv (m k : ℕ) (x y : ℝ) : HasDerivAt (sterm m k x) (sterm' m k x y) y :=
  ((midf_deriv m k x y).cos).const_mul (-2)

/-- ORACLE: spectral-theory/FourierMode.v : sterm'_cont. -/
theorem sterm'_cont (m k : ℕ) (x : ℝ) : Continuous (sterm' m k x) := by
  unfold sterm'
  exact continuous_const.mul ((Real.continuous_sin.comp (midf_cont m k x)).neg.mul continuous_const)

/-- ORACLE: spectral-theory/FourierMode.v : Gsin_derivable. -/
theorem Gsin_derivable (m : ℕ) (x y : ℝ) : HasDerivAt (Gsin m x) (Gsin' m x y) y :=
  Rsum_hasDerivAt (fun k => sterm m k x) (fun k => sterm' m k x) m y
    fun k => sterm_deriv m k x y

/-- ORACLE: spectral-theory/FourierMode.v : Gsin'_cont. -/
theorem Gsin'_cont (m : ℕ) (x : ℝ) : Continuous (Gsin' m x) :=
  Rsum_continuous (fun k => sterm' m k x) m fun k => sterm'_cont m k x

/-- ORACLE (definition): spectral-theory/FourierMode.v : gsinC. `Gsin` as a `C1_fun`. -/
noncomputable def gsinC (m : ℕ) (x : ℝ) : C1_fun where
  c1 := Gsin m x
  diff0 := fun t => (Gsin_derivable m x t).differentiableAt
  cont1 := by
    rw [show deriv (Gsin m x) = Gsin' m x from funext fun t => (Gsin_derivable m x t).deriv]
    exact Gsin'_cont m x

/-- ORACLE: spectral-theory/FourierMode.v : gsinC_val. -/
theorem gsinC_val (m : ℕ) (x y : ℝ) : (gsinC m x).c1 y = Gsin m x y := rfl

/-- ORACLE: spectral-theory/FourierMode.v : sterm_identity.
`−2 cos(mid(k+1)) · sin((x−y)/2) = sin φ(k+1) − sin φ(k)`. -/
theorem sterm_identity (m k : ℕ) (x y : ℝ) :
    sterm m (k + 1) x y * sin ((x - y) / 2) = sin (phi m (k + 1) x y) - sin (phi m k x y) := by
  obtain ⟨E1, E2⟩ := midf_bridge m k x y
  unfold sterm
  rw [show -2 * cos (midf m (k + 1) x y) * sin ((x - y) / 2)
      = -(2 * cos (midf m (k + 1) x y) * sin ((x - y) / 2)) by ring, two_cos_sin, E1, E2]
  ring

/-- ORACLE: spectral-theory/FourierMode.v : Hg_sin_mode.
The localiser identity for `sin(m·)`, for all `y`. -/
theorem Hg_sin_mode (m : ℕ) (x y : ℝ) :
    (gsinC m x).c1 y * sin ((x - y) / 2) = sin ((m : ℝ) * y) - sin ((m : ℝ) * x) := by
  rw [gsinC_val, Gsin, Rsum_mult_r,
    Rsum_ext_from1 _ (fun k => sin (phi m k x y) - sin (phi m (k - 1) x y)) m
      (fun k => by simp only [sterm_identity, Nat.add_sub_cancel]),
    Rsum_telescope (fun k => sin (phi m k x y)) m, phi_self, phi_zero]

/-- ORACLE: spectral-theory/FourierMode.v : fourier_sin_mode. **`S_N sin(m·)(x) → sin(mx)`.** -/
theorem fourier_sin_mode (m : ℕ) (x : ℝ) :
    Tendsto (fun N => SN (fun y => sin ((m : ℝ) * y)) (sin_lam_cont m) N x) atTop
      (𝓝 (sin ((m : ℝ) * x))) :=
  fourier_pointwise (fun y => sin ((m : ℝ) * y)) (sin_lam_cont m) x (gsinC m x)
    (Hg_sin_mode m x)

/-! ## Beyond Rocq: a mode is its own Fourier series -/

/-- **`S_N cos(m·) = cos(m·)` for every `N ≥ m`.** -/
theorem SN_cos_mode (m N : ℕ) (hN : m ≤ N) (x : ℝ) :
    SN (fun y => cos ((m : ℝ) * y)) (cos_lam_cont m) N x = cos ((m : ℝ) * x) := by
  have ha : ∀ k : ℕ, acoef (fun y => cos ((m : ℝ) * y)) (cos_lam_cont m) k
      = if m = k then (if m = 0 then 2 else 1) else 0 := by
    intro k
    rw [acoef_eq, FourierCosSin.integral_cos_mul_cos m k]
    split_ifs <;> (field_simp [pi_pos.ne']; try ring)
  have hb : ∀ k : ℕ, bcoef (fun y => cos ((m : ℝ) * y)) (cos_lam_cont m) k = 0 := by
    intro k
    rw [bcoef_eq, FourierCosSin.integral_cos_mul_sin m k, mul_zero]
  simp only [SN, ha, hb, Rsum_eq, zero_mul, add_zero]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · rw [Finset.sum_eq_zero fun k hk => by
      rw [if_neg (by simp at hk; omega)]; ring]
    simp
  · have hm0 : m ≠ 0 := hm.ne'
    simp only [hm0, if_false, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq (Finset.Icc 1 N) m (fun k => cos ((k : ℝ) * x))]
    simp [show 1 ≤ m from hm, hN]

/-- **`S_N sin(m·) = sin(m·)` for every `N ≥ m`.** -/
theorem SN_sin_mode (m N : ℕ) (hN : m ≤ N) (x : ℝ) :
    SN (fun y => sin ((m : ℝ) * y)) (sin_lam_cont m) N x = sin ((m : ℝ) * x) := by
  have ha : ∀ k : ℕ, acoef (fun y => sin ((m : ℝ) * y)) (sin_lam_cont m) k = 0 := by
    intro k
    rw [acoef_eq]
    simp_rw [mul_comm (sin _)]
    rw [FourierCosSin.integral_cos_mul_sin k m, mul_zero]
  have hb : ∀ k : ℕ, bcoef (fun y => sin ((m : ℝ) * y)) (sin_lam_cont m) k
      = if m = k ∧ m ≠ 0 then 1 else 0 := by
    intro k
    rw [bcoef_eq, FourierCosSin.integral_sin_mul_sin m k]
    split_ifs <;> (field_simp [pi_pos.ne']; try ring)
  simp only [SN, ha, hb, Rsum_eq, zero_mul, zero_add, zero_div]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · have hm0 : m ≠ 0 := hm.ne'
    simp only [hm0, ne_eq, not_false_eq_true, and_true, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq (Finset.Icc 1 N) m (fun k => sin ((k : ℝ) * x))]
    simp [show 1 ≤ m from hm, hN]

end TDLean.Spectral.FourierMode

/-
  TDLean.Spectral.Ell2Fock

  ORACLE: spectral-theory/Ell2Fock.v

  WHAT THE ROCQ FILE PROVES. Three families of operators on sequences `ℕ → ℝ`, indexed by
  `p`: `crea p f n = f (n/p)` if `p ∣ n`, else `0`; `anni p f n = f (p n)`; and the diagonal
  `Nop p = Dmul (n ↦ v_p(n))` (`PadicValuation.vp`). On the standard basis `e n` of ℓ²:
  `Dmul a (e i) = a i · e i` (`Dmul_e`), `Nop p (e i) = v_p(i) e i` (`Nop_eigen`),
  `crea p (e m) = e (p m)` (`crea_e`), `anni p (e n) = e (n/p)` if `p ∣ n`, else `0`
  (`anni_e`), `anni p (crea p (e m)) = e m` (`anni_crea_e`),
  `crea p (crea q (e m)) = crea q (crea p (e m))` (`crea_crea_e`), and for `p ≥ 2`
  `anni p (e 1) = 0`, `Nop p (e 1) = 0` (`anni_vacuum`, `Nop_vacuum`); each operator keeps a
  basis vector in ℓ² (`Ell2_crea_e`, `Ell2_anni_e`, `Ell2_Nop_e`); `primon_fock_tower` bundles
  five of these. All 12 results are ported (and the three definitions).

  TRANSCRIPTION. `Nat.eqb (n mod p) 0` is `n % p = 0` (Rocq's and Lean's `mod`, `/` agree,
  including `p = 0`); `vp (Z.of_nat p) (Z.of_nat n)` is `vp p n` on `ℤ`-casts; Rocq's
  functional extensionality is `funext`.

  MATHLIB IDENTIFICATIONS (beyond Rocq, exact).
  * For prime `p`, `v_p(n)` is `n.factorization p` for every `n` (`vp_eq_factorization`), so
    `Nop_eigen_factorization`; `crea p` sends `e m` to `e (p m)` and
    `(p m).factorization = m.factorization + single p 1` for `m ≠ 0`
    (`factorization_crea_index`): the "occupation vector" of the index is mathlib's
    `Nat.factorization`.
  * For `p ≥ 1`, `crea p` is a linear isometry of ℓ² (`creaL : ℓ² →ₗᵢ[ℝ] ℓ²`), `anni p` is a
    bounded operator (`anniL`, `‖anniL‖ ≤ 1`) and is its mathlib adjoint
    (`anniL_eq_adjoint`: `anniL p = (creaL p)†`); on all of ℓ², `anni p ∘ crea p = id`
    (`anni_crea`, `anniL_comp_creaL`) and `crea p ∘ crea q = crea q ∘ crea p` (`crea_crea`).
    So `crea p` is the isometry `f ↦ f(·/p)` of the multiplicative semigroup ℕ, not a
    weighted shift.

  FINDINGS — what the "bosonic Fock tower" is and is not. True as stated; the names say more.
  * `anni p ∘ crea p = I` is the relation of an isometry and its adjoint, not the canonical
    commutation relation: `crea p ∘ anni p` is the projection onto the multiples of `p`
    (`crea_anni_e`), so `anni p crea p − crea p anni p ≠ I` (`not_ccr`, at `e p`), and
    `crea p anni p ≠ Nop p` (`crea_anni_ne_Nop`, at `e (p²)`: `1` vs `2`). The bosonic
    ladder operators of the primon gas carry a factor `√(k+1)`; these do not, so `Nop p` is
    not `a_p† a_p` and the operators are not a representation of the CCR.
  * The identification "Fock space = ℓ²(ℕ_{≥1})" does not hold for Rocq's ℓ², which is
    indexed by ℕ including `0`: `e 0` is fixed by every `crea p` and `anni p` (`crea_e_zero`,
    `anni_e_zero`) and has `Nop p (e 0) = 0` for every `p` — a second joint zero-occupation
    vector besides the "vacuum" `e 1`, not killed by any `anni p`.
  * `primon_fock_tower` is the conjunction of five of the lemmas; nothing about ζ.
  Rocq: classical reals + functional extensionality; Lean `[propext, Classical.choice,
  Quot.sound]`.
-/
import TDLean.Spectral.Ell2Parseval
import TDLean.Spectral.PadicValuation
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Data.Nat.Factorization.Basic

namespace TDLean.Spectral.Ell2Fock

open TDLean.Spectral.Ell2 TDLean.Spectral.Ell2Operator TDLean.Spectral.Ell2Basis
open TDLean.Spectral.Ell2Parseval TDLean.Spectral.PadicValuation

/-! ## The per-mode operators -/

/-- ORACLE (definition): spectral-theory/Ell2Fock.v : crea. `e m ↦ e (p m)`. -/
noncomputable def crea (p : ℕ) (f : ℕ → ℝ) : ℕ → ℝ :=
  fun n => if n % p = 0 then f (n / p) else 0

/-- ORACLE (definition): spectral-theory/Ell2Fock.v : anni. `f ↦ f (p ·)`. -/
def anni (p : ℕ) (f : ℕ → ℝ) : ℕ → ℝ := fun n => f (p * n)

/-- ORACLE (definition): spectral-theory/Ell2Fock.v : Nop. The diagonal `v_p(n)`. -/
noncomputable def Nop (p : ℕ) : (ℕ → ℝ) → ℕ → ℝ := Dmul (fun n => (vp p n : ℝ))

/-! ## The number operator -/

/-- ORACLE: spectral-theory/Ell2Fock.v : Dmul_e. -/
theorem Dmul_e (a : ℕ → ℝ) (i n : ℕ) : Dmul a (e i) n = a i * e i n := Dmul_eigen a i n

/-- ORACLE: spectral-theory/Ell2Fock.v : Nop_eigen. `N_p e_i = v_p(i) e_i`. -/
theorem Nop_eigen (p i n : ℕ) : Nop p (e i) n = (vp p i : ℝ) * e i n := Dmul_e _ i n

/-- For prime `p`, `v_p(n) = n.factorization p` for every `n`. -/
theorem vp_eq_factorization (p n : ℕ) (hp : p.Prime) : vp p n = n.factorization p := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [vp, vpf]
  · rw [vp_natCast p n hp.two_le hn, Nat.factorization_def n hp]

/-- `N_p e_i = (i.factorization p) e_i`. -/
theorem Nop_eigen_factorization (p i n : ℕ) (hp : p.Prime) :
    Nop p (e i) n = (i.factorization p : ℝ) * e i n := by
  rw [Nop_eigen, vp_eq_factorization p i hp]

/-! ## Creation and annihilation on the basis -/

theorem crea_eq_ite (p : ℕ) (f : ℕ → ℝ) (n : ℕ) :
    crea p f n = if p ∣ n then f (n / p) else 0 := by
  simp only [crea, Nat.dvd_iff_mod_eq_zero]

theorem crea_mul (p : ℕ) (hp : 1 ≤ p) (f : ℕ → ℝ) (m : ℕ) : crea p f (p * m) = f m := by
  rw [crea_eq_ite p, if_pos (dvd_mul_right p m), Nat.mul_div_cancel_left m hp]

theorem crea_of_not_dvd (p : ℕ) (f : ℕ → ℝ) {n : ℕ} (h : ¬ p ∣ n) :
    crea p f n = 0 := by
  rw [crea_eq_ite p, if_neg h]

/-- ORACLE: spectral-theory/Ell2Fock.v : crea_e. `a_p† e_m = e_{p m}`. -/
theorem crea_e (p m : ℕ) (hp : 1 ≤ p) : crea p (e m) = e (p * m) := by
  funext n
  by_cases h : p ∣ n
  · obtain ⟨k, rfl⟩ := h
    rw [crea_mul p hp]
    simp only [e, Nat.mul_left_cancel_iff (by omega : 0 < p)]
  · rw [crea_of_not_dvd p _ h, e_off]
    rintro rfl; exact h (dvd_mul_right p m)

/-- `anni p ∘ crea p = id` on every sequence. -/
theorem anni_crea (p : ℕ) (hp : 1 ≤ p) (f : ℕ → ℝ) : anni p (crea p f) = f := by
  funext n; exact crea_mul p hp f n

/-- ORACLE: spectral-theory/Ell2Fock.v : anni_crea_e. `a_p a_p† e_m = e_m`. -/
theorem anni_crea_e (p m : ℕ) (hp : 1 ≤ p) : anni p (crea p (e m)) = e m :=
  anni_crea p hp _

theorem crea_crea_eq (p q : ℕ) (hp : 1 ≤ p) (f : ℕ → ℝ) (n : ℕ) :
    crea p (crea q f) n = if p * q ∣ n then f (n / (p * q)) else 0 := by
  by_cases h : p ∣ n
  · obtain ⟨k, rfl⟩ := h
    rw [crea_mul p hp, crea_eq_ite q]
    simp only [Nat.mul_dvd_mul_iff_left (by omega : 0 < p),
      Nat.mul_div_mul_left k q (by omega : 0 < p)]
  · rw [crea_of_not_dvd p _ h, if_neg fun h' => h (dvd_trans (dvd_mul_right p q) h')]

/-- Distinct (indeed all) modes commute: `crea p ∘ crea q = crea q ∘ crea p`. -/
theorem crea_crea (p q : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) (f : ℕ → ℝ) :
    crea p (crea q f) = crea q (crea p f) := by
  funext n; rw [crea_crea_eq p q hp, crea_crea_eq q p hq, mul_comm]

/-- ORACLE: spectral-theory/Ell2Fock.v : crea_crea_e. -/
theorem crea_crea_e (p q m : ℕ) (hp : 1 ≤ p) (hq : 1 ≤ q) :
    crea p (crea q (e m)) = crea q (crea p (e m)) := crea_crea p q hp hq _

/-! ## The vacuum `e 1` -/

/-- ORACLE: spectral-theory/Ell2Fock.v : anni_vacuum. `a_p e_1 = 0` for `p ≥ 2`. -/
theorem anni_vacuum (p : ℕ) (hp : 2 ≤ p) : anni p (e 1) = fun _ => 0 := by
  funext n
  refine e_off 1 (p * n) fun h => ?_
  have := (mul_eq_one.1 h).1; omega

/-- ORACLE: spectral-theory/Ell2Fock.v : Nop_vacuum. `N_p e_1 = 0` for `p ≥ 2`. -/
theorem Nop_vacuum (p n : ℕ) (hp : 2 ≤ p) : Nop p (e 1) n = 0 := by
  rw [Nop_eigen, show ((1 : ℕ) : ℤ) = 1 from rfl, show vp (p : ℤ) 1 = 0 by
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, vp_natCast p 1 hp one_pos, padicValNat.one]]
  simp

/-! ## ℓ²-membership on the basis -/

/-- ORACLE: spectral-theory/Ell2Fock.v : anni_e. `a_p e_n = e_{n/p}` if `p ∣ n`, else `0`. -/
theorem anni_e (p n : ℕ) (hp : 1 ≤ p) :
    anni p (e n) = if n % p = 0 then e (n / p) else fun _ => 0 := by
  funext k
  split_ifs with h
  · obtain ⟨j, rfl⟩ := Nat.dvd_of_mod_eq_zero h
    simp only [anni, e, Nat.mul_div_cancel_left j (by omega : 0 < p),
      Nat.mul_left_cancel_iff (by omega : 0 < p)]
  · refine e_off n (p * k) fun h' => h ?_
    rw [← h', Nat.mul_mod_right]

/-- ORACLE: spectral-theory/Ell2Fock.v : Ell2_crea_e. -/
theorem Ell2_crea_e (p m : ℕ) (hp : 1 ≤ p) : Ell2 (crea p (e m)) := by
  rw [crea_e p m hp]; exact Ell2_e _

/-- ORACLE: spectral-theory/Ell2Fock.v : Ell2_anni_e. -/
theorem Ell2_anni_e (p n : ℕ) (hp : 1 ≤ p) : Ell2 (anni p (e n)) := by
  rw [anni_e p n hp]; split_ifs
  · exact Ell2_e _
  · exact Ell2_zero

/-- ORACLE: spectral-theory/Ell2Fock.v : Ell2_Nop_e. -/
theorem Ell2_Nop_e (p i : ℕ) : Ell2 (Nop p (e i)) :=
  Ell2_ext (fun n => (Nop_eigen p i n).symm) (Ell2_scal _ (Ell2_e i))

/-- ORACLE: spectral-theory/Ell2Fock.v : primon_fock_tower. The conjunction of `Nop_eigen`,
`crea_e`, `anni_crea_e`, `crea_crea_e`, `anni_vacuum` (see the header for what it is not). -/
theorem primon_fock_tower :
    (∀ p i n : ℕ, Nop p (e i) n = (vp p i : ℝ) * e i n) ∧
    (∀ p m : ℕ, 1 ≤ p → crea p (e m) = e (p * m)) ∧
    (∀ p m : ℕ, 1 ≤ p → anni p (crea p (e m)) = e m) ∧
    (∀ p q m : ℕ, 1 ≤ p → 1 ≤ q → crea p (crea q (e m)) = crea q (crea p (e m))) ∧
    (∀ p : ℕ, 2 ≤ p → anni p (e 1) = fun _ => 0) :=
  ⟨Nop_eigen, crea_e, anni_crea_e, crea_crea_e, anni_vacuum⟩

/-! ## Findings: not the CCR; the extra vector `e 0`; occupation = factorization -/

/-- `a_p† a_p e_n = e_n` if `p ∣ n`, else `0`: the projection onto multiples of `p`. -/
theorem crea_anni_e (p n : ℕ) (hp : 1 ≤ p) :
    crea p (anni p (e n)) = if p ∣ n then e n else fun _ => 0 := by
  by_cases h : p ∣ n
  · rw [anni_e p n hp, if_pos (Nat.mod_eq_zero_of_dvd h), if_pos h, crea_e p _ hp,
      Nat.mul_div_cancel' h]
  · rw [anni_e p n hp, if_neg fun h' => h (Nat.dvd_of_mod_eq_zero h'), if_neg h]
    funext k; simp [crea]

/-- The canonical commutation relation fails: `(a_p a_p† − a_p† a_p) e_p ≠ e_p`. -/
theorem not_ccr (p : ℕ) (hp : 1 ≤ p) :
    (fun n => anni p (crea p (e p)) n - crea p (anni p (e p)) n) ≠ e p := by
  intro h
  have := congrFun h p
  rw [anni_crea_e p p hp, crea_anni_e p p hp, if_pos dvd_rfl, sub_self, e_diag] at this
  exact zero_ne_one this

/-- `a_p† a_p ≠ N_p`: at `e (p²)` the first gives `1`, the number operator `2`. -/
theorem crea_anni_ne_Nop (p : ℕ) (hp : p.Prime) :
    crea p (anni p (e (p ^ 2))) ≠ Nop p (e (p ^ 2)) := by
  intro h
  have := congrFun h (p ^ 2)
  rw [crea_anni_e p _ hp.one_le, if_pos (dvd_pow_self p two_ne_zero),
    Nop_eigen_factorization p _ _ hp, hp.factorization_pow, e_diag] at this
  norm_num at this

/-- `e 0` is fixed by every creation operator. -/
theorem crea_e_zero (p : ℕ) (hp : 1 ≤ p) : crea p (e 0) = e 0 := by
  rw [crea_e p 0 hp, mul_zero]

/-- `e 0` is fixed by every annihilation operator (so it is not a vacuum). -/
theorem anni_e_zero (p : ℕ) (hp : 1 ≤ p) : anni p (e 0) = e 0 := by
  funext n; simp only [anni, e, mul_eq_zero]
  simp [show p ≠ 0 by omega]

/-- `N_p e 0 = 0` for every `p`. -/
theorem Nop_e_zero (p n : ℕ) : Nop p (e 0) n = 0 := by
  rw [Nop_eigen]; simp [vp, vpf]

/-- Creation raises the occupation vector by one in mode `p`: for prime `p`, `m ≠ 0`,
`(p m).factorization = m.factorization + single p 1`. -/
theorem factorization_crea_index (p m : ℕ) (hp : p.Prime) (hm : m ≠ 0) :
    (p * m).factorization = m.factorization + Finsupp.single p 1 := by
  rw [Nat.factorization_mul hp.ne_zero hm, hp.factorization, add_comm]

/-! ## Bundled: `crea p` is an isometry of ℓ², `anni p` its adjoint -/

/-- `⟨crea p f, g⟩ = ⟨f, anni p g⟩` for all sequences (total `ip`). -/
theorem ip_crea_left (p : ℕ) (hp : 1 ≤ p) (f g : ℕ → ℝ) : ip (crea p f) g = ip f (anni p g) := by
  have hinj : Function.Injective (fun m : ℕ => p * m) :=
    fun a b h => Nat.eq_of_mul_eq_mul_left (by omega) h
  rw [ip, ip, ← hinj.tsum_eq]
  · exact tsum_congr fun m => by simp only [crea_mul p hp, anni]
  · intro n hn
    by_contra h
    refine hn ?_
    change crea p f n * g n = 0
    rw [crea_of_not_dvd p f fun ⟨k, hk⟩ => h ⟨k, hk.symm⟩, zero_mul]

theorem Ell2_crea (p : ℕ) (hp : 1 ≤ p) {f : ℕ → ℝ} (hf : Ell2 f) : Ell2 (crea p f) := by
  have hinj : Function.Injective (fun m : ℕ => p * m) :=
    fun a b h => Nat.eq_of_mul_eq_mul_left (by omega) h
  rw [ell2_iff_summable] at hf ⊢
  rw [← hinj.summable_iff]
  · simpa only [Function.comp_def, crea_mul p hp] using hf
  · rintro n hn
    rw [crea_of_not_dvd p f fun ⟨k, hk⟩ => hn ⟨k, hk.symm⟩]; ring

theorem Ell2_anni (p : ℕ) (hp : 1 ≤ p) {f : ℕ → ℝ} (hf : Ell2 f) : Ell2 (anni p f) := by
  have hinj : Function.Injective (fun m : ℕ => p * m) :=
    fun a b h => Nat.eq_of_mul_eq_mul_left (by omega) h
  rw [ell2_iff_summable] at hf ⊢
  exact hf.comp_injective hinj

theorem ip_anni_self_le (p : ℕ) (hp : 1 ≤ p) {f : ℕ → ℝ} (hf : Ell2 f) :
    ip (anni p f) (anni p f) ≤ ip f f := by
  have hinj : Function.Injective (fun m : ℕ => p * m) :=
    fun a b h => Nat.eq_of_mul_eq_mul_left (by omega) h
  rw [ell2_iff_summable] at hf
  simp only [ip, anni, ← sq]
  exact tsum_comp_le_tsum_of_inj hf (fun n => sq_nonneg _) hinj

/-- `crea p` as a linear map on `ℓ²(ℕ, ℝ)`. -/
noncomputable def creaLin (p : ℕ) (hp : 1 ≤ p) :
    lp (fun _ : ℕ => ℝ) 2 →ₗ[ℝ] lp (fun _ : ℕ => ℝ) 2 where
  toFun F := toL2 (crea p ⇑F) (Ell2_crea p hp (ell2_coe F))
  map_add' F G := by
    ext n; simp only [toL2, lp.coeFn_add, Pi.add_apply, crea]; split_ifs <;> simp
  map_smul' c F := by
    ext n; simp only [toL2, lp.coeFn_smul, Pi.smul_apply, crea, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> simp

/-- `crea p` is a linear isometry of `ℓ²(ℕ, ℝ)`. -/
noncomputable def creaL (p : ℕ) (hp : 1 ≤ p) :
    lp (fun _ : ℕ => ℝ) 2 →ₗᵢ[ℝ] lp (fun _ : ℕ => ℝ) 2 where
  toLinearMap := creaLin p hp
  norm_map' F := by
    rw [← l2norm_coe, ← l2norm_coe]
    change Real.sqrt (ip (crea p ⇑F) (crea p ⇑F)) = Real.sqrt (ip ⇑F ⇑F)
    rw [ip_crea_left p hp, anni_crea p hp]

theorem creaL_apply (p : ℕ) (hp : 1 ≤ p) (F : lp (fun _ : ℕ => ℝ) 2) :
    ⇑(creaL p hp F) = crea p ⇑F := rfl

/-- `anni p` as a bounded operator on `ℓ²(ℕ, ℝ)`, `‖anni p F‖ ≤ ‖F‖`. -/
noncomputable def anniL (p : ℕ) (hp : 1 ≤ p) :
    lp (fun _ : ℕ => ℝ) 2 →L[ℝ] lp (fun _ : ℕ => ℝ) 2 :=
  LinearMap.mkContinuous
    { toFun := fun F => toL2 (anni p ⇑F) (Ell2_anni p hp (ell2_coe F))
      map_add' := fun F G => by ext n; simp only [toL2, anni, lp.coeFn_add, Pi.add_apply]
      map_smul' := fun c F => by
        ext n; simp only [toL2, anni, lp.coeFn_smul, Pi.smul_apply, RingHom.id_apply] }
    1 (fun F => by
      simp only [LinearMap.coe_mk, AddHom.coe_mk, one_mul]
      rw [← l2norm_coe, ← l2norm_coe]
      exact Real.sqrt_le_sqrt (ip_anni_self_le p hp (ell2_coe F)))

theorem anniL_apply (p : ℕ) (hp : 1 ≤ p) (F : lp (fun _ : ℕ => ℝ) 2) :
    ⇑(anniL p hp F) = anni p ⇑F := rfl

theorem anniL_norm_le (p : ℕ) (hp : 1 ≤ p) : ‖anniL p hp‖ ≤ 1 :=
  LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- `anni p` is the adjoint of `crea p` (mathlib's `ContinuousLinearMap.adjoint`). -/
theorem anniL_eq_adjoint (p : ℕ) (hp : 1 ≤ p) :
    anniL p hp = ContinuousLinearMap.adjoint (creaL p hp).toContinuousLinearMap := by
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro F G
  rw [← ip_coe, ← ip_coe]
  change ip (anni p ⇑F) ⇑G = ip ⇑F (crea p ⇑G)
  rw [ip_sym, ← ip_crea_left p hp, ip_sym]

/-- `a_p a_p† = I` on ℓ². -/
theorem anniL_comp_creaL (p : ℕ) (hp : 1 ≤ p) :
    (anniL p hp).comp (creaL p hp).toContinuousLinearMap = ContinuousLinearMap.id ℝ _ := by
  refine ContinuousLinearMap.ext fun F => lp.ext (funext fun n => ?_)
  change anni p (crea p ⇑F) n = F n
  rw [anni_crea p hp]

end TDLean.Spectral.Ell2Fock

/-
  TDLean.Constructive.CxRHMertensHalf -- **W420: RH ⇒ `M(x) = O(x^{1/2+ε})`, so `MertensHalf ⇔ RH`**.

  * `Cx.zfhpU_mono`, `Cx.mb_mono`: a zero-free half-plane and a Mertens bound weaken monotonically;
  * **`Cx.zfh_mertens`**: a uniformly zero-free half-plane `Re s > σ₀` (`½ ≤ σ₀`) gives **`|M(n+1)| ≤ C(n+1)^θ`
    for every rational `θ ∈ (σ₀, 1)`** — through `1/ζ ≪ T^ε` (`Cx.zeta_eps`, three circles) and Perron's formula
    with kernel `1/s` (`Cx.mu_power'`);
  * **`Cx.rh_mertensHalf`**: the uniform Riemann hypothesis gives `M(x) = O(x^{1/2+ε})` for every `ε`;
  * **`Cx.mertensHalf_iff`**: `MertensHalf ⇔ RiemannHypothesisU`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxMuPS
import TDLean.Constructive.CxZetaEps
import TDLean.Constructive.CxRHMertens
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem zfhpU_mono {a b : Q} (h : ZeroFreeHalfPlaneU (R.ofQ a)) (hab : Q.Le a b) : ZeroFreeHalfPlaneU (R.ofQ b) :=
  fun m S => by
    obtain ⟨k, hk⟩ := h m S
    exact ⟨k, fun j S' s hs hS' hS hre => hk j S' s hs hS' hS
      (R.le_trans (R.add_le_add (R.ofQ_le hab) (R.le_refl _)) hre)⟩

theorem mb_mono {a b : Q} {C : Nat} (h : MertensBound (R.ofQ a) C) (hab : Q.Le a b) : MertensBound (R.ofQ b) C :=
  fun n => R.le_trans (h n) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.le_of_eqv_of_le (rpow_eqv a n) (R.le_trans (R.exp_mono (R.mul_le_mul_nonneg (R.ofQ_le hab) (R.lnat_nonneg n)))
      (R.le_of_eqv (R.eqv_symm (rpow_eqv b n))))))

/-- `4505/256`. -/
abbrev q4505 : Q := ⟨4505, 256, by decide⟩

/-- The total excess of the exponent: `σ₁ + 2/(M+1) = σ₀ + (4505/256)/(M+1)`. -/
theorem small3_eqv (σ0 : Q) (M : Nat) :
    Q.Eqv (σ1 (sLo (sLo3 σ0 M M) M M) M + (invSucc M + invSucc M)) (σ0 + q4505 * invSucc M) := by
  unfold σ1 sLo3 sLo thS mq ofInt rho invSucc
  unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, show q4505.num = 4505 from rfl,
    show q4505.den = 256 from rfl]; iring

theorem q_d18 (d : Q) (h : 0 < d.num) : Q.Le (q4505 * invSucc (18 * d.den)) d := by
  unfold Q.Le invSucc; simp only [mul_num, mul_den, show q4505.num = 4505 from rfl,
    show q4505.den = 256 from rfl]
  simp only [Int.natCast_add, Int.natCast_mul, Int.natCast_one, Int.cast_ofNat_Int, Int.one_mul, Int.mul_one]
  have hd := d.den_pos
  have h1 := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ d.num by omega)
    (show (0 : Int) ≤ 256 * (18 * (d.den : Int) + 1) by omega)
  iring_nf; iring_nf at h1; omega

theorem sLo3_ge (σ0 : Q) (M : Nat) : Q.Le σ0 (sLo3 σ0 M M) :=
  Q.le_trans (Q.le_trans (le_add_of_nonneg_right (invSucc_nonneg _)) (Q.le_trans (le_add_of_nonneg_right (w4_nonneg _))
    (le_add_of_nonneg_right (q_th_nn _)))) sLo_le_sLo3

/-- **A uniformly zero-free half-plane `Re s > σ₀` gives a Mertens bound with every exponent `θ > σ₀`** (for
`1/2 ≤ σ₀ < θ < 1`): `|M(n+1)| ≤ C(n+1)^θ`. -/
theorem zfh_mertens {σ0 θ : Q} (hz : ZeroFreeHalfPlaneU (R.ofQ σ0)) (hhalf : Q.Le (invSucc 1) σ0)
    (hθ : Q.Lt σ0 θ) (hθ1 : Q.Lt θ 1) : ∃ C : Nat, MertensBound (R.ofQ θ) C := by
  have hdp := q_sub_pos hθ
  have hep := q_sub_pos hθ1
  obtain ⟨M, hM⟩ : ∃ M, M = 18 * (θ + -σ0).den := ⟨_, rfl⟩
  obtain ⟨E1, hE1⟩ : ∃ E1, E1 = (1 + -θ).den := ⟨_, rfl⟩
  have hM18 : 18 ≤ M := by have := (θ + -σ0).den_pos; omega
  -- the exponent
  have hsum : Q.Le (σ1 (sLo (sLo3 σ0 M M) M M) M + (invSucc M + invSucc M)) θ := by
    refine Q.le_of_eqv_of_le (Q.eqv_symm (small3_eqv σ0 M)) (Q.le_trans (Q.add_le_add (Q.le_refl σ0)
      (show Q.Le (q4505 * invSucc M) (θ + -σ0) by rw [hM]; exact q_d18 _ hdp)) (Q.le_of_eqv (by qcv)))
  have hσθ : Q.Lt (σ1 (sLo (sLo3 σ0 M M) M M) M) θ :=
    q_lt_of_add M (Q.le_trans (Q.add_le_add (Q.le_refl _) (le_add_of_nonneg_right (invSucc_nonneg M))) hsum)
  have hE1le : Q.Le (invSucc E1) (1 + -θ) := by rw [hE1]; exact q_inv_den_le _ hep
  have hθE : Q.Le θ (1 + -invSucc E1) := Q.le_of_eqv_of_le (show Q.Eqv (θ + invSucc E1 + -invSucc E1) θ by qcv)
    (Q.add_le_add (Q.le_of_le_of_eqv (Q.add_le_add (Q.le_refl θ) hE1le) (show Q.Eqv (θ + (1 + -θ)) 1 by qcv))
      (Q.le_refl _))
  have hσ1lt1 : Q.Lt (σ1 (sLo (sLo3 σ0 M M) M M) M) 1 := Q.lt_trans hσθ hθ1
  have hσ1le1 : Q.Le (σ1 (sLo (sLo3 σ0 M M) M M) M) 1 := Q.le_of_lt hσ1lt1
  -- the lower pieces
  have hsm : Q.Le (sLo (sLo3 σ0 M M) M M) (σ1 (sLo (sLo3 σ0 M M) M M) M) :=
    le_add_of_nonneg_right (Q.add_nonneg (w4_nonneg _) (invSucc_nonneg _))
  have hLs : Q.Le (sLo3 σ0 M M + invSucc M) (sLo (sLo3 σ0 M M) M M) :=
    Q.le_trans (le_add_of_nonneg_right (w4_nonneg _)) (le_add_of_nonneg_right (q_th_nn _))
  have hσ' := sLo3_ge σ0 M
  have hs1 : Q.Le (sLo3 σ0 M M + invSucc M) 1 := Q.le_trans hLs (Q.le_trans hsm hσ1le1)
  have hσ0M : Q.Le (σ0 + invSucc M) (sLo3 σ0 M M + invSucc M) := Q.add_le_add hσ' (Q.le_refl _)
  have hh : Q.Le (invSucc 1) (sLo (sLo3 σ0 M M) M M) :=
    Q.le_trans hhalf (Q.le_trans hσ' (Q.le_trans (le_add_of_nonneg_right (invSucc_nonneg _)) hLs))
  have h3 : Q.Le (sLo (sLo3 σ0 M M) M M) 3 := Q.le_trans hsm (Q.le_trans hσ1le1 (by decide))
  have hj : Q.Le (invSucc 1) (σ0 + invSucc M) := Q.le_trans hhalf (le_add_of_nonneg_right (invSucc_nonneg _))
  have h0 : Q.Le 0 (σ0 + invSucc M) := Q.le_trans (invSucc_nonneg 1) hj
  have h1 : Q.Le (σ0 + invSucc M) 1 := Q.le_trans hσ0M hs1
  have hj' : Q.Le (invSucc 1) (sLo3 σ0 M M + invSucc M) := Q.le_trans hj hσ0M
  have h0' : Q.Le 0 (sLo3 σ0 M M + invSucc M) := Q.le_trans (invSucc_nonneg 1) hj'
  have hm : Q.Le (mq 4 * rho M) 1 := by
    unfold Q.Le mq ofInt rho invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; omega
  have hw1 : Q.Le (mq 4 * rho M + invSucc (32 * M + 31)) 1 := by
    unfold Q.Le mq ofInt rho invSucc; simp only [add_num, add_den, mul_num, mul_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast
    have hM' : ((18 : Nat) : Int) ≤ (M : Int) := Int.ofNat_le.mpr hM18
    have h2 := Int.mul_le_mul_of_nonneg_right hM' (Int.natCast_nonneg M)
    push_cast at hM' h2; iring_nf; iring_nf at h2; omega
  -- `1/ζ ≪ T^ε` and the cover at the shifted edge
  obtain ⟨Cε, hε⟩ := zeta_eps hz (j := 1) hj h0 h1 hm (3 * M + 2)
  obtain ⟨K0, hK0⟩ := zeta_cover (zfhpU_mono hz hσ') (j := 1) hj' h0' hs1 hm
  have hE1pos : 1 ≤ E1 := by rw [hE1]; exact (1 + -θ).den_pos
  have hσc : Q.Lt (σ1 (sLo (sLo3 σ0 M M) M M) M) (cj 0) := Q.lt_trans hσ1lt1 (by unfold cj invSucc; decide)
  have hE1a : Q.Lt (σ1 (sLo (sLo3 σ0 M M) M M) M) (1 + -invSucc E1) := Q.lt_of_lt_of_le hσθ hθE
  have hE1b : Q.Lt (1 + invSucc E1) (cj 0) := by
    unfold cj Q.Lt invSucc; simp only [add_num, add_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; omega
  have hA : ∀ (T : Nat) {s : Cx} {j' S' : Nat} (hs' : ZStrip j' s) (hS' : R.Le (norm s) (R.ofQ (mq S'))),
      R.Le (R.ofQ (sLo (sLo3 σ0 M M) M M)) s.re → R.Le s.re (R.ofQ 2) → R.Le (R.abs s.im) (R.ofQ (mq T)) →
      R.Le (normSq (s + -ofR (R.ofQ 1)))
        (R.ofQ (mq ((Cε + 1) * 2 ^ (Nat.log2 (T + 7) / (3 * M + 2 + 1)))) * normSq (zeta1 j' S' s hs' hS')) :=
    fun T s j' S' hs' hS' hre hre2 hT => R.le_trans (hε T hs' hS'
      (R.le_trans (R.ofQ_le (Q.le_trans (le_add_of_nonneg_right (invSucc_nonneg _)) hLs)) hre) hre2 hT)
      (mq_mono_mul (Nat.mul_le_mul_right _ (Nat.le_succ _)) (nsq_nonneg _))
  exact ⟨_, mb_mono (mu_power' hh h3 K0 hK0 M 0 E1 hσc hw1 hE1a hE1b hσ1le1 M (Cε + 1) (by omega) hA) hsum⟩

/-- The uniform Riemann hypothesis is the uniformly zero-free half-plane `Re s > 1/2`. -/
theorem rhU_zfhpU (h : RiemannHypothesisU) : ZeroFreeHalfPlaneU (R.ofQ (invSucc 1)) := fun m S => by
  obtain ⟨k, hk⟩ := h m S 1
  refine ⟨k, fun j S' s hs hS' hS hre => hk j S' s hs hS' hS ?_ ?_⟩
  · exact R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 1))
      (e2 := .add (.const (invSucc 1)) (.const 0)) fun v => by qr2)) (R.add_le_add (R.le_refl _)
        (R.ofQ_le (invSucc_nonneg m)))) hre
  · refine R.le_trans ?_ (R.le_abs_self' _)
    exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc m))
      (e2 := .add (.add (.const (invSucc 1)) (.const (invSucc m))) (.neg (.const (invSucc 1)))) fun v => by qr2))
      (R.add_le_add hre (R.le_refl _))

/-- **RH ⇒ `M(x) = O(x^{1/2+ε})` for every `ε`.** -/
theorem rh_mertensHalf (h : RiemannHypothesisU) : MertensHalf := fun m => by
  have hz := rhU_zfhpU h
  have hθ : Q.Lt (invSucc 1) (invSucc 1 + invSucc (m + 2)) := by
    unfold Q.Lt invSucc; simp only [add_num, add_den]; push_cast; iring_nf; omega
  have hθ1 : Q.Lt (invSucc 1 + invSucc (m + 2)) 1 := by
    unfold Q.Lt invSucc; simp only [add_num, add_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; iring_nf; omega
  obtain ⟨C, hC⟩ := zfh_mertens hz (Q.le_refl _) hθ hθ1
  exact ⟨C, mb_mono hC (Q.add_le_add (Q.le_refl _) (invSucc_anti (by omega)))⟩

/-- **`M(x) = O(x^{1/2+ε})` for every `ε` is equivalent to the (uniform) Riemann hypothesis.** -/
theorem mertensHalf_iff : MertensHalf ↔ RiemannHypothesisU := ⟨mertensHalf_rhU, rh_mertensHalf⟩

end Cx

end TDLean.Constructive

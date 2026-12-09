import TDLean.Millennium.BSDRVZA4
import TDLean.Millennium.BSDCubeDer2nd3

/-!
# Route T, M1: the instantiation of `T1aTarget` for the cube sums `x³ + y³ = p`, `p ≡ 1 (mod 9)`, choice-free

The hypotheses of `T1aTarget` (`BSDRVZ1`) for `E_p : y² + y = x³ + k`, `4k + 1 = Ec p = −27p²`:

* **modulus** `Q = 3p` (`QX_kD`: `3^{e₃(E)} tcond|E| = 3p`);
* **weight** `λ = lamX E` (`BSDAdelChi1`: `λ(z) = conj χ̃_E(uz) · u`, `uz ≡ 1 mod 3`), the weight of the theta
  transformation `selfDual_sexticX`; periodic mod `3p` (**`cube_lam_per`**, from `SelfDual.per` with `κ = 1`,
  `f = 3p`);
* **table and `K`**: `c = thetaG (chiX E) = 2aₙ` with **`K = 3`** (`circ_lamX`). This settles the `K = 6` vs `3c`
  question: `Σ_{Nz=m} Re λ(z) Tr z = 3 c_θ(m) = 6 aₙ(m)` for `m ≥ 1`, so `K = 6` against `aₙ` is the same identity;
  but `T1aTarget` asks for `K c(m)` at **every** `m`, and `aₙ(0) = mulN _ 0 = 1` while `circ 0 = 0`, so the instance
  must use `c_θ` (`c_θ(0) = 0`), with `K = 3`. The two completed `Λ`'s agree up to the factor `2`
  (**`cube_lam_two`**: `Λ_θ = 2Λ_a`; `Λ` only reads `c(m + 1)`);
* **scale**: `scC p` (`ℓ = log 6p + ½ log(3/128) = log 3p + ½ log(3/32)`, **`cube_scale`**);
* **theta transformation** with root number `+1`: `thetaFE_der2C` (`BSDCubeDer2nd3`).

Results:

* **`t1a_cube`**: `T1aTarget → T1aAgg (scC p) c_θ (3p) (lamX E) 3` for every prime `p ≡ 1 (mod 9)` (given
  `lamX E 0 = 0`);
* **`t1a_cube_lines`**: the same aggregate directly from the per-class inputs `hE`, `hJ` of `t1aAgg_of_linesT`
  (so the cube instance needs nothing beyond those per-class identities);
* **`t1a_cube_aN`**: in the `aₙ` normalisation of the certificates: `π · 6 Λ_a(1) = √3 Σ_{a,b<3p} Re λ(a + bω) Re 𝓔(z_{ab})`;
* **`t1a_E19`**: the instance `p = 19` (`k = −2437`, `Q = 57`), with exactly the `Λ` of `LamD219_der2_apart`
  (`LamPE (scC 19) 1 aₙ(y² + y = x³ − 2437)`).

Numerically (`T1aAgg` with the Lean tables `lamX E` and `c_θ` dumped by `#eval`): at `p = 73` both sides are
`4329.2098564061925…` (difference `0` in double precision, `20736` non-zero classes); at `p = 19` both sides are
`O(10⁻¹³)` against a term mass `√3 Σ |Re λ Re 𝓔| = 3752.68` (the vanishing `Λ_19(1) = 0`).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.RVZ

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Millennium.BSD.SX TDLean.Millennium.BSD.SX.CS
open TDLean.Millennium.BSD.CF (tcS tcS_congr)
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.style.longLine false

/-! ## 1. Linearity in the table from the coefficients `c(m + 1)` only -/

section LinS

variable (sc : ScaleE) (c : Nat → Int) {B : Nat} (hc : CBd c B) (K : Int) (N : Nat) (wt : Nat → Int)
  (cs : Nat → Nat → Int) (Bs : Nat → Nat) (hcs : ∀ i, CBd (cs i) (Bs i))

/-- `hv_lin`, from the coefficients `m ≥ 1`. -/
theorem hv_linS (hK : ∀ m, K * c (m + 1) = tcS (fun i => wt i * cs i (m + 1)) N) (v : Cx) {S : Nat}
    (hS : R.Le (norm v) (R.ofQ (mq S))) (u : R) :
    Eqv (ofZ K * HvPE sc c hc v hS u) (esum (fun i => ofZ (wt i) * HvPE sc (cs i) (hcs i) v hS u) N) := by
  unfold HvPE tsumR
  refine eqv_trans (eqv_symm (dLim_cmul (ofZ K) _ (DBound_cmul (ofZ K) (rpb_dbound (hBP_rpbE sc hc hS) u)))) ?_
  refine eqv_trans (dLim_congr _ (lw_dbound (f := fun r m => hBPE sc (cs r) v m u)
    (fun i => rpb_dbound (hBP_rpbE sc (hcs i) hS) u) (fun i => ofZ (wt i)) N) fun m => ?_)
    (dLim_wesum (f := fun r m => hBPE sc (cs r) v m u) (fun i => rpb_dbound (hBP_rpbE sc (hcs i) hS) u) _ N _)
  show Eqv (ofZ K * (ofZ (c (m + 1)) * thBPE sc v m (R.rpos u)))
    (esum (fun r => ofZ (wt r) * (ofZ (cs r (m + 1)) * thBPE sc v m (R.rpos u))) N)
  refine eqv_trans (eqv_trans (eqv_symm (mul_assoc _ _ _)) (mul_respects (eqv_symm (ofZ_mul _ _)) (eqv_refl _))) ?_
  rw [hK m]
  exact eqv_trans (ofZ_tcS_mul _ _ N) (esum_respects' fun i _ =>
    eqv_trans (mul_respects (ofZ_mul _ _) (eqv_refl _)) (mul_assoc _ _ _))

/-- `iv_lin`, from the coefficients `m ≥ 1`. -/
theorem iv_linS (hK : ∀ m, K * c (m + 1) = tcS (fun i => wt i * cs i (m + 1)) N) (v : Cx) :
    Eqv (ofZ K * IvCPE sc c hc v) (esum (fun i => ofZ (wt i) * IvCPE sc (cs i) (hcs i) v) N) := by
  unfold IvCPE IvPE
  have hU := HvP_locucE sc c hc v (norm_le_cxM v)
  have hD := HvP_rdecayE sc c hc v (norm_le_cxM v)
  have tU : ∀ i, i < N → ∃ ω, LocUC (fun u => ofZ (wt i) * HvPE sc (cs i) (hcs i) v (norm_le_cxM v) u) ω :=
    fun i _ => ⟨_, locuc_cmul _ (HvP_locucE sc (cs i) (hcs i) v (norm_le_cxM v))⟩
  have tD : ∀ i, i < N → ∃ K, RDecay (fun u => ofZ (wt i) * HvPE sc (cs i) (hcs i) v (norm_le_cxM v) u) K :=
    fun i _ => ⟨_, rdecay_cmul' _ (HvP_rdecayE sc (cs i) (hcs i) v (norm_le_cxM v))⟩
  obtain ⟨ω1, h1⟩ := locuc_esum (fun i u => ofZ (wt i) * HvPE sc (cs i) (hcs i) v (norm_le_cxM v) u) N tU
  obtain ⟨K1, d1⟩ := rdecay_esum (fun i u => ofZ (wt i) * HvPE sc (cs i) (hcs i) v (norm_le_cxM v) u) N tD
  refine eqv_trans (eqv_symm (HInt_cmul (ofZ K) hU hD (locuc_cmul _ hU) (rdecay_cmul' _ hD))) ?_
  refine eqv_trans (HInt_congr _ _ h1 d1 fun u => hv_linS sc c hc K N wt cs Bs hcs hK v _ u) ?_
  exact HInt_esum _ _ N tU tD (fun i _ _ _ hU' hD' => HInt_cmul _ (HvP_locucE sc (cs i) (hcs i) v (norm_le_cxM v))
    (HvP_rdecayE sc (cs i) (hcs i) v (norm_le_cxM v)) hU' hD') h1 d1

/-- `lam_lin`, from the coefficients `m ≥ 1`. -/
theorem lam_linS (ε : Int) (hK : ∀ m, K * c (m + 1) = tcS (fun i => wt i * cs i (m + 1)) N) (w : Cx) :
    Eqv (ofZ K * LamPE sc ε c hc w) (esum (fun i => ofZ (wt i) * LamPE sc ε (cs i) (hcs i) w) N) := by
  have e1 := iv_linS sc c hc K N wt cs Bs hcs hK w
  have e2 := iv_linS sc c hc K N wt cs Bs hcs hK (MCx.two + -w)
  have e3 := esum_plus (fun i => ofZ (wt i) * IvCPE sc (cs i) (hcs i) w)
    (fun i => ofZ ε * (ofZ (wt i) * IvCPE sc (cs i) (hcs i) (MCx.two + -w))) N
  have e4 := esum_smul (ofZ ε) (fun i => ofZ (wt i) * IvCPE sc (cs i) (hcs i) (MCx.two + -w)) N
  refine eqv_trans (lam_alg1 _ _ _ _) (eqv_trans (add_respects e1 (mul_respects (eqv_refl _) e2)) ?_)
  refine eqv_trans (add_respects (eqv_refl _) (eqv_symm e4)) (eqv_trans (eqv_symm e3) ?_)
  exact esum_respects' fun i _ => lam_alg2 _ _ _ _

end LinS

/-- **`Λ_c = 2Λ_a`** whenever `c(m + 1) = 2a(m + 1)`. -/
theorem lam_two (sc : ScaleE) (ε : Int) {c a : ℕ → ℤ} (h : ∀ m, c (m + 1) = 2 * a (m + 1)) {B B' : ℕ}
    (hc : CBd c B) (ha : CBd a B') (w : Cx) : Eqv (LamPE sc ε c hc w) (ofZ 2 * LamPE sc ε a ha w) := by
  have e := lam_linS sc c hc 1 1 (fun _ => 2) (fun _ => a) (fun _ => B') (fun _ => ha) ε
    (fun m => by rw [h m]; show _ = 0 + _; rw [Int.one_mul, Int.zero_add]) w
  refine eqv_trans (eqv_symm (one_mul_eqv _)) (eqv_trans e ?_)
  exact zero_add' _

/-! ## 2. The scale -/

theorem t1_l31 : R.Eqv (R.lnat 31) (R.lnat 1 + R.lnat 1 + R.lnat 1 + R.lnat 1 + R.lnat 1) := by
  have h3 : R.Eqv (R.lnat 3) (R.lnat 1 + R.lnat 1) := R.eqv_symm (lnat_add 1 1)
  have h7 : R.Eqv (R.lnat 7) (R.lnat 1 + R.lnat 1 + R.lnat 1) :=
    R.eqv_trans (R.eqv_symm (lnat_add 3 1)) (R.add_respects h3 (R.eqv_refl _))
  have h15 : R.Eqv (R.lnat 15) (R.lnat 1 + R.lnat 1 + R.lnat 1 + R.lnat 1) :=
    R.eqv_trans (R.eqv_symm (lnat_add 7 1)) (R.add_respects h7 (R.eqv_refl _))
  exact R.eqv_trans (R.eqv_symm (lnat_add 15 1)) (R.add_respects h15 (R.eqv_refl _))

/-- **The scale of `T1aTarget` at `Q = 3p`**: `ℓ(scC p) = log 6p + ½ log(3/128) = log 3p + ½ log(3/32)`. -/
theorem cube_scale {p : ℕ} (h5 : 5 ≤ p) :
    R.Eqv (scC p h5).ℓ (R.lnat (p * 3 - 1) + R.ofQ (invSucc 1) * (R.lnat 2 + -R.lnat 31)) := by
  refine R.eqv_trans (AD.ellC_eq (p := p) (by omega)) ?_
  refine R.eqv_trans (R.add_respects (SXT.lnat_2M (M := p * 3) (by omega))
    (R.mul_respects (R.eqv_refl _) (R.add_respects (R.eqv_refl _) (R.neg_respects lnat_127)))) ?_
  refine R.eqv_trans ?_ (R.add_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _)
    (R.add_respects (R.eqv_refl _) (R.neg_respects (R.eqv_symm t1_l31)))))
  exact RE.eqv [R.lnat (p * 3 - 1), R.lnat 1, R.lnat 2]
    (e1 := .add (.add (.var 1) (.var 0)) (.mul (.const (invSucc 1)) (.add (.var 2) (.neg (.mul (.const (mq 7)) (.var 1))))))
    (e2 := .add (.var 0) (.mul (.const (invSucc 1)) (.add (.var 2)
      (.neg (.add (.add (.add (.add (.var 1) (.var 1)) (.var 1)) (.var 1)) (.var 1))))))
    fun v => by qrv

/-! ## 3. The weight: periodicity mod `3p` -/

section Cube

variable {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p) {k : ℤ} (hk : 4 * k + 1 = Ec p)

theorem natW_mul (Q : ℕ) (x y : ℤ) : ((Q : ℕ) : ZW) * ⟨x, y⟩ = ⟨(Q : ℤ) * x, (Q : ℤ) * y⟩ := by
  refine ZW.ext ?_ ?_ <;> simp only [ZW.re_mul, ZW.im_mul, ZW.re_natCast, ZW.im_natCast] <;> ring

include hp h5 hk in
/-- **`λ = lamX E` is periodic mod `3p`** (`p ≡ 1 (mod 9)`): from `SelfDual.per` with `κ = 1`, `f = 3p`. -/
theorem cube_lam_per (h9 : p % 9 = 1) (z : ZW) :
    AD.lamX (4 * k + 1) z = AD.lamX (4 * k + 1) ⟨z.re % ((p * 3 : ℕ) : ℤ), z.im % ((p * 3 : ℕ) : ℤ)⟩ := by
  have hE : (4 * k + 1) ≠ 0 := by omega
  obtain ⟨ε, -, -, S⟩ := AD.selfDual_sexticX (E := 4 * k + 1) (by omega) (AD.sf6_kD hp h5 hk) (AD.loc3Xi hE)
  have hk3 : AD.k3X (4 * k + 1) = false := by
    cases h : AD.k3X (4 * k + 1)
    · rfl
    · exact absurd ((AD.k3X_kD hp h5 hk).1 h) (by omega)
  have hκ : (AD.loc3Xi hE).B3.κ = 1 := by
    show (AD.loc3X _ hE).κ = 1
    rw [AD.loc3X_κk, hk3]
    rfl
  have hQ : 3 ^ (AD.loc3Xi hE).e3 * AD.tcond (4 * k + 1).natAbs = p * 3 := AD.QX_kD hp h5 hk
  have hf := S.hκf
  rw [hκ, one_mul, hQ] at hf
  have e := S.per ⟨z.re % ((p * 3 : ℕ) : ℤ), z.im % ((p * 3 : ℕ) : ℤ)⟩ ⟨z.re / ((p * 3 : ℕ) : ℤ), z.im / ((p * 3 : ℕ) : ℤ)⟩
  rw [hf, natW_mul] at e
  rw [← e]
  congr 1
  refine ZW.ext ?_ ?_ <;> simp only [ZW.re_add, ZW.im_add] <;> exact (Int.emod_add_mul_ediv _ _).symm

/-! ## 4. The instance -/

include hp h5 hk in
/-- **`T1aTarget` at the cube sum `x³ + y³ = p`**, `p ≡ 1 (mod 9)`: `Q = 3p`, `λ = lamX E`, `c = c_θ = 2aₙ`,
`K = 3`, scale `scC p`. -/
theorem t1a_cube (T : T1aTarget) (h9 : p % 9 = 1) (h0 : AD.lamX (4 * k + 1) 0 = 0) :
    T1aAgg (scC p h5) (thetaG (chiX (4 * k + 1))) (SXT.tX_bd k) (p * 3) (AD.lamX (4 * k + 1)) 3 :=
  T (p * 3) (by omega) (scC p h5) (cube_scale h5) (AD.lamX (4 * k + 1)) (cube_lam_per hp h5 hk h9) h0 3 _
    (SXT.tX_bd k) (AD.circ_lamX _ (by omega)) (AD.thetaFE_der2C hp h5 hk h9)

include hp h5 hk in
/-- **The cube instance from the per-class identities** of `t1aAgg_of_linesT` (`hE`: `E a b = 𝓔(z_{ab})`; `hJ`:
`π J_{ab} = √3 Re E a b`, `J_{ab}` the whole-line class integral), for every class with `λ ≠ 0`. -/
theorem t1a_cube_lines (h9 : p % 9 = 1) (E : Nat → Nat → Cx)
    (hE : ∀ a b, a < p * 3 → b < p * 3 → AD.lamX (4 * k + 1) ⟨(a : ℤ), (b : ℤ)⟩ ≠ 0 → IsEcal (p * 3) a b (E a b))
    (hJ : ∀ a b, a < p * 3 → b < p * 3 → AD.lamX (4 * k + 1) ⟨(a : ℤ), (b : ℤ)⟩ ≠ 0 →
      Eqv (piC * JlinePE (scC p h5) (clsT (p * 3) a b) (clsT_bd (by omega) a b)
        (clsLeft (scC p h5) (scDual (scC p h5) (p * 3) (ell_le_2Q (cube_scale h5))) (by omega) a b (R.eqv_refl _)))
        (ofR s3 * ofR (E a b).re)) :
    T1aAgg (scC p h5) (thetaG (chiX (4 * k + 1))) (SXT.tX_bd k) (p * 3) (AD.lamX (4 * k + 1)) 3 :=
  t1aAgg_of_linesT (scC p h5) (by omega) (cube_scale h5) (AD.lamX (4 * k + 1)) (cube_lam_per hp h5 hk h9) 3 _
    (SXT.tX_bd k) (AD.circ_lamX _ (by omega)) (AD.thetaFE_der2C hp h5 hk h9) E hE hJ

/-- `Λ_θ = 2Λ_a` for `y² + y = x³ + k`. -/
theorem cube_lam_two {B : ℕ} (hb : CBd (CF.aN (SX.WXc k)) B) (sc : ScaleE) (ε : ℤ) (w : Cx) :
    Eqv (LamPE sc ε (thetaG (chiX (4 * k + 1))) (SXT.tX_bd k) w) (ofZ 2 * LamPE sc ε (CF.aN (SX.WXc k)) hb w) :=
  lam_two sc ε (fun m => (SXT.L_WX_cont k).1 m) (SXT.tX_bd k) hb w

theorem t1_alg32 (P L : Cx) : Eqv (P * (ofZ 3 * (ofZ 2 * L))) (P * (ofZ 6 * L)) :=
  mul_respects (eqv_refl _) (eqv_trans (eqv_symm (mul_assoc _ _ _))
    (mul_respects (eqv_symm (ofZ_mul 3 2)) (eqv_refl _)))

/-- **The aggregate in the `aₙ` normalisation**: `T1aAgg … 3` for `c_θ` is
`π · 6 Λ_a(1) = √3 Σ_{a,b<3p} Re λ(a + bω) · Re E a b`, with `Λ_a = LamPE (scC p) 1 aₙ` (the `Λ` of the
certificates `BSDCubeDer2nd<p>`). -/
theorem t1a_aN_of_agg {B : ℕ} (hb : CBd (CF.aN (SX.WXc k)) B)
    (A : T1aAgg (scC p h5) (thetaG (chiX (4 * k + 1))) (SXT.tX_bd k) (p * 3) (AD.lamX (4 * k + 1)) 3) :
    ∃ E : ℕ → ℕ → Cx,
      (∀ a b, a < p * 3 → b < p * 3 → AD.lamX (4 * k + 1) ⟨(a : ℤ), (b : ℤ)⟩ ≠ 0 → IsEcal (p * 3) a b (E a b)) ∧
      Cx.Eqv (piC * (ofZ 6 * LamPE (scC p h5) 1 (CF.aN (SX.WXc k)) hb oneB))
        (ofR s3 * TDLean.Millennium.BSD.QG.bsum (p * 3)
          (fun (a b : ℕ) => ofZ (AD.lamX (4 * k + 1) ⟨(a : ℤ), (b : ℤ)⟩).re * ofR (E a b).re)) := by
  obtain ⟨E, hE, hA⟩ := A
  refine ⟨E, hE, eqv_trans ?_ hA⟩
  refine eqv_trans (eqv_symm (t1_alg32 _ _)) (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) ?_))
  exact eqv_symm (cube_lam_two hb _ 1 oneB)

include hp hk in
/-- **`T1aTarget → (π · 6 Λ_a(1) = √3 Σ Re λ · Re 𝓔)`** for `x³ + y³ = p`, `p ≡ 1 (mod 9)`. -/
theorem t1a_cube_aN (T : T1aTarget) (h9 : p % 9 = 1) (h0 : AD.lamX (4 * k + 1) 0 = 0) {B : ℕ}
    (hb : CBd (CF.aN (SX.WXc k)) B) :
    ∃ E : ℕ → ℕ → Cx,
      (∀ a b, a < p * 3 → b < p * 3 → AD.lamX (4 * k + 1) ⟨(a : ℤ), (b : ℤ)⟩ ≠ 0 → IsEcal (p * 3) a b (E a b)) ∧
      Cx.Eqv (piC * (ofZ 6 * LamPE (scC p h5) 1 (CF.aN (SX.WXc k)) hb oneB))
        (ofR s3 * TDLean.Millennium.BSD.QG.bsum (p * 3)
          (fun (a b : ℕ) => ofZ (AD.lamX (4 * k + 1) ⟨(a : ℤ), (b : ℤ)⟩).re * ofR (E a b).re)) :=
  t1a_aN_of_agg h5 hb (t1a_cube hp h5 hk T h9 h0)

end Cube

/-! ## 5. `p = 19` -/

theorem isPrime19T : IsPrime 19 := ⟨by decide, fun d hd => by
  have h := Nat.le_of_dvd (by decide) hd
  interval_cases d <;> first | (left; rfl) | (right; rfl) | exact absurd hd (by decide)⟩

theorem h5T19 : 5 ≤ 19 := by decide

theorem hkT19 : 4 * (-2437 : ℤ) + 1 = Ec 19 := by decide

/-- `λ(0) = 0` for `E = −27·19²`. -/
theorem lam0T19 : AD.lamX (4 * (-2437) + 1) 0 = 0 := by decide +kernel

/-- **`x³ + y³ = 19`**: `T1aTarget` gives `π · 6 Λ_19(1) = √3 Σ_{a,b<57} Re λ(a + bω) Re 𝓔(z_{ab})` with
`Λ_19 = LamPE (scC 19) 1 aₙ(y² + y = x³ − 2437)` (the `Λ` of `LamD219_der2_apart`), `λ = lamX (−9747)`. -/
theorem t1a_E19 (T : T1aTarget) {B : ℕ} (hb : CBd (CF.aN (SX.WXc (-2437))) B) :
    ∃ E : ℕ → ℕ → Cx,
      (∀ a b : ℕ, a < 19 * 3 → b < 19 * 3 → AD.lamX (4 * (-2437) + 1) ⟨(a : ℤ), (b : ℤ)⟩ ≠ 0 →
        IsEcal (19 * 3) a b (E a b)) ∧
      Cx.Eqv (piC * (ofZ 6 * LamPE (scC 19 h5T19) 1 (CF.aN (SX.WXc (-2437))) hb oneB))
        (ofR s3 * TDLean.Millennium.BSD.QG.bsum (19 * 3)
          (fun (a b : ℕ) => ofZ (AD.lamX (4 * (-2437) + 1) ⟨(a : ℤ), (b : ℤ)⟩).re * ofR (E a b).re)) :=
  t1a_cube_aN isPrime19T h5T19 hkT19 T (by decide) lam0T19 hb

end TDLean.Millennium.BSD.RVZ
-- guards --

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hv_linS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms hv_linS

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.iv_linS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms iv_linS

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.lam_linS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lam_linS

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.lam_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lam_two

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.t1_l31' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms t1_l31

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.cube_scale' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cube_scale

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.natW_mul' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms natW_mul

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.cube_lam_per' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cube_lam_per

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.t1a_cube' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms t1a_cube

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.t1a_cube_lines' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms t1a_cube_lines

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.cube_lam_two' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cube_lam_two

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.t1_alg32' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms t1_alg32

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.t1a_aN_of_agg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms t1a_aN_of_agg

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.t1a_cube_aN' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms t1a_cube_aN

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.isPrime19T' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms isPrime19T

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.h5T19' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms h5T19

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.hkT19' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms hkT19

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.lam0T19' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lam0T19

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.t1a_E19' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms t1a_E19

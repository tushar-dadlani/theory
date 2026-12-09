import TDLean.Millennium.BSDRVZA2
import TDLean.Millennium.BSDSTheta2

/-!
# Route T, M1 (a1): the class theta transformation in two-table form, and the left half-line integrand of every
class table, choice-free

* **`cls_feq`** (the `ℤ[ω]` class transformation, two-table form, the per-class analogue of
  `BSDQTheta1.PhiU_feq`): for the class table `c_g = clsT Q a b` and `N = 8Q`,

      Φ_{c_g}(−u − log 2Q) = e^{2u} Σ_{k,l<N} κ_{kl} Φ_{c'_{kl}}(u − log 3Q),

  with `κ = SXT.kapS Q (N−1) T_g` (the additive-character transform of the class table `T_g = TL (lamI Q a b)`) and
  the dual tables `c'_{kl} = SXT.csS N k l`. It is `SXT.PhiS_feq` for the table `T_g` (`|T_g| ≤ 1`), with the
  primal identification `c_g(m) = cUK 0 2 N T_g (4m)` (`BSDAdelFE2.cUK_TL_circ`, `BSDRVZA1.clsT_circ`).
* **`clsLeft`**: hence, at a second scale `sc'` with `ℓ' = log 2Q + log 3Q − ℓ`, the left integrand
  `e^{−u} Ψ_{c_g}(−u)` equals `Σ_{k,l} (D κ_{kl}) H'_{kl}(u)` for `u ≥ 0`, `D = e^{2(ℓ − log 2Q)}`,
  `H'_{kl}(u) = e^{u} Φ_{c'_{kl}}(u − ℓ')` (`HvPE sc' c'_{kl} 1`), which is locally uniformly continuous and decays:
  a `ClsLeft` package for every class (no hypothesis).
* **`jline_two_table`**: the whole-line class integral in two-table form,
  `∫_ℝ eᵘ Ψ_{c_g}(u) du = I_{c_g}(1) + Σ_{k,l} D κ_{kl} I'_{c'_{kl}}(1)`.
* **`t1aAgg_of_lines'`**: `T1aAgg` from the per-class whole-line identities, the left integrands supplied by
  `clsLeft`.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.RVZ

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Millennium.BSD.SX TDLean.Millennium.BSD.SX.CS

set_option linter.style.longLine false

/-! ## 1. Explicit moduli for finite sums -/

/-- The local-uniform-continuity modulus of `Σ_{i<N} F_i`. -/
def esumMod (ω : Nat → Nat → Nat → Nat) : Nat → Nat → Nat → Nat
  | 0 => fun _ _ => 0
  | N + 1 => fun A k => esumMod ω N A (2 * k + 1) + ω N A (2 * k + 1)

/-- The decay constant of `Σ_{i<N} F_i`. -/
def esumKd (K : Nat → Nat) : Nat → Nat
  | 0 => 0
  | N + 1 => esumKd K N + K N

theorem locuc_esumE (F : Nat → R → Cx) (ω : Nat → Nat → Nat → Nat) (h : ∀ i, LocUC (F i) (ω i)) :
    ∀ N, LocUC (fun u => esum (fun i => F i u) N) (esumMod ω N)
  | 0 => fun _ k _ _ _ _ _ => zero_sub_small k
  | N + 1 => locuc_add (locuc_esumE F ω h N) (h N)

theorem rdecay_esumE (F : Nat → R → Cx) (K : Nat → Nat) (h : ∀ i, RDecay (F i) (K i)) :
    ∀ N, RDecay (fun u => esum (fun i => F i u) N) (esumKd K N)
  | 0 => fun n _ _ => zero_le_r2 n
  | N + 1 => rdecay_add (rdecay_esumE F K h N) (h N)

/-! ## 2. The class transformation -/

/-- **The class theta transformation, two-table form**: `Φ_{c_g}(−u − log 2Q) = e^{2u} Σ_{k,l<8Q} κ_{kl} Φ_{c'_{kl}}(u − log 3Q)`. -/
theorem cls_feq {Q : ℕ} (hQ : 0 < Q) (a b : ℕ) (u : R) :
    Eqv (MCx.Phi (clsT Q a b) (clsT_bd hQ a b) (-u + -R.lnat (2 * Q - 1)))
      (exp (ofR (R.ofQ (mq 2) * u)) * esum (fun k => esum (fun l => SXT.kapS Q (Q * 2 * 4 - 1) (AD.TL (lamI Q a b)) k l *
        MCx.Phi (SXT.csS (Q * 2 * 4 - 1 + 1) k l) (SXT.csS_bd (Nat.succ_pos _) k l) (u + -R.lnat (3 * Q - 1)))
          (Q * 2 * 4 - 1 + 1)) (Q * 2 * 4 - 1 + 1)) := by
  have hN : Q * 2 * 4 - 1 + 1 = Q * 2 * 4 := by omega
  exact SXT.PhiS_feq (M := Q) (P := Q * 2 * 4 - 1) hQ (by omega) (T := AD.TL (lamI Q a b))
    (fun r _ s _ => TLI_bd Q a b r s) (c := clsT Q a b)
    (fun m => by
      rw [hN, AD.cUK_TL_circ (Q := Q) (lam := lamI Q a b) hQ (fun hz => lamI_per Q a b hz) (by decide) (m + 1),
        clsT_circ])
    (fun n hn => by rw [hN]; exact AD.cUK_TL_off (Q := Q) (lam := lamI Q a b) hQ (fun hz => lamI_per Q a b hz) n hn)
    (clsT_bd hQ a b) u

/-! ## 3. The left integrand of a class table -/

section Left

variable (sc sc' : ScaleE) {Q : ℕ} (hQ : 0 < Q) (a b : ℕ)

/-- `D = e^{2(ℓ − log 2Q)}`. -/
abbrev clsD (Q : ℕ) : Cx := exp (ofR (R.ofQ (mq 2) * (sc.ℓ + -R.lnat (2 * Q - 1))))

/-- The dual coefficient `D κ_{kl}`. -/
abbrev clsW (k l : ℕ) : Cx := clsD sc Q * SXT.kapS Q (Q * 2 * 4 - 1) (AD.TL (lamI Q a b)) k l

/-- `H'_{kl}(u) = e^{u⁺} Φ_{c'_{kl}}(u⁺ − ℓ')`. -/
abbrev clsH (k l : ℕ) (u : R) : Cx :=
  HvPE sc' (SXT.csS (Q * 2 * 4 - 1 + 1) k l) (SXT.csS_bd (Nat.succ_pos _) k l) oneB (norm_le_cxM oneB) u

/-- The left integrand `Σ_{k,l} D κ_{kl} H'_{kl}(u)`. -/
abbrev clsF (u : R) : Cx :=
  esum (fun k => esum (fun l => clsW sc a b (Q := Q) k l * clsH sc' (Q := Q) k l u) (Q * 2 * 4 - 1 + 1)) (Q * 2 * 4 - 1 + 1)

theorem rvl_exp_alg2 (u d : R) :
    Eqv (-(ofR u) + ofR (R.ofQ (mq 2) * (u + d))) (oneB * ofR u + ofR (R.ofQ (mq 2) * d)) :=
  ⟨RE.eqv [u, d] (e1 := .add (.neg (.var 0)) (.mul (.const (mq 2)) (.add (.var 0) (.var 1))))
      (e2 := .add (.add (.mul (.const (mq 1)) (.var 0)) (.neg (.mul (.const 0) (.const 0))))
        (.mul (.const (mq 2)) (.var 1))) fun v => by qrv,
   RE.eqv [u, d] (e1 := .add (.neg (.const 0)) (.const 0))
      (e2 := .add (.add (.mul (.const (mq 1)) (.const 0)) (.mul (.const 0) (.var 0))) (.const 0)) fun v => by qrv⟩

theorem rvl_shift1 (u l L2 : R) : R.Eqv (-u + -l) (-(u + (l + -L2)) + -L2) :=
  RE.eqv [u, l, L2] (e1 := .add (.neg (.var 0)) (.neg (.var 1)))
    (e2 := .add (.neg (.add (.var 0) (.add (.var 1) (.neg (.var 2))))) (.neg (.var 2))) fun v => by qrv

theorem rvl_shift2 (u l L2 L3 : R) : R.Eqv (u + (l + -L2) + -L3) (u + -(L2 + L3 + -l)) :=
  RE.eqv [u, l, L2, L3] (e1 := .add (.add (.var 0) (.add (.var 1) (.neg (.var 2)))) (.neg (.var 3)))
    (e2 := .add (.var 0) (.neg (.add (.add (.var 2) (.var 3)) (.neg (.var 1))))) fun v => by qrv

theorem rvl_rearr3 (Em E2 Eu Dd S : Cx) (h : Eqv (Em * E2) (Eu * Dd)) :
    Eqv (Em * (E2 * S)) (Dd * (Eu * S)) :=
  eqv_trans (eqv_symm (mul_assoc _ _ _)) (eqv_trans (mul_respects h (eqv_refl _))
    (CE.eqv [Eu, Dd, S] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2)))
      (fun _ => by cering) (fun _ => by cering)))

theorem rvl_rearr4 (Dd k E P : Cx) : Eqv (Dd * (E * (k * P))) ((Dd * k) * (E * P)) :=
  CE.eqv [Dd, k, E, P] (e1 := .mul (.var 0) (.mul (.var 2) (.mul (.var 1) (.var 3))))
    (e2 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3))) (fun _ => by cering) (fun _ => by cering)

/-- **The left integrand of a class table** in two-table form: for `u ≥ 0`, `e^{−u} Ψ_{c_g}(−u) = Σ_{k,l} D κ_{kl} H'_{kl}(u)`. -/
theorem clsF_eq (hsc' : R.Eqv sc'.ℓ (R.lnat (2 * Q - 1) + R.lnat (3 * Q - 1) + -sc.ℓ)) {u : R}
    (hu : R.Le (R.ofQ 0) u) :
    Eqv (clsF sc sc' (Q := Q) a b u) (exp (-(ofR u)) * MCx.Phi (clsT Q a b) (clsT_bd hQ a b) (-u + -sc.ℓ)) := by
  refine eqv_symm ?_
  refine eqv_trans (mul_respects (eqv_refl _) (MCx.Phi_respects _ _ (rvl_shift1 u sc.ℓ (R.lnat (2 * Q - 1))))) ?_
  refine eqv_trans (mul_respects (eqv_refl _) (cls_feq hQ a b _)) ?_
  refine eqv_trans (rvl_rearr3 _ _ (exp (oneB * ofR u)) (clsD sc Q) _ (eqv_trans (eqv_symm (exp_add _ _))
    (eqv_trans (exp_respects (rvl_exp_alg2 u _)) (exp_add _ _)))) ?_
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans (mul_esum' _ _ _) (esum_respects' fun k _ =>
    mul_esum' _ _ _))) ?_
  refine eqv_trans (eqv_trans (mul_esum' _ _ _) (esum_respects' fun k _ => mul_esum' _ _ _)) ?_
  refine esum_respects' fun k _ => esum_respects' fun l _ => ?_
  refine eqv_trans (rvl_rearr4 _ _ _ _) (mul_respects (eqv_refl _) ?_)
  refine eqv_symm (eqv_trans (HvP_splitE sc' (SXT.csS_bd (Nat.succ_pos _) k l) oneB (norm_le_cxM oneB) hu)
    (mul_respects (eqv_refl _) ?_))
  exact MCx.Phi_respects _ _ (R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects hsc'))
    (R.eqv_symm (rvl_shift2 u sc.ℓ _ _)))

/-- **The left half-line package of every class table** (from the class transformation). -/
def clsLeft (hsc' : R.Eqv sc'.ℓ (R.lnat (2 * Q - 1) + R.lnat (3 * Q - 1) + -sc.ℓ)) :
    ClsLeft sc (clsT Q a b) (clsT_bd hQ a b) :=
  ⟨clsF sc sc' (Q := Q) a b, _, _,
    locuc_esumE _ _ (fun k => locuc_esumE _ _ (fun l => locuc_cmul (clsW sc a b (Q := Q) k l)
      (HvP_locucE sc' _ (SXT.csS_bd (Nat.succ_pos _) k l) oneB (norm_le_cxM oneB))) _) _,
    rdecay_esumE _ _ (fun k => rdecay_esumE _ _ (fun l => rdecay_cmul' (clsW sc a b (Q := Q) k l)
      (HvP_rdecayE sc' _ (SXT.csS_bd (Nat.succ_pos _) k l) oneB (norm_le_cxM oneB))) _) _,
    fun _ hu => clsF_eq sc sc' hQ a b hsc' hu⟩

/-- **The whole-line class integral in two-table form**:
`∫_ℝ eᵘ Ψ_{c_g}(u) du = I_{c_g}(1) + Σ_{k,l<8Q} D κ_{kl} I'_{c'_{kl}}(1)` (`I'` at the scale `sc'`). -/
theorem jline_two_table (hsc' : R.Eqv sc'.ℓ (R.lnat (2 * Q - 1) + R.lnat (3 * Q - 1) + -sc.ℓ)) :
    Eqv (JlinePE sc (clsT Q a b) (clsT_bd hQ a b) (clsLeft sc sc' hQ a b hsc'))
      (IvCPE sc (clsT Q a b) (clsT_bd hQ a b) oneB +
        esum (fun k => esum (fun l => clsW sc a b (Q := Q) k l *
          IvCPE sc' (SXT.csS (Q * 2 * 4 - 1 + 1) k l) (SXT.csS_bd (Nat.succ_pos _) k l) oneB)
            (Q * 2 * 4 - 1 + 1)) (Q * 2 * 4 - 1 + 1)) := by
  refine add_respects (eqv_refl _) ?_
  unfold ClsLeft.val clsLeft
  exact HInt_esum _ _ _ (fun k _ => ⟨_, locuc_esumE _ _ (fun l => locuc_cmul (clsW sc a b (Q := Q) k l)
      (HvP_locucE sc' _ (SXT.csS_bd (Nat.succ_pos _) k l) oneB (norm_le_cxM oneB))) _⟩)
    (fun k _ => ⟨_, rdecay_esumE _ _ (fun l => rdecay_cmul' (clsW sc a b (Q := Q) k l)
      (HvP_rdecayE sc' _ (SXT.csS_bd (Nat.succ_pos _) k l) oneB (norm_le_cxM oneB))) _⟩)
    (fun k _ _ _ hU hD => HInt_esum _ _ _
      (fun l _ => ⟨_, locuc_cmul (clsW sc a b (Q := Q) k l)
        (HvP_locucE sc' _ (SXT.csS_bd (Nat.succ_pos _) k l) oneB (norm_le_cxM oneB))⟩)
      (fun l _ => ⟨_, rdecay_cmul' (clsW sc a b (Q := Q) k l)
        (HvP_rdecayE sc' _ (SXT.csS_bd (Nat.succ_pos _) k l) oneB (norm_le_cxM oneB))⟩)
      (fun l _ _ _ hU' hD' => HInt_cmul _ (HvP_locucE sc' _ (SXT.csS_bd (Nat.succ_pos _) k l) oneB (norm_le_cxM oneB))
        (HvP_rdecayE sc' _ (SXT.csS_bd (Nat.succ_pos _) k l) oneB (norm_le_cxM oneB)) hU' hD') hU hD) _ _

end Left

/-! ## 4. `T1aAgg` from the whole-line class identities, no left-integrand hypothesis -/

/-- **`T1aAgg` from the per-class whole-line identities** `π ∫_ℝ eᵘ Ψ_{c_{ab}}(u) du = √3 Re 𝓔(z_{ab})`, with the left
integrands from the class transformation (`clsLeft`) at a scale `sc'` with `ℓ' = log 2Q + log 3Q − ℓ`. -/
theorem t1aAgg_of_lines' (sc sc' : ScaleE) (c : Nat → Int) {B : Nat} (hc : CBd c B) (K : Int) {Q : Nat} (hQ : 0 < Q)
    (hsc' : R.Eqv sc'.ℓ (R.lnat (2 * Q - 1) + R.lnat (3 * Q - 1) + -sc.ℓ))
    (lam : ZW → ZW) (hlam : ∀ z : ZW, lam z = lam ⟨z.re % (Q : ℤ), z.im % (Q : ℤ)⟩)
    (hcirc : ∀ m, CS.circ m (fun z => (lam z).re * trW z) = K * c m) (hΨ : ThetaFEPE sc 1 c hc)
    (E : Nat → Nat → Cx)
    (hE : ∀ a b, a < Q → b < Q → lam ⟨(a : ℤ), (b : ℤ)⟩ ≠ 0 → IsEcal Q a b (E a b))
    (hJ : ∀ a b, a < Q → b < Q → lam ⟨(a : ℤ), (b : ℤ)⟩ ≠ 0 →
      Eqv (piC * JlinePE sc (clsT Q a b) (clsT_bd hQ a b) (clsLeft sc sc' hQ a b hsc')) (ofR s3 * ofR (E a b).re)) :
    T1aAgg sc c hc Q lam K :=
  t1aAgg_of_lines sc c hc K hQ lam hlam hcirc hΨ (fun a b => clsLeft sc sc' hQ a b hsc') E hE hJ

end TDLean.Millennium.BSD.RVZ
-- guards --

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.locuc_esumE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms locuc_esumE

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rdecay_esumE' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rdecay_esumE

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.cls_feq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms cls_feq

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.clsF_eq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clsF_eq

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.clsLeft' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms clsLeft

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.jline_two_table' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms jline_two_table

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.t1aAgg_of_lines'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms t1aAgg_of_lines'

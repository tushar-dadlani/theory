/-
  TDLean.PureReal.CExpLogD308 -- **H153: `e^{∫_a^b γ'/γ} γ(a) = γ(b)`, with no axioms at all** (the parts of
  `TDLean.Constructive.CxExpLog` the height-308 chain uses for the integrality of winding numbers).

  * `C.HasDerivI`: a derivative along a rational interval; `C.int_dev`: `‖∫_t^{t'} g − g(t)(t' − t)‖ ≤ 2(t' − t)/(K+1)`
    below the modulus; **the local step** `C.lstep`: `‖γ(t') − e^{∫_t^{t'} γ'/γ} γ(t)‖ ≤ Δ(1 + 2B)/(K+1) + O(Δ²)`.
  * The partition `t_k = a + min(k, N+1) Δ` (`C.ptk`, with `C.nmin` decided by `if`, since the core lemmas on
    `Nat.min` depend on `propext`), its pieces `C.piece`, their sums (`C.piece_sum`), and the telescoping
    `D_k = e^{−∫_{t_0}^{t_k} γ'/γ} γ(t_k)` (`C.D_step`, `C.D_tele`, `C.exp_ld_approx`).
  * **`C.exp_logderiv`**: for a path with a uniform derivative, bounded away from `0`,
    `e^{∫_a^b γ'/γ} γ(a) = γ(b)`. All index inequalities are proved without `omega`.

  Guards: `TDLean/Audit/PureRealWave193.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CWindPt308
import TDLean.PureReal.CZetaDeriv
import TDLean.PureReal.CGammaScale
import TDLean.PureReal.CRealPow
import TDLean.PureReal.CIdentity2
import TDLean.PureReal.CLine
import TDLean.PureReal.CStripH
import TDLean.PureReal.CTheta2
import TDLean.PureReal.CBeta

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-- **A derivative along the rational interval `[a, b]`.** -/
def HasDerivI (γ γ' : R → C) (a b : Q) (ω : Nat → Nat) : Prop :=
  ∀ k (t t' : Q), Q.Le a t → Q.Le t t' → Q.Le t' b → Q.Le (t' + -t) (invSucc (ω k)) →
    R.Le (n1 (γ (R.ofQ t') + -γ (R.ofQ t) + -(γ' (R.ofQ t) * ofR (R.ofQ t' + -R.ofQ t))))
      (R.ofQ (invSucc k) * R.abs (R.ofQ t' + -R.ofQ t))

theorem cd_alg0 (t : Q) : Q.Eqv 0 (t + -t) := by pring

theorem clamp_dev {t t' : Q} (htt : Q.Le t t') (y : R) :
    R.Le (R.abs (R.clampQ t t' y + -R.ofQ t)) (R.ofQ (t' + -t)) := by
  have h0 : R.Le (R.ofQ 0) (R.clampQ t t' y + -R.ofQ t) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const t) (.neg (.const t)))
      fun _ => cd_alg0 t)) (R.add_le_add (R.clampQ_lo t t' y) (R.le_refl _))
  exact R.le_of_eqv_of_le (R.abs_of_nonneg' h0) (R.le_trans (R.add_le_add (R.clampQ_hi htt y)
    (R.le_refl _)) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const t') (.neg (.const t))) (e2 := .const (t' + -t))
      fun _ => Q.eqv_refl' _)))

/-- **`‖∫_t^{t'} g − g(t)(t' − t)‖ ≤ 2(t' − t)/(K+1)`** for `t' − t` below the modulus. -/
theorem int_dev {g : R → C} {M : Nat} {ω : Nat → Nat} (hg : UCI g M ω)
    (hge : ∀ x y, R.Eqv x y → Eqv (g x) (g y)) (hM : 1 ≤ M) {t t' : Q} (ht : Q.Le (Q.abs t) (qn M))
    (ht' : Q.Le (Q.abs t') (qn M)) (htt : Q.Le t t') {K : Nat}
    (hΔ : Q.Le (t' + -t) (invSucc (ω K))) :
    R.Le (n1 (intI g hg ht ht' + -(g (R.ofQ t) * ofR (R.ofQ t' + -R.ofQ t))))
      (R.ofQ (invSucc K * Q.abs (t' - t) + invSucc K * Q.abs (t' - t))) := by
  have hc := uci_clamp hg ht ht' htt
  have e1 : Eqv (intI g hg ht ht') (intI _ hc ht ht') :=
    intI_congr_on hg hc ht ht' ht ht' htt fun q h1 h2 => hge _ _ (R.eqv_symm (clamp_self h1 h2))
  have hn := uci_neg (uciC (g (R.ofQ t)) M)
  have hs := uci_add hc hn
  have e3 := intI_add hc hn hs ht ht'
  have e4 := intI_neg (uciC (g (R.ofQ t)) M) hn ht ht'
  have e2 := intI_const (g (R.ofQ t)) hM ht ht'
  have eq : Eqv (intI g hg ht ht' + -(g (R.ofQ t) * ofR (R.ofQ t' + -R.ofQ t))) (intI _ hs ht ht') :=
    eqv_symm (eqv_trans e3 (add_respects (eqv_symm e1) (eqv_trans e4 (neg_respects e2))))
  refine R.le_of_eqv_of_le (n1_respects eq) (intI_bound hs ht ht' (Q.invSucc_nonneg K) fun y _ => ?_)
  exact hg K _ _ (clamp_abs_le ht ht' htt y) (abs_ofQ_le ht)
    (R.le_trans (clamp_dev htt y) (R.ofQ_le hΔ))

def edL : CE := .add (.var 0) (.neg (.mul (.var 3) (.var 1)))
def edR : CE := .add (.add (.add (.add (.add (.var 0) (.neg (.var 1))) (.neg (.mul (.var 2) (.var 6))))
  (.neg (.mul (.add (.var 3) (.neg (.add (.ofQ 1) (.var 4)))) (.var 1))))
  (.neg (.mul (.add (.var 4) (.neg (.mul (.var 5) (.var 6)))) (.var 1))))
  (.mul (.add (.var 2) (.neg (.mul (.var 5) (.var 1)))) (.var 6))

theorem el_dec_alg (P G D E I g h : C) :
    Eqv (P + -(E * G)) (((P + -G) + -(D * h)) + -((E + -(ofR (R.ofQ 1) + I)) * G) +
      -((I + -(g * h)) * G) + (D + -(g * G)) * h) := by
  have e : Eqv (edL.toC [P, G, D, E, I, g, h]) (edR.toC [P, G, D, E, I, g, h]) :=
    CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

section
variable {γ γ' : R → C} {M : Nat} {ωd ωg : Nat → Nat} {c B B' : Nat} {aI bI : Q}
  (hd : HasDerivI γ γ' aI bI ωd) (hγe : ∀ x y, R.Eqv x y → Eqv (γ x) (γ y))
  (hlow : ∀ t, R.Le (R.ofQ (invSucc c)) (n1 (γ t)))
  (hB : ∀ t, R.Le (n1 (γ t)) (R.ofQ (qn B))) (hB' : ∀ t, R.Le (n1 (γ' t)) (R.ofQ (qn B')))
  (hgu : UCI (fun t => γ' t * invA (γ t) ⟨c, hlow t⟩) M ωg)
  (hge : ∀ x y, R.Eqv x y → Eqv (γ' x * invA (γ x) ⟨c, hlow x⟩) (γ' y * invA (γ y) ⟨c, hlow y⟩))

/-- The bound `C = B' · 2(c+1)` of `γ'/γ`. -/
abbrev elC (c B' : Nat) : Nat := B' * (2 * (c + 1))

include hB' in
theorem lg_bd (t : R) : R.Le (n1 (γ' t * invA (γ t) ⟨c, hlow t⟩)) (R.ofQ (qn (elC c B'))) :=
  bd_mul (hB' t) (inv_bdK _ rfl)

theorem ls_alg1 (C : Nat) (Δ : Q) : Q.Eqv (qn C * Δ + qn C * Δ) (qn (2 * C) * Δ) := by pring
theorem ls_alg2 (C : Nat) : Q.Eqv (qn (2 * C) * 1) (qn (2 * C)) := by pring
theorem ls_alg3 (K B C E : Nat) (Δ : Q) :
    Q.Eqv (invSucc K * Δ + qn (2 * C) * Δ * (qn (2 * C) * Δ) * qn E * qn B + (invSucc K * Δ + invSucc K * Δ) * qn B + 0)
      (Δ * (invSucc K * qn (1 + 2 * B)) + Δ * Δ * qn (4 * C * C * E * B)) := by pring

include hd hγe hB hB' hge in
/-- **The local step**: `‖γ(t') − e^{∫_t^{t'} γ'/γ} γ(t)‖ ≤ Δ(1 + 2B)/(K+1) + 4C²e^{2C}BΔ²`. -/
theorem lstep (hM : 1 ≤ M) (K : Nat) {t t' : Q} (ht : Q.Le (Q.abs t) (qn M))
    (ht' : Q.Le (Q.abs t') (qn M)) (htt : Q.Le t t') (hat : Q.Le aI t) (htb : Q.Le t' bI)
    (hΔd : Q.Le (t' + -t) (invSucc (ωd K))) (hΔg : Q.Le (t' + -t) (invSucc (ωg K))) (hΔ1 : Q.Le (t' + -t) 1) :
    R.Le (n1 (γ (R.ofQ t') + -(cexp (intI _ hgu ht ht') * γ (R.ofQ t))))
      (R.ofQ ((t' + -t) * (invSucc K * qn (1 + 2 * B)) +
        (t' + -t) * (t' + -t) * qn (4 * elC c B' * elC c B' * eB (2 * elC c B') * B))) := by
  have hΔ0 : Q.Le 0 (t' + -t) := Q.le_of_le_of_eqv (Q.sub_nonneg_of_le htt) (Q.eqv_refl' _)
  have hAbs : Q.Eqv (Q.abs (t' - t)) (t' + -t) := Q.abs_of_nonneg hΔ0
  have hh : R.Eqv (R.ofQ t' + -R.ofQ t) (R.ofQ (t' + -t)) :=
    RE.eqv [] (e1 := .add (.const t') (.neg (.const t))) (e2 := .const (t' + -t)) fun _ => Q.eqv_refl' _
  have hhabs : R.Le (R.abs (R.ofQ t' + -R.ofQ t)) (R.ofQ (t' + -t)) :=
    R.le_of_eqv_of_le (R.abs_respects hh) (R.le_of_eqv (R.abs_of_nonneg' (R.ofQ_le hΔ0)))
  have T1 := hd K t t' hat htt htb hΔd
  have T3 := int_dev hgu hge hM ht ht' htt hΔg
  have hI := intI_bound hgu ht ht' (Q.ofNat_nonneg (elC c B')) fun y _ => lg_bd hlow hB' y
  have T2 := exp_rem_sharp (intI _ hgu ht ht')
  have T4 : Eqv (γ' (R.ofQ t) + -((γ' (R.ofQ t) * invA (γ (R.ofQ t)) ⟨c, hlow _⟩) * γ (R.ofQ t)))
      (ofR (R.ofQ 0)) :=
    sub_zero_of (eqv_symm (eqv_trans (mul_assoc _ _ _) (eqv_trans (mul_respects (eqv_refl _)
      (eqv_trans (mul_comm _ _) (mul_invA _ _))) (mul_one_eqv _))))
  generalize intI _ hgu ht ht' = I at T2 T3 hI ⊢
  generalize γ' (R.ofQ t) * invA (γ (R.ofQ t)) ⟨c, hlow _⟩ = g at T3 T4
  have hG := hB (R.ofQ t)
  generalize γ (R.ofQ t) = G at T1 T4 hG ⊢
  generalize γ' (R.ofQ t) = D at T1 T4
  generalize hA : Q.abs (t' - t) = A at T3 hI hAbs
  generalize t' + -t = Δ at hΔ0 hAbs hh hhabs hΔ1 ⊢
  have hI' : R.Le (n1 I) (R.ofQ (qn (2 * elC c B') * Δ)) :=
    R.le_trans hI (R.le_of_eqv (R.ofQ_eqv (Q.eqv_trans' (Q.add_respects (Q.mul_respects (Q.eqv_refl' _) hAbs)
      (Q.mul_respects (Q.eqv_refl' _) hAbs)) (ls_alg1 _ _))))
  have hI2 : R.Le (n1 I) (R.ofQ (qn (2 * elC c B'))) :=
    R.le_trans hI' (R.ofQ_le (Q.le_of_le_of_eqv (Q.mul_le_mul (Q.ofNat_nonneg _) (Q.le_refl _) hΔ0 hΔ1)
      (ls_alg2 _)))
  have hn0 := n1_nonneg I
  have e2 : R.Le (n1 (cexp I + -(ofR (R.ofQ 1) + I)))
      (R.ofQ (qn (2 * elC c B') * Δ) * R.ofQ (qn (2 * elC c B') * Δ) * R.ofQ (qn (eB (2 * elC c B')))) :=
    R.le_trans T2 (rmul_le2 (rmul_le2 hI' hI' (R.le_trans hn0 hI') hn0)
      (rexp_le_eB' hI2) (R.mul_nonneg (R.le_trans hn0 hI') (R.le_trans hn0 hI')) (R.exp_nonneg _))
  have m1 : R.Le (n1 ((γ (R.ofQ t') + -G) + -(D * ofR (R.ofQ t' + -R.ofQ t)))) (R.ofQ (invSucc K * Δ)) :=
    R.le_trans T1 (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (Q.invSucc_nonneg K)) hhabs)
      (R.le_of_eqv (R.ofQ_mulE _ _)))
  have m2 : R.Le (n1 (-((cexp I + -(ofR (R.ofQ 1) + I)) * G)))
      ((R.ofQ (qn (2 * elC c B') * Δ) * R.ofQ (qn (2 * elC c B') * Δ) * R.ofQ (qn (eB (2 * elC c B')))) *
        R.ofQ (qn B)) :=
    R.le_of_eqv_of_le (n1_neg _) (R.le_trans (n1_mul_le _ _) (rmul_le2 e2 hG
      (R.le_trans (n1_nonneg _) e2) (n1_nonneg _)))
  have m3 : R.Le (n1 (-((I + -(g * ofR (R.ofQ t' + -R.ofQ t))) * G)))
      (R.ofQ (invSucc K * A + invSucc K * A) * R.ofQ (qn B)) :=
    R.le_of_eqv_of_le (n1_neg _) (R.le_trans (n1_mul_le _ _) (rmul_le2 T3 hG
      (R.le_trans (n1_nonneg _) T3) (n1_nonneg _)))
  have m4 : R.Le (n1 ((D + -(g * G)) * ofR (R.ofQ t' + -R.ofQ t))) (R.ofQ 0) :=
    R.le_of_eqv (n1_zero_eqv (eqv_trans (mul_respects T4 (eqv_refl _)) (zero_mul_eqv _)))
  refine R.le_of_eqv_of_le (n1_respects (el_dec_alg _ _ _ _ _ _ _)) (R.le_trans (n1_add_le _ _)
    (R.le_trans (R.add_le_add (R.le_trans (n1_add_le _ _) (R.add_le_add (R.le_trans (n1_add_le _ _)
      (R.add_le_add m1 m2)) m3)) m4) (R.le_of_eqv ?_)))
  have hA' : R.Eqv (R.ofQ (invSucc K * A + invSucc K * A)) (R.ofQ (invSucc K * Δ + invSucc K * Δ)) :=
    R.ofQ_eqv (Q.add_respects (Q.mul_respects (Q.eqv_refl' _) hAbs) (Q.mul_respects (Q.eqv_refl' _) hAbs))
  refine R.eqv_trans (R.add_respects (R.add_respects (R.eqv_refl _) (R.mul_respects hA' (R.eqv_refl _)))
    (R.eqv_refl _)) ?_
  exact RE.eqv [] (e1 := .add (.add (.add (.const (invSucc K * Δ)) (.mul (.mul (.mul
      (.const (qn (2 * elC c B') * Δ)) (.const (qn (2 * elC c B') * Δ))) (.const (qn (eB (2 * elC c B')))))
      (.const (qn B)))) (.mul (.const (invSucc K * Δ + invSucc K * Δ)) (.const (qn B)))) (.const 0))
    (e2 := .const (Δ * (invSucc K * qn (1 + 2 * B)) +
      Δ * Δ * qn (4 * elC c B' * elC c B' * eB (2 * elC c B') * B)))
    fun _ => ls_alg3 K B (elC c B') (eB (2 * elC c B')) Δ

end

/-! ### The partition `t_k = a + min(k, N+1) Δ`, `Δ = (b − a)/(N+1)` -/

/-- `min k m`, decided by `if` (the core lemmas on `Nat.min` depend on `propext`). -/
def nmin (k m : Nat) : Nat := if k ≤ m then k else m

theorem nmin_le (k m : Nat) : nmin k m ≤ m := by
  unfold nmin
  cases Nat.decLe k m with
  | isTrue h => rw [if_pos h]; exact h
  | isFalse h => rw [if_neg h]; exact Nat.le_refl m

theorem nmin_eq {k m : Nat} (h : k ≤ m) : nmin k m = k := by unfold nmin; rw [if_pos h]

theorem nmin_mono {k k' : Nat} (m : Nat) (h : k ≤ k') : nmin k m ≤ nmin k' m := by
  unfold nmin
  cases Nat.decLe k m with
  | isTrue h1 =>
    rw [if_pos h1]
    cases Nat.decLe k' m with
    | isTrue h2 => rw [if_pos h2]; exact h
    | isFalse h2 => rw [if_neg h2]; exact h1
  | isFalse h1 =>
    rw [if_neg h1]
    cases Nat.decLe k' m with
    | isTrue h2 => exact absurd (Nat.le_trans h h2) h1
    | isFalse h2 => rw [if_neg h2]; exact Nat.le_refl m

abbrev pΔ (a b : Q) (N : Nat) : Q := (b + -a) * invSucc N
abbrev ptk (a b : Q) (N k : Nat) : Q := a + qn (nmin k (N + 1)) * pΔ a b N

theorem pΔ_nonneg {a b : Q} (hab : Q.Le a b) (N : Nat) : Q.Le 0 (pΔ a b N) :=
  Q.mul_nonneg (Q.le_of_le_of_eqv (Q.sub_nonneg_of_le hab) (Q.eqv_refl' _)) (Q.invSucc_nonneg N)

theorem pts_alg (a d : Q) (k : Nat) : Q.Eqv (a + qn (k + 1) * d + -(a + qn k * d)) d := by pring
theorem ptz_alg (a d : Q) : Q.Eqv (a + qn 0 * d) a := by pring
theorem ptl_alg (a b : Q) (N : Nat) : Q.Eqv (a + qn (N + 1) * ((b + -a) * invSucc N)) b := by pring
theorem ptsc_alg (a d : Q) (k : Nat) : Q.Eqv (a + qn (k + 1) * d) ((a + qn k * d) + d) := by pring

theorem pt_step {a b : Q} {N k : Nat} (hk : k ≤ N) : Q.Eqv (ptk a b N (k + 1) + -ptk a b N k) (pΔ a b N) := by
  unfold ptk; rw [nmin_eq (Nat.succ_le_succ hk), nmin_eq (Nat.le_succ_of_le hk)]
  exact pts_alg _ _ _

theorem pt_zero (a b : Q) (N : Nat) : Q.Eqv (ptk a b N 0) a := by
  unfold ptk; rw [nmin_eq (Nat.zero_le _)]; exact ptz_alg _ _

theorem pt_last (a b : Q) (N : Nat) : Q.Eqv (ptk a b N (N + 1)) b := by
  unfold ptk pΔ; rw [nmin_eq (Nat.le_refl _)]; exact ptl_alg _ _ _

theorem pt_ge {a b : Q} (hab : Q.Le a b) (N k : Nat) : Q.Le a (ptk a b N k) :=
  Q.le_add_of_nonneg_right (Q.mul_nonneg (Q.ofNat_nonneg _) (pΔ_nonneg hab N))

theorem pt_le {a b : Q} (hab : Q.Le a b) (N k : Nat) : Q.Le (ptk a b N k) b :=
  Q.le_trans (Q.add_le_add (Q.le_refl a) (Q.mul_le_mul (Q.ofNat_nonneg _) (Q.ofZ_le (Z.ofNat_le (nmin_le k (N + 1))))
    (pΔ_nonneg hab N) (Q.le_refl _))) (Q.le_of_eqv (ptl_alg a b N))

theorem pt_abs {a b : Q} {M : Nat} (hab : Q.Le a b) (ha : Q.Le (Q.abs a) (qn M))
    (hb : Q.Le (Q.abs b) (qn M)) (N k : Nat) : Q.Le (Q.abs (ptk a b N k)) (qn M) :=
  Q.abs_le_between ha hb (pt_ge hab N k) (pt_le hab N k)

theorem pdp_alg (a : Q) : Q.Eqv 0 (a + -a) := by pring

theorem pΔ_pos {a b : Q} (hab : Q.Lt a b) (N : Nat) : Q.Lt 0 (pΔ a b N) :=
  Q.mul_pos (Q.lt_of_le_of_lt (Q.le_of_eqv (pdp_alg a)) (Q.add_lt_add_of_lt_of_le hab (Q.le_refl (-a))))
    (Q.invSucc_pos N)

theorem pt_succ {a b : Q} {N k : Nat} (hk : k ≤ N) :
    Q.Eqv (ptk a b N (k + 1)) (ptk a b N k + pΔ a b N) := by
  unfold ptk; rw [nmin_eq (Nat.succ_le_succ hk), nmin_eq (Nat.le_succ_of_le hk)]
  exact ptsc_alg _ _ _

theorem pt_lt {a b : Q} (hab : Q.Lt a b) {N k : Nat} (hk : k ≤ N) :
    Q.Lt (ptk a b N k) (ptk a b N (k + 1)) :=
  Q.lt_of_lt_of_le (Q.lt_add_of_pos (pΔ_pos hab N)) (Q.le_of_eqv (Q.eqv_symm' (pt_succ hk)))

theorem ptk_mono {a b : Q} (hab : Q.Le a b) (N : Nat) {k k' : Nat} (h : k ≤ k') :
    Q.Le (ptk a b N k) (ptk a b N k') :=
  Q.add_le_add (Q.le_refl a) (Q.mul_le_mul (Q.ofNat_nonneg _) (Q.ofZ_le (Z.ofNat_le (nmin_mono (N + 1) h)))
    (pΔ_nonneg hab N) (Q.le_refl _))

def esL : CE := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.mul (.var 0) (.var 2)) (.var 3)))
def esR : CE := .mul (.var 0) (.add (.var 1) (.neg (.mul (.var 2) (.var 3))))

theorem el_step_alg (X P E G : C) : Eqv (X * P + -((X * E) * G)) (X * (P + -(E * G))) := by
  have e : Eqv (esL.toC [X, P, E, G]) (esR.toC [X, P, E, G]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def enL : CE := .add (.neg (.add (.var 0) (.var 1))) (.var 1)

theorem el_neg_alg (S I : C) : Eqv (-(S + I) + I) (-S) := by
  have e : Eqv (enL.toC [S, I]) ((CE.neg (.var 0)).toC [S, I]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

section
variable {γ γ' : R → C} {M : Nat} {ωd ωg : Nat → Nat} {c B B' : Nat} {a b : Q}
  (hd : HasDerivI γ γ' a b ωd) (hγe : ∀ x y, R.Eqv x y → Eqv (γ x) (γ y))
  (hlow : ∀ t, R.Le (R.ofQ (invSucc c)) (n1 (γ t)))
  (hB : ∀ t, R.Le (n1 (γ t)) (R.ofQ (qn B))) (hB' : ∀ t, R.Le (n1 (γ' t)) (R.ofQ (qn B')))
  (hgu : UCI (fun t => γ' t * invA (γ t) ⟨c, hlow t⟩) M ωg)
  (hge : ∀ x y, R.Eqv x y → Eqv (γ' x * invA (γ x) ⟨c, hlow x⟩) (γ' y * invA (γ y) ⟨c, hlow y⟩))
  (hab : Q.Lt a b) (ha : Q.Le (Q.abs a) (qn M)) (hb : Q.Le (Q.abs b) (qn M))

/-- The `k`-th piece `∫_{t_k}^{t_{k+1}} γ'/γ`. -/
def piece (N k : Nat) : C :=
  intI _ hgu (pt_abs (Q.le_of_lt hab) ha hb N k) (pt_abs (Q.le_of_lt hab) ha hb N (k + 1))

include hge in
/-- **The pieces add up**: `Σ_{k ≤ n} ∫_{t_k}^{t_{k+1}} = ∫_{t_0}^{t_{n+1}}`. -/
theorem piece_sum (N : Nat) : ∀ n, n ≤ N →
    Eqv (esum (piece hlow hgu hab ha hb N) (n + 1))
      (intI _ hgu (pt_abs (Q.le_of_lt hab) ha hb N 0) (pt_abs (Q.le_of_lt hab) ha hb N (n + 1)))
  | 0, _ => eqv_trans (add_comm _ _) (eqv_symm (cz_eqv _))
  | n + 1, hn => by
    have ih := piece_sum N n (Nat.le_of_succ_le hn)
    have h0 : Q.Lt (ptk a b N 0) (ptk a b N (n + 1)) :=
      Q.lt_of_lt_of_le (pt_lt hab (Nat.zero_le N)) (ptk_mono (Q.le_of_lt hab) N (Nat.succ_le_succ (Nat.zero_le n)))
    have sp := intI_split hgu (fun h => hge _ _ h) (pt_abs (Q.le_of_lt hab) ha hb N 0)
      (pt_abs (Q.le_of_lt hab) ha hb N (n + 1)) (pt_abs (Q.le_of_lt hab) ha hb N (n + 2)) h0 (pt_lt hab hn)
    exact eqv_trans (add_respects ih (eqv_refl _)) (eqv_symm sp)

theorem pcb_alg (C : Nat) (d : Q) : Q.Eqv (qn C * d + qn C * d) (qn (2 * C) * d) := by pring

include hB' in
theorem pcB (N : Nat) {k : Nat} (hk : k ≤ N) :
    R.Le (n1 (piece hlow hgu hab ha hb N k)) (R.ofQ (qn (2 * elC c B') * pΔ a b N)) := by
  have hI := intI_bound hgu (pt_abs (Q.le_of_lt hab) ha hb N k) (pt_abs (Q.le_of_lt hab) ha hb N (k + 1))
    (Q.ofNat_nonneg (elC c B')) fun y _ => lg_bd hlow hB' y
  have e := pt_step (a := a) (b := b) hk
  have hA : Q.Eqv (Q.abs (ptk a b N (k + 1) - ptk a b N k)) (pΔ a b N) :=
    Q.eqv_trans' (Q.abs_of_nonneg (Q.le_of_le_of_eqv (pΔ_nonneg (Q.le_of_lt hab) N) (Q.eqv_symm' e))) e
  exact R.le_trans hI (R.le_of_eqv (R.ofQ_eqv (Q.eqv_trans' (Q.add_respects (Q.mul_respects
    (Q.eqv_refl' _) hA) (Q.mul_respects (Q.eqv_refl' _) hA)) (pcb_alg _ _))))

theorem pcs_alg0 (d : Q) : Q.Le 0 (qn 0 * d) := Q.le_of_eqv (by pring)
theorem pcs_alg (n : Nat) (d : Q) : Q.Eqv (qn n * d + d) (qn (n + 1) * d) := by pring

include hB' in
theorem pcS (N : Nat) : ∀ n, n ≤ N + 1 →
    R.Le (n1 (esum (piece hlow hgu hab ha hb N) n)) (R.ofQ (qn n * (qn (2 * elC c B') * pΔ a b N)))
  | 0, _ => R.le_trans n1_zero_le' (R.ofQ_le (pcs_alg0 _))
  | n + 1, hn => R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add (pcS N n (Nat.le_of_succ_le hn))
      (pcB hlow hB' hgu hab ha hb N (Nat.le_of_succ_le_succ hn))) (R.le_of_eqv (R.eqv_trans R.ofQ_add
        (R.ofQ_eqv (pcs_alg _ _)))))

theorem wl_alg (a b : Q) (N : Nat) : Q.Eqv (qn (N + 1) * ((b + -a) * invSucc N)) (b + -a) := by pring
theorem wl_alg2 (M : Nat) : Q.Eqv (qn M + qn M) (qn (2 * M)) := by pring

include ha hb in
theorem width_le (N : Nat) : Q.Le (qn (N + 1) * pΔ a b N) (qn (2 * M)) :=
  Q.le_of_eqv_of_le (Q.eqv_symm' (wl_alg a b N)) (Q.le_trans (Q.add_le_add (Q.le_trans (Q.le_abs_self b) hb)
    (Q.le_trans (Q.le_trans (Q.le_abs_self (-a)) (Q.le_of_eqv (Q.abs_neg a))) ha)) (Q.le_of_eqv (wl_alg2 M)))

theorem psm_alg (C N : Nat) (d : Q) : Q.Eqv (qn (N + 1) * (qn C * d)) (qn C * (qn (N + 1) * d)) := by pring
theorem psm_alg2 (C M : Nat) : Q.Eqv (qn C * qn (2 * M)) (qn (C * (2 * M))) := by pring

include hB' in
theorem psum_mq (N : Nat) {n : Nat} (hn : n ≤ N + 1) :
    R.Le (n1 (esum (piece hlow hgu hab ha hb N) n)) (R.ofQ (qn (2 * elC c B' * (2 * M)))) := by
  have hX : Q.Le 0 (qn (2 * elC c B') * pΔ a b N) := Q.mul_nonneg (Q.ofNat_nonneg _) (pΔ_nonneg (Q.le_of_lt hab) N)
  refine R.le_trans (pcS hlow hB' hgu hab ha hb N n hn) (R.ofQ_le (Q.le_trans (Q.mul_le_mul (Q.ofNat_nonneg _)
    (Q.ofZ_le (Z.ofNat_le hn)) hX (Q.le_refl _)) ?_))
  have w := width_le ha hb N
  exact Q.le_trans (Q.le_of_eqv (psm_alg _ _ _)) (Q.le_trans (Q.mul_le_mul (Q.ofNat_nonneg _) (Q.le_refl _)
    (Q.mul_nonneg (Q.ofNat_nonneg _) (pΔ_nonneg (Q.le_of_lt hab) N)) w) (Q.le_of_eqv (psm_alg2 _ _)))

/-- `D_k = e^{−∫_{t_0}^{t_k} γ'/γ} γ(t_k)`. -/
def Dk (N n : Nat) : C :=
  cexp (-(esum (piece hlow hgu hab ha hb N) n)) * γ (R.ofQ (ptk a b N n))

abbrev elE2 (c B B' : Nat) : Nat := 4 * elC c B' * elC c B' * eB (2 * elC c B') * B
abbrev elXB (c B' M : Nat) : Nat := 2 * eB (2 * elC c B' * (2 * M))

theorem D_core {S I P G : C} {XB : Nat} {L : R} (hX : R.Le (n1 (cexp (-(S + I)))) (R.ofQ (qn XB)))
    (hL : R.Le (n1 (P + -(cexp I * G))) L) :
    R.Le (n1 (cexp (-(S + I)) * P + -(cexp (-S) * G))) (R.ofQ (qn XB) * L) := by
  have ee : Eqv (cexp (-S)) (cexp (-(S + I)) * cexp I) :=
    eqv_trans (cexp_respects (eqv_symm (el_neg_alg _ _))) (cexp_add _ _)
  exact R.le_of_eqv_of_le (n1_respects (eqv_trans (add_respects (eqv_refl _) (neg_respects
    (mul_respects ee (eqv_refl _)))) (el_step_alg _ _ _ _))) (R.le_trans (n1_mul_le _ _)
      (rmul_le2 hX hL (R.ofQ_le (Q.ofNat_nonneg _)) (n1_nonneg _)))

include hd hγe hB hB' hge in
theorem D_step (hM : 1 ≤ M) (K N : Nat) {k : Nat} (hk : k ≤ N)
    (hΔd : Q.Le (pΔ a b N) (invSucc (ωd K))) (hΔg : Q.Le (pΔ a b N) (invSucc (ωg K)))
    (hΔ1 : Q.Le (pΔ a b N) 1) :
    R.Le (n1 (Dk hlow hgu hab ha hb N (k + 1) + -Dk hlow hgu hab ha hb N k))
      (R.ofQ (qn (elXB c B' M)) * R.ofQ (pΔ a b N * (invSucc K * qn (1 + 2 * B)) +
        pΔ a b N * pΔ a b N * qn (elE2 c B B'))) := by
  have e := pt_step (a := a) (b := b) hk
  have ls := lstep hd hγe hlow hB hB' hgu hge hM K (pt_abs (Q.le_of_lt hab) ha hb N k)
    (pt_abs (Q.le_of_lt hab) ha hb N (k + 1)) (Q.le_of_lt (pt_lt hab hk)) (pt_ge (Q.le_of_lt hab) N k)
    (pt_le (Q.le_of_lt hab) N (k + 1)) (Q.le_of_eqv_of_le (Q.eqv_symm' e) hΔd)
    (Q.le_of_eqv_of_le (Q.eqv_symm' e) hΔg) (Q.le_of_eqv_of_le (Q.eqv_symm' e) hΔ1)
  have hX := norm_exp_ball (bd_neg (psum_mq hlow hB' hgu hab ha hb N (n := k + 1) (Nat.succ_le_succ hk)))
  have ls' := R.le_trans ls (R.le_of_eqv (R.ofQ_eqv (Q.add_respects (Q.mul_respects e (Q.eqv_refl' _))
    (Q.mul_respects (Q.mul_respects e e) (Q.eqv_refl' _)))))
  exact D_core hX ls'

theorem dt_alg0 (X : Q) : Q.Le 0 (qn 0 * X) := Q.le_of_eqv (by pring)
theorem dt_alg (n : Nat) (F : Q) : Q.Eqv (F + qn n * F) (qn (n + 1) * F) := by pring

include hd hγe hB hB' hge in
theorem D_tele (hM : 1 ≤ M) (K N : Nat) (hΔd : Q.Le (pΔ a b N) (invSucc (ωd K)))
    (hΔg : Q.Le (pΔ a b N) (invSucc (ωg K))) (hΔ1 : Q.Le (pΔ a b N) 1) : ∀ n, n ≤ N + 1 →
    R.Le (n1 (Dk hlow hgu hab ha hb N n + -Dk hlow hgu hab ha hb N 0))
      (R.ofQ (qn n * (qn (elXB c B' M) * (pΔ a b N * (invSucc K * qn (1 + 2 * B)) +
        pΔ a b N * pΔ a b N * qn (elE2 c B B')))))
  | 0, _ => R.le_trans (R.le_of_eqv (n1_zero_eqv (sub_self_zero _))) (R.ofQ_le (dt_alg0 _))
  | n + 1, hn => by
    have ih := D_tele hM K N hΔd hΔg hΔ1 n (Nat.le_of_succ_le hn)
    have st := D_step hd hγe hlow hB hB' hgu hge hab ha hb hM K N (k := n) (Nat.le_of_succ_le_succ hn) hΔd hΔg hΔ1
    refine R.le_of_eqv_of_le (n1_respects (tri_alg _ _ (Dk hlow hgu hab ha hb N n)))
      (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add st ih) (R.le_of_eqv ?_)))
    generalize pΔ a b N * (invSucc K * qn (1 + 2 * B)) + pΔ a b N * pΔ a b N * qn (elE2 c B B') = E
    refine R.eqv_trans (R.add_respects (R.ofQ_mulE _ _) (R.eqv_refl _)) (R.eqv_trans R.ofQ_add (R.ofQ_eqv ?_))
    exact dt_alg _ _

include hab ha hb in
theorem pΔ_small (N T : Nat) (h : 2 * M * (T + 1) ≤ N + 1) : Q.Le (pΔ a b N) (invSucc T) := by
  have w := width_le ha hb 0
  have hw : Q.Le (b + -a) (qn (2 * M)) := Q.le_of_eqv_of_le (wl_alg a b 0) w
  refine Q.le_trans (Q.mul_le_mul (Q.le_of_le_of_eqv (Q.sub_nonneg_of_le (Q.le_of_lt hab)) (Q.eqv_refl' _))
    hw (Q.invSucc_nonneg N) (Q.le_refl _)) (Q.ofNat_mul_invSucc_le h)

/-- The index for accuracy `1/(K+1)`. -/
abbrev elN (M : Nat) (ωd ωg : Nat → Nat) (E2 K : Nat) : Nat := 2 * M * (ωd K + ωg K + E2 * (K + 1) + 1)

abbrev elCt (c B B' M : Nat) : Nat := elXB c B' M * (2 * M) * (2 + 2 * B)

theorem elN_ge (M : Nat) (ωd ωg : Nat → Nat) (E2 K X : Nat) (hX : X ≤ ωd K + ωg K + E2 * (K + 1)) :
    2 * M * (X + 1) ≤ elN M ωd ωg E2 K + 1 :=
  Nat.le_succ_of_le (Nat.mul_le_mul_left (2 * M) (Nat.succ_le_succ hX))

theorem ela_alg (XB E2 K B N : Nat) (Δ X : Q) (hX : Q.Eqv (qn (N + 1) * Δ) X) :
    Q.Eqv (qn (N + 1) * (qn XB * (Δ * (invSucc K * qn (1 + 2 * B)) + Δ * Δ * qn E2)))
      (qn XB * (X * (invSucc K * qn (1 + 2 * B) + Δ * qn E2))) := by
  have h : Q.Eqv (qn (N + 1) * (qn XB * (Δ * (invSucc K * qn (1 + 2 * B)) + Δ * Δ * qn E2)))
      (qn XB * ((qn (N + 1) * Δ) * (invSucc K * qn (1 + 2 * B) + Δ * qn E2))) := by pring
  exact Q.eqv_trans' h (Q.mul_respects (Q.eqv_refl' _) (Q.mul_respects hX (Q.eqv_refl' _)))

theorem ela_alg2 (XB M K B : Nat) :
    Q.Eqv (qn XB * (qn (2 * M) * (invSucc K * qn (1 + 2 * B) + invSucc K))) (qn (XB * (2 * M) * (2 + 2 * B)) * invSucc K) := by
  pring

include hd hγe hB hB' hge in
/-- `‖e^{−∫_a^b γ'/γ} γ(b) − γ(a)‖ ≤ C/(K+1)`. -/
theorem exp_ld_approx (hM : 1 ≤ M) (K : Nat) :
    R.Le (n1 (Dk hlow hgu hab ha hb (elN M ωd ωg (elE2 c B B') K) (elN M ωd ωg (elE2 c B B') K + 1) +
      -Dk hlow hgu hab ha hb (elN M ωd ωg (elE2 c B B') K) 0))
      (R.ofQ (qn (elCt c B B' M) * invSucc K)) := by
  have hNd := elN_ge M ωd ωg (elE2 c B B') K (ωd K) (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
  have hNg := elN_ge M ωd ωg (elE2 c B B') K (ωg K) (Nat.le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _))
  have hN1 := elN_ge M ωd ωg (elE2 c B B') K 0 (Nat.zero_le _)
  have hNE := elN_ge M ωd ωg (elE2 c B B') K (elE2 c B B' * (K + 1)) (Nat.le_add_left _ _)
  generalize elN M ωd ωg (elE2 c B B') K = N at hNd hNg hN1 hNE
  have hΔd := pΔ_small hab ha hb N _ hNd
  have hΔg := pΔ_small hab ha hb N _ hNg
  have hΔ1 : Q.Le (pΔ a b N) 1 := Q.le_trans (pΔ_small hab ha hb N 0 hN1) (by decide)
  have hΔE : Q.Le (pΔ a b N * qn (elE2 c B B')) (invSucc K) :=
    Q.le_trans (Q.le_of_eqv_of_le (Q.mul_comm _ _) (Q.mul_le_mul (Q.ofNat_nonneg _) (Q.le_refl _)
      (pΔ_nonneg (Q.le_of_lt hab) N) (pΔ_small hab ha hb N _ hNE))) (qsmall _ K)
  have t := D_tele hd hγe hlow hB hB' hgu hge hab ha hb hM K N hΔd hΔg hΔ1 (N + 1) (Nat.le_refl _)
  refine R.le_trans t (R.ofQ_le ?_)
  have w := width_le ha hb N
  have hΔ0 := pΔ_nonneg (Q.le_of_lt hab) N
  generalize pΔ a b N = Δ at w hΔ0 hΔE ⊢
  have hX0 : Q.Le 0 (qn (N + 1) * Δ) := Q.mul_nonneg (Q.ofNat_nonneg _) hΔ0
  have e := ela_alg (elXB c B' M) (elE2 c B B') K B N Δ (qn (N + 1) * Δ) (Q.eqv_refl' _)
  generalize qn (N + 1) * Δ = X at w hX0 e
  have he1 : Q.Le 0 (invSucc K * qn (1 + 2 * B) + invSucc K) :=
    Q.add_nonneg (Q.mul_nonneg (Q.invSucc_nonneg _) (Q.ofNat_nonneg _)) (Q.invSucc_nonneg _)
  have sa := Q.add_le_add (Q.le_refl (invSucc K * qn (1 + 2 * B))) hΔE
  have sb := Q.mul_le_mul hX0 (Q.le_refl X) (Q.le_trans (Q.le_of_eqv (by pring)) (Q.add_le_add
    (Q.mul_nonneg (Q.invSucc_nonneg _) (Q.ofNat_nonneg _)) (Q.mul_nonneg hΔ0 (Q.ofNat_nonneg _)))) sa
  have sc : Q.Le (X * (invSucc K * qn (1 + 2 * B) + invSucc K))
      (qn (2 * M) * (invSucc K * qn (1 + 2 * B) + invSucc K)) :=
    Q.mul_le_mul hX0 w he1 (Q.le_refl _)
  have sd := Q.mul_le_mul (Q.ofNat_nonneg (elXB c B' M)) (Q.le_refl _)
    (Q.mul_nonneg hX0 (Q.add_nonneg (Q.mul_nonneg (Q.invSucc_nonneg _) (Q.ofNat_nonneg _))
      (Q.mul_nonneg hΔ0 (Q.ofNat_nonneg _)))) (Q.le_trans sb sc)
  exact Q.le_of_eqv_of_le (Q.eqv_symm' e) (Q.le_trans sd (Q.le_of_eqv (ela_alg2 _ _ _ _)))

include hγe hge in
theorem D_last (N : Nat) :
    Eqv (Dk hlow hgu hab ha hb N (N + 1)) (cexp (-(intI _ hgu ha hb)) * γ (R.ofQ b)) :=
  mul_respects (cexp_respects (neg_respects (eqv_trans (piece_sum hlow hgu hge hab ha hb N N (Nat.le_refl _))
    (intI_endpoints hgu hgu hge (pt_zero a b N) (pt_last a b N) _ _ ha hb))))
    (hγe _ _ (R.ofQ_eqv (pt_last a b N)))

include hγe in
theorem D_first (N : Nat) : Eqv (Dk hlow hgu hab ha hb N 0) (γ (R.ofQ a)) :=
  eqv_trans (mul_respects (eqv_trans (cexp_respects neg_zero_eqv) cexp_zero) (hγe _ _ (R.ofQ_eqv (pt_zero a b N))))
    (one_mul_eqv _)

theorem el_fin_alg (X : Q) : Q.Eqv X (0 + X) := by pring

include hd hγe hB hB' hge hab in
/-- **`e^{∫_a^b γ'/γ} γ(a) = γ(b)`** for a path with a uniform derivative, bounded away from `0`. -/
theorem exp_logderiv (hM : 1 ≤ M) : Eqv (cexp (intI _ hgu ha hb) * γ (R.ofQ a)) (γ (R.ofQ b)) := by
  have h : Eqv (cexp (-(intI _ hgu ha hb)) * γ (R.ofQ b)) (γ (R.ofQ a)) :=
    eqv_of_n1_sub (R.le_of_le_add_small (c := elCt c B B' M) fun K => by
      have t := exp_ld_approx hd hγe hlow hB hB' hgu hge hab ha hb hM K
      refine R.le_of_eqv_of_le (n1_respects (add_respects (eqv_symm (D_last hγe hlow hgu hge hab ha hb _))
        (neg_respects (eqv_symm (D_first hγe hlow hgu hab ha hb _))))) (R.le_trans t (R.le_of_eqv ?_))
      exact R.eqv_trans (R.ofQ_eqv (el_fin_alg _)) (RE.eqv [] (e1 := .const (0 + qn (elCt c B B' M) * invSucc K))
        (e2 := .add (.const 0) (.const (qn (elCt c B B' M) * invSucc K))) fun _ => Q.eqv_refl' _))
  exact eqv_trans (mul_respects (eqv_refl _) (eqv_symm h)) (eqv_trans (eqv_symm (mul_assoc _ _ _))
    (eqv_trans (mul_respects (cexp_mul_neg _) (eqv_refl _)) (one_mul_eqv _)))

end

end C

end TDLean.PureReal

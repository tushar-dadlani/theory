/-
  TDLean.Constructive.CxBlockSum -- **D22 (Selberg): the unweighted θ-part on a block below the transition**.

  For `[p₀, r₀] ⊂ [0, S]` with `r₀ + ℓ_{pp′} ≤ 0` for all pairs of pairs (below the transition `eˣ ≈ 1/(κλ²)`):
  each pair of pairs is `w_{pp′}·½e^{−ℓ/2}(r₀ − p₀)` up to `|w|(E + 10e^{r₀/2}(r₀−p₀))` (`Cx.pp_blk`, W521 + W506), and
  summing with W516: **`Re∫_{p₀}^{r₀}|K₂|² ≤ ½(r₀−p₀)e^{−ℓ_c/2}|S(0)| + Σ|w|(E + 10e^{r₀/2}(r₀−p₀))`** (`Cx.blk_bd`) —
  the local density `½e^{−ℓ_c/2}|S(0)|` per unit `x`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxDiagQ
import TDLean.Core.SetTac

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The modulus of `e^{x/2}ψ(e^{x+ℓ})`, uniform in `ℓ`. -/
abbrev ωD0 (A C0 S : Nat) : Nat → Nat :=
  fun k => ωRx (invSucc 1) S (bPs A C0 * (2 * k + 1 + 1)) + ωPL A C0 (bRx (invSucc 1) S * (2 * k + 1 + 1))

theorem rmul_add_eqv (w x y : R) : R.Eqv (w * x + w * y) (w * (x + y)) :=
  RE.eqv [w, x, y] (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))) (e2 := .mul (.var 0) (.add (.var 1) (.var 2)))
    fun _ => by simp only [RE.ev]; qeqA

section Blk
variable (A : Nat) {C0 : Nat} {y0 : Q} (hy0 : Q.Le 0 y0)
  (hcos : ∀ y : R, R.Le (R.ofQ (-y0)) y → R.Le y (R.ofQ y0) → R.Le (R.ofQ (invSucc C0)) (R.cos y))

include hy0 hcos in
theorem D0g_uci {ℓ : R} {Rb S : Nat} (h1S : 1 ≤ S) (hℓ : R.Le (R.abs ℓ) (R.ofQ (mq Rb))) (hbox : S + Rb ≤ A) :
    UCI (D0g A hy0 hcos ℓ) S (ωD0 A C0 S) := by
  have u2 := rexp_uci' (invSucc 1) h1S
  have u3 := uci_rshift (psL_uci A hy0 hcos (Nat.le_refl A)) ℓ hℓ (show S + Rb ≤ A from hbox)
  have h := uci_mul_loc u2 u3 (fun t ht => rexp_bd _ ht) (fun t _ => psiT_bd A hy0 hcos _)
  exact h

include hy0 hcos in
/-- **One pair of pairs on a block below the transition**: `≈ w·½e^{−ℓ/2}(r₀ − p₀)`. -/
theorem pp_blk {y ℓc : R} (hℓc : R.Eqv (R.exp ℓc) (R.ofQ (mq 2) * R.cos y)) (hcy : R.Le (R.ofQ 0) (R.cos y))
    (hsy : R.Le (R.ofQ (invSucc 1)) (R.abs (R.sin y))) (c c' : R) (a b a' b' N1 : Nat) {S Rb : Nat} (h1S : 1 ≤ S)
    {p0 r0 : Q} (hp0 : Q.Le (Q.abs p0) (mq S)) (hr0 : Q.Le (Q.abs r0) (mq S)) (h0p : Q.Le 0 p0) (hpr : Q.Le p0 r0)
    (hℓb : R.Le (R.abs (ellPP ℓc a b a' b')) (R.ofQ (mq Rb))) (hbox : S + Rb ≤ A) (hRp : 1 ≤ RpP a b a' b' N1)
    (hbl : R.Le (R.ofQ r0 + ellPP ℓc a b a' b') (R.ofQ 0)) :
    R.Le (norm (intI _ (ppq_uci c c' (θab a b) (θab a' b') y N1 h1S) hp0 hr0 +
      -(ofR (wPP c c' (θab a b) (θab a' b')) * ((ofR (R.exp (-(R.ofQ (invSucc 1) * ellPP ℓc a b a' b'))) *
        ofR (R.ofQ (invSucc 1))) * ofR (R.ofQ r0 + -R.ofQ p0)))))
      (R.abs (wPP c c' (θab a b) (θab a' b')) *
        (((R.exp (R.ofQ (mq (2 * Rb))) * R.ofQ (invSucc (RpP a b a' b' N1 - 1)) * R.ofQ (Q.abs (r0 - p0)) +
          R.exp (R.ofQ (mq (2 * Rb))) * R.ofQ (invSucc (RpP a b a' b' N1 - 1)) * R.ofQ (Q.abs (r0 - p0))) +
         R.ofQ (mq ((b + 1) * (b' + 1) * ((b + 1) * (b' + 1)))) * (R.ofQ (mq 8) + R.ofQ (mq 8) * R.ofQ (Q.abs (r0 - p0))) *
          (R.ofQ (mq 12) * ((R.ofQ 1 + R.lnat N1) * (R.ofQ 1 + R.lnat N1)))) +
        (R.ofQ (mq 5) * R.exp (R.ofQ (invSucc 1) * R.ofQ r0) * R.ofQ (Q.abs (r0 - p0)) +
          R.ofQ (mq 5) * R.exp (R.ofQ (invSucc 1) * R.ofQ r0) * R.ofQ (Q.abs (r0 - p0))))) := by
  have hD := D0g_uci A hy0 hcos h1S hℓb hbox
  have P1 := ppq_int_bd A hy0 hcos hℓc hcy hsy c c' a b a' b' N1 h1S hp0 hr0 h0p hpr hℓb hbox hRp hD
  have P2 := diag_blk A hy0 hcos hℓb hbox h1S hp0 hr0 hpr hbl hD
  refine R.le_of_eqv_of_le (norm_respects (triw_alg _ (intI (D0g A hy0 hcos (ellPP ℓc a b a' b')) hD hp0 hr0) _ _))
    (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add P1 (R.le_of_eqv_of_le (norm_ofR_mul _ _)
      (R.mul_le_mul_left' (R.abs_nonneg _) P2))) (R.le_of_eqv ?_)))
  exact rmul_add_eqv _ _ _

theorem K2q_sq_pt (yq : Q) (c θ : Nat → Nat → R) (N N1 : Nat) (x : R) :
    Eqv (K2N yq c θ N N1 x * conj (K2N yq c θ N N1 x))
      (dsum (fun a => dsum (fun b => dsum (fun a' => dsum (fun b' =>
        gTr (c a b) (θ a b) (R.ofQ yq) N1 x * conj (gTr (c a' b') (θ a' b') (R.ofQ yq) N1 x)) N) N) N) N) := by
  refine eqv_trans (eqv_trans (mul_respects (eqv_refl _)
    (eqv_trans (conj_dsum _ N) (dsum_congr_le N fun a' _ => conj_dsum _ N))) (dsum_prod _ _ N N)) ?_
  exact dsum_congr_le N fun a _ => eqv_trans (dsum_congr_le N fun a' _ => dsum_prod _ _ N N) (dsum_swap _ N N)

theorem K2q_sq_int (yq : Q) (c θ : Nat → Nat → R) (N N1 : Nat) {S : Nat} (h1S : 1 ≤ S) {a0 b0 : Q}
    (ha : Q.Le (Q.abs a0) (mq S)) (hb : Q.Le (Q.abs b0) (mq S)) {ωK : Nat → Nat}
    (hK : UCI (fun x => K2N yq c θ N N1 x * conj (K2N yq c θ N N1 x)) S ωK) :
    Eqv (intI _ hK ha hb)
      (dsum (fun a => dsum (fun b => dsum (fun a' => dsum (fun b' =>
        intI _ (ppq_uci (c a b) (c a' b') (θ a b) (θ a' b') (R.ofQ yq) N1 h1S) ha hb) N) N) N) N) := by
  have h4 := fun a b a' b' => ppq_uci (c a b) (c a' b') (θ a b) (θ a' b') (R.ofQ yq) N1 h1S
  have h3 := fun a b a' => uci_dsum (h4 a b a') N
  have h2 := fun a b => uci_dsum (h3 a b) N
  have h1 := fun a => uci_dsum (h2 a) N
  have h0 := uci_dsum h1 N
  refine eqv_trans (intI_congr hK h0 ha hb ha hb (K2q_sq_pt yq c θ N N1)) (eqv_trans (intI_dsum h1 ha hb N) ?_)
  refine dsum_congr_le N fun a _ => eqv_trans (intI_dsum (h2 a) ha hb N) (dsum_congr_le N fun b _ =>
    eqv_trans (intI_dsum (h3 a b) ha hb N) (dsum_congr_le N fun a' _ => intI_dsum (h4 a b a') ha hb N))

/-- The error of one pair of pairs on a block. -/
abbrev EBP (Rb N1 a b a' b' : Nat) (p0 r0 : Q) : R :=
  ((R.exp (R.ofQ (mq (2 * Rb))) * R.ofQ (invSucc (RpP a b a' b' N1 - 1)) * R.ofQ (Q.abs (r0 - p0)) +
      R.exp (R.ofQ (mq (2 * Rb))) * R.ofQ (invSucc (RpP a b a' b' N1 - 1)) * R.ofQ (Q.abs (r0 - p0))) +
    R.ofQ (mq ((b + 1) * (b' + 1) * ((b + 1) * (b' + 1)))) * (R.ofQ (mq 8) + R.ofQ (mq 8) * R.ofQ (Q.abs (r0 - p0))) *
      (R.ofQ (mq 12) * ((R.ofQ 1 + R.lnat N1) * (R.ofQ 1 + R.lnat N1)))) +
  (R.ofQ (mq 5) * R.exp (R.ofQ (invSucc 1) * R.ofQ r0) * R.ofQ (Q.abs (r0 - p0)) +
    R.ofQ (mq 5) * R.exp (R.ofQ (invSucc 1) * R.ofQ r0) * R.ofQ (Q.abs (r0 - p0)))

include hy0 hcos in
/-- **The unweighted θ-part on a block below the transition**:
  `Re∫_{p₀}^{r₀}|K₂|² ≤ ½(r₀−p₀)e^{−ℓ_c/2}|S(0)| + Σ|w|E_blk`. -/
theorem blk_bd (yq : Q) {ℓc : R} (hℓc : R.Eqv (R.exp ℓc) (R.ofQ (mq 2) * R.cos (R.ofQ yq)))
    (hcy : R.Le (R.ofQ 0) (R.cos (R.ofQ yq))) (hsy : R.Le (R.ofQ (invSucc 1)) (R.abs (R.sin (R.ofQ yq)))) (η : Q) (N N1 : Nat)
    {S Rb : Nat} (h1S : 1 ≤ S) {p0 r0 : Q} (hp0 : Q.Le (Q.abs p0) (mq S)) (hr0 : Q.Le (Q.abs r0) (mq S)) (h0p : Q.Le 0 p0)
    (hpr : Q.Le p0 r0) (hbox : S + Rb ≤ A)
    (hℓb : ∀ a b a' b', a ≤ N → b ≤ N → a' ≤ N → b' ≤ N → R.Le (R.abs (ellPP ℓc a b a' b')) (R.ofQ (mq Rb)))
    (hbl : ∀ a b a' b', a ≤ N → b ≤ N → a' ≤ N → b' ≤ N → R.Le (R.ofQ r0 + ellPP ℓc a b a' b') (R.ofQ 0))
    (hRp : ∀ a b a' b', a ≤ N → b ≤ N → a' ≤ N → b' ≤ N → 1 ≤ RpP a b a' b' N1) {ωK : Nat → Nat}
    (hK : UCI (fun x => K2N yq (cMol (betaM η N)) (fun a b => θab a b) N N1 x *
      conj (K2N yq (cMol (betaM η N)) (fun a b => θab a b) N N1 x)) S ωK) :
    R.Le (intI _ hK hp0 hr0).re
      (R.ofQ (invSucc 1) * (R.ofQ r0 + -R.ofQ p0) * (R.exp (-(R.ofQ (invSucc 1) * ℓc)) * R.abs (Seps 0 η N)) +
        R.sumR (fun a => R.sumR (fun b => R.sumR (fun a' => R.sumR (fun b' =>
          R.abs (wQ η N a b a' b') * EBP Rb N1 a b a' b' p0 r0) N) N) N) N) := by
  have hK2 := K2q_sq_int yq (cMol (betaM η N)) (fun a b => θab a b) N N1 h1S hp0 hr0 hK
  have hL0 : R.Le (R.ofQ 0) (R.ofQ r0 + -R.ofQ p0) := R.le_trans (R.le_of_eqv (R.eqv_symm (R.sub_self_eqv (R.ofQ p0))))
    (R.add_le_add (R.ofQ_le hpr) (R.le_refl _))
  iset Mn : Nat → Nat → Nat → Nat → Cx := fun a b a' b' => ofR (wQ η N a b a' b') *
    ((ofR (R.exp (-(R.ofQ (invSucc 1) * ellPP ℓc a b a' b'))) * ofR (R.ofQ (invSucc 1))) * ofR (R.ofQ r0 + -R.ofQ p0)) with hMn
  have hsplit := dsum4_split (fun a b a' b' => intI _ (ppq_uci (cMol (betaM η N) a b) (cMol (betaM η N) a' b') (θab a b)
    (θab a' b') (R.ofQ yq) N1 h1S) hp0 hr0) Mn N
  have hoff : R.Le (norm (dsum (fun a => dsum (fun b => dsum (fun a' => dsum (fun b' =>
      intI _ (ppq_uci (cMol (betaM η N) a b) (cMol (betaM η N) a' b') (θab a b) (θab a' b') (R.ofQ yq) N1 h1S) hp0 hr0 +
        -Mn a b a' b') N) N) N) N))
      (R.sumR (fun a => R.sumR (fun b => R.sumR (fun a' => R.sumR (fun b' =>
        R.abs (wQ η N a b a' b') * EBP Rb N1 a b a' b' p0 r0) N) N) N) N) :=
    R.le_trans (norm_dsum4_le _ N) (R.sumR_le fun a ha => R.sumR_le fun b hb => R.sumR_le fun a' ha' => R.sumR_le fun b' hb' =>
      pp_blk A hy0 hcos hℓc hcy hsy (cMol (betaM η N) a b) (cMol (betaM η N) a' b') a b a' b' N1 h1S hp0 hr0 h0p hpr
        (hℓb a b a' b' ha hb ha' hb') hbox (hRp a b a' b' ha hb ha' hb') (hbl a b a' b' ha hb ha' hb'))
  have hmain : R.Le (dsum (fun a => dsum (fun b => dsum (fun a' => dsum (fun b' => Mn a b a' b') N) N) N) N).re
      (R.ofQ (invSucc 1) * (R.ofQ r0 + -R.ofQ p0) * (R.exp (-(R.ofQ (invSucc 1) * ℓc)) * R.abs (Seps 0 η N))) := by
    refine R.le_of_eqv_of_le (dsum4_re _ N) ?_
    have hre : ∀ a b a' b', R.Eqv (Mn a b a' b').re (R.ofQ (invSucc 1) * (R.ofQ r0 + -R.ofQ p0) *
        (wQ η N a b a' b' * R.exp (-(R.ofQ (invSucc 1) * ellPP ℓc a b a' b')))) := fun a b a' b' => by
      rw [hMn]
      show R.Eqv (ofR (wQ η N a b a' b') * ((ofR (R.exp (-(R.ofQ (invSucc 1) * ellPP ℓc a b a' b'))) * ofR (R.ofQ (invSucc 1))) *
        ofR (R.ofQ r0 + -R.ofQ p0))).re _
      generalize wQ η N a b a' b' = w; generalize R.exp (-(R.ofQ (invSucc 1) * ellPP ℓc a b a' b')) = E
      generalize R.ofQ r0 + -R.ofQ p0 = L
      exact RE.eqv [w, E, L]
        (e1 := .add (.mul (.var 0) (.add (.mul (.add (.mul (.var 1) (.const (invSucc 1))) (.neg (.mul (.const 0) (.const 0)))) (.var 2))
          (.neg (.mul (.add (.mul (.var 1) (.const 0)) (.mul (.const 0) (.const (invSucc 1)))) (.const 0)))))
          (.neg (.mul (.const 0) (.add (.mul (.add (.mul (.var 1) (.const (invSucc 1))) (.neg (.mul (.const 0) (.const 0)))) (.const 0))
            (.mul (.add (.mul (.var 1) (.const 0)) (.mul (.const 0) (.const (invSucc 1)))) (.var 2))))))
        (e2 := .mul (.mul (.const (invSucc 1)) (.var 2)) (.mul (.var 0) (.var 1))) fun _ => by simp only [RE.ev]; qeqA
    refine R.le_of_eqv_of_le (R.sumR_congr fun a _ => R.sumR_congr fun b _ => R.sumR_congr fun a' _ => R.sumR_congr fun b' _ =>
      hre a b a' b') (R.le_of_eqv_of_le (sumR_smul4 _ _ N) (R.mul_le_mul_left'
        (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1)) hL0) ?_))
    exact R.le_trans (R.le_of_eqv (quad_S0 η N ℓc)) (R.mul_le_mul_left' (R.exp_nonneg _) (R.le_abs_self' _))
  exact R.le_of_eqv_of_le (eqv_trans hK2 hsplit).1 (R.add_le_add hmain (R.le_trans (R.le_abs_self' _) (R.le_trans (abs_re_le _) hoff)))

end Blk

end Cx

end TDLean.Constructive

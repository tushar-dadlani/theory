/-
  TDLean.Constructive.CxK2int -- **D18 (Selberg): `∫e^{−εx/2}|K₂|²` as a sum over pairs of pairs**.

  * **Monotonicity of `Re ∫`** (`Cx.intI_re_mono`): from `Re f ≤ Re g` on `[a,b]` (and any bound on the gap),
    via `intI_re_ge` applied to `g − f`.
  * **`∫e^{−εx/2}|Σ_pg_p|² = Σ_{p,p′}∫e^{−εx/2}g_pḡ_{p′}`** (`Cx.K2_sq_int`): the 4-fold expansion with explicit moduli
    (`Cx.pp_uci`, from the `e^{qx}e^{−zeˣ}` sums of W514).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxKdec

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **`Re ∫ f ≤ Re ∫ g`** from `Re f ≤ Re g ≤ Re f + C` on `[a, b]`. -/
theorem intI_re_mono {f g : R → Cx} {M : Nat} {ω1 ω2 : Nat → Nat} (hf : UCI f M ω1) (hg : UCI g M ω2) (hM : 1 ≤ M)
    {a b : Q} (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) (hab : Q.Le a b) {C : R}
    (hle : ∀ y, R.Le (R.ofQ a) y → R.Le y (R.ofQ b) → R.Le (f y).re (g y).re)
    (hC : ∀ y, R.Le (R.ofQ a) y → R.Le y (R.ofQ b) → R.Le ((g y).re + -(f y).re) C) :
    R.Le (intI f hf ha hb).re (intI g hg ha hb).re := by
  have hd := uci_sub hg hf
  have hn : UCI (fun x => -f x) M ω1 := uci_neg hf
  have e := intI_add hg hn hd ha hb
  have e2 := intI_neg hf hn ha hb
  have h0 := intI_re_ge hd hM ha hb hab (c := R.ofQ 0) (C := C) (fun y h1 h2 => by
    show R.Le (R.ofQ 0) ((g y).re + -(f y).re)
    exact R.le_trans (R.le_of_eqv (R.eqv_symm (R.sub_self_eqv (f y).re))) (R.add_le_add (hle y h1 h2) (R.le_refl _))) hC
  have h0' : R.Le (R.ofQ 0) ((intI g hg ha hb).re + -(intI f hf ha hb).re) :=
    R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (Q.abs (b - a))] (e1 := .const 0) (e2 := .mul (.const 0) (.var 0))
      fun _ => by simp only [RE.ev]; qeqA)) h0) (R.le_of_eqv (eqv_trans e (add_respects (eqv_refl _) e2)).1)
  refine R.le_trans (R.le_of_eqv (RE.eqv [(intI f hf ha hb).re] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun _ => by
    simp only [RE.ev]; qeqA)) (R.le_trans (R.add_le_add (R.le_refl _) h0') (R.le_of_eqv ?_))
  exact RE.eqv [(intI f hf ha hb).re, (intI g hg ha hb).re] (e1 := .add (.var 0) (.add (.var 1) (.neg (.var 0))))
    (e2 := .var 1) fun _ => by simp only [RE.ev]; qeqA

/-- The explicit modulus family of the pair integrands `e^{−εx/2}g_pḡ_{p′}`. -/
theorem pp_uci (e : Nat) (c c' θ θ' y : R) (N1 : Nat) {S : Nat} (h1S : 1 ≤ S) :
    UCI (fun x => ofR (wv e x) * (gTr c θ y N1 x * conj (gTr c' θ' y N1 x))) S
      (fun k => ωDS (fun n => ωDS (fun n' => ωEU (ofR (R.ofQ (qe e))) (-zPr n n' θ θ' y) S) N1) N1
        (cxM (ofR (wPP c c' θ θ')) * (k + 1))) :=
  uci_congr (uci_cmul _ (uci_dsum (fun n => uci_dsum (fun n' => eE_uci' (ofR (R.ofQ (qe e))) (-zPr n n' θ θ' y) h1S) N1) N1))
    (fun x => eqv_symm (pp_pt e c c' θ θ' y N1 x))

theorem K2_sq_pt (e : Nat) (yq : Q) (c θ : Nat → Nat → R) (N N1 : Nat) (x : R) :
    Eqv (ofR (wv e x) * (K2N yq c θ N N1 x * conj (K2N yq c θ N N1 x)))
      (dsum (fun a => dsum (fun b => dsum (fun a' => dsum (fun b' => ofR (wv e x) *
        (gTr (c a b) (θ a b) (R.ofQ yq) N1 x * conj (gTr (c a' b') (θ a' b') (R.ofQ yq) N1 x))) N) N) N) N) := by
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans (mul_respects (eqv_refl _)
    (eqv_trans (conj_dsum _ N) (dsum_congr_le N fun a' _ => conj_dsum _ N))) (dsum_prod _ _ N N))) ?_
  refine eqv_trans (mul_respects (eqv_refl _) (dsum_congr_le N fun a _ => eqv_trans (dsum_congr_le N fun a' _ =>
    dsum_prod _ _ N N) (dsum_swap _ N N))) ?_
  refine eqv_trans (eqv_symm (dsum_cmul _ _ N)) (dsum_congr_le N fun a _ => eqv_trans (eqv_symm (dsum_cmul _ _ N))
    (dsum_congr_le N fun b _ => eqv_trans (eqv_symm (dsum_cmul _ _ N)) (dsum_congr_le N fun a' _ => eqv_symm (dsum_cmul _ _ N))))

/-- **`∫e^{−εx/2}|K₂|² = Σ_{p,p′}∫e^{−εx/2}g_pḡ_{p′}`.** -/
theorem K2_sq_int (e : Nat) (yq : Q) (c θ : Nat → Nat → R) (N N1 : Nat) {S : Nat} (h1S : 1 ≤ S) {a0 b0 : Q}
    (ha : Q.Le (Q.abs a0) (mq S)) (hb : Q.Le (Q.abs b0) (mq S)) {ωK : Nat → Nat}
    (hK : UCI (fun x => ofR (wv e x) * (K2N yq c θ N N1 x * conj (K2N yq c θ N N1 x))) S ωK) :
    Eqv (intI _ hK ha hb)
      (dsum (fun a => dsum (fun b => dsum (fun a' => dsum (fun b' =>
        intI _ (pp_uci e (c a b) (c a' b') (θ a b) (θ a' b') (R.ofQ yq) N1 h1S) ha hb) N) N) N) N) := by
  have h4 := fun a b a' b' => pp_uci e (c a b) (c a' b') (θ a b) (θ a' b') (R.ofQ yq) N1 h1S
  have h3 := fun a b a' => uci_dsum (h4 a b a') N
  have h2 := fun a b => uci_dsum (h3 a b) N
  have h1 := fun a => uci_dsum (h2 a) N
  have h0 := uci_dsum h1 N
  refine eqv_trans (intI_congr hK h0 ha hb ha hb (K2_sq_pt e yq c θ N N1)) (eqv_trans (intI_dsum h1 ha hb N) ?_)
  refine dsum_congr_le N fun a _ => eqv_trans (intI_dsum (h2 a) ha hb N) (dsum_congr_le N fun b _ =>
    eqv_trans (intI_dsum (h3 a b) ha hb N) (dsum_congr_le N fun a' _ => intI_dsum (h4 a b a') ha hb N))

end Cx

end TDLean.Constructive

/-
  TDLean.Constructive.CxLExpl1 -- **W1364: `Λ(s, χ)` as entire data, and the weighted argument principle for it**
  (move 21, explicit formula, step E1).

  UNCONDITIONAL. `Cx.LamChi_holo`/`Cx.LamO_holo` (W1349, W1363) say that `Λ(s, χ)` is holomorphic on every disk, but
  as a `Prop`; the winding integrals need the derivative as a function. Here it is built as data:
  * `Cx.der_resp_ball`: on the disks `‖w‖ ≤ S`, a derivative respects equality (from `Cx.deriv_resp`);
  * `Cx.Ent.fold`: for `E : Ent F F'` and constants `a`, `ε`, the function `w ↦ F(w) + ε F(a − w)` is entire with
    derivative `F'(w) + ε (F'(a − w)·(−1))` (`Cx.compD`, `Cx.cmulD`, `Cx.addD`);
  * `Cx.ivEnt`, `Cx.ivoEnt`: the half-line integrals `I_c`, `I_{1,c}` with their derivatives (`Cx.IvC'`, `Cx.IvoC'`);
  * **`Cx.lamEnt`** (even real `χ`, `Λ(w) = I(w) + ε I(1/2 − w)`, `s = 2w`) and **`Cx.lamOEnt`** (odd real `χ`,
    `Λ(w) = I₁(w) + ε I₁(3/2 − w)`, `s = 2w − 1`), agreeing with `Cx.LamChi`/`Cx.LamO` (`Cx.lamE_eq`, `Cx.lamOE_eq`);
  * **`Cx.windh_exact_ent`** and the instances **`Cx.windh_exact_lam`**, **`Cx.windh_exact_lamO`**: on a rectangle
    where `|Λ|` is bounded below on the boundary and the winding number is `2πi n` for `n` listed separated zeros
    `ρ_i`, **`∮_{∂r} h Λ′/Λ = 2πi Σ_{i<n} h(ρ_i)`** for every weight `h` holomorphic near `r`: the zero side of the
    explicit formula for `L(s, χ)` on one rectangle.
  Nothing about where the zeros are; GRH is not touched.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxOddH
import TDLean.Constructive.CxEntire
import TDLean.Constructive.CxWindWeight
import TDLean.Constructive.CxIdentity2

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Generic: derivatives respect equality, and the fold -/

theorem ball_resp {S : Nat} {a b : Cx} (e : Eqv a b) (ha : Ball S a) : Ball S b :=
  R.le_of_eqv_of_le (norm_respects (eqv_symm e)) ha

theorem invS_le1 (M : Nat) : Q.Le (invSucc M) (mq 1) := by
  unfold Q.Le invSucc mq ofInt; push_cast; omega

theorem ball_shift (p : Cx) (M : Nat) : Ball (cxM p + 1) (p + ofR (R.ofQ (invSucc M))) :=
  bd_add (norm_le_cxM p) (R.le_of_eqv_of_le (norm_ofR _)
    (R.le_of_eqv_of_le (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg _))) (R.ofQ_le (invS_le1 M))))

/-- **A derivative on every disk respects equality.** -/
theorem der_resp_ball {F F' : Cx → Cx} {ω : Nat → Nat → Nat}
    (hd : ∀ S, HasDerivOnD (Ball S) (fun w _ => F w) (fun w _ => F' w) (ω S))
    (hFe : ∀ {a b : Cx}, Eqv a b → Eqv (F a) (F b)) {a b : Cx} (e : Eqv a b) : Eqv (F' a) (F' b) :=
  deriv_resp (E := Ball (cxM a + 1)) (fun e ha => ball_resp e ha) (hd (cxM a + 1))
    (fun _ _ _ _ e => hFe e) (R.le_mq_up (norm_le_cxM a) (Nat.le_succ _))
    (ball_resp e (R.le_mq_up (norm_le_cxM a) (Nat.le_succ _))) e (M0 := 0) (fun M _ => ball_shift a M)

theorem refl_alg (a z : Cx) : Eqv (-((z + -a) * ofR (R.ofQ 1))) (a + -z) :=
  CE.eqv [z, a] (e1 := .neg (.mul (.add (.var 0) (.neg (.var 1))) (.const 1)))
    (e2 := .add (.var 1) (.neg (.var 0))) (fun v => by cering) (fun v => by cering)

theorem reflDa (a : Cx) (S : Nat) :
    HasDerivOnD (Ball S) (fun z _ => a + -z) (fun _ _ => -(ofR (R.ofQ 1) * ofR (R.ofQ 1))) (fun _ => 0) :=
  hasDerivOnD_congr (affcD (-a) (ofR (R.ofQ 1))) fun z _ => refl_alg a z

theorem ball_refl (a : Cx) {S : Nat} {z : Cx} (hz : Ball S z) : Ball (cxM a + S) (a + -z) :=
  bd_add (norm_le_cxM a) (bd_neg hz)

namespace Ent

variable {F F' : Cx → Cx} (E : Ent F F')

/-- The bound used for the reflected factor on `‖w‖ ≤ S`. -/
abbrev fB (a : Cx) (S : Nat) : Nat := E.B' (cxM a + S) + 1

/-- The modulus of the reflected factor on `‖w‖ ≤ S`. -/
abbrev fωr (a : Cx) (S : Nat) (k : Nat) : Nat :=
  0 + (E.fB a S + 1) * (E.ω (cxM a + S) ((E.fB a S + 1) * (2 * k + 1 + 1)) + 1)

/-- The modulus of the fold on `‖w‖ ≤ S`. -/
abbrev fω (a ε : Cx) (S : Nat) (k : Nat) : Nat :=
  E.ω S (2 * k + 1) + E.fωr a S (cxM ε * (2 * k + 1 + 1))

theorem fold_der (a ε : Cx) (S : Nat) :
    HasDerivOnD (Ball S) (fun w _ => F w + ε * F (a + -w))
      (fun w _ => F' w + ε * (F' (a + -w) * -(ofR (R.ofQ 1) * ofR (R.ofQ 1)))) (E.fω a ε S) := by
  have h := addD (E.der S) (cmulD (compD (D := Ball S) (E := Ball (cxM a + S)) (fun e ha => ball_resp e ha)
    (E.der (cxM a + S)) (fun e => E.eF e) (reflDa a S) (fun z hz => ball_refl a hz) (B := E.fB a S)
    (fun z hz => R.le_mq_up (E.bF' _ _ (ball_refl a hz)) (Nat.le_succ _))
    (fun _ _ => R.le_mq_up norm_m11 (Nat.le_add_left 1 _))) ε (norm_le_cxM ε))
  exact h

/-- **The fold `w ↦ F(w) + ε F(a − w)` of an entire function is entire.** -/
def fold (a ε : Cx) : Ent (fun w => F w + ε * F (a + -w))
    (fun w => F' w + ε * (F' (a + -w) * -(ofR (R.ofQ 1) * ofR (R.ofQ 1)))) where
  ω := E.fω a ε
  B := fun S => E.B S + cxM ε * E.B (cxM a + S)
  B' := fun S => E.B' S + cxM ε * (E.B' (cxM a + S) * 1)
  der := E.fold_der a ε
  bF := fun S w hw => bd_add (E.bF S w hw) (bd_mul (norm_le_cxM ε) (E.bF _ _ (ball_refl a hw)))
  bF' := fun S w hw => bd_add (E.bF' S w hw) (bd_mul (norm_le_cxM ε)
    (bd_mul (E.bF' _ _ (ball_refl a hw)) norm_m11))
  eF := fun e => add_respects (E.eF e) (mul_respects (eqv_refl _)
    (E.eF (add_respects (eqv_refl _) (neg_respects e))))
  eF' := fun e => add_respects (E.eF' e) (mul_respects (eqv_refl _)
    (mul_respects (E.eF' (add_respects (eqv_refl _) (neg_respects e))) (eqv_refl _)))

end Ent

/-! ## The half-line integrals as entire data -/

section Twist

variable (c : Nat → Int) (hc : ∀ i, -1 ≤ c i ∧ c i ≤ 1) (P : Nat)

theorem IvC'_respects {a b : Cx} (e : Eqv a b) : Eqv (IvC' c hc P a) (IvC' c hc P b) :=
  der_resp_ball (IvC_hasDeriv c hc P) (fun e => IvC_respects c hc P e) e

/-- **`I_c` with its derivative, as an entire function.** -/
def ivEnt : Ent (IvC c hc P) (IvC' c hc P) where
  ω := Ivω P
  B := IvB P
  B' := IvB' P
  der := IvC_hasDeriv c hc P
  bF := fun _ _ hw => IvC_bd c hc P hw
  bF' := fun _ _ hw => IvC'_bd c hc P hw
  eF := fun e => IvC_respects c hc P e
  eF' := fun e => IvC'_respects c hc P e

theorem IvoC'_respects {a b : Cx} (e : Eqv a b) : Eqv (IvoC' c hc P a) (IvoC' c hc P b) :=
  der_resp_ball (IvoC_hasDeriv c hc P) (fun e => IvoC_respects c hc P e) e

/-- **`I_{1,c}` with its derivative, as an entire function.** -/
def ivoEnt : Ent (IvoC c hc P) (IvoC' c hc P) where
  ω := Ivoω P
  B := IvoB P
  B' := IvoB' P
  der := IvoC_hasDeriv c hc P
  bF := fun _ _ hw => IvoC_bd c hc P hw
  bF' := fun _ _ hw => IvoC'_bd c hc P hw
  eF := fun e => IvoC_respects c hc P e
  eF' := fun e => IvoC'_respects c hc P e

end Twist

/-! ## `Λ(s, χ)` as entire data -/

section Lam

variable (P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1)

/-- `Λ(w) = I(w) + ε I(1/2 − w)` (even `χ`, `s = 2w`), total. -/
abbrev LamE (w : Cx) : Cx :=
  IvC (vN P v) (vN_bd' P v hb) P w + epsT P v * IvC (vN P v) (vN_bd' P v hb) P (hf + -w)

/-- `Λ′(w) = I′(w) − ε I′(1/2 − w)`. -/
abbrev LamE' (w : Cx) : Cx :=
  IvC' (vN P v) (vN_bd' P v hb) P w + epsT P v * (IvC' (vN P v) (vN_bd' P v hb) P (hf + -w) *
    -(ofR (R.ofQ 1) * ofR (R.ofQ 1)))

/-- **`Λ(s, χ)` for an even real character, with its derivative, as an entire function.** -/
def lamEnt : Ent (LamE P v hb) (LamE' P v hb) := (ivEnt (vN P v) (vN_bd' P v hb) P).fold hf (epsT P v)

theorem lamE_eq (w : Cx) {S : Nat} (hS : R.Le (norm w) (R.ofQ (mq S))) :
    Eqv (LamE P v hb w) (LamChi P v hb w hS) :=
  add_respects (Iv_congr _ _ (eqv_refl _) _ _ P) (mul_respects (eqv_refl _) (Iv_congr _ _ (eqv_refl _) _ _ P))

/-- `Λ(w) = I₁(w) + ε I₁(3/2 − w)` (odd `χ`, `s = 2w − 1`), total. -/
abbrev LamOE (w : Cx) : Cx :=
  IvoC (vN P v) (vN_bd' P v hb) P w + epsO P v * IvoC (vN P v) (vN_bd' P v hb) P (hf3 + -w)

/-- `Λ′(w) = I₁′(w) − ε I₁′(3/2 − w)`. -/
abbrev LamOE' (w : Cx) : Cx :=
  IvoC' (vN P v) (vN_bd' P v hb) P w + epsO P v * (IvoC' (vN P v) (vN_bd' P v hb) P (hf3 + -w) *
    -(ofR (R.ofQ 1) * ofR (R.ofQ 1)))

/-- **`Λ(s, χ)` for an odd real character, with its derivative, as an entire function.** -/
def lamOEnt : Ent (LamOE P v hb) (LamOE' P v hb) := (ivoEnt (vN P v) (vN_bd' P v hb) P).fold hf3 (epsO P v)

theorem lamOE_eq (w : Cx) {S : Nat} (hS : R.Le (norm w) (R.ofQ (mq S))) :
    Eqv (LamOE P v hb w) (LamO P v hb w hS) :=
  add_respects (Ivo_congr _ _ (eqv_refl _) _ _ P) (mul_respects (eqv_refl _) (Ivo_congr _ _ (eqv_refl _) _ _ P))

end Lam

/-! ## The weighted argument principle for entire data -/

/-- **`∮_{∂r} h F′/F = 2πi Σ_{i<n} h(zᵢ)`** for an entire `F` (as data), `n` listed separated zeros in `r` and
winding number `2πi n`. -/
theorem windh_exact_ent {F F' : Cx → Cx} (E : Ent F F') {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M)
    {x0 y0 : Q} {K : Nat} (hin : ∀ z, r.In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (K + 1) * invSucc 3)))
    {A : Nat} {h h' : Cx → Cx} (hHr : HoloR r h h') (n : Nat) {MB : Nat}
    (hMB : (bigSq x0 y0 (4 * pw32 n K - 1)).Bd MB) (hHB : HoloR (bigSq x0 y0 (4 * pw32 n K - 1)) h h')
    (zs : Nat → ZPt r M) (h0s : ∀ i, i < n → Eqv (F (zs i).z) (ofR (R.ofQ 0)))
    (hap : ∀ i j, i < n → j < n → i ≠ j → R.Le (R.ofQ (invSucc A)) (norm ((zs i).z + -(zs j).z)))
    {c : Nat} (hlow : BdLowF r F c)
    (hn : Eqv (windI (E.holo hM) (2 * (2 * c + 1) + 1 + 1) hM) (c2pi * ofR (R.ofQ (mq n)))) :
    Eqv (windh hHr (E.holo hM) (2 * (2 * c + 1) + 1 + 1) hM) (c2pi * sumW h zs n) :=
  windh_exact hM hM1 hin hHr n (E.holo hM) (E.holo hMB) hHB zs h0s hap hlow hn

/-- **The zero side of the explicit formula for `L(s, χ)`, `χ` even real, on one rectangle.** -/
theorem windh_exact_lam (P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1)
    {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M)
    {x0 y0 : Q} {K : Nat} (hin : ∀ z, r.In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (K + 1) * invSucc 3)))
    {A : Nat} {h h' : Cx → Cx} (hHr : HoloR r h h') (n : Nat) {MB : Nat}
    (hMB : (bigSq x0 y0 (4 * pw32 n K - 1)).Bd MB) (hHB : HoloR (bigSq x0 y0 (4 * pw32 n K - 1)) h h')
    (zs : Nat → ZPt r M) (h0s : ∀ i, i < n → Eqv (LamE P v hb (zs i).z) (ofR (R.ofQ 0)))
    (hap : ∀ i j, i < n → j < n → i ≠ j → R.Le (R.ofQ (invSucc A)) (norm ((zs i).z + -(zs j).z)))
    {c : Nat} (hlow : BdLowF r (LamE P v hb) c)
    (hn : Eqv (windI ((lamEnt P v hb).holo hM) (2 * (2 * c + 1) + 1 + 1) hM) (c2pi * ofR (R.ofQ (mq n)))) :
    Eqv (windh hHr ((lamEnt P v hb).holo hM) (2 * (2 * c + 1) + 1 + 1) hM) (c2pi * sumW h zs n) :=
  windh_exact_ent (lamEnt P v hb) hM hM1 hin hHr n hMB hHB zs h0s hap hlow hn

/-- **The zero side of the explicit formula for `L(s, χ)`, `χ` odd real, on one rectangle.** -/
theorem windh_exact_lamO (P : Nat) (v : Nat → Int) (hb : ∀ r, r < P + 1 → -1 ≤ v r ∧ v r ≤ 1)
    {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M)
    {x0 y0 : Q} {K : Nat} (hin : ∀ z, r.In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (K + 1) * invSucc 3)))
    {A : Nat} {h h' : Cx → Cx} (hHr : HoloR r h h') (n : Nat) {MB : Nat}
    (hMB : (bigSq x0 y0 (4 * pw32 n K - 1)).Bd MB) (hHB : HoloR (bigSq x0 y0 (4 * pw32 n K - 1)) h h')
    (zs : Nat → ZPt r M) (h0s : ∀ i, i < n → Eqv (LamOE P v hb (zs i).z) (ofR (R.ofQ 0)))
    (hap : ∀ i j, i < n → j < n → i ≠ j → R.Le (R.ofQ (invSucc A)) (norm ((zs i).z + -(zs j).z)))
    {c : Nat} (hlow : BdLowF r (LamOE P v hb) c)
    (hn : Eqv (windI ((lamOEnt P v hb).holo hM) (2 * (2 * c + 1) + 1 + 1) hM) (c2pi * ofR (R.ofQ (mq n)))) :
    Eqv (windh hHr ((lamOEnt P v hb).holo hM) (2 * (2 * c + 1) + 1 + 1) hM) (c2pi * sumW h zs n) :=
  windh_exact_ent (lamOEnt P v hb) hM hM1 hin hHr n hMB hHB zs h0s hap hlow hn

end Cx

end TDLean.Constructive

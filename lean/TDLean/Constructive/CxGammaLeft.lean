/-
  TDLean.Constructive.CxGammaLeft -- **`Γ` continued to the left by the recurrence**:
  `Γ_N(s) = Γ(s+N)/(s(s+1)⋯(s+N−1))` on `Re s > −N`, away from the poles. It agrees with `Γ`
  (`N = 0`), does not depend on `N` (`Cx.GamL_succN`), satisfies `Γ(s+1) = sΓ(s)` everywhere
  (`Cx.GamL_rec`) and is holomorphic (`Cx.GamL_holo`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxStripId
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `s(s+1)⋯(s+N−1)`. -/
def Pp : Nat → Cx → Cx
  | 0, _ => ofR (R.ofQ 1)
  | N + 1, s => Pp N s * (s + ofR (R.ofQ (mq N)))

theorem Pp_respects {s s' : Cx} (h : Eqv s s') : ∀ N, Eqv (Pp N s) (Pp N s')
  | 0 => eqv_refl _
  | N + 1 => mul_respects (Pp_respects h N) (add_respects h (eqv_refl _))

/-- The shift `s + N`. -/
abbrev shN (N : Nat) (s : Cx) : Cx := s + ofR (R.ofQ (mq N))

/-- The domain: `s + N` in the `Γ`-domain, `|s(s+1)⋯(s+N−1)| ≥ 1/(K+1)`. -/
abbrev GLD (j S N K : Nat) (s : Cx) : Prop :=
  GD j S (shN N s) ∧ R.Le (R.ofQ (invSucc K)) (norm (Pp N s))

/-- **`Γ_N(s) = Γ(s+N)/(s(s+1)⋯(s+N−1))`**. -/
def GamL (j S N K : Nat) (s : Cx) (hs : GLD j S N K s) : Cx :=
  Gam j S (shN N s) hs.1.1 hs.1.2 * inv (Pp N s) ⟨K, hs.2⟩

theorem shN_succ (N : Nat) (s : Cx) : Eqv (shN (N + 1) s) (shN N s + ofR (R.ofQ 1)) :=
  ⟨RE.eqv [s.re] (e1 := .add (.var 0) (.const (mq (N + 1))))
      (e2 := .add (.add (.var 0) (.const (mq N))) (.const 1)) fun v => by
        simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt
        simp only [add_num, add_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
        push_cast; iring,
   RE.eqv [s.im] (e1 := .add (.var 0) (.const 0))
      (e2 := .add (.add (.var 0) (.const 0)) (.const 0)) fun v => by qringc⟩

theorem shN_zero (s : Cx) : Eqv (shN 0 s) s := eqv_symm (cz_eqv s)

/-- `Γ_0 = Γ`. -/
theorem GamL_zero {j S K : Nat} {s : Cx} (hs : GLD j S 0 K s) (hs' : ZStrip j s)
    (hS' : R.Le (norm s) (R.ofQ (mq S))) : Eqv (GamL j S 0 K s hs) (Gam j S s hs' hS') := by
  unfold GamL
  have hi : Eqv (inv (Pp 0 s) ⟨K, hs.2⟩) (ofR (R.ofQ 1)) :=
    inv_unique (mul_inv _ _) (mul_one_eqv _)
  exact eqv_trans (mul_respects (Gam_resp (shN_zero s) _ _ _ _) hi) (mul_one_eqv _)

theorem inv_step {P a : Cx} (hP : Apart0 P) (hPa : Apart0 (P * a)) :
    Eqv (a * inv (P * a) hPa) (inv P hP) :=
  inv_unique (eqv_trans (eqv_symm (mul_assoc _ _ _)) (mul_inv _ hPa)) (mul_inv P hP)

/-- **`Γ_N` does not depend on `N`.** -/
theorem GamL_succN {j S S' N K K' : Nat} {s : Cx} (hs : GLD j S N K s) (hs' : GLD j S' (N + 1) K' s) :
    Eqv (GamL j S' (N + 1) K' s hs') (GamL j S N K s hs) := by
  unfold GamL
  have hG : Eqv (Gam j S' (shN (N + 1) s) hs'.1.1 hs'.1.2) (shN N s * Gam j S (shN N s) hs.1.1 hs.1.2) := by
    have h1 : ZStrip j (shN N s + ofR (R.ofQ 1)) := R.le_trans hs'.1.1 (R.le_of_eqv (shN_succ N s).1)
    have h2 : R.Le (norm (shN N s + ofR (R.ofQ 1))) (R.ofQ (mq S')) :=
      R.le_of_eqv_of_le (norm_respects (eqv_symm (shN_succ N s))) hs'.1.2
    exact eqv_trans (Gam_resp (shN_succ N s) _ _ h1 h2) (Gam_succ hs.1.1 hs.1.2 h1 h2)
  have hi := inv_step (P := Pp N s) (a := shN N s) ⟨K, hs.2⟩ ⟨K', hs'.2⟩
  refine eqv_trans (mul_respects hG (eqv_refl _)) (eqv_trans (mul_comm' _ _) ?_)
  refine eqv_trans (eqv_symm (mul_assoc _ _ _)) (eqv_trans (mul_respects (eqv_trans (mul_comm' _ _) hi)
    (eqv_refl _)) (mul_comm' _ _))

theorem shN_one (N : Nat) (s : Cx) : Eqv (shN N (s + ofR (R.ofQ 1))) (shN (N + 1) s) :=
  ⟨RE.eqv [s.re] (e1 := .add (.add (.var 0) (.const 1)) (.const (mq N)))
      (e2 := .add (.var 0) (.const (mq (N + 1)))) fun v => by
        simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt
        simp only [add_num, add_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
        push_cast; iring,
   RE.eqv [s.im] (e1 := .add (.add (.var 0) (.const 0)) (.const 0))
      (e2 := .add (.var 0) (.const 0)) fun v => by qringc⟩

/-- `s · (s+1)(s+2)⋯(s+N) = s(s+1)⋯(s+N)`. -/
theorem Pp_shift (s : Cx) : ∀ N, Eqv (s * Pp N (s + ofR (R.ofQ 1))) (Pp (N + 1) s)
  | 0 => eqv_trans (mul_one_eqv s) (eqv_trans (cz_eqv s) (eqv_symm (one_mul_eqv' _)))
  | N + 1 => eqv_trans (eqv_symm (mul_assoc _ _ _)) (mul_respects (Pp_shift s N) (shN_one N s))

/-- **`Γ(s+1) = sΓ(s)` for the continuation.** -/
theorem GamL_rec {j S S' N K K' : Nat} {s : Cx} (h1 : GLD j S N K (s + ofR (R.ofQ 1)))
    (h2 : GLD j S' (N + 1) K' s) :
    Eqv (GamL j S N K (s + ofR (R.ofQ 1)) h1) (s * GamL j S' (N + 1) K' s h2) := by
  unfold GamL
  have hi : Eqv (inv (Pp N (s + ofR (R.ofQ 1))) ⟨K, h1.2⟩) (s * inv (Pp (N + 1) s) ⟨K', h2.2⟩) :=
    inv_unique (mul_inv _ _) (eqv_trans (eqv_symm (mul_assoc _ _ _)) (eqv_trans (mul_respects
      (eqv_trans (mul_comm' _ _) (Pp_shift s N)) (eqv_refl _)) (mul_inv _ _)))
  refine eqv_trans (mul_respects (Gam_resp (shN_one N s) _ _ h2.1.1 h2.1.2) hi) ?_
  exact eqv_trans (mul_comm' _ _) (eqv_trans (mul_assoc _ _ _) (mul_respects (eqv_refl _) (mul_comm' _ _)))

/-! ## Holomorphy -/

theorem shift_alg (z h c : Cx) : Eqv ((z + h) + c) ((z + c) + h) :=
  ⟨RE.eqv [z.re, h.re, c.re] (e1 := .add (.add (.var 0) (.var 1)) (.var 2))
      (e2 := .add (.add (.var 0) (.var 2)) (.var 1)) fun v => by qring,
   RE.eqv [z.im, h.im, c.im] (e1 := .add (.add (.var 0) (.var 1)) (.var 2))
      (e2 := .add (.add (.var 0) (.var 2)) (.var 1)) fun v => by qring⟩

/-- **Holomorphy is preserved by translation.** -/
theorem holo_shift {D E : Cx → Prop} (c : Cx) (hDE : ∀ z, D z → E (z + c))
    (hEe : ∀ {a b : Cx}, Eqv a b → E a → E b) {F : (z : Cx) → E z → Cx}
    (hFe : ∀ a b (ha : E a) (hb : E b), Eqv a b → Eqv (F a ha) (F b hb)) (h : HoloOn E F) :
    HoloOn D (fun z hz => F (z + c) (hDE z hz)) := by
  obtain ⟨G, ω, B, B', hd, hb, hb'⟩ := h
  refine ⟨fun z hz => G (z + c) (hDE z hz), ω, B, B', fun k z h hz hzh hh => ?_, fun _ _ => hb _ _,
    fun _ _ => hb' _ _⟩
  have hE : E ((z + c) + h) := hEe (shift_alg z h c) (hDE _ hzh)
  exact R.le_of_eqv_of_le (norm_respects (add_respects (add_respects (hFe _ _ _ _ (shift_alg z h c))
    (eqv_refl _)) (eqv_refl _))) (hd k (z + c) h (hDE z hz) hE hh)

theorem Pp_holo {D : Cx → Prop} {B : Nat} (hB : ∀ z, D z → R.Le (norm z) (R.ofQ (mq B))) :
    ∀ N, HoloOn D (fun z _ => Pp N z)
  | 0 => holo_const _ norm_one_le
  | N + 1 => holo_mul (Pp_holo hB N) (holo_add (holo_id hB) (holo_const _ (norm_ofQ_le N)))

theorem GLD_respects {j S N K : Nat} {a b : Cx} (h : Eqv a b) (ha : GLD j S N K a) : GLD j S N K b :=
  ⟨⟨R.le_trans ha.1.1 (R.le_of_eqv (add_respects h (eqv_refl _)).1),
    R.le_of_eqv_of_le (norm_respects (add_respects (eqv_symm h) (eqv_refl _))) ha.1.2⟩,
    R.le_trans ha.2 (R.le_of_eqv (norm_respects (Pp_respects h N)))⟩

theorem GLD_bd {j S N K : Nat} {s : Cx} (hs : GLD j S N K s) : R.Le (norm s) (R.ofQ (mq (S + N))) :=
  R.le_of_eqv_of_le (norm_respects (show Eqv (shN N s + -ofR (R.ofQ (mq N))) s from
    ⟨RE.eqv [s.re] (e1 := .add (.add (.var 0) (.const (mq N))) (.neg (.const (mq N))))
        (e2 := .var 0) fun v => by qringc,
     RE.eqv [s.im] (e1 := .add (.add (.var 0) (.const 0)) (.neg (.const 0)))
        (e2 := .var 0) fun v => by qringc⟩) |> R.eqv_symm) (bd_add hs.1.2 (bd_neg (norm_ofQ_le N)))

/-- **`Γ_N` is holomorphic** on its domain. -/
theorem GamL_holo (j S N K : Nat) : HoloOn (GLD j S N K) (GamL j S N K) := by
  have hg := holo_shift (D := GLD j S N K) (E := GD j S) (ofR (R.ofQ (mq N))) (fun z hz => hz.1)
    (fun e ha => ⟨R.le_trans ha.1 (R.le_of_eqv e.1), R.le_of_eqv_of_le (norm_respects (eqv_symm e)) ha.2⟩)
    (fun a b ha hb e => Gam_resp e _ _ _ _) (Gam_holo j S)
  have hp := holo_inv (Pp_holo (D := GLD j S N K) (fun z hz => GLD_bd hz) N) (K := K) (fun z hz => hz.2)
  exact holo_mul hg hp

end Cx

end TDLean.Constructive

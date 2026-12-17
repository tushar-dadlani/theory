/-
  TDLean.Constructive.CxDigammaRec -- **W343: EF11b, the digamma recurrence `ψ(s+1) = ψ(s) + 1/s`**.

  * `Cx.deriv_agree`: two functions equal on a set have equal derivatives at every point from which small real
    shifts stay in the set (from `Cx.deriv_unique_core`);
  * **`Cx.GamD_succ`**: `Γ′(s+1) = Γ(s) + sΓ′(s)`, the derivative of `Γ(s+1) = sΓ(s)` (`Cx.Gam_succ`);
  * **`Cx.psi_succ`**: `Γ′/Γ(s+1) = Γ′/Γ(s) + 1/s` wherever `Γ(s)`, `Γ(s+1)` and `s` are apart from `0`.

  This moves the digamma function `ψ = Γ′/Γ` from any point of the strip to the region of Stirling's formula at the
  cost of `Σ 1/(s+k)`, and keeps the constants of `ψ` near the imaginary axis free of the strip width.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEFDecay
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem zh1_alg (z h : Cx) : Eqv (z + h + ofR (R.ofQ 1)) (z + ofR (R.ofQ 1) + h) :=
  ⟨RE.eqv [(z).re, (z).im, (h).re, (h).im]
      (e1 := (.add (.add (.var 0) (.var 2)) (.const 1)))
      (e2 := (.add (.add (.var 0) (.const 1)) (.var 2)))
      fun v => by qr2,
   RE.eqv [(z).re, (z).im, (h).re, (h).im]
      (e1 := (.add (.add (.var 1) (.var 3)) (.const 0)))
      (e2 := (.add (.add (.var 1) (.const 0)) (.var 3)))
      fun v => by qr2⟩

theorem psr1_alg (s g a b : Cx) : Eqv (s * g * (a * b)) (s * a * (g * b)) :=
  ⟨RE.eqv [(s).re, (s).im, (g).re, (g).im, (a).re, (a).im, (b).re, (b).im]
      (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))))))
      (e2 := (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7))))) (.neg (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6)))))))
      fun v => by qr2,
   RE.eqv [(s).re, (s).im, (g).re, (g).im, (a).re, (a).im, (b).re, (b).im]
      (e1 := (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))))))
      (e2 := (.add (.mul (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))) (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6)))) (.mul (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))) (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7)))))))
      fun v => by qr2⟩

theorem psr2_alg (g s d a b : Cx) : Eqv ((ofR (R.ofQ 1) * g + s * d) * (a * b)) (g * b * a + s * a * (d * b)) :=
  ⟨RE.eqv [(g).re, (g).im, (s).re, (s).im, (d).re, (d).im, (a).re, (a).im, (b).re, (b).im]
      (e1 := (.add (.mul (.add (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9))))) (.neg (.mul (.add (.add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0))) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8)))))))
      (e2 := (.add (.add (.mul (.add (.mul (.var 0) (.var 8)) (.neg (.mul (.var 1) (.var 9)))) (.var 6)) (.neg (.mul (.add (.mul (.var 0) (.var 9)) (.mul (.var 1) (.var 8))) (.var 7)))) (.add (.mul (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7)))) (.add (.mul (.var 4) (.var 8)) (.neg (.mul (.var 5) (.var 9))))) (.neg (.mul (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6))) (.add (.mul (.var 4) (.var 9)) (.mul (.var 5) (.var 8))))))))
      fun v => by qr2,
   RE.eqv [(g).re, (g).im, (s).re, (s).im, (d).re, (d).im, (a).re, (a).im, (b).re, (b).im]
      (e1 := (.add (.mul (.add (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))) (.add (.mul (.var 6) (.var 9)) (.mul (.var 7) (.var 8)))) (.mul (.add (.add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0))) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4)))) (.add (.mul (.var 6) (.var 8)) (.neg (.mul (.var 7) (.var 9)))))))
      (e2 := (.add (.add (.mul (.add (.mul (.var 0) (.var 8)) (.neg (.mul (.var 1) (.var 9)))) (.var 7)) (.mul (.add (.mul (.var 0) (.var 9)) (.mul (.var 1) (.var 8))) (.var 6))) (.add (.mul (.add (.mul (.var 2) (.var 6)) (.neg (.mul (.var 3) (.var 7)))) (.add (.mul (.var 4) (.var 9)) (.mul (.var 5) (.var 8)))) (.mul (.add (.mul (.var 2) (.var 7)) (.mul (.var 3) (.var 6))) (.add (.mul (.var 4) (.var 8)) (.neg (.mul (.var 5) (.var 9))))))))
      fun v => by qr2⟩

theorem psr3_alg (a x : Cx) : Eqv (ofR (R.ofQ 1) * a + ofR (R.ofQ 1) * x) (x + a) :=
  ⟨RE.eqv [(a).re, (a).im, (x).re, (x).im]
      (e1 := (.add (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.add (.mul (.const 1) (.var 2)) (.neg (.mul (.const 0) (.var 3))))))
      (e2 := (.add (.var 2) (.var 0)))
      fun v => by qr2,
   RE.eqv [(a).re, (a).im, (x).re, (x).im]
      (e1 := (.add (.add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0))) (.add (.mul (.const 1) (.var 3)) (.mul (.const 0) (.var 2)))))
      (e2 := (.add (.var 3) (.var 1)))
      fun v => by qr2⟩


/-- **Equal functions have equal derivatives** where small real shifts stay in the set. -/
theorem deriv_agree {E : Cx → Prop} {F G F' G' : (z : Cx) → E z → Cx} {ωF ωG : Nat → Nat}
    (hF : HasDerivOnD E F F' ωF) (hG : HasDerivOnD E G G' ωG) (hFG : ∀ z hz, Eqv (F z hz) (G z hz))
    {p : Cx} (hp : E p) {M0 : Nat} (hsh : ∀ M, M0 ≤ M → E (p + ofR (R.ofQ (invSucc M)))) :
    Eqv (F' p hp) (G' p hp) := by
  refine eqv_of_norm_sub (R.le_of_le_add_small (c := 2) fun k => ?_)
  have hph := hsh (ωF k + ωG k + M0) (Nat.le_add_left _ _)
  have hn1 : R.Le (norm (ofR (R.ofQ (invSucc (ωF k + ωG k + M0))))) (R.ofQ (invSucc (ωF k))) :=
    R.le_of_eqv_of_le (norm_ofR _) (R.le_of_eqv_of_le (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg _)))
      (R.ofQ_le (invSucc_anti (by omega))))
  have hn2 : R.Le (norm (ofR (R.ofQ (invSucc (ωF k + ωG k + M0))))) (R.ofQ (invSucc (ωG k))) :=
    R.le_of_eqv_of_le (norm_ofR _) (R.le_of_eqv_of_le (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg _)))
      (R.ofQ_le (invSucc_anti (by omega))))
  have r := deriv_unique_core (hF k p _ hp hph hn1) (hG k p _ hp hph hn2) (hFG _ hph) (hFG _ hp)
  exact R.le_trans r (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc k + invSucc k))
    (e2 := .add (.const 0) (.const (ofInt ((2 : Nat) : Int) * invSucc k))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den,
        show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; iring))

theorem gd_resp {s s' : Cx} (e : Eqv s s') (u : R) : Eqv (gd s u) (gd s' u) :=
  mul_respects (eqv_refl _) (gu_resp_s e u)

/-- **`Γ′` respects equality** (any witnesses). -/
theorem GamD_resp {j j' S S' : Nat} {s s' : Cx} (e : Eqv s s') (hs : ZStrip j s)
    (hS : R.Le (norm s) (R.ofQ (mq S))) (hs' : ZStrip j' s') (hS' : R.Le (norm s') (R.ofQ (mq S'))) :
    Eqv (GamD j S s hs hS) (GamD j' S' s' hs' hS') :=
  add_respects (dLim_congr _ _ fun n => intI_congr _ _ _ _ _ _ fun τ => gd_resp e _)
    (dLim_congr _ _ fun n => intI_congr _ _ _ _ _ _ fun τ => gd_resp e _)

/-- The bound of `Γ′`. -/
abbrev GamDB (j S : Nat) : Nat := 2 * (2 * fact (S + 4)) * (0 + 2) + 2 + (2 * gKD j * (0 + 2) + 2)

theorem GamD_le {j S : Nat} {s : Cx} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S))) :
    R.Le (norm (GamD j S s hs hS)) (R.ofQ (mq (GamDB j S))) :=
  bd_add (dLim_bd (gRd_bound hS)) (dLim_bd (gLd_bound hs))

theorem re_le_shift (x : R) {q : Q} (hq : Q.Le 0 q) : R.Le x (x + R.ofQ q) :=
  R.le_trans (R.le_of_eqv (RE.eqv [x] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qr2))
    (R.add_le_add (R.le_refl _) (R.ofQ_le hq))

theorem zs_shift {j : Nat} {p : Cx} (h : ZStrip j p) {q : Q} (hq : Q.Le 0 q) : ZStrip j (p + ofR (R.ofQ q)) :=
  R.le_trans h (re_le_shift p.re hq)

theorem zs_one {j : Nat} {p : Cx} (h : ZStrip j p) : ZStrip j (p + ofR (R.ofQ 1)) :=
  zs_shift h (by decide)

theorem norm_ofR_invSucc_le (M : Nat) : R.Le (norm (ofR (R.ofQ (invSucc M)))) (R.ofQ (mq 1)) :=
  R.le_of_eqv_of_le (norm_ofR _) (R.le_of_eqv_of_le (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg _)))
    (R.ofQ_le (Q.le_trans (invSucc_le_one _) (by unfold Q.Le mq ofInt; decide))))

section
variable {j S : Nat}

/-- **`Γ′(s+1) = Γ(s) + sΓ′(s)`.** -/
theorem GamD_succ {s : Cx} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S))) :
    Eqv (GamD j (S + 1 + 1) (s + ofR (R.ofQ 1)) (zs_one hs) (bd_add (R.le_trans hS (mq_cast_le (Nat.le_succ S))) one_bd1))
      (ofR (R.ofQ 1) * Gam j (S + 1) s hs (R.le_trans hS (mq_cast_le (Nat.le_succ S))) +
        s * GamD j (S + 1) s hs (R.le_trans hS (mq_cast_le (Nat.le_succ S)))) := by
  have hA : HasDerivOnD (GD j (S + 1))
      (fun z hz => Gam j (S + 1 + 1) (z + ofR (R.ofQ 1)) (zs_one hz.1) (bd_add hz.2 one_bd1))
      (fun z hz => GamD j (S + 1 + 1) (z + ofR (R.ofQ 1)) (zs_one hz.1) (bd_add hz.2 one_bd1)) (gω j (S + 1 + 1)) := by
    intro k z h hz hzh hh
    have e := zh1_alg z h
    have h1 : GD j (S + 1 + 1) (z + ofR (R.ofQ 1)) := ⟨zs_one hz.1, bd_add hz.2 one_bd1⟩
    have h2 : GD j (S + 1 + 1) (z + ofR (R.ofQ 1) + h) :=
      ⟨R.le_of_le_of_eqv (zs_one hzh.1) e.1, R.le_of_eqv_of_le (norm_respects (eqv_symm e)) (bd_add hzh.2 one_bd1)⟩
    have d := Gam_hasDeriv j (S + 1 + 1) k (z + ofR (R.ofQ 1)) h h1 h2 hh
    exact R.le_of_eqv_of_le (norm_respects (add_respects (add_respects
      (Gam_resp e _ _ _ _) (eqv_refl _)) (eqv_refl _))) d
  have hB := mulD (id_hasDerivOnD (GD j (S + 1))) (Gam_hasDeriv j (S + 1))
    (BF := S + 1) (BF' := 1) (BG := GamB j (S + 1)) (BG' := GamDB j (S + 1))
    (fun z hz => hz.2) (fun _ _ => one_bd1) (fun z hz => Gam_le hz.1 hz.2) (fun z hz => GamD_le hz.1 hz.2)
  exact deriv_agree hA hB (fun z hz => Gam_succ hz.1 hz.2 (zs_one hz.1) (bd_add hz.2 one_bd1))
    (p := s) ⟨hs, R.le_trans hS (mq_cast_le (Nat.le_succ S))⟩
    (M0 := 0) (fun M _ => ⟨zs_shift hs (invSucc_nonneg M), bd_add hS (norm_ofR_invSucc_le M)⟩)

/-- **`ψ(s+1) = ψ(s) + 1/s`.** -/
theorem psi_succ {s : Cx} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S)))
    (a : Apart0 (Gam j (S + 1) s hs (R.le_trans hS (mq_cast_le (Nat.le_succ S)))))
    (b : Apart0 (Gam j (S + 1 + 1) (s + ofR (R.ofQ 1)) (zs_one hs)
      (bd_add (R.le_trans hS (mq_cast_le (Nat.le_succ S))) one_bd1)))
    (c : Apart0 s) :
    Eqv (GamD j (S + 1 + 1) (s + ofR (R.ofQ 1)) (zs_one hs) (bd_add (R.le_trans hS (mq_cast_le (Nat.le_succ S))) one_bd1) *
        inv _ b)
      (GamD j (S + 1) s hs (R.le_trans hS (mq_cast_le (Nat.le_succ S))) * inv _ a + inv s c) := by
  have hg := Gam_succ hs (R.le_trans hS (mq_cast_le (Nat.le_succ S))) (zs_one hs)
    (bd_add (R.le_trans hS (mq_cast_le (Nat.le_succ S))) one_bd1)
  -- `1/Γ(s+1) = (1/s)(1/Γ(s))`
  have hc : Eqv (inv _ b) (inv s c * inv _ a) :=
    inv_unique (mul_inv _ b) (eqv_trans (mul_respects hg (eqv_refl _)) (eqv_trans (psr1_alg _ _ _ _)
      (eqv_trans (mul_respects (mul_inv s c) (mul_inv _ a)) (one_mul_eqv' _))))
  refine eqv_trans (mul_respects (GamD_succ hs hS) hc) (eqv_trans (psr2_alg _ _ _ _ _) ?_)
  exact eqv_trans (add_respects (mul_respects (mul_inv _ a) (eqv_refl _)) (mul_respects (mul_inv s c) (eqv_refl _)))
    (psr3_alg _ _)

end

end Cx

end TDLean.Constructive

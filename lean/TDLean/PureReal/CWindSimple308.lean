/-
  TDLean.PureReal.CWindSimple308 -- **H344: the zeros counted by the winding number are simple, quantitatively, with no axioms at all** (the parts of `TDLean.Constructive.CxWindSimple` the
  height-308 chain uses).

  Guards: `TDLean/Audit/PureRealWave444.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CLowPt308
import TDLean.PureReal.CZPtGen308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

set_option linter.unusedSimpArgs false

namespace C


theorem subc_der_alg (A B Cc h c : C) :
    Eqv (((A + -c) + -(B + -c)) + -(Cc * h)) ((A + -B) + -(Cc * h)) :=
  ⟨RE.eqvQ [(A).re, (A).im, (B).re, (B).im, (Cc).re, (Cc).im, (h).re, (h).im, (c).re, (c).im]
      (e1 := (.add (.add (.add (.var 0) (.neg (.var 8))) (.neg (.add (.var 2) (.neg (.var 8))))) (.neg (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))))))
      (e2 := (.add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))))) (by decide +kernel),
    RE.eqvQ [(A).re, (A).im, (B).re, (B).im, (Cc).re, (Cc).im, (h).re, (h).im, (c).re, (c).im]
      (e1 := (.add (.add (.add (.var 1) (.neg (.var 9))) (.neg (.add (.var 3) (.neg (.var 9))))) (.neg (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6))))))
      (e2 := (.add (.add (.var 1) (.neg (.var 3))) (.neg (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))))) (by decide +kernel)⟩

theorem subc_sub_alg (A B c : C) :
    Eqv ((A + -c) + -(B + -c)) (A + -B) :=
  ⟨RE.eqvQ [(A).re, (A).im, (B).re, (B).im, (c).re, (c).im]
      (e1 := (.add (.add (.var 0) (.neg (.var 4))) (.neg (.add (.var 2) (.neg (.var 4))))))
      (e2 := (.add (.var 0) (.neg (.var 2)))) (by decide +kernel),
    RE.eqvQ [(A).re, (A).im, (B).re, (B).im, (c).re, (c).im]
      (e1 := (.add (.add (.var 1) (.neg (.var 5))) (.neg (.add (.var 3) (.neg (.var 5))))))
      (e2 := (.add (.var 1) (.neg (.var 3)))) (by decide +kernel)⟩

theorem subc_diff_alg (A c : C) :
    Eqv ((A + -c) + -A) (-c) :=
  ⟨RE.eqvQ [(A).re, (A).im, (c).re, (c).im]
      (e1 := (.add (.add (.var 0) (.neg (.var 2))) (.neg (.var 0))))
      (e2 := (.neg (.var 2))) (by decide +kernel),
    RE.eqvQ [(A).re, (A).im, (c).re, (c).im]
      (e1 := (.add (.add (.var 1) (.neg (.var 3))) (.neg (.var 1))))
      (e2 := (.neg (.var 3))) (by decide +kernel)⟩

theorem cancel_add_alg (X W : C) :
    Eqv W ((X + W) + -X) :=
  ⟨RE.eqvQ [(X).re, (X).im, (W).re, (W).im]
      (e1 := (.var 2))
      (e2 := (.add (.add (.var 0) (.var 2)) (.neg (.var 0)))) (by decide +kernel),
    RE.eqvQ [(X).re, (X).im, (W).re, (W).im]
      (e1 := (.var 3))
      (e2 := (.add (.add (.var 1) (.var 3)) (.neg (.var 1)))) (by decide +kernel)⟩

theorem assoc3_alg (z w P G : C) :
    Eqv ((z + -w) * (P * G)) (((z + -w) * P) * G) :=
  ⟨RE.eqvQ [(z).re, (z).im, (w).re, (w).im, (P).re, (P).im, (G).re, (G).im]
      (e1 := (.add (.mul (.add (.var 0) (.neg (.var 2))) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.neg (.mul (.add (.var 1) (.neg (.var 3))) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))))))
      (e2 := (.add (.mul (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 4)) (.neg (.mul (.add (.var 1) (.neg (.var 3))) (.var 5)))) (.var 6)) (.neg (.mul (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 5)) (.mul (.add (.var 1) (.neg (.var 3))) (.var 4))) (.var 7))))) (by decide +kernel),
    RE.eqvQ [(z).re, (z).im, (w).re, (w).im, (P).re, (P).im, (G).re, (G).im]
      (e1 := (.add (.mul (.add (.var 0) (.neg (.var 2))) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.mul (.add (.var 1) (.neg (.var 3))) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7)))))))
      (e2 := (.add (.mul (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 4)) (.neg (.mul (.add (.var 1) (.neg (.var 3))) (.var 5)))) (.var 7)) (.mul (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 5)) (.mul (.add (.var 1) (.neg (.var 3))) (.var 4))) (.var 6)))) (by decide +kernel)⟩

theorem der0_alg (G Gp w : C) :
    Eqv (ofR (R.ofQ 1) * G + (w + -w) * Gp) G :=
  ⟨RE.eqvQ [(G).re, (G).im, (Gp).re, (Gp).im, (w).re, (w).im]
      (e1 := (.add (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.add (.mul (.add (.var 4) (.neg (.var 4))) (.var 2)) (.neg (.mul (.add (.var 5) (.neg (.var 5))) (.var 3))))))
      (e2 := (.var 0)) (by decide +kernel),
    RE.eqvQ [(G).re, (G).im, (Gp).re, (Gp).im, (w).re, (w).im]
      (e1 := (.add (.add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0))) (.add (.mul (.add (.var 4) (.neg (.var 4))) (.var 3)) (.mul (.add (.var 5) (.neg (.var 5))) (.var 2)))))
      (e2 := (.var 1)) (by decide +kernel)⟩

theorem derj_alg (G Gp z w : C) :
    Eqv (ofR (R.ofQ 1) * ofR (R.ofQ 0) + (z + -w) * Gp) ((z + -w) * Gp) :=
  ⟨RE.eqvQ [(G).re, (G).im, (Gp).re, (Gp).im, (z).re, (z).im, (w).re, (w).im]
      (e1 := (.add (.add (.mul (.const 1) (.const 0)) (.neg (.mul (.const 0) (.const 0)))) (.add (.mul (.add (.var 4) (.neg (.var 6))) (.var 2)) (.neg (.mul (.add (.var 5) (.neg (.var 7))) (.var 3))))))
      (e2 := (.add (.mul (.add (.var 4) (.neg (.var 6))) (.var 2)) (.neg (.mul (.add (.var 5) (.neg (.var 7))) (.var 3))))) (by decide +kernel),
    RE.eqvQ [(G).re, (G).im, (Gp).re, (Gp).im, (z).re, (z).im, (w).re, (w).im]
      (e1 := (.add (.add (.mul (.const 1) (.const 0)) (.mul (.const 0) (.const 0))) (.add (.mul (.add (.var 4) (.neg (.var 6))) (.var 3)) (.mul (.add (.var 5) (.neg (.var 7))) (.var 2)))))
      (e2 := (.add (.mul (.add (.var 4) (.neg (.var 6))) (.var 3)) (.mul (.add (.var 5) (.neg (.var 7))) (.var 2)))) (by decide +kernel)⟩

theorem wsum_alg (Cc X W : C) :
    Eqv (Cc + (Cc * X + W)) ((Cc + Cc * X) + W) :=
  ⟨RE.eqvQ [(Cc).re, (Cc).im, (X).re, (X).im, (W).re, (W).im]
      (e1 := (.add (.var 0) (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.var 4))))
      (e2 := (.add (.add (.var 0) (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3))))) (.var 4))) (by decide +kernel),
    RE.eqvQ [(Cc).re, (Cc).im, (X).re, (X).im, (W).re, (W).im]
      (e1 := (.add (.var 1) (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var 5))))
      (e2 := (.add (.add (.var 1) (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2)))) (.var 5))) (by decide +kernel)⟩

/-! ## Subtracting a constant -/

/-- `F − c` with the same derivative. -/
def HoloR.subc {r : Rct} {F F' : C → C} (h : HoloR r F F') (c : C) {Bc : Nat} (hc : R.Le (n1 c) (R.ofQ (qn Bc))) :
    HoloR r (fun z => F z + -c) F' :=
  ⟨h.ωd, h.ωF, h.ωF', h.B + Bc, h.B',
    fun k z hh hz hzh hle => R.le_of_eqv_of_le (n1_respects (subc_der_alg _ _ _ _ _)) (h.der k z hh hz hzh hle),
    fun k z w hz hw hle => R.le_of_eqv_of_le (n1_respects (subc_sub_alg _ _ _)) (h.uF k z w hz hw hle),
    h.uF',
    fun z hz => R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add (h.bF z hz) (R.le_of_eqv_of_le (n1_neg _) hc))
      (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (mq_addQ _ _))))),
    h.bF', fun e => add_respects (h.eF e) (eqv_refl _), h.eF'⟩

/-! ## Minimum modulus from the winding number -/

theorem c2pi_mq0 : Eqv (c2pi * ofR (R.ofQ (qn 0))) (ofR (R.ofQ 0)) :=
  eqv_trans (mul_respects (eqv_refl _) (ofR_respects (R.ofQ_eqv (by decide)))) (mul_zero_eqv _)

/-- **`|H(z*)| ≥ 1/(4c+4)`** for `H` with winding number `0` and `|H| ≥ 1/(c+1)` on `∂r`, at a `ZPt` point. -/
theorem low_inside {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {x0 y0 : Q} {K : Nat}
    (hin : ∀ z, r.In z → R.Le (n1 (z + -ctr x0 y0)) (R.ofQ (qn (K + 1) * invSucc 3)))
    {H H' : C → C} (hH : HoloR r H H') (hHB : HoloR (bigSq x0 y0 (4 * pw32 1 K - 1)) H H')
    {c : Nat} (hlow : BdLowF r H c) (hw0 : Eqv (windI hH (2 * (2 * c + 1) + 1 + 1) hM) (c2pi * ofR (R.ofQ (qn 0))))
    (p : ZPt r M) : R.Le (R.ofQ (invSucc (2 * (2 * c + 1) + 1))) (n1 (H p.z)) := by
  rcases (ltQ_margin (2 * c + 1)).cotrans (n1 (H p.z)) with h | h
  · exact R.le_of_lt h
  · exfalso
    have hsm : R.Le (n1 (H p.z)) (R.ofQ (invSucc (2 * c + 1))) := R.le_of_lt h
    have hBc : R.Le (n1 (H p.z)) (R.ofQ (qn 1)) :=
      R.le_trans hsm (R.ofQ_le (Q.le_trans (Q.invSucc_le_one _) (Q.le_of_eqv one_mq)))
    have hK := hH.subc (H p.z) hBc
    have hKB := hHB.subc (H p.z) hBc
    have hdouble : R.Le (R.ofQ (invSucc (2 * c + 1)) + R.ofQ (invSucc (2 * c + 1))) (R.ofQ (invSucc c)) :=
      R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (Q.invSucc_double c)))
    have lowK : ∀ z, R.Le (R.ofQ (invSucc c)) (n1 (H z)) → R.Le (R.ofQ (invSucc (2 * c + 1))) (n1 (H z + -H p.z)) :=
      fun z hz => R.le_of_add_le_add_r (Y := n1 (H p.z)) (R.le_trans (R.add_le_add (R.le_refl _) hsm)
        (R.le_trans hdouble (R.le_trans hz (R.le_of_le_of_eqv (norm_split_w (H z) (H p.z)) (R.add_commW _ _)))))
    have hlowK : BdLowF r (fun z => H z + -H p.z) (2 * c + 1) := fun t =>
      ⟨lowK _ (hlow t).1, lowK _ (hlow t).2.1, lowK _ (hlow t).2.2.1, lowK _ (hlow t).2.2.2⟩
    have rou : ∀ z, R.Le (R.ofQ (invSucc c)) (n1 (H z)) →
        R.Le (n1 ((H z + -H p.z) + -H z) + R.ofQ (invSucc (2 * c + 1))) (n1 (H z)) := fun z hz =>
      R.le_trans (R.add_le_add (R.le_of_eqv_of_le (R.eqv_trans (n1_respects (subc_diff_alg _ _)) (n1_neg _)) hsm)
        (R.le_refl _)) (R.le_trans hdouble hz)
    have hR : BdRou r (fun z => H z + -H p.z) H (2 * c + 1) := fun t =>
      ⟨rou _ (hlow t).1, rou _ (hlow t).2.1, rou _ (hlow t).2.2.1, rou _ (hlow t).2.2.2⟩
    obtain ⟨m, hm, hwK⟩ := wind_ge hM hM1 hin (A := 0) 1 hK hKB (fun _ => p) (fun _ _ => sub_self_zero _)
      (fun i j hi hj hij => absurd ((Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hi)).trans (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ hj)).symm) hij) hlowK
    have e1 := rouche hK hH (E' := 2 * (2 * (2 * c + 1) + 1) + 1) (Nat.le_refl _) hM hM1 hR
    have e2 := windI_mod hH (c := c) (E1 := 2 * (2 * (2 * c + 1) + 1) + 1) (E2 := 2 * (2 * c + 1) + 1) (ms_le _) (Nat.le_refl _) hM hlow
    have e : Eqv (c2pi * ofR (R.ofQ (qn m))) (c2pi * ofR (R.ofQ (qn 0))) :=
      eqv_trans (eqv_symm hwK) (eqv_trans e1 (eqv_trans e2 hw0))
    have hm0 : m = 0 := int_close (n := Z.ofNat m) (k := Z.ofNat 0)
      (R.le_trans (R.le_of_eqv (n1_zero_eqv (eqv_trans (add_respects e (eqv_refl _)) (sub_self_zero _))))
      (R.ofQ_le (by decide)))
    rw [hm0] at hm
    exact absurd hm (by decide)

/-! ## Products over the zeros -/

/-- The points of the first `n` entries. -/
def ptsList {r : Rct} {M : Nat} (zs : Nat → ZPt r M) : Nat → List C
  | 0 => []
  | n + 1 => (zs 0).z :: ptsList (fun i => zs (i + 1)) n

/-- `Π_{w ∈ l} (z − w)`. -/
def prodZ : List C → C → C
  | [], _ => ofR (R.ofQ 1)
  | w :: l, z => (z + -w) * prodZ l z

theorem mem_ptsList {r : Rct} {M : Nat} : ∀ (zs : Nat → ZPt r M) (n : Nat) {w : C}, w ∈ ptsList zs n → ∃ i, i < n ∧ w = (zs i).z
  | _, 0, _, h => nomatch h
  | zs, n + 1, w, h => by
    cases h with
    | head => exact ⟨0, Nat.succ_pos n, rfl⟩
    | tail _ e =>
      obtain ⟨i, hi, e'⟩ := mem_ptsList (fun i => zs (i + 1)) n e
      exact ⟨i + 1, Nat.succ_lt_succ hi, e'⟩

theorem ptsList_length {r : Rct} {M : Nat} : ∀ (zs : Nat → ZPt r M) (n : Nat), (ptsList zs n).length = n
  | _, 0 => rfl
  | zs, n + 1 => congrArg (· + 1) (ptsList_length (fun i => zs (i + 1)) n)

theorem q_half_A (A : Nat) (x : Q) : Q.Eqv (invSucc 1 * (invSucc A * x)) (x * invSucc (2 * A + 1)) := by
  generalize x = y; pring

/-- **`|Π(z − w)| ≥ (1/(2A+2))^|l|`** when every `|z − w| ≥ 1/(A+1)`. -/
theorem norm_prodL_ge {A : Nat} : ∀ (l : List C) (z : C), (∀ w, w ∈ l → R.Le (R.ofQ (invSucc A)) (n1 (z + -w))) →
    R.Le (R.ofQ (qpw (invSucc (2 * A + 1)) l.length)) (n1 (prodZ l z))
  | [], _, _ => R.le_of_eqv (R.eqv_symm n1_ofR_one)
  | w :: l, z, h => by
    have ih := norm_prodL_ge l z (fun w' hw' => h w' (List.Mem.tail w hw'))
    have hw := h w (List.Mem.head _)
    refine R.le_trans ?_ (norm_mul_ge (z + -w) (prodZ l z))
    refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.ofQ_eqv (Q.eqv_symm' (q_half_A A _))) (R.eqv_trans (R.eqv_symm (ofQ_mulW _ _))
      (R.mul_respects (R.eqv_refl _) (R.eqv_symm (ofQ_mulW _ _)))))) ?_
    exact R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg 1)) (rmul_le2 hw ih (n1_nonneg _) (R.ofQ_le (qpw_nonneg' (Q.invSucc_nonneg _) _)))

theorem qpw_step (A n : Nat) (x : Q) :
    Q.Eqv ((invSucc 1 * qpw (invSucc (2 * A + 1)) (n + 1)) * x)
      (invSucc 1 * (invSucc A * ((invSucc 1 * qpw (invSucc (2 * A + 1)) n) * x))) := by
  show Q.Eqv ((invSucc 1 * (qpw (invSucc (2 * A + 1)) n * invSucc (2 * A + 1))) * x) _
  generalize qpw (invSucc (2 * A + 1)) n = P; generalize x = y; pring

theorem qpw_anti_succ {a : Q} (h0 : Q.Le 0 a) (h1 : Q.Le a 1) (n : Nat) : Q.Le (qpw a (n + 1)) (qpw a n) :=
  Q.le_of_le_of_eqv (Q.mul_le_mul_left' (qpw_nonneg' h0 n) h1) (Q.mul_one _)

/-! ## The full factorisation -/

theorem c2pi_wsum (n : Nat) (W : C) :
    Eqv (c2pi + (c2pi * ofR (R.ofQ (qn n)) + W)) (c2pi * ofR (R.ofQ (qn (n + 1))) + W) :=
  eqv_trans (wsum_alg _ _ _) (add_respects (c2pi_succ n) (eqv_refl _))

/-- **`F = Π(z − zᵢ)·H` with `H` holomorphic, bounded below on `∂r`, `∮F'/F = 2πi·n + ∮H'/H`, and
  `|F'(zⱼ)| ≥ ½(1/(2A+2))ⁿ|H(zⱼ)|`.** -/
theorem quot_ge {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {x0 y0 : Q} {K : Nat}
    (hin : ∀ z, r.In z → R.Le (n1 (z + -ctr x0 y0)) (R.ofQ (qn (K + 1) * invSucc 3))) {A : Nat} (b : Nat) :
    ∀ (n : Nat) {F F' : C → C} (hF : HoloR r F F') (_hB : HoloR (bigSq x0 y0 (4 * pw32 (b + n) K - 1)) F F')
      (zs : Nat → ZPt r M) (_h0s : ∀ i, i < n → Eqv (F (zs i).z) (ofR (R.ofQ 0)))
      (_hap : ∀ i j, i < n → j < n → i ≠ j → R.Le (R.ofQ (invSucc A)) (n1 ((zs i).z + -(zs j).z)))
      {c : Nat} (hlow : BdLowF r F c),
      ∃ (H H' : C → C) (hH : HoloR r H H') (_ : HoloR (bigSq x0 y0 (4 * pw32 b K - 1)) H H') (cH : Nat),
        BdLowF r H cH ∧
        (∀ z, r.In z → Eqv (F z) (prodZ (ptsList zs n) z * H z)) ∧
        (∀ j, j < n → R.Le (R.ofQ (invSucc 1 * qpw (invSucc (2 * A + 1)) n) * n1 (H (zs j).z)) (n1 (F' (zs j).z))) ∧
        Eqv (windI hF (2 * (2 * c + 1) + 1 + 1) hM) (c2pi * ofR (R.ofQ (qn n)) + windI hH (2 * (2 * cH + 1) + 1 + 1) hM)
  | 0, F, F', hF, hB, _, _, _, c, hlow =>
    ⟨F, F', hF, hB, c, hlow, fun z _ => eqv_symm (one_mul_eqv' _), fun _ hj => absurd hj (Nat.not_lt_zero _),
      eqv_symm (eqv_trans (add_respects c2pi_mq0 (eqv_refl _)) (zero_add' _))⟩
  | n + 1, F, F', hF, hB, zs, h0s, hap, c, hlow => by
    have hin' := hin_lift hin (b + n + 1)
    have hsub' := hsub_sq x0 y0 (b + n + 1) K
    have h00 := h0s 0 (Nat.succ_pos n)
    have hG := Gq_holo hB (ctr x0 y0) (Lv (b + n + 1) K) hsub' (hin' _ (zs 0).hz) (hin_sq x0 y0 (b + n) K)
    have e1 := wind_div hF hB hin' hsub' hM hM1 (zs 0).hz h00 (zs 0).hpx (zs 0).hpy (zs 0).hx1 (zs 0).hx2 (zs 0).hy1 (zs 0).hy2
      (zs 0).hδ (zs 0).hdc hlow
    have hGz : ∀ i, i < n → Eqv (Gq hB (ctr x0 y0) (Lv (b + n + 1) K) hsub' (hin' _ (zs 0).hz) (zs (i + 1)).z) (ofR (R.ofQ 0)) :=
      fun i hi => zero_of_mul_apart ⟨A, hap (i + 1) 0 (Nat.succ_lt_succ hi) (Nat.succ_pos n) (fun h => Nat.noConfusion h)⟩
        (eqv_trans (eqv_symm (Gq_eq hB (ctr x0 y0) (Lv (b + n + 1) K) hsub' (hin' _ (zs 0).hz) h00 (hin' _ (zs (i + 1)).hz)))
          (h0s (i + 1) (Nat.succ_lt_succ hi)))
    have hap' : ∀ i j, i < n → j < n → i ≠ j → R.Le (R.ofQ (invSucc A)) (n1 ((zs (i + 1)).z + -(zs (j + 1)).z)) :=
      fun i j hi hj hij => hap (i + 1) (j + 1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hj) (fun h => hij (Nat.succ.inj h))
    have hlow' := Gq_low hB (ctr x0 y0) (Lv (b + n + 1) K) hsub' (hin' _ (zs 0).hz) hin' hM (zs 0).hz h00 hM1 hlow
    obtain ⟨H, H', hH, hHB, cH, hlowH, prodG, derG, windG⟩ := quot_ge hM hM1 hin b n (Gq_holo hB (ctr x0 y0) (Lv (b + n + 1) K) hsub' (hin' _ (zs 0).hz) hin') hG (fun i => zs (i + 1)) hGz hap' hlow'
    refine ⟨H, H', hH, hHB, cH, hlowH, ?_, ?_, ?_⟩
    · intro z hz
      exact eqv_trans (Gq_eq hB (ctr x0 y0) (Lv (b + n + 1) K) hsub' (hin' _ (zs 0).hz) h00 (hin' z hz))
        (eqv_trans (mul_respects (eqv_refl _) (prodG z hz)) (assoc3_alg _ _ _ _))
    · intro j hj
      have dj := Gq_eq' hB (ctr x0 y0) (Lv (b + n + 1) K) hsub' (hin' _ (zs 0).hz) hin' hM (zs 0).hz h00 hF (zs j).hz
      have hq1 : Q.Le 0 (invSucc (2 * A + 1)) := Q.invSucc_nonneg _
      cases j with
      | zero =>
        -- `F'(z₀) = G(z₀) = Π(z₀ − zᵢ) H(z₀)`
        have e : Eqv (F' (zs 0).z) (prodZ (ptsList (fun i => zs (i + 1)) n) (zs 0).z * H (zs 0).z) :=
          eqv_trans dj (eqv_trans (der0_alg _ _ _) (prodG _ (zs 0).hz))
        have hpr : R.Le (R.ofQ (qpw (invSucc (2 * A + 1)) n)) (n1 (prodZ (ptsList (fun i => zs (i + 1)) n) (zs 0).z)) := by
          refine R.le_of_eqv_of_le (R.ofQ_eqv (by rw [ptsList_length]; exact Q.eqv_refl' _)) (norm_prodL_ge (A := A) _ _ fun w hw => ?_)
          obtain ⟨i, hi, rfl⟩ := mem_ptsList _ n hw
          exact hap 0 (i + 1) (Nat.succ_pos n) (Nat.succ_lt_succ hi) (fun h => Nat.noConfusion h)
        refine R.le_trans ?_ (R.le_of_eqv_of_le (R.eqv_symm (n1_respects e)) (R.le_refl _))
        refine R.le_trans ?_ (norm_mul_ge _ _)
        refine R.le_trans (R.le_of_eqv (R.eqv_trans (R.mul_respects (R.eqv_symm (ofQ_mulW (invSucc 1) (qpw (invSucc (2 * A + 1)) (n + 1)))) (R.eqv_refl _)) (R.mul_assoc _ _ _))) ?_
        refine R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg 1)) (rmul_le2 (R.le_trans (R.ofQ_le (qpw_anti_succ hq1 (Q.invSucc_le_one _) n)) hpr)
          (R.le_refl _) (n1_nonneg _) (n1_nonneg _))
      | succ j' =>
        have hj' : j' < n := Nat.lt_of_succ_lt_succ hj
        -- `F'(zⱼ) = (zⱼ − z₀) G'(zⱼ)`
        have e : Eqv (F' (zs (j' + 1)).z) (((zs (j' + 1)).z + -(zs 0).z) *
            Gq' hB (ctr x0 y0) (Lv (b + n + 1) K) hsub' (hin' _ (zs 0).hz) (zs (j' + 1)).z) :=
          eqv_trans dj (eqv_trans (add_respects (mul_respects (eqv_refl _) (hGz j' hj')) (eqv_refl _)) (derj_alg (ofR (R.ofQ 0)) _ _ _))
        have hapj := hap (j' + 1) 0 hj (Nat.succ_pos n) (fun h => Nat.noConfusion h)
        refine R.le_trans ?_ (R.le_of_eqv_of_le (R.eqv_symm (n1_respects e)) (R.le_refl _))
        refine R.le_trans ?_ (norm_mul_ge _ _)
        refine R.le_trans ?_ (R.mul_le_mul_left (R.ofQ_le (Q.invSucc_nonneg 1)) (rmul_le2 hapj (derG j' hj') (n1_nonneg _)
          (R.mul_nonneg (R.ofQ_le (Q.mul_nonneg (Q.invSucc_nonneg 1) (qpw_nonneg' hq1 n))) (n1_nonneg _))))
        refine R.le_of_eqv ?_
        -- `½ (1/(2A+2))^{n+1} · X ≡ ½ (1/(A+1) · (½ (1/(2A+2))^n · X))`
        exact RE.eqv [n1 (H (zs (j' + 1)).z)]
          (e1 := .mul (.const (invSucc 1 * qpw (invSucc (2 * A + 1)) (n + 1))) (.var 0))
          (e2 := .mul (.const (invSucc 1)) (.mul (.const (invSucc A)) (.mul (.const (invSucc 1 * qpw (invSucc (2 * A + 1)) n)) (.var 0))))
          fun vv => by show Q.Eqv ((invSucc 1 * qpw (invSucc (2 * A + 1)) (n + 1)) * (vv 0)) ((invSucc 1) * ((invSucc A) * ((invSucc 1 * qpw (invSucc (2 * A + 1)) n) * (vv 0)))); generalize vv 0 = v0; pring
    · exact eqv_trans e1 (eqv_trans (add_respects (eqv_refl _) windG) (c2pi_wsum n _))

/-! ## Simplicity -/

theorem Q.lt_zero_mul {a b : Q} (ha : Q.Lt 0 a) (hb : Q.Lt 0 b) : Q.Lt 0 (a * b) := Q.mul_pos ha hb

theorem invSucc_posQ (k : Nat) : Q.Lt 0 (invSucc k) := Q.invSucc_pos k

theorem qpw_posW {a : Q} (ha : Q.Lt 0 a) : ∀ n, Q.Lt 0 (qpw a n)
  | 0 => show Q.Lt 0 1 from by decide
  | n + 1 => Q.lt_zero_mul (qpw_posW ha n) ha

/-- **The zeros counted exactly are simple, with an explicit positive lower bound on `|F'(zⱼ)|`.** -/
theorem simple_of_count {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {x0 y0 : Q} {K : Nat}
    (hin : ∀ z, r.In z → R.Le (n1 (z + -ctr x0 y0)) (R.ofQ (qn (K + 1) * invSucc 3))) {A : Nat} (n : Nat)
    {F F' : C → C} (hF : HoloR r F F') (hB : HoloR (bigSq x0 y0 (4 * pw32 (1 + n) K - 1)) F F')
    (zs : Nat → ZPt r M) (h0s : ∀ i, i < n → Eqv (F (zs i).z) (ofR (R.ofQ 0)))
    (hap : ∀ i j, i < n → j < n → i ≠ j → R.Le (R.ofQ (invSucc A)) (n1 ((zs i).z + -(zs j).z)))
    {c : Nat} (hlow : BdLowF r F c) (hcount : Eqv (windI hF (2 * (2 * c + 1) + 1 + 1) hM) (c2pi * ofR (R.ofQ (qn n)))) :
    ∀ j, j < n → ∃ q : Q, Q.Lt 0 q ∧ R.Le (R.ofQ q) (n1 (F' (zs j).z)) := by
  obtain ⟨H, H', hH, hHB, cH, hlowH, _, derH, windH⟩ := quot_ge hM hM1 hin (A := A) 1 n hF hB zs h0s hap hlow
  have hw0 : Eqv (windI hH (2 * (2 * cH + 1) + 1 + 1) hM) (c2pi * ofR (R.ofQ (qn 0))) :=
    eqv_trans (cancel_add_alg (c2pi * ofR (R.ofQ (qn n))) _) (eqv_trans (add_respects (eqv_trans (eqv_symm windH) hcount) (eqv_refl _))
      (eqv_trans (sub_self_zero _) (eqv_symm c2pi_mq0)))
  intro j hj
  have hHj := low_inside hM hM1 hin hH hHB hlowH hw0 (zs j)
  refine ⟨invSucc 1 * qpw (invSucc (2 * A + 1)) n * invSucc (2 * (2 * cH + 1) + 1),
    Q.lt_zero_mul (Q.lt_zero_mul (invSucc_posQ 1) (qpw_posW (invSucc_posQ _) n)) (invSucc_posQ _), ?_⟩
  exact R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_mulW _ _))) (R.le_trans (R.mul_le_mul_left
    (R.ofQ_le (Q.mul_nonneg (Q.invSucc_nonneg 1) (qpw_nonneg' (Q.invSucc_nonneg _) n))) hHj) (derH j hj))

end C

end TDLean.PureReal

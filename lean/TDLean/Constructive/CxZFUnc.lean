/-
  TDLean.Constructive.CxZFUnc -- **W297b: the zero-free region, unconditionally in the height**.

  For a zero `ρ = β + iγ` of `ζ` (`G(ρ) = 1 + (ρ−1)η(ρ) = 0`) with `1/2 ≤ β ≤ 2` and `|γ| ≤ T`:
  **`β ≤ 1 − 1/(7 M(blen(2T+10)) + 7 + B₀)`** (`Cx.zero_free_unc`), `M(L) = 8(aL + b) + 6C₀ + 47`, `B₀` a fixed
  constant. No rounded heights and no threshold in the hypotheses:
  * `Cx.zf_low`: `|γ| ≤ T₀ + 2` is handled by the fixed-width rectangle `Cx.wden_apart`: `β ≤ 1 − δ(T₀ + 2)`;
  * `γ ≥ T₀` by `Cx.zf_high` (rounding inside the proof);
  * `γ ≤ −T₀` by conjugation: `ρ̄` is again a zero (`Cx.G_conj_zero`, through `|ζ_C(ρ̄)| = |ζ_C(ρ)|`);
  the threshold `T₀ = 2^(2 blen(4C) + 32)` is a closed term, and the three cases are split on a rational reading of `γ`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZFRound
import TDLean.Constructive.CxZetaApart
import TDLean.Constructive.CxZetaSide
import TDLean.Constructive.CxZetaLog

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem zcG_alg (d i e : Cx) : Eqv (i * (ofR (R.ofQ 1) + d * e)) (i + (d * i) * e) :=
  ⟨RE.eqv [d.re, d.im, i.re, i.im, e.re, e.im]
      (e1 := (.add (.mul (.var 2) (.add (.const 1) (.add (.mul (.var 0) (.var 4)) (.neg (.mul
        (.var 1) (.var 5)))))) (.neg (.mul (.var 3) (.add (.const 0) (.add (.mul (.var 0) (.var
        5)) (.mul (.var 1) (.var 4))))))))
      (e2 := (.add (.var 2) (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var
        3)))) (.var 4)) (.neg (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var
        5))))))
      fun v => by qrc,
    RE.eqv [d.re, d.im, i.re, i.im, e.re, e.im]
      (e1 := (.add (.mul (.var 2) (.add (.const 0) (.add (.mul (.var 0) (.var 5)) (.mul (.var 1)
        (.var 4))))) (.mul (.var 3) (.add (.const 1) (.add (.mul (.var 0) (.var 4)) (.neg (.mul
        (.var 1) (.var 5))))))))
      (e2 := (.add (.var 3) (.add (.mul (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var
        3)))) (.var 5)) (.mul (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.var
        4)))))
      fun v => by qrc⟩

theorem one_mul_alg (e : Cx) : Eqv (ofR (R.ofQ 1) * e) e :=
  ⟨RE.eqv [e.re, e.im]
      (e1 := (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1)))))
      (e2 := (.var 0))
      fun v => by qrc,
    RE.eqv [e.re, e.im]
      (e1 := (.add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0))))
      (e2 := (.var 1))
      fun v => by qrc⟩

theorem norm_mul_zero (z w : Cx) (h : R.Le (norm w) (R.ofQ 0)) : R.Le (norm (z * w)) (R.ofQ 0) :=
  R.le_trans (norm_mul_le _ _) (R.le_trans (R.mul_le_mul_left' (norm_nonneg z) h) (R.le_of_eqv (RE.eqv [norm z]
    (e1 := .mul (.var 0) (.const 0)) (e2 := .const 0) fun v => by qrc)))

/-- `G(s) = 0` with `s` apart from `1` gives `ζ_C(s) = 0`. -/
theorem zetaC_zero {j S : Nat} {s : Cx} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S))) (a : Apart s (ofR (R.ofQ 1)))
    (hz : Eqv (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * eta j S s hs hS) (ofR (R.ofQ 0))) :
    R.Le (norm (zetaC j S s hs hS a)) (R.ofQ 0) := by
  have e : Eqv (inv (s + -ofR (R.ofQ 1)) a * (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * eta j S s hs hS))
      (zetaC j S s hs hS a) :=
    eqv_trans (zcG_alg _ _ _) (add_respects (eqv_refl _) (eqv_trans (mul_respects (mul_inv _ a) (eqv_refl _))
      (one_mul_alg _)))
  exact R.le_of_eqv_of_le (norm_respects (eqv_symm e)) (norm_mul_zero _ _ (R.le_of_eqv (norm_zero_eqv hz)))

/-- **The conjugate of a zero is a zero**: `G(ρ) = 0`, `ρ` apart from `1` ⇒ `G(ρ̄) = 0`. -/
theorem G_conj_zero {S : Nat} {ρ : Cx} (hs : ZStrip 1 ρ) (hS : R.Le (norm ρ) (R.ofQ (mq S)))
    (a : Apart ρ (ofR (R.ofQ 1))) (hS' : R.Le (norm (conj ρ)) (R.ofQ (mq S)))
    (hz : Eqv (ofR (R.ofQ 1) + (ρ + -ofR (R.ofQ 1)) * eta 1 S ρ hs hS) (ofR (R.ofQ 0))) :
    Eqv (ofR (R.ofQ 1) + (conj ρ + -ofR (R.ofQ 1)) * eta 1 S (conj ρ) hs hS') (ofR (R.ofQ 0)) := by
  have a' : Apart (conj ρ) (ofR (R.ofQ 1)) :=
    ⟨a.k, R.le_of_le_of_eqv a.bound (R.eqv_symm (R.eqv_trans (norm_respects (eqv_symm (cj_sub1 ρ))) (cj_norm _)))⟩
  have hσ : R.Le (R.ofQ 1 + R.ofQ (invSucc 0)) (ρ.re + R.ofQ (mq 4)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 1) (.const (invSucc 0))) (e2 := .const (mq 2)) fun v => by simp only [RE.ev]; unfold Q.Eqv; decide))
      (R.le_trans (R.ofQ_le (by decide : Q.Le (mq 2) (invSucc 1 + mq 4))) (R.le_trans (R.le_of_eqv (RE.eqv []
        (e1 := .const (invSucc 1 + mq 4)) (e2 := .add (.const (invSucc 1)) (.const (mq 4))) fun _ => Q.eqv_refl _))
        (R.add_le_add hs (R.le_refl _))))
  have z0 := zetaC_zero hs hS a hz
  have z1 : R.Le (norm (zetaC 1 S (conj ρ) hs hS' a')) (R.ofQ 0) :=
    R.le_of_eqv_of_le (zetaC_norm_conj hs hS a hs hS' a' hσ) z0
  have e : Eqv ((conj ρ + -ofR (R.ofQ 1)) * zetaC 1 S (conj ρ) hs hS' a')
      (ofR (R.ofQ 1) + (conj ρ + -ofR (R.ofQ 1)) * eta 1 S (conj ρ) hs hS') :=
    eqv_trans (ge_alg _ _ _) (add_respects (mul_inv _ a') (eqv_refl _))
  exact eqv_zero_of_norm (R.le_of_eqv_of_le (norm_respects (eqv_symm e)) (norm_mul_zero _ _ z1))

/-- **Low zeros**: `|γ| ≤ T` gives `β ≤ 1 − δ(T)` (the fixed-width rectangle `Cx.wden_apart`). -/
theorem zf_low {T S : Nat} {ρ : Cx} (hs : ZStrip 1 ρ) (hS : R.Le (norm ρ) (R.ofQ (mq S)))
    (hre2 : R.Le ρ.re (R.ofQ (mq 2))) (him : R.Le (R.abs ρ.im) (R.ofQ (mq T)))
    (hz : Eqv (ofR (R.ofQ 1) + (ρ + -ofR (R.ofQ 1)) * eta 1 S ρ hs hS) (ofR (R.ofQ 0))) :
    R.Le ρ.re (R.ofQ 1 + -R.ofQ (nδ T)) := by
  refine R.le_of_le_imp fun h => False.elim ?_
  have h1 : R.Le (R.ofQ (-nδ T)) (ρ.re + -R.ofQ 1) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-nδ T)) (e2 := .add (.add (.const 1) (.neg (.const (nδ T))))
      (.neg (.const 1))) fun v => by qrc)) (R.add_le_add h (R.le_refl _))
  have hW : WRect T 1 ρ := ⟨⟨h1, hre2⟩, him⟩
  have w := wden_apart T 1 ρ hW
  have e := eqv_trans (add_respects (eqv_refl _) (mul_respects (eqv_refl _)
    (eta_eqv (wrect_edom hW).1 (wrect_edom hW).2 hs hS (eqv_refl ρ)))) hz
  have q := R.ofQ_le_reflect (R.le_trans w (R.le_of_eqv (norm_zero_eqv e)))
  unfold Q.Le invSucc at q
  simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at q
  omega

theorem le_sub_mono {x : R} {p q : Q} (h : R.Le x (R.ofQ 1 + -R.ofQ p)) (hq : Q.Le q p) :
    R.Le x (R.ofQ 1 + -R.ofQ q) :=
  R.le_trans h (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.ofQ_le hq)))

theorem nδ_ge (T A : Nat) : Q.Le (invSucc (A + (nδ T).den)) (nδ T) := by
  have h := nδ_num T
  unfold Q.Le invSucc; simp only
  have : (1 : Int) * ((A + (nδ T).den + 1 : Nat) : Int) ≤ (nδ T).num * ((A + (nδ T).den + 1 : Nat) : Int) :=
    Int.mul_le_mul_of_nonneg_right h (Int.natCast_nonneg _)
  push_cast at this ⊢
  omega

theorem neg_lo {x : R} {q : Q} (h : R.Le x (R.ofQ (-q))) : R.Le (R.ofQ q) (-x) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const q) (e2 := .neg (.const (-q))) fun v => by qrc)) (R.neg_le_neg h)

theorem neg_hi {x : R} {q : Q} (h : R.Le (R.ofQ (-q)) x) : R.Le (-x) (R.ofQ q) :=
  R.le_trans (R.neg_le_neg h) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (-q))) (e2 := .const q) fun v => by qrc))

theorem neg_le_abs' (u : R) : R.Le (-u) (R.abs u) :=
  R.le_trans (R.le_abs_self' (-u)) (R.le_of_eqv (R.abs_neg_eqv u))

/-- The threshold height. -/
abbrev T0u (a b : Nat) : Nat := 2 ^ (2 * blen (4 * CcZ a b C0n) + 32)

/-- **The zero-free region, unconditional in the height** (generic in the degree constants `a, b`). -/
theorem zf_unc_gen (a b : Nat) (hdeg : ∀ S, bpD (S + 2) S ≤ a * blen (S + 2) + b) {ρ : Cx} {S T : Nat}
    (hs : ZStrip 1 ρ) (hS : R.Le (norm ρ) (R.ofQ (mq S))) (hre2 : R.Le ρ.re (R.ofQ (mq 2)))
    (hT : R.Le (R.abs ρ.im) (R.ofQ (mq T)))
    (hzero : Eqv (ofR (R.ofQ 1) + (ρ + -ofR (R.ofQ 1)) * eta 1 S ρ hs hS) (ofR (R.ofQ 0))) :
    R.Le ρ.re (R.ofQ 1 + -R.ofQ (invSucc (7 * MmL a b C0n (blen (2 * T + 10)) + 6 + (nδ (T0u a b + 2)).den))) := by
  have hT07 : 7 ≤ T0u a b :=
    Nat.le_trans (by decide : 7 ≤ 2 ^ 3) (Nat.pow_le_pow_right (n := 2) (by decide)
      (show 3 ≤ 2 * blen (4 * CcZ a b C0n) + 32 by omega))
  have hT0 : 2 * blen (4 * CcZ a b C0n) + 32 ≤ blen (T0u a b + 8) :=
    Nat.le_trans (Nat.le_succ _) (blen_ge_of_pow (Nat.le_add_right (2 ^ (2 * blen (4 * CcZ a b C0n) + 32)) 8))
  generalize T0u a b = T0 at hT07 hT0 ⊢
  have hhi : ∀ {σ : Cx} (hs' : ZStrip 1 σ) (hS' : R.Le (norm σ) (R.ofQ (mq S))), R.Le σ.re (R.ofQ (mq 2)) →
      R.Le (R.ofQ (mq T0)) σ.im → R.Le σ.im (R.ofQ (mq T)) →
      Eqv (ofR (R.ofQ 1) + (σ + -ofR (R.ofQ 1)) * eta 1 S σ hs' hS') (ofR (R.ofQ 0)) →
      R.Le σ.re (R.ofQ 1 + -R.ofQ (invSucc (7 * MmL a b C0n (blen (2 * T + 10)) + 6 + (nδ (T0 + 2)).den))) :=
    fun hs' hS' h2 h0 hT' hz => le_sub_mono (zf_high a b hdeg hT07 hT0 hs' hS' h2 h0 hz hT')
      (invSucc_anti (Nat.le_add_right _ _))
  have hlo := rlo ρ.im
  have hup := rhi ρ.im
  cases (inferInstance : Decidable (Q.Le (mq (T0 + 1)) (ρ.im.seq 999))) with
  | isTrue h =>
    refine hhi hs hS hre2 (R.le_trans (R.ofQ_le ?_) hlo) (R.le_trans (R.le_abs_self' _) hT) hzero
    refine Q.le_trans ?_ (Q.add_le_add h (Q.le_refl _))
    unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den]; push_cast; omega
  | isFalse h =>
    cases (inferInstance : Decidable (Q.Le (ρ.im.seq 999) (-mq (T0 + 1)))) with
    | isTrue h' =>
      have hneg : R.Le ρ.im (R.ofQ (-mq T0)) := by
        refine R.le_trans hup (R.ofQ_le (Q.le_trans (Q.add_le_add h' (Q.le_refl _)) ?_))
        unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den]; push_cast; omega
      have hγ0 : R.Le (R.ofQ (mq T0)) (conj ρ).im := neg_lo hneg
      have a : Apart ρ (ofR (R.ofQ 1)) :=
        apart1 (R.le_trans (R.ofQ_le (by unfold Q.Le mq ofInt; simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; omega : Q.Le 1 (mq T0)))
          (R.le_trans hγ0 (neg_le_abs' _)))
      have hS' : R.Le (norm (conj ρ)) (R.ofQ (mq S)) := R.le_of_eqv_of_le (cj_norm ρ) hS
      exact hhi (σ := conj ρ) hs hS' hre2 hγ0 (R.le_trans (neg_le_abs' _) hT) (G_conj_zero hs hS a hS' hzero)
    | isFalse h' =>
      have l1 := Q.lt_of_not_le h
      have l2 := Q.lt_of_not_le h'
      have him : R.Le (R.abs ρ.im) (R.ofQ (mq (T0 + 2))) := by
        refine R.abs_le_of_both (R.le_trans hup (R.ofQ_le (Q.le_trans (Q.add_le_add (Q.le_of_lt l1) (Q.le_refl _)) ?_)))
          (neg_hi (R.le_trans (R.ofQ_le (Q.le_trans ?_ (Q.add_le_add (Q.le_of_lt l2) (Q.le_refl (-invSucc 999))))) hlo))
        · unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den]; push_cast; omega
        · unfold Q.Le mq ofInt invSucc; simp only [add_num, add_den, neg_num, neg_den]; push_cast; omega
      exact le_sub_mono (zf_low hs hS hre2 him hzero) (nδ_ge (T0 + 2) (7 * MmL a b C0n (blen (2 * T + 10)) + 6))

/-- **The zero-free region `σ ≥ 1 − c/log t`, unconditionally**: every zero `ρ = β + iγ` of `ζ` (`G(ρ) = 0`) with
`1/2 ≤ β ≤ 2` and `|γ| ≤ T` has **`β ≤ 1 − 1/(7M + 7 + B₀)`**, `M = 8(a L + b) + 6C₀ + 47`, `L = blen(2T + 10)`
(`a, b` from `Cx.degZ_le`), `B₀ = den δ(T₀ + 2)` for the closed threshold `T₀ = 2^(2 blen(4C) + 32)`. -/
theorem zero_free_unc {ρ : Cx} {S T : Nat} (hs : ZStrip 1 ρ) (hS : R.Le (norm ρ) (R.ofQ (mq S)))
    (hre2 : R.Le ρ.re (R.ofQ (mq 2))) (hT : R.Le (R.abs ρ.im) (R.ofQ (mq T)))
    (hzero : Eqv (ofR (R.ofQ 1) + (ρ + -ofR (R.ofQ 1)) * eta 1 S ρ hs hS) (ofR (R.ofQ 0))) :
    R.Le ρ.re (R.ofQ 1 + -R.ofQ (invSucc (7 * MmL (kDz * pbz_C.e) (kDz * blen pbz_C.c + b0Dz) C0n (blen (2 * T + 10)) + 6
      + (nδ (T0u (kDz * pbz_C.e) (kDz * blen pbz_C.c + b0Dz) + 2)).den))) :=
  zf_unc_gen (kDz * pbz_C.e) (kDz * blen pbz_C.c + b0Dz) degZ_le hs hS hre2 hT hzero

end Cx

end TDLean.Constructive

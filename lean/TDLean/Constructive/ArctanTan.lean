/-
  TDLean.Constructive.ArctanTan -- `tan (arctan x) = x`, and `π = 4 arctan 1`.

  * **Grönwall** (`R.gronwall`): if `|G'| ≤ L |G|` on `[−M, M]` and `G 0 = 0`, then `G = 0`
    there. For `t ≥ 0`, `|G t| ≤ B Lⁿ tⁿ/n!` by induction (the comparison mean value
    inequality against `B Lⁿ⁺¹ tⁿ⁺¹/(n+1)!`), and `B (LM)ⁿ/n! → 0`. For `t ≤ 0` the same holds
    for `G (−t)`. A general `y` is compared, by the mean value inequality, with its clamped
    reading, whose sign is decidable.
  * **`sin (arctan x) = x cos (arctan x)`**: `G = sin ∘ arctan − x · cos ∘ arctan` has
    `G' = x G/(1 + x²)` (chain and product rules, and `(1 + x²) · 1/(1 + x²) = 1`), and `G 0 = 0`.
  * **`π = 4 arctan 1`**: `cos (2 arctan 1) = cos² − sin² = 0` and `1 ≤ 2 arctan 1 ≤ 2`, so
    `2 arctan 1 = π/2` (`R.cos_zero_unique`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.Arctan
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

/-! ## `|uᵏ/k!| ≤ Aᵏ/k!` -/

theorem R.tq_bound_tm {u : R} {A : Nat} (hu : R.Le (R.abs u) (R.ofQ (mq A))) :
    ∀ k, R.Le (R.abs (R.tq k u)) (R.ofQ (tm (mq A) k))
  | 0 => R.abs_ofQ_le (by change Q.Le (Q.abs 1) 1; unfold Q.Le; decide)
  | k + 1 => by
    have hc : R.Le (R.abs (u * R.ofQ (invSucc k))) (R.ofQ (invSucc k) * R.ofQ (mq A)) :=
      R.le_of_eqv_of_le (R.abs_respects (R.mul_comm _ _))
        (R.abs_ofQ_mul_le (invSucc_nonneg k) hu)
    refine R.le_trans (R.abs_mul_le_of (tm_nonneg A k) (R.tq_bound_tm hu k))
      (R.le_trans (R.mul_le_mul_ofQ (tm_nonneg A k) hc) (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const (tm (mq A) k)) (.mul (.const (invSucc k)) (.const (mq A))))
        (e2 := .const (tm (mq A) (k + 1))) fun v => by
          simp only [RE.ev]; change Q.Eqv _ (tm (mq A) k * mq A * invSucc k)
          unfold Q.Eqv; simp only [mul_num, mul_den, Int.natCast_mul]; iring)))

theorem tm_scale (L M : Nat) : ∀ n, Q.Eqv (mq (L ^ n) * tm (mq M) n) (tm (mq (L * M)) n)
  | 0 => by change Q.Eqv (mq (L ^ 0) * 1) 1; rw [Nat.pow_zero]; unfold Q.Eqv; decide
  | n + 1 => by
    change Q.Eqv (mq (L ^ (n + 1)) * (tm (mq M) n * mq M * invSucc n))
      (tm (mq (L * M)) n * mq (L * M) * invSucc n)
    refine Q.eqv_trans ?_ (Q.mul_respects (Q.mul_respects (tm_scale L M n) (Q.eqv_refl _))
      (Q.eqv_refl _))
    generalize tm (mq M) n = T
    unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, Nat.pow_succ, Int.natCast_mul]
    first | iring | (push_cast; iring)

/-! ## Grönwall -/

/-- **Grönwall, to the right of `0`**: `|G t| ≤ B Lⁿ tⁿ/n!` for `0 ≤ t ≤ M`. -/
theorem R.gronwall_steps {G G' : R → R} {M : Nat} {ω : Nat → Nat}
    (hD : R.HasDerivOnR G G' M ω) (hGr : ∀ {u v : R}, R.Eqv u v → R.Eqv (G u) (G v))
    (hM : 1 ≤ M) {L B : Nat}
    (hL : ∀ t, R.Le (R.abs t) (R.ofQ (mq M)) →
      R.Le (R.abs (G' t)) (R.ofQ (mq L) * R.abs (G t)))
    (h0 : R.Eqv (G (R.ofQ 0)) (R.ofQ 0))
    (hB : ∀ t, R.Le (R.abs t) (R.ofQ (mq M)) → R.Le (R.abs (G t)) (R.ofQ (mq B))) :
    ∀ n t, R.Le (R.abs t) (R.ofQ (mq M)) → R.Le (R.ofQ 0) t →
      R.Le (R.abs (G t)) (R.ofQ (mq (B * L ^ n)) * R.tp (R.ofQ 0) n t)
  | 0, t, ht, _ => R.le_of_le_of_eqv (hB t ht) (RE.eqv []
      (e1 := .const (mq B)) (e2 := .mul (.const (mq (B * L ^ 0))) (.const 1)) fun v => by
        simp only [RE.ev]; rw [Nat.pow_zero, Nat.mul_one]
        exact Q.eqv_symm (Q.eqv_trans (Q.mul_comm _ _) (one_mul' _)))
  | n + 1, t, ht, h0t => by
    obtain ⟨ωp, hP⟩ := R.tp_hasDeriv (x := R.ofQ 0) (R.abs_zero_le M) n
    have hGc := R.HasDerivOnR.const_mul (R.ofQ (mq (B * L ^ (n + 1)))) hP
    have c := R.mean_value_cmp (F := G) (F' := G')
      (G := fun s => R.ofQ (mq (B * L ^ (n + 1))) * R.tp (R.ofQ 0) (n + 1) s)
      (G' := fun s => R.ofQ (mq (B * L ^ (n + 1))) * R.tp (R.ofQ 0) n s) hD hGc
      (fun h => hGr h) (fun h => R.mul_respects (R.eqv_refl _) (R.tp_respects _ _ h))
      (fun s hs h0s => R.le_trans (hL s hs) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _)
        (R.gronwall_steps hD hGr hM hL h0 hB n s hs h0s)) (R.le_of_eqv (RE.eqv
          [R.tp (R.ofQ 0) n s] (e1 := .mul (.const (mq L)) (.mul (.const (mq (B * L ^ n)))
            (.var 0))) (e2 := .mul (.const (mq (B * L ^ (n + 1)))) (.var 0)) fun v => by
            simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt,
              Nat.pow_succ, Int.natCast_mul]; first | iring | (push_cast; iring)))))
      hM (R.abs_zero_le M) ht h0t
    exact R.abs_le_of_cmp (F := G)
      (G := fun s => R.ofQ (mq (B * L ^ (n + 1))) * R.tp (R.ofQ 0) (n + 1) s) c h0
      (R.G_self _ _ n)

/-- **Grönwall on `[0, M]`**: `G t = 0`. -/
theorem R.gronwall_pos {G G' : R → R} {M : Nat} {ω : Nat → Nat}
    (hD : R.HasDerivOnR G G' M ω) (hGr : ∀ {u v : R}, R.Eqv u v → R.Eqv (G u) (G v))
    (hM : 1 ≤ M) {L B : Nat}
    (hL : ∀ t, R.Le (R.abs t) (R.ofQ (mq M)) →
      R.Le (R.abs (G' t)) (R.ofQ (mq L) * R.abs (G t)))
    (h0 : R.Eqv (G (R.ofQ 0)) (R.ofQ 0))
    (hB : ∀ t, R.Le (R.abs t) (R.ofQ (mq M)) → R.Le (R.abs (G t)) (R.ofQ (mq B)))
    {t : R} (ht : R.Le (R.abs t) (R.ofQ (mq M))) (h0t : R.Le (R.ofQ 0) t) :
    R.Eqv (G t) (R.ofQ 0) := by
  refine R.eqv_zero_of_abs_le (R.le_of_le_add_small (c := B) fun j => ?_)
  have S := R.gronwall_steps hD hGr hM hL h0 hB (deg (L * M) j) t ht h0t
  have hu : R.Le (R.abs (t + -R.ofQ 0)) (R.ofQ (mq M)) :=
    R.le_of_eqv_of_le (R.abs_respects (RE.eqv [t] (e1 := .add (.var 0) (.neg (.const 0)))
      (e2 := .var 0) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
          Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring))
      ht
  refine R.le_trans S (R.le_trans (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _)
    (R.le_trans (R.le_abs_self' _) (R.tq_bound_tm hu _))) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (mq (B * L ^ deg (L * M) j))) (.const (tm (mq M) (deg (L * M) j))))
      (e2 := .const (mq B * tm (mq (L * M)) (deg (L * M) j))) fun v => by
        simp only [RE.ev]
        refine Q.eqv_trans ?_ (Q.mul_respects (Q.eqv_refl _) (tm_scale L M _))
        unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, Int.natCast_mul]
        first | iring | (push_cast; iring))))
    (R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (mq B * tm (mq (L * M)) (deg (L * M) j)))
      (e2 := .add (.const 0) (.const (mq B * tm (mq (L * M)) (deg (L * M) j))))
      fun v => by simp only [RE.ev]; exact Q.eqv_symm (Q.zero_add_eqv _))
      (R.add_le_add (R.le_refl _) (R.ofQ_le (Q.mul_le_mul_left' (ofInt_nonneg _)
        (Q.le_trans (tm_deg_le _ j) (invSucc_anti (by omega))))))))

theorem Q.neg_add_le {a e t : Q} (h : Q.Le (-(a + e)) t) : Q.Le (-a) (t + e) :=
  Q.le_of_eqv_of_le (show Q.Eqv (-(a + e) + e) (-a) by
      unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul]; iring)
    (Q.add_le_add h (Q.le_refl e))

/-- The clamped reading moves at most the excess: `|clampK K t − t| ≤ e` for `|t| ≤ K + e`. -/
theorem Q.clampK_close {K : Nat} {t e : Q} (he : Q.Le 0 e) (h : Q.Le (Q.abs t) (mq K + e)) :
    Q.Le (Q.abs (Q.clampK K t - t)) e := by
  have hu : Q.Le t (mq K + e) := Q.le_trans (le_abs_self t) h
  have hl : Q.Le (-(mq K)) (t + e) := Q.neg_add_le (Q.neg_le_of_abs_le h)
  unfold Q.clampK Q.max Q.min
  by_cases h1 : Q.Le t (mq K)
  · rw [if_pos h1]; by_cases h2 : Q.Le t (-(mq K))
    · rw [if_pos h2]; exact abs_sub_le_of hl (Q.le_trans h2 (Q.le_add_of_nonneg_right he))
    · rw [if_neg h2]; exact abs_sub_self_le he
  · rw [if_neg h1]; by_cases h2 : Q.Le (mq K) (-(mq K))
    · rw [if_pos h2]; exact abs_sub_le_of hl (Q.le_trans hu (Q.add_le_add h2 (Q.le_refl e)))
    · rw [if_neg h2]
      exact abs_sub_le_of (Q.le_trans (Q.le_of_not_le' h1) (Q.le_add_of_nonneg_right he)) hu

/-- A real point of `[−M, M]` is within `3/(n+1)` of its clamped reading. -/
theorem R.nearK {y : R} {M : Nat} (hy : R.Le (R.abs y) (R.ofQ (mq M))) (n : Nat) :
    R.Le (R.abs (y + -R.ofQ (Q.clampK M (y.seq n))))
      (R.ofQ (invSucc n + (invSucc n + invSucc n))) := by
  have c := Q.clampK_close (K := M) (add_nonneg (invSucc_nonneg n) (invSucc_nonneg n)) (hy n)
  refine R.le_of_eqv_of_le (R.abs_respects (RE.eqv [y]
    (e1 := .add (.var 0) (.neg (.const (Q.clampK M (y.seq n)))))
    (e2 := .add (.add (.var 0) (.neg (.const (y.seq n))))
      (.const (y.seq n + -Q.clampK M (y.seq n)))) fun v => by qring)) ?_
  refine R.le_trans (R.abs_add_le _ _) (R.le_of_le_of_eqv (R.add_le_add (R.abs_sub_reading y n)
    (R.abs_ofQ_le (Q.le_of_eqv_of_le (Q.abs_sub_comm' _ _) c))) ?_)
  exact RE.eqv [] (e1 := .add (.const _) (.const _)) (e2 := .const _) fun _ => Q.eqv_refl _

/-- **Grönwall**: `|G'| ≤ L |G|` on `[−M, M]` and `G 0 = 0` give `G = 0` there. -/
theorem R.gronwall {G G' : R → R} {M : Nat} {ω : Nat → Nat}
    (hD : R.HasDerivOnR G G' M ω) (hGr : ∀ {u v : R}, R.Eqv u v → R.Eqv (G u) (G v))
    (hM : 1 ≤ M) {L B : Nat}
    (hL : ∀ t, R.Le (R.abs t) (R.ofQ (mq M)) →
      R.Le (R.abs (G' t)) (R.ofQ (mq L) * R.abs (G t)))
    (h0 : R.Eqv (G (R.ofQ 0)) (R.ofQ 0))
    (hB : ∀ t, R.Le (R.abs t) (R.ofQ (mq M)) → R.Le (R.abs (G t)) (R.ofQ (mq B)))
    {y : R} (hy : R.Le (R.abs y) (R.ofQ (mq M))) : R.Eqv (G y) (R.ofQ 0) := by
  -- the reflected function `G (−t)`
  have hDn := R.HasDerivOnR.comp_neg hD hGr
  have n0 : R.Eqv (-R.ofQ 0) (R.ofQ 0) := RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0)
    fun v => by simp only [RE.ev]; unfold Q.Eqv; decide
  have neg_side : ∀ {t : R}, R.Le (R.abs t) (R.ofQ (mq M)) → R.Le t (R.ofQ 0) →
      R.Eqv (G t) (R.ofQ 0) := fun {t} ht ht0 =>
    R.eqv_trans (hGr (R.eqv_symm (R.neg_neg_eqv t))) (R.gronwall_pos (G := fun s => G (-s)) hDn
      (fun h => hGr (R.neg_respects h)) hM
      (fun s hs => R.le_of_eqv_of_le (R.abs_neg_eqv _) (hL (-s) (R.abs_neg_mq hs)))
      (R.eqv_trans (hGr n0) h0) (fun s hs => hB (-s) (R.abs_neg_mq hs)) (R.abs_neg_mq ht)
      (R.le_of_eqv_of_le (R.eqv_symm n0) (R.neg_le_neg ht0)))
  -- `G` is Lipschitz with constant `L B`
  have hGB : ∀ z, R.Le (R.abs z) (R.ofQ (mq M)) → R.Le (R.abs (G' z)) (R.ofQ (mq (L * B))) :=
    fun z hz => R.le_trans (hL z hz) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) (hB z hz))
      (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq L)) (.const (mq B)))
        (e2 := .const (mq (L * B))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt,
            Int.natCast_mul]; first | iring | (push_cast; iring))))
  refine R.eqv_zero_of_abs_le (R.le_of_le_add_small (c := 3 * (L * B)) fun n => ?_)
  have hq : Q.Le (Q.abs (Q.clampK M (y.seq n))) (mq M) := Q.abs_clampK_le M _
  have Gq : R.Eqv (G (R.ofQ (Q.clampK M (y.seq n)))) (R.ofQ 0) := by
    cases (inferInstance : Decidable (Q.Le 0 (Q.clampK M (y.seq n)))) with
    | isTrue h => exact R.gronwall_pos hD hGr hM hL h0 hB (R.abs_ofQ_le hq) (R.ofQ_le h)
    | isFalse h => exact neg_side (R.abs_ofQ_le hq) (R.ofQ_le (Q.le_of_not_le' h))
  have lip := R.mean_value_le hD hGr (B := mq (L * B)) hGB (ofInt_nonneg _) hM
    (R.abs_ofQ_le hq) hy
  refine R.le_of_eqv_of_le (R.abs_respects (R.eqv_symm (R.eqv_trans (R.add_respects
    (R.eqv_refl _) (R.neg_respects Gq)) (RE.eqv [G y] (e1 := .add (.var 0) (.neg (.const 0)))
      (e2 := .var 0) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
          Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
        iring)))) ?_
  refine R.le_trans lip (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _) (R.nearK hy n))
    (R.le_of_eqv ?_))
  exact RE.eqv [] (e1 := .mul (.const (mq (L * B))) (.const (invSucc n + (invSucc n +
      invSucc n)))) (e2 := .add (.const 0) (.const (ofInt ((3 * (L * B) : Nat) : Int) *
      invSucc n))) fun v => by
    simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt,
      invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]
    first | iring | (push_cast; iring)

/-! ## `tan (arctan x) = x` -/

theorem one_le_Cbd (M : Nat) : 1 ≤ Cbd M := ceilQ_pos _

theorem R.abs_sin_le {M : Nat} {y : R} (hy : R.Le (R.abs y) (R.ofQ (mq M))) :
    R.Le (R.abs (R.sin y)) (R.ofQ (mq (Cbd (M + 2)))) := R.ofSeries_abs_le bdd_sin hy

theorem R.abs_cos_le {M : Nat} {y : R} (hy : R.Le (R.abs y) (R.ofQ (mq M))) :
    R.Le (R.abs (R.cos y)) (R.ofQ (mq (Cbd (M + 2)))) := R.ofSeries_abs_le bdd_cos hy

/-- `|c y| ≤ C D` from `|c| ≤ C`, `|y| ≤ D`. -/
theorem R.abs_mul_mq {a b : R} {A B : Nat} (ha : R.Le (R.abs a) (R.ofQ (mq A)))
    (hb : R.Le (R.abs b) (R.ofQ (mq B))) : R.Le (R.abs (a * b)) (R.ofQ (mq (A * B))) :=
  R.le_trans (R.abs_mul_le_of (ofInt_nonneg _) ha) (R.le_trans (R.mul_le_mul_ofQ (ofInt_nonneg _)
    hb) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq A)) (.const (mq B)))
      (e2 := .const (mq (A * B))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt,
          Int.natCast_mul]; first | iring | (push_cast; iring))))

/-- The derivative of `G = sin ∘ arctan − x cos ∘ arctan` is `(x/(1 + x²)) G`. -/
theorem R.atanG_identity (t a : R) :
    R.Eqv (R.cos a * R.atanF t + -(R.ofQ 1 * R.cos a + t * (-R.sin a * R.atanF t)))
      ((t * R.atanF t) * (R.sin a + -(t * R.cos a))) := by
  have one := R.one_add_sq_mul_atanF t
  refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects (R.add_respects
    (R.mul_respects (R.eqv_refl _) (R.eqv_symm (R.eqv_trans (R.mul_respects one
      (R.eqv_refl (R.cos a))) (RE.eqv [R.cos a]
        (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by
          simp only [RE.ev]; exact one_mul' _)))) (R.eqv_refl _)))) ?_
  generalize R.cos a = c
  generalize R.sin a = sn
  generalize R.atanF t = F
  exact RE.eqv [c, sn, F, t]
    (e1 := .add (.mul (.var 0) (.var 2)) (.neg (.add (.mul (.const 1)
      (.mul (.mul (.add (.const 1) (.mul (.var 3) (.var 3))) (.var 2)) (.var 0)))
      (.mul (.var 3) (.mul (.neg (.var 1)) (.var 2))))))
    (e2 := .mul (.mul (.var 3) (.var 2)) (.add (.var 1) (.neg (.mul (.var 3) (.var 0)))))
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; iring

theorem R.atanG_zero :
    R.Eqv (R.sin (R.arctan (R.ofQ 0)) + -(R.ofQ 0 * R.cos (R.arctan (R.ofQ 0)))) (R.ofQ 0) := by
  refine R.eqv_trans (R.add_respects (R.eqv_trans (R.sin_respects R.arctan_zero) R.sin_zero)
    (R.eqv_refl _)) ?_
  generalize R.cos (R.arctan (R.ofQ 0)) = c
  exact RE.eqv [c] (e1 := .add (.const 0) (.neg (.mul (.const 0) (.var 0))))
    (e2 := .const 0) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
        mul_num, mul_den, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; iring

theorem R.abs_arctan_mq {M : Nat} (hM : 1 ≤ M) {x : R} (hx : R.Le (R.abs x) (R.ofQ (mq M))) :
    R.Le (R.abs (R.arctan x)) (R.ofQ (mq M)) := R.le_trans (R.abs_arctan_le hM hx) hx

/-- **The derivative of `G`.** -/
theorem R.atanG_hasDeriv {M : Nat} (hM : 1 ≤ M) :
    ∃ ω, R.HasDerivOnR (fun t => R.sin (R.arctan t) + -(t * R.cos (R.arctan t)))
      (fun t => (t * R.atanF t) * (R.sin (R.arctan t) + -(t * R.cos (R.arctan t)))) M ω := by
  obtain ⟨ωA, hA⟩ := R.arctan_hasDeriv hM
  have hf1 : ∀ x, R.Le (R.abs (R.atanF x)) (R.ofQ (mq (Cbd (M + 2)))) := fun x =>
    R.le_mq_up (R.atanF_bound x) (one_le_Cbd _)
  have hS := R.HasDerivOnR.comp (F := R.sin) (G := R.cos) (K := R.arctan) (GK := R.atanF)
    (R.sin_hasDerivR M) hA (fun _ _ h => R.sin_respects h) (fun _ h => R.abs_arctan_mq hM h)
    (fun _ h => R.abs_cos_le h) (fun x _ => hf1 x) hM
  have hC := R.HasDerivOnR.comp (F := R.cos) (G := fun y => -R.sin y) (K := R.arctan)
    (GK := R.atanF) (R.cos_hasDerivR M) hA (fun _ _ h => R.cos_respects h)
    (fun _ h => R.abs_arctan_mq hM h) (fun _ h => R.abs_neg_mq (R.abs_sin_le h))
    (fun x _ => hf1 x) hM
  have hP := R.HasDerivOnR.mul (B := 2 * M + Cbd (M + 2)) (F1 := fun t => t)
    (G1 := fun _ => R.ofQ 1) (R.HasDerivOnR.id M (fun _ => 0)) hC
    (fun x h hx hh => R.le_mq_up (R.abs_add_mq hx hh) (by omega))
    (fun x hx => R.le_mq_up (R.abs_cos_le (R.abs_arctan_mq hM hx)) (by omega))
    (fun _ _ => R.abs_ofQ_le (Q.le_trans (by unfold Q.Le; decide)
      (ofInt_le (Int.ofNat_le.2 (show 1 ≤ 2 * M + Cbd (M + 2) by omega)))))
    (fun x hx => R.le_mq_up (R.abs_mul_mq (R.abs_neg_mq (R.abs_sin_le (R.abs_arctan_mq hM hx)))
      (R.atanF_bound x)) (by rw [Nat.mul_one]; omega))
  exact ⟨_, R.HasDerivOnR.congr (R.HasDerivOnR.add hS (R.HasDerivOnR.neg hP))
    fun t => R.atanG_identity t (R.arctan t)⟩

/-- `G = sin ∘ arctan − x · cos ∘ arctan`. -/
def R.atanG (t : R) : R := R.sin (R.arctan t) + -(t * R.cos (R.arctan t))

theorem R.atanG_respects {u v : R} (h : R.Eqv u v) : R.Eqv (R.atanG u) (R.atanG v) :=
  R.add_respects (R.sin_respects (R.arctan_respects h)) (R.neg_respects
    (R.mul_respects h (R.cos_respects (R.arctan_respects h))))

theorem R.atanG_lip {M : Nat} {t : R} (ht : R.Le (R.abs t) (R.ofQ (mq M))) :
    R.Le (R.abs ((t * R.atanF t) * R.atanG t)) (R.ofQ (mq M) * R.abs (R.atanG t)) :=
  R.abs_mul_le_of (ofInt_nonneg _) (R.le_of_le_of_eqv (R.abs_mul_mq ht (R.atanF_bound t))
    (by rw [Nat.mul_one]; exact R.eqv_refl _))

theorem R.atanG_bound {M : Nat} (hM : 1 ≤ M) {t : R} (ht : R.Le (R.abs t) (R.ofQ (mq M))) :
    R.Le (R.abs (R.atanG t)) (R.ofQ (mq (Cbd (M + 2) + M * Cbd (M + 2)))) :=
  R.abs_add_mq (R.abs_sin_le (R.abs_arctan_mq hM ht))
    (R.abs_neg_mq (R.abs_mul_mq ht (R.abs_cos_le (R.abs_arctan_mq hM ht))))

/-- **`sin (arctan x) = x cos (arctan x)`** on `[−M, M]`, by Grönwall. -/
theorem R.sin_arctan_on {M : Nat} (hM : 1 ≤ M) {y : R} (hy : R.Le (R.abs y) (R.ofQ (mq M))) :
    R.Eqv (R.sin (R.arctan y)) (y * R.cos (R.arctan y)) := by
  obtain ⟨ω, hG⟩ := R.atanG_hasDeriv hM
  have g : R.Eqv (R.atanG y) (R.ofQ 0) :=
    R.gronwall (G := R.atanG) (G' := fun t => (t * R.atanF t) * R.atanG t) hG
      (fun h => R.atanG_respects h) hM (L := M) (B := Cbd (M + 2) + M * Cbd (M + 2))
      (fun _ ht => R.atanG_lip ht) R.atanG_zero (fun _ ht => R.atanG_bound hM ht) hy
  unfold R.atanG at g
  generalize R.sin (R.arctan y) = a at g ⊢
  generalize y * R.cos (R.arctan y) = b at g ⊢
  exact R.eqv_trans (RE.eqv [a, b] (e1 := .var 0)
    (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by qring)
    (R.eqv_trans (R.add_respects g (R.eqv_refl _)) (RE.eqv [b]
      (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by
        simp only [RE.ev]; exact Q.zero_add_eqv _))

/-- **`tan (arctan x) = x`**, as `sin (arctan x) = x cos (arctan x)`, for every real `x`. -/
theorem R.sin_arctan (y : R) : R.Eqv (R.sin (R.arctan y)) (y * R.cos (R.arctan y)) :=
  R.sin_arctan_on (M := R.bound y + 1) (by omega) (R.abs_le_bound1 y)

/-! ## `π = 4 arctan 1` -/

theorem Q.inv_nonneg' (a : Q) (h : 0 < a.num) : Q.Le 0 (inv a h) := by
  unfold Q.Le inv; change (0 : Int) * _ ≤ ((a.den : Nat) : Int) * 1
  rw [Int.zero_mul, Int.mul_one]; exact Int.natCast_nonneg _

theorem R.inv_nonneg (x : R) (hx : R.PosBound x) : R.Le (R.ofQ 0) (R.inv x hx) := fun n =>
  Q.le_trans (show Q.Le 0 ((R.inv x hx).seq n) from
    Q.inv_nonneg' _ (num_pos_of_ge (hx.bound _ (Nat.le_add_right _ _))))
    (Q.le_add_of_nonneg_right (add_nonneg (invSucc_nonneg n) (invSucc_nonneg n)))

theorem R.atanF_nonneg (t : R) : R.Le (R.ofQ 0) (R.atanF t) := R.inv_nonneg _ _

/-- `1/(1 + t²) ≥ 1/2` for `0 ≤ t ≤ 1`. -/
theorem R.atanF_ge_half {t : R} (h0 : R.Le (R.ofQ 0) t) (h1 : R.Le t (R.ofQ 1)) :
    R.Le (R.ofQ qhalf) (R.atanF t) := by
  have tt : R.Le (t * t) (R.ofQ 1) := R.le_trans (R.mul_le_mul_nonneg h1 h0)
    (R.le_of_eqv_of_le (RE.eqv [t] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by
      simp only [RE.ev]; exact one_mul' _) h1)
  have two : R.Le (R.ofQ 1 + t * t) (R.ofQ 2) := R.le_of_le_of_eqv (R.add_le_add (R.le_refl _) tt)
    (RE.eqv [] (e1 := .add (.const 1) (.const 1)) (e2 := .const 2) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; decide)
  have p := R.le_of_eqv_of_le (R.eqv_symm (R.one_add_sq_mul_atanF t))
    (R.mul_le_mul_nonneg two (R.atanF_nonneg t))
  refine R.le_of_eqv_of_le (RE.eqv [] (e1 := .const qhalf) (e2 := .mul (.const qhalf) (.const 1))
    fun v => by simp only [RE.ev]; unfold Q.Eqv qhalf; decide)
    (R.le_trans (R.mul_le_mul_ofQ (by unfold Q.Le qhalf; decide) p) (R.le_of_eqv ?_))
  exact RE.eqv [R.atanF t] (e1 := .mul (.const qhalf) (.mul (.const 2) (.var 0))) (e2 := .var 0)
    fun v => by
      simp only [RE.ev]; unfold Q.Eqv qhalf; simp only [mul_num, mul_den, Int.natCast_mul,
        show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; iring

def q34 : Q := ⟨3, 4, by decide⟩
def q14 : Q := ⟨1, 4, by decide⟩

theorem R.atan34_bound {t : R} (ht : R.Le (R.abs t) (R.ofQ (mq 1))) (h0t : R.Le (R.ofQ 0) t) :
    R.Le (R.abs (R.atanF t + -(R.ofQ q34 * R.ofQ 1))) (R.ofQ q14 * R.ofQ 1) := by
  have h1 : R.Le t (R.ofQ 1) := R.le_trans (R.le_abs_self' t) ht
  have lo := R.atanF_ge_half h0t h1
  have hi : R.Le (R.atanF t) (R.ofQ 1) := R.le_trans (R.le_abs_self' _) (R.atanF_bound t)
  generalize R.atanF t = f at lo hi ⊢
  refine R.abs_le_of_both (R.le_trans (R.add_le_add hi (R.le_refl _)) (R.le_of_eqv ?_))
    (R.le_trans (R.le_of_eqv (RE.eqv [f]
      (e1 := .neg (.add (.var 0) (.neg (.mul (.const q34) (.const 1)))))
      (e2 := .add (.neg (.var 0)) (.mul (.const q34) (.const 1))) fun v => by qring))
      (R.le_trans (R.add_le_add (R.neg_le_neg lo) (R.le_refl _)) (R.le_of_eqv ?_)))
  · exact RE.eqv [] (e1 := .add (.const 1) (.neg (.mul (.const q34) (.const 1))))
      (e2 := .mul (.const q14) (.const 1)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv q34 q14; decide
  · exact RE.eqv [] (e1 := .add (.neg (.const qhalf)) (.mul (.const q34) (.const 1)))
      (e2 := .mul (.const q14) (.const 1)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv q34 q14 qhalf; decide

theorem R.half_le_of {A A0 : R} (z : R.Eqv A0 (R.ofQ 0))
    (g : R.Le (A0 + -(R.ofQ q34 * R.ofQ 0))
      ((A + -(R.ofQ q34 * R.ofQ 1)) + (R.ofQ q14 * R.ofQ 1 + -(R.ofQ q14 * R.ofQ 0)))) :
    R.Le (R.ofQ qhalf) A := by
  have e0 : R.Eqv (R.ofQ qhalf) ((A0 + -(R.ofQ q34 * R.ofQ 0)) + R.ofQ qhalf) :=
    R.eqv_trans (R.eqv_symm (R.eqv_trans (R.add_respects z (R.eqv_refl _)) (RE.eqv []
      (e1 := .add (.const 0) (.const qhalf)) (e2 := .const qhalf) fun v => by
        simp only [RE.ev]; exact Q.zero_add_eqv _))) (RE.eqv [A0]
      (e1 := .add (.var 0) (.const qhalf))
      (e2 := .add (.add (.var 0) (.neg (.mul (.const q34) (.const 0)))) (.const qhalf))
      fun v => by
        simp only [RE.ev]; unfold Q.Eqv q34; simp only [add_num, add_den, neg_num, neg_den,
          mul_num, mul_den, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
          show (0 : Q).den = 1 from rfl]; iring)
  refine R.le_of_eqv_of_le e0 (R.le_trans (R.add_le_add g (R.le_refl _)) (R.le_of_eqv ?_))
  exact RE.eqv [A] (e1 := .add (.add (.add (.var 0) (.neg (.mul (.const q34) (.const 1))))
      (.add (.mul (.const q14) (.const 1)) (.neg (.mul (.const q14) (.const 0))))) (.const qhalf))
    (e2 := .var 0) fun v => by
      simp only [RE.ev]; unfold Q.Eqv q34 q14 qhalf; simp only [add_num, add_den, neg_num,
        neg_den, mul_num, mul_den, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; iring

/-- **`arctan 1 ≥ 1/2`**, by the comparison mean value inequality for `arctan t − 3t/4`. -/
theorem R.arctan_one_ge : R.Le (R.ofQ qhalf) (R.arctan (R.ofQ 1)) := by
  obtain ⟨ω, hA⟩ := R.arctan_hasDeriv (M := 1) (by decide)
  have hF := R.HasDerivOnR.add hA (R.HasDerivOnR.neg
    (R.HasDerivOnR.const_mul (R.ofQ q34) (R.HasDerivOnR.id 1 (fun _ => 0))))
  have hG := R.HasDerivOnR.const_mul (R.ofQ q14) (R.HasDerivOnR.id 1 (fun _ => 0))
  have c := R.mean_value_cmp (F := fun t => R.arctan t + -(R.ofQ q34 * t))
    (F' := fun t => R.atanF t + -(R.ofQ q34 * R.ofQ 1)) (G := fun t => R.ofQ q14 * t)
    (G' := fun _ => R.ofQ q14 * R.ofQ 1) hF hG
    (fun h => R.add_respects (R.arctan_respects h) (R.neg_respects
      (R.mul_respects (R.eqv_refl _) h))) (fun h => R.mul_respects (R.eqv_refl _) h)
    (x := R.ofQ 0) (y := R.ofQ 1) (fun _ ht h0t => R.atan34_bound ht h0t)
    (by decide) (R.abs_zero_le 1) (R.abs_ofQ_le (by unfold Q.Le; decide))
    (R.ofQ_le (by unfold Q.Le; decide))
  exact R.half_le_of R.arctan_zero (R.ge_of_abs_add' c)

theorem R.arctan_one_le : R.Le (R.arctan (R.ofQ 1)) (R.ofQ 1) :=
  R.le_trans (R.le_abs_self' _) (R.le_trans (R.abs_arctan_le (M := 1) (by decide)
    (R.abs_ofQ_le (by unfold Q.Le; decide))) (R.abs_ofQ_le (by unfold Q.Le; decide)))

/-- **`π = 4 arctan 1`**: `cos (2 arctan 1) = cos² − sin² = 0` (as `sin = cos` there) and
  `1 ≤ 2 arctan 1 ≤ 2`, so `2 arctan 1 = π/2`. -/
theorem R.pi_eq_four_arctan_one : R.Eqv R.pi (R.ofQ 4 * R.arctan (R.ofQ 1)) := by
  have sc := R.sin_arctan (R.ofQ 1)
  have lo := R.arctan_one_ge
  have hi := R.arctan_one_le
  have cz : R.Eqv (R.cos (R.arctan (R.ofQ 1) + R.arctan (R.ofQ 1))) (R.ofQ 0) := by
    refine R.eqv_trans (R.cos_add _ _) ?_
    generalize R.sin (R.arctan (R.ofQ 1)) = sn at sc ⊢
    generalize R.cos (R.arctan (R.ofQ 1)) = c at sc ⊢
    refine R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects (R.mul_respects sc sc))) ?_
    exact RE.eqv [c] (e1 := .add (.mul (.var 0) (.var 0)) (.neg (.mul (.mul (.const 1) (.var 0))
      (.mul (.const 1) (.var 0))))) (e2 := .const 0) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
          mul_num, mul_den, Int.natCast_mul, show (1 : Q).num = 1 from rfl,
          show (1 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
          show (0 : Q).den = 1 from rfl]; iring
  generalize R.arctan (R.ofQ 1) = a at lo hi cz ⊢
  have h1 : R.Le (R.ofQ 1) (a + a) := R.le_of_eqv_of_le (RE.eqv []
    (e1 := .const 1) (e2 := .add (.const qhalf) (.const qhalf)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv qhalf; decide) (R.add_le_add lo lo)
  have h2 : R.Le (a + a) (R.ofQ 2) := R.le_of_le_of_eqv (R.add_le_add hi hi) (RE.eqv []
    (e1 := .add (.const 1) (.const 1)) (e2 := .const 2) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; decide)
  have u := R.cos_zero_unique h1 h2 cz
  refine R.eqv_trans (R.add_respects (R.eqv_symm u) (R.eqv_symm u)) ?_
  exact RE.eqv [a] (e1 := .add (.add (.var 0) (.var 0)) (.add (.var 0) (.var 0)))
    (e2 := .mul (.const 4) (.var 0)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den,
        Int.natCast_mul, show (4 : Q).num = 4 from rfl, show (4 : Q).den = 1 from rfl]; iring

end TDLean.Constructive

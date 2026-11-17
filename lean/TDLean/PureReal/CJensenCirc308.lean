/-
  TDLean.PureReal.CJensenCirc308 -- **H355: Jensen's inequality on a circle of roots of unity, with no axioms at all**
  (the parts of `TDLean.Constructive.CxJensenCirc` that the Hurwitz chain uses): the Blaschke-type factors
  `R² − āx` (`C.blP`, `C.blList`), the mean value `Σ_{j<2^m} p(rω^j) = 2^m p(0)` (`C.mean_val`), the circle
  inequality `C.jensen_circ` and **`C.jensen_circ_count`**: at most `B` roots of a monic `p` lie in `|a|² ≤ ρ²` when
  `(ρ²)^{B+1}(R²)^{B+1}M_b < (R⁴)^{B+1}m₀` and `m₀ ≤ |p(0)|²`. The length of `List.take` is proved by recursion
  (`List.length_take` carries `propext`).

  Guards: `TDLean/Audit/PureRealWave455.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CBorelLow308
import TDLean.PureReal.CHurA308

set_option Elab.async false
set_option autoImplicit false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

/-! ## From `CxJensenCirc` -/

theorem jc_ab (α β x P : C) : Eqv (α * P + β * (ofR (R.ofQ 0) + x * P)) ((α + β * x) * P) :=
  ⟨RE.eqvQ [α.re, α.im, P.re, P.im, β.re, β.im, x.re, x.im]
    (e1 := (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 4) (.add (.const 0) (.add (.mul (.var 6) (.var 2)) (.neg (.mul (.var 7) (.var 3)))))) (.neg (.mul (.var 5) (.add (.const 0) (.add (.mul (.var 6) (.var 3)) (.mul (.var 7) (.var 2)))))))))
    (e2 := (.add (.mul (.add (.var 0) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.var 2)) (.neg (.mul (.add (.var 1) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.var 3))))) (by decide +kernel),
  RE.eqvQ [α.re, α.im, P.re, P.im, β.re, β.im, x.re, x.im]
    (e1 := (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 4) (.add (.const 0) (.add (.mul (.var 6) (.var 3)) (.mul (.var 7) (.var 2))))) (.mul (.var 5) (.add (.const 0) (.add (.mul (.var 6) (.var 2)) (.neg (.mul (.var 7) (.var 3)))))))))
    (e2 := (.add (.mul (.add (.var 0) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.var 3)) (.mul (.add (.var 1) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.var 2)))) (by decide +kernel)⟩
theorem jc_bl (r2 : R) (a x : C) : Eqv (ofR r2 + -conj a * x) (ofR r2 + -(conj a * x)) :=
  ⟨RE.eqvQ [r2, a.re, a.im, x.re, x.im]
    (e1 := (.add (.var 0) (.add (.mul (.neg (.var 1)) (.var 3)) (.neg (.mul (.neg (.neg (.var 2))) (.var 4))))))
    (e2 := (.add (.var 0) (.neg (.add (.mul (.var 1) (.var 3)) (.neg (.mul (.neg (.var 2)) (.var 4))))))) (by decide +kernel),
  RE.eqvQ [r2, a.re, a.im, x.re, x.im]
    (e1 := (.add (.const 0) (.add (.mul (.neg (.var 1)) (.var 4)) (.mul (.neg (.neg (.var 2))) (.var 3)))))
    (e2 := (.add (.const 0) (.neg (.add (.mul (.var 1) (.var 4)) (.mul (.neg (.var 2)) (.var 3)))))) (by decide +kernel)⟩
theorem jc_blid (r2 : R) (a u : C) :
    R.Eqv (normSq (ofR r2 + -(conj a * u))) (r2 * normSq (u + -a) + (r2 + -normSq a) * (r2 + -normSq u)) :=
  RE.eqvQ [r2, a.re, a.im, u.re, u.im]
    (e1 := (.add (.mul (.add (.var 0) (.neg (.add (.mul (.var 1) (.var 3)) (.neg (.mul (.neg (.var 2)) (.var 4)))))) (.add (.var 0) (.neg (.add (.mul (.var 1) (.var 3)) (.neg (.mul (.neg (.var 2)) (.var 4))))))) (.mul (.add (.const 0) (.neg (.add (.mul (.var 1) (.var 4)) (.mul (.neg (.var 2)) (.var 3))))) (.add (.const 0) (.neg (.add (.mul (.var 1) (.var 4)) (.mul (.neg (.var 2)) (.var 3))))))))
    (e2 := (.add (.mul (.var 0) (.add (.mul (.add (.var 3) (.neg (.var 1))) (.add (.var 3) (.neg (.var 1)))) (.mul (.add (.var 4) (.neg (.var 2))) (.add (.var 4) (.neg (.var 2)))))) (.mul (.add (.var 0) (.neg (.add (.mul (.var 1) (.var 1)) (.mul (.var 2) (.var 2))))) (.add (.var 0) (.neg (.add (.mul (.var 3) (.var 3)) (.mul (.var 4) (.var 4)))))))) (by decide +kernel)
theorem jc_nsofR (r : R) : R.Eqv (normSq (ofR r)) (r * r) :=
  RE.eqvQ [r] (e1 := (.add (.mul (.var 0) (.var 0)) (.mul (.const 0) (.const 0)))) (e2 := (.mul (.var 0) (.var 0)))
    (by decide +kernel)
theorem zjc_jen_re1 (v0 v1 v2 v3 : Q) (M : Nat) :
    Q.Eqv (((qn M) * ((((v0) + (v2)) * ((v0) + (v2))) + (((v1) + (v3)) * ((v1) + (v3))))) + ((((v0) + (-(((qn M) * (v2)) + (-((0) * (v3)))))) * ((v0) + (-(((qn M) * (v2)) + (-((0) * (v3))))))) + (((v1) + (-(((qn M) * (v3)) + ((0) * (v2))))) * ((v1) + (-(((qn M) * (v3)) + ((0) * (v2)))))))) ((qn (M + 1)) * ((((v0) * (v0)) + ((v1) * (v1))) + ((qn M) * (((v2) * (v2)) + ((v3) * (v3)))))) := by pring

theorem jc_sum (S w : C) (M : Nat) :
    R.Eqv (R.ofQ (qn M) * normSq (S + w) + normSq (S + -(ofR (R.ofQ (qn M)) * w)))
      (R.ofQ (qn (M + 1)) * (normSq S + R.ofQ (qn M) * normSq w)) :=
  RE.eqv [S.re, S.im, w.re, w.im]
    (e1 := (.add (.mul (.const (qn M)) (.add (.mul (.add (.var 0) (.var 2)) (.add (.var 0) (.var 2))) (.mul (.add (.var 1) (.var 3)) (.add (.var 1) (.var 3))))) (.add (.mul (.add (.var 0) (.neg (.add (.mul (.const (qn M)) (.var 2)) (.neg (.mul (.const 0) (.var 3)))))) (.add (.var 0) (.neg (.add (.mul (.const (qn M)) (.var 2)) (.neg (.mul (.const 0) (.var 3))))))) (.mul (.add (.var 1) (.neg (.add (.mul (.const (qn M)) (.var 3)) (.mul (.const 0) (.var 2))))) (.add (.var 1) (.neg (.add (.mul (.const (qn M)) (.var 3)) (.mul (.const 0) (.var 2)))))))))
    (e2 := (.mul (.const (qn (M + 1))) (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.const (qn M)) (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3))))))) fun v => zjc_jen_re1 (v 0) (v 1) (v 2) (v 3) M
theorem jc_nsneg (a : C) : R.Eqv (normSq (ofR (R.ofQ 0) + -a)) (normSq a) :=
  RE.eqvQ [a.re, a.im]
    (e1 := (.add (.mul (.add (.const 0) (.neg (.var 0))) (.add (.const 0) (.neg (.var 0)))) (.mul (.add (.const 0) (.neg (.var 1))) (.add (.const 0) (.neg (.var 1))))))
    (e2 := (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))) (by decide +kernel)
theorem jc_bl0 (r2 : R) (a : C) : Eqv (ofR r2 + -(conj a * ofR (R.ofQ 0))) (ofR r2) :=
  ⟨RE.eqvQ [r2, a.re, a.im]
    (e1 := (.add (.var 0) (.neg (.add (.mul (.var 1) (.const 0)) (.neg (.mul (.neg (.var 2)) (.const 0)))))))
    (e2 := (.var 0)) (by decide +kernel),
  RE.eqvQ [r2, a.re, a.im]
    (e1 := (.add (.const 0) (.neg (.add (.mul (.var 1) (.const 0)) (.mul (.neg (.var 2)) (.const 0))))))
    (e2 := (.const 0)) (by decide +kernel)⟩
theorem jc_0add (z : C) : Eqv (ofR (R.ofQ 0) + z) z :=
  ⟨RE.eqvQ [z.re, z.im]
    (e1 := (.add (.const 0) (.var 0)))
    (e2 := (.var 0)) (by decide +kernel),
  RE.eqvQ [z.re, z.im]
    (e1 := (.add (.const 0) (.var 1)))
    (e2 := (.var 1)) (by decide +kernel)⟩
theorem jc_m1 (P : C) : Eqv (P * ofR (R.ofQ 1)) P :=
  ⟨RE.eqvQ [P.re, P.im]
    (e1 := (.add (.mul (.var 0) (.const 1)) (.neg (.mul (.var 1) (.const 0)))))
    (e2 := (.var 0)) (by decide +kernel),
  RE.eqvQ [P.re, P.im]
    (e1 := (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 1))))
    (e2 := (.var 1)) (by decide +kernel)⟩

/-- `(α + βx) p(x)`. -/
def pmulAB (α β : C) (p : List C) : List C := padd (pscale α p) (pscale β (ofR (R.ofQ 0) :: p))

theorem peval_pmulAB (α β : C) (p : List C) (x : C) :
    Eqv (peval (pmulAB α β p) x) ((α + β * x) * peval p x) :=
  eqv_trans (peval_padd _ _ x) (eqv_trans (add_respects (peval_pscale _ _ x) (peval_pscale _ _ x)) (jc_ab _ _ _ _))

theorem pmulAB_length (α β : C) (p : List C) : (pmulAB α β p).length = p.length + 1 := by
  unfold pmulAB
  rw [padd_length_of_le _ _ (by rw [pscale_length, pscale_length]; exact Nat.le_succ _), pscale_length]; rfl

/-- `Π_{a ∈ L} (R² − āx)`. -/
def blP (r2 : R) : List C → C → C
  | [], _ => ofR (R.ofQ 1)
  | a :: L, x => (ofR r2 + -(conj a * x)) * blP r2 L x

/-- The coefficients of `Π_{a ∈ L}(R² − āx) · p(x)`. -/
def blList (r2 : R) : List C → List C → List C
  | [], p => p
  | a :: L, p => pmulAB (ofR r2) (-conj a) (blList r2 L p)

theorem peval_blList (r2 : R) (p : List C) (x : C) : ∀ L,
    Eqv (peval (blList r2 L p) x) (blP r2 L x * peval p x)
  | [] => eqv_symm (one_mul_eqv' _)
  | a :: L => eqv_trans (peval_pmulAB _ _ _ x) (eqv_trans (mul_respects (jc_bl _ _ _) (peval_blList r2 p x L))
      (bc_assoc _ _ _))

theorem blList_length (r2 : R) (p : List C) : ∀ L, (blList r2 L p).length = L.length + p.length
  | [] => (Nat.zero_add _).symm
  | a :: L => by
    show (pmulAB _ _ _).length = _
    rw [pmulAB_length, blList_length r2 p L]; exact (Nat.succ_add _ _).symm

theorem plin_length : ∀ zs : List C, (plin zs).length = zs.length + 1
  | [] => rfl
  | z :: zs => by show (pmulLin _ _).length = _; rw [pmulLin_length, plin_length zs]; rfl

/-- `sublist_split` with the length of the complement. -/
theorem sublist_splitL {L zs : List C} (h : L.Sublist zs) :
    ∃ L' : List C, L.length + L'.length = zs.length ∧ ∀ x, Eqv (prodLin zs x) (prodLin L x * prodLin L' x) := by
  induction h with
  | slnil => exact ⟨[], rfl, fun x => eqv_symm (mul_one_eqv _)⟩
  | cons a _ ih =>
    obtain ⟨L', hl, h⟩ := ih
    exact ⟨a :: L', (Nat.add_succ _ _).trans (congrArg Nat.succ hl), fun x => eqv_trans (mul_respects (eqv_refl _) (h x)) (jl1 x a _ _)⟩
  | cons₂ a _ ih =>
    obtain ⟨L', hl, h⟩ := ih
    exact ⟨L', (Nat.succ_add _ _).trans (congrArg Nat.succ hl), fun x => eqv_trans (mul_respects (eqv_refl _) (h x)) (jl2 x a _ _)⟩

section
variable {m : Nat}

/-- **The mean value at roots of unity**: `Σ_{j<2^m} p(rω^j) = 2^m p(0)`. -/
theorem mean_val (p : List C) (hp : p.length ≤ 2 ^ m) (r : R) :
    Eqv (esum (fun j => peval p (ofR r * pow (ωm m) j)) (2 ^ m))
      (ofR (R.ofQ (qn (2 ^ m))) * peval p (ofR (R.ofQ 0))) := by
  obtain ⟨K, hK⟩ : ∃ K, 2 ^ m = K + 1 := ⟨2 ^ m - 1, (ru_sub1 _ (ru_two_pow_pos m)).symm⟩
  have e1 : ∀ j, j < 2 ^ m → Eqv (peval p (ofR r * pow (ωm m) j))
      (esum (fun k => bcc (pcoef p) r k * pow (ωm m) (k * j)) (K + 1)) := fun j _ =>
    eqv_trans (peval_dsum p _ K (hK ▸ hp)) (eqv_trans (dsum_esum _ K) (esum_respects' (fun k _ => bc_term _ m r j k)))
  refine eqv_trans (esum_respects' e1) (eqv_trans (bc_sum_swap (K := K) (fun k j => pow (ωm m) (k * j)) _ _) ?_)
  refine eqv_trans (esum_single1 (l := 0) (Nat.zero_lt_succ K) (fun k hk hk0 => eqv_trans (mul_respects (eqv_refl _)
    (dft_zero m k (fun hd => Nat.lt_irrefl _ (Nat.lt_of_le_of_lt (TDLean.Factor.EuclidLoop.le_of_dvd'
      (Nat.pos_of_ne_zero hk0) hd) (hK ▸ hk))))) (mul_zero_eqv _))) ?_
  exact eqv_trans (mul_respects (jc_m1 _) (dft_full ⟨0, (Nat.mul_zero _).symm⟩)) (eqv_trans (mul_comm _ _)
    (mul_respects (eqv_refl _) (eqv_symm (peval_zero p))))

end

/-- **`‖Σ_{j<M} z_j‖² ≤ M² Y`** when every `‖z_j‖² ≤ Y`. -/
theorem zjc_jen_re2 (v0 : Q) :
    Q.Eqv ((0) * (0)) (((qn 0) * (qn 0)) * (v0)) := by pring

theorem zjc_jen_re3 (v0 : Q) (M : Nat) :
    Q.Eqv ((qn (M + 1)) * ((((qn M) * (qn M)) * (v0)) + ((qn M) * (v0)))) ((qn M) * (((qn (M + 1)) * (qn (M + 1))) * (v0))) := by pring

theorem zjc_jen_re4 (v0 : Q) :
    Q.Eqv (v0) (((qn (0 + 1)) * (qn (0 + 1))) * (v0)) := by pring

theorem ns_sum_le {z : Nat → C} {Y : R} (hY : R.Le (R.ofQ 0) Y) : ∀ M, (∀ j, j < M → R.Le (normSq (z j)) Y) →
    R.Le (normSq (esum z M)) (R.ofQ (qn M) * R.ofQ (qn M) * Y)
  | 0, _ => R.le_of_eqv_of_le (jc_nsofR _) (R.le_of_eqv (RE.eqv [Y] (e1 := .mul (.const 0) (.const 0))
      (e2 := .mul (.mul (.const (qn 0)) (.const (qn 0))) (.var 0)) fun v => zjc_jen_re2 (v 0)))
  | M + 1, h => by
    have ih := ns_sum_le hY M (fun j hj => h j (Nat.lt_succ_of_lt hj))
    have hw := h M (Nat.lt_succ_self M)
    have e := jc_sum (esum z M) (z M) M
    have hn := R.mul_self_nonneg ((esum z M + -(ofR (R.ofQ (qn M)) * z M)).re)
    have hn2 := R.mul_self_nonneg ((esum z M + -(ofR (R.ofQ (qn M)) * z M)).im)
    have key : R.Le (R.ofQ (qn M) * normSq (esum z (M + 1)))
        (R.ofQ (qn M) * (R.ofQ (qn (M + 1)) * R.ofQ (qn (M + 1)) * Y)) := by
      refine R.le_trans (R.le_of_le_of_eqv (R.le_trans (R.le_of_eqv (RE.eqvQ [R.ofQ (qn M) * normSq (esum z (M + 1))]
        (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) (by decide +kernel)))
        (R.add_le_add (R.le_refl _) (R.add_nn hn hn2))) e) ?_
      refine R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (R.add_le_add ih
        (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) hw))) (R.le_of_eqv ?_)
      exact RE.eqv [Y] (e1 := .mul (.const (qn (M + 1))) (.add (.mul (.mul (.const (qn M)) (.const (qn M))) (.var 0))
        (.mul (.const (qn M)) (.var 0))))
        (e2 := .mul (.const (qn M)) (.mul (.mul (.const (qn (M + 1))) (.const (qn (M + 1)))) (.var 0))) fun v => zjc_jen_re3 (v 0) M
    rcases M with _ | N
    · refine R.le_of_eqv_of_le (normSq_respects (jc_0add _)) (R.le_trans (h 0 (Nat.zero_lt_succ 0)) (R.le_of_eqv
        (RE.eqv [Y] (e1 := .var 0) (e2 := .mul (.mul (.const (qn (0 + 1))) (.const (qn (0 + 1)))) (.var 0)) fun v => zjc_jen_re4 (v 0))))
    · exact R.le_of_sub_nonneg (nonneg_of_mq_mul (N := N) (R.le_of_le_of_eqv (R.sub_nonneg key)
        (RE.eqv [normSq (esum z (N + 1 + 1)), R.ofQ (qn (N + 1 + 1)) * R.ofQ (qn (N + 1 + 1)) * Y]
          (e1 := .add (.mul (.const (qn (N + 1))) (.var 1)) (.neg (.mul (.const (qn (N + 1))) (.var 0))))
          (e2 := .mul (.const (qn (N + 1))) (.add (.var 1) (.neg (.var 0)))) fun vv => by show Q.Eqv (((qn (N + 1)) * (vv 1)) + (-((qn (N + 1)) * (vv 0)))) ((qn (N + 1)) * ((vv 1) + (-(vv 0)))); generalize vv 0 = v0; generalize vv 1 = v1; pring)))

theorem jc_normSq_ee (t : R) : R.Eqv (normSq (ee t)) (R.ofQ 1) :=
  R.eqv_trans (normSq_exp _) (R.eqv_trans (R.exp_respects (RE.eqvQ [R.pi, t]
    (e1 := .add (.add (.mul (.const 0) (.var 1)) (.neg (.mul (.add (.var 0) (.var 0)) (.const 0))))
      (.add (.mul (.const 0) (.var 1)) (.neg (.mul (.add (.var 0) (.var 0)) (.const 0)))))
    (e2 := .const 0) (by decide +kernel))) R.exp_zero)

theorem ns_ωpt (m : Nat) (r : R) (j : Nat) : R.Eqv (normSq (ofR r * pow (ωm m) j)) (r * r) :=
  R.eqv_trans (normSq_mul _ _) (R.eqv_trans (R.mul_respects (jc_nsofR r) (R.eqv_trans (normSq_respects (pow_ee _ j))
    (jc_normSq_ee _))) (RE.eqvQ [r] (e1 := .mul (.mul (.var 0) (.var 0)) (.const 1)) (e2 := .mul (.var 0) (.var 0))
      (by decide +kernel)))

/-- **On the circle**, `|Π_L (R² − āu)|² = R^{2|L|} |Π_L (u − a)|²`. -/
theorem blP_circle {r2 : R} {u : C} (hu : R.Eqv (normSq u) r2) : ∀ L,
    R.Eqv (normSq (blP r2 L u)) (R.pw r2 L.length * normSq (prodLin L u))
  | [] => RE.eqvQ [normSq (ofR (R.ofQ 1))] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) (by decide +kernel)
  | a :: L => by
    have ih := blP_circle hu L
    have hf : R.Eqv (normSq (ofR r2 + -(conj a * u))) (r2 * normSq (u + -a)) :=
      R.eqv_trans (jc_blid _ _ _) (R.eqv_trans (R.add_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _)
        (R.add_respects (R.eqv_refl _) (R.neg_respects hu)))) (RE.eqvQ [r2, normSq (u + -a), normSq a]
          (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.add (.var 0) (.neg (.var 2))) (.add (.var 0) (.neg (.var 0)))))
          (e2 := .mul (.var 0) (.var 1)) (by decide +kernel)))
    refine R.eqv_trans (normSq_mul _ _) (R.eqv_trans (R.mul_respects hf ih) (R.eqv_trans ?_
      (R.mul_respects (R.eqv_refl _) (R.eqv_symm (normSq_mul _ _)))))
    show R.Eqv _ (R.pw r2 L.length * r2 * (normSq (u + -a) * normSq (prodLin L u)))
    exact RE.eqvQ [r2, normSq (u + -a), R.pw r2 L.length, normSq (prodLin L u)]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
      (e2 := .mul (.mul (.var 2) (.var 0)) (.mul (.var 1) (.var 3))) (by decide +kernel)

theorem blP_zero (r2 : R) : ∀ L, R.Eqv (normSq (blP r2 L (ofR (R.ofQ 0)))) (R.pw (r2 * r2) L.length)
  | [] => R.eqv_trans (jc_nsofR _) (RE.eqvQ [] (e1 := .mul (.const 1) (.const 1)) (e2 := .const 1) (by decide +kernel))
  | a :: L => R.eqv_trans (normSq_mul _ _) (R.eqv_trans (R.mul_respects (R.eqv_trans (normSq_respects (jc_bl0 _ _))
      (jc_nsofR _)) (blP_zero r2 L)) (R.mul_comm _ _))

theorem prodLin_zero_le {ρ2 : R} (hρ0 : R.Le (R.ofQ 0) ρ2) : ∀ L : List C, (∀ w, w ∈ L → R.Le (normSq w) ρ2) →
    R.Le (normSq (prodLin L (ofR (R.ofQ 0)))) (R.pw ρ2 L.length)
  | [], _ => R.le_of_eqv_of_le (jc_nsofR _) (R.le_of_eqv (RE.eqvQ [] (e1 := .mul (.const 1) (.const 1))
      (e2 := .const 1) (by decide +kernel)))
  | a :: L, h => R.le_of_eqv_of_le (R.eqv_trans (normSq_mul _ _) (R.mul_respects (jc_nsneg a) (R.eqv_refl _)))
      (R.le_of_le_of_eqv (rmul_le2 (h a List.mem_cons_self) (prodLin_zero_le hρ0 L (fun w hw => h w (List.mem_cons_of_mem _ hw)))
        hρ0 (normSq_nn _)) (R.mul_comm _ _))

/-- **Jensen's inequality on a circle**: `(R⁴)^{|L|} |p(0)|² ≤ (ρ²)^{|L|} (R²)^{|L|} M_b`. -/
theorem jensen_circ {p : List C} {n m : Nat} (hlen : p.length = n + 1) (hlead : Eqv (pcoef p n) (ofR (R.ofQ 1)))
    (hM : n + 1 ≤ 2 ^ m) {R0 Mb ρ2 : R} (hMb0 : R.Le (R.ofQ 0) Mb)
    (hMb : ∀ j, j < 2 ^ m → R.Le (normSq (peval p (ofR R0 * pow (ωm m) j))) Mb)
    {L : List C} (hL : L.Sublist (pfactor n p hlen hlead).1) (hρ0 : R.Le (R.ofQ 0) ρ2)
    (hLρ : ∀ w, w ∈ L → R.Le (normSq w) ρ2) :
    R.Le (R.pw (R0 * R0 * (R0 * R0)) L.length * normSq (peval p (ofR (R.ofQ 0))))
      (R.pw ρ2 L.length * (R.pw (R0 * R0) L.length * Mb)) := by
  obtain ⟨L', hlL, hsp⟩ := sublist_splitL hL
  have hz := (pfactor n p hlen hlead).2.1
  have hp : ∀ x, Eqv (peval p x) (prodLin L x * prodLin L' x) := fun x =>
    eqv_trans ((pfactor n p hlen hlead).2.2 x) (hsp x)
  have hq : ∀ x, Eqv (peval (blList (R0 * R0) L (plin L')) x) (blP (R0 * R0) L x * prodLin L' x) := fun x =>
    eqv_trans (peval_blList _ _ x L) (mul_respects (eqv_refl _) (peval_plin L' x))
  have hqlen : (blList (R0 * R0) L (plin L')).length ≤ 2 ^ m := by
    rw [blList_length, plin_length]
    exact Nat.le_trans (Nat.le_of_eq ((Nat.add_assoc _ _ _).symm.trans (congrArg (· + 1) (hlL.trans hz)))) hM
  have hY0 : R.Le (R.ofQ 0) (R.pw (R0 * R0) L.length * Mb) :=
    R.mul_nonneg (R.pw_nonneg (R.mul_self_nonneg _) _) hMb0
  have hY : ∀ j, j < 2 ^ m → R.Le (normSq (peval (blList (R0 * R0) L (plin L')) (ofR R0 * pow (ωm m) j)))
      (R.pw (R0 * R0) L.length * Mb) := fun j hj => by
    refine R.le_of_eqv_of_le (R.eqv_trans (normSq_respects (hq _)) (R.eqv_trans (normSq_mul _ _)
      (R.mul_respects (blP_circle (ns_ωpt m R0 j) L) (R.eqv_refl _)))) ?_
    refine R.le_of_eqv_of_le (RE.eqvQ [R.pw (R0 * R0) L.length, normSq (prodLin L (ofR R0 * pow (ωm m) j)),
      normSq (prodLin L' (ofR R0 * pow (ωm m) j))] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2))
      (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) (by decide +kernel))
      (R.mul_le_mul_left (R.pw_nonneg (R.mul_self_nonneg _) _) (R.le_of_eqv_of_le (R.eqv_symm (R.eqv_trans
        (normSq_respects (hp _)) (normSq_mul _ _))) (hMb j hj)))
  have hsum := ns_sum_le hY0 (2 ^ m) hY
  have hmean := normSq_respects (mean_val (m := m) _ hqlen R0)
  obtain ⟨N, hN⟩ : ∃ N, 2 ^ m = N + 1 := ⟨2 ^ m - 1, (ru_sub1 _ (ru_two_pow_pos m)).symm⟩
  rw [hN] at hsum hmean
  have hq0 : R.Le (normSq (peval (blList (R0 * R0) L (plin L')) (ofR (R.ofQ 0)))) (R.pw (R0 * R0) L.length * Mb) := by
    have h1 := R.le_of_eqv_of_le (R.eqv_symm (R.eqv_trans hmean (R.eqv_trans (normSq_mul _ _)
      (R.mul_respects (jc_nsofR _) (R.eqv_refl _))))) hsum
    have h2 := R.sub_nonneg h1
    refine R.le_of_sub_nonneg (nonneg_of_mq_mul (N := N) (nonneg_of_mq_mul (N := N) (R.le_of_le_of_eqv h2 ?_)))
    exact RE.eqv [normSq (peval (blList (R0 * R0) L (plin L')) (ofR (R.ofQ 0))), R.pw (R0 * R0) L.length * Mb]
      (e1 := .add (.mul (.mul (.const (qn (N + 1))) (.const (qn (N + 1)))) (.var 1))
        (.neg (.mul (.mul (.const (qn (N + 1))) (.const (qn (N + 1)))) (.var 0))))
      (e2 := .mul (.const (qn (N + 1))) (.mul (.const (qn (N + 1))) (.add (.var 1) (.neg (.var 0))))) fun vv => by show Q.Eqv ((((qn (N + 1)) * (qn (N + 1))) * (vv 1)) + (-(((qn (N + 1)) * (qn (N + 1))) * (vv 0)))) ((qn (N + 1)) * ((qn (N + 1)) * ((vv 1) + (-(vv 0))))); generalize vv 0 = v0; generalize vv 1 = v1; pring
  have hq0e : R.Eqv (normSq (peval (blList (R0 * R0) L (plin L')) (ofR (R.ofQ 0))))
      (R.pw (R0 * R0 * (R0 * R0)) L.length * normSq (prodLin L' (ofR (R.ofQ 0)))) :=
    R.eqv_trans (normSq_respects (hq _)) (R.eqv_trans (normSq_mul _ _) (R.mul_respects (blP_zero _ L) (R.eqv_refl _)))
  have hp0 : R.Le (normSq (peval p (ofR (R.ofQ 0)))) (R.pw ρ2 L.length * normSq (prodLin L' (ofR (R.ofQ 0)))) :=
    R.le_of_eqv_of_le (R.eqv_trans (normSq_respects (hp _)) (normSq_mul _ _))
      (R.mul_le_mul_right_r (prodLin_zero_le hρ0 L hLρ) (normSq_nn _))
  have hA0 := R.pw_nonneg (R.mul_nonneg (R.mul_self_nonneg R0) (R.mul_self_nonneg R0)) L.length
  refine R.le_trans (R.mul_le_mul_left hA0 hp0) (R.le_trans (R.le_of_eqv ?_) (R.mul_le_mul_left
    (R.pw_nonneg hρ0 _) (R.le_of_eqv_of_le (R.eqv_symm hq0e) hq0)))
  exact RE.eqvQ [R.pw (R0 * R0 * (R0 * R0)) L.length, R.pw ρ2 L.length, normSq (prodLin L' (ofR (R.ofQ 0)))]
    (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2))) (by decide +kernel)

/-- **The circle Jensen count**: at most `B` roots with `|a|² ≤ ρ²` when
  `(ρ²)^{B+1}(R²)^{B+1} M_b < (R⁴)^{B+1} m₀` and `m₀ ≤ |p(0)|²`. -/
theorem jc_take_len {α : Type} : ∀ (n : Nat) (L : List α), n ≤ L.length → (L.take n).length = n
  | 0, _, _ => rfl
  | _ + 1, [], h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, _ :: L, h => congrArg Nat.succ (jc_take_len n L (Nat.le_of_succ_le_succ h))

theorem jensen_circ_count {p : List C} {n m : Nat} (hlen : p.length = n + 1) (hlead : Eqv (pcoef p n) (ofR (R.ofQ 1)))
    (hM : n + 1 ≤ 2 ^ m) {R0 Mb ρ2 m0 : R} (hMb0 : R.Le (R.ofQ 0) Mb)
    (hMb : ∀ j, j < 2 ^ m → R.Le (normSq (peval p (ofR R0 * pow (ωm m) j))) Mb)
    (hρ0 : R.Le (R.ofQ 0) ρ2) (hm0 : R.Le m0 (normSq (peval p (ofR (R.ofQ 0))))) {B : Nat}
    (hB : R.Lt (R.pw ρ2 (B + 1) * (R.pw (R0 * R0) (B + 1) * Mb)) (R.pw (R0 * R0 * (R0 * R0)) (B + 1) * m0))
    {L : List C} (hL : L.Sublist (pfactor n p hlen hlead).1) (hLρ : ∀ w, w ∈ L → R.Le (normSq w) ρ2) :
    L.length ≤ B := by
  rcases Nat.lt_or_ge L.length (B + 1) with h | h
  · exact Nat.le_of_lt_succ h
  · exfalso
    have hl : (L.take (B + 1)).length = B + 1 := jc_take_len (B + 1) L h
    have j := jensen_circ hlen hlead hM hMb0 hMb ((List.take_sublist (B + 1) L).trans hL) hρ0
      (fun w hw => hLρ w (List.mem_of_mem_take hw))
    rw [hl] at j
    exact R.not_lt_of_le (R.le_trans (R.mul_le_mul_left (R.pw_nonneg (R.mul_nonneg (R.mul_self_nonneg R0)
      (R.mul_self_nonneg R0)) _) hm0) j) hB


end C

end TDLean.PureReal

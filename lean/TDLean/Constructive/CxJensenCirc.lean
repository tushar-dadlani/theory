/-
  TDLean.Constructive.CxJensenCirc -- **Jensen's inequality on circles**, by Blaschke factors and the mean
  value at roots of unity.

  * **Mean value**: `Σ_{j<2^m} p(rω_m^j) = 2^m p(0)` for `|p| ≤ 2^m` (`Cx.mean_val`), from `Cx.dft_zero`.
  * `‖Σ_{j<M} z_j‖² ≤ M² Y` when every `‖z_j‖² ≤ Y` (`Cx.ns_sum_le`, no square roots).
  * **Blaschke**: on `|u|² = R²`, `|R² − āu|² = R²|u − a|²` (`Cx.jc_blid`), so
    `Q(u) = Π_{a ∈ L}(R² − āu) · Π_{rest}(u − w)` has `|Q|² = R^{2|L|}|p|²` on the circle and
    `Q(0) = R^{2|L|}Π_{rest}(−w)`.
  * **`Cx.jensen_circ`**: for a monic `p` with `deg p < 2^m`, `|p(Rω^j)|² ≤ M_b` and roots `L` with `|a|² ≤ ρ²`:
    `(R⁴)^{|L|} |p(0)|² ≤ (ρ²)^{|L|} (R²)^{|L|} M_b`; **`Cx.jensen_circ_count`** turns it into a root count.
  Euclidean throughout (`normSq`), so no `√2` is lost per factor.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBorelLow
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem jc_ab (α β x P : Cx) : Eqv (α * P + β * (ofR (R.ofQ 0) + x * P)) ((α + β * x) * P) :=
  ⟨RE.eqv [α.re, α.im, P.re, P.im, β.re, β.im, x.re, x.im]
    (e1 := (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 4) (.add (.const 0) (.add (.mul (.var 6) (.var 2)) (.neg (.mul (.var 7) (.var 3)))))) (.neg (.mul (.var 5) (.add (.const 0) (.add (.mul (.var 6) (.var 3)) (.mul (.var 7) (.var 2)))))))))
    (e2 := (.add (.mul (.add (.var 0) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.var 2)) (.neg (.mul (.add (.var 1) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.var 3))))) fun v => by first | qr2 | qrh2 | qringc,
  RE.eqv [α.re, α.im, P.re, P.im, β.re, β.im, x.re, x.im]
    (e1 := (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 4) (.add (.const 0) (.add (.mul (.var 6) (.var 3)) (.mul (.var 7) (.var 2))))) (.mul (.var 5) (.add (.const 0) (.add (.mul (.var 6) (.var 2)) (.neg (.mul (.var 7) (.var 3)))))))))
    (e2 := (.add (.mul (.add (.var 0) (.add (.mul (.var 4) (.var 6)) (.neg (.mul (.var 5) (.var 7))))) (.var 3)) (.mul (.add (.var 1) (.add (.mul (.var 4) (.var 7)) (.mul (.var 5) (.var 6)))) (.var 2)))) fun v => by first | qr2 | qrh2 | qringc⟩
theorem jc_bl (r2 : R) (a x : Cx) : Eqv (ofR r2 + -conj a * x) (ofR r2 + -(conj a * x)) :=
  ⟨RE.eqv [r2, a.re, a.im, x.re, x.im]
    (e1 := (.add (.var 0) (.add (.mul (.neg (.var 1)) (.var 3)) (.neg (.mul (.neg (.neg (.var 2))) (.var 4))))))
    (e2 := (.add (.var 0) (.neg (.add (.mul (.var 1) (.var 3)) (.neg (.mul (.neg (.var 2)) (.var 4))))))) fun v => by first | qr2 | qrh2 | qringc,
  RE.eqv [r2, a.re, a.im, x.re, x.im]
    (e1 := (.add (.const 0) (.add (.mul (.neg (.var 1)) (.var 4)) (.mul (.neg (.neg (.var 2))) (.var 3)))))
    (e2 := (.add (.const 0) (.neg (.add (.mul (.var 1) (.var 4)) (.mul (.neg (.var 2)) (.var 3)))))) fun v => by first | qr2 | qrh2 | qringc⟩
theorem jc_blid (r2 : R) (a u : Cx) :
    R.Eqv (normSq (ofR r2 + -(conj a * u))) (r2 * normSq (u + -a) + (r2 + -normSq a) * (r2 + -normSq u)) :=
  RE.eqv [r2, a.re, a.im, u.re, u.im]
    (e1 := (.add (.mul (.add (.var 0) (.neg (.add (.mul (.var 1) (.var 3)) (.neg (.mul (.neg (.var 2)) (.var 4)))))) (.add (.var 0) (.neg (.add (.mul (.var 1) (.var 3)) (.neg (.mul (.neg (.var 2)) (.var 4))))))) (.mul (.add (.const 0) (.neg (.add (.mul (.var 1) (.var 4)) (.mul (.neg (.var 2)) (.var 3))))) (.add (.const 0) (.neg (.add (.mul (.var 1) (.var 4)) (.mul (.neg (.var 2)) (.var 3))))))))
    (e2 := (.add (.mul (.var 0) (.add (.mul (.add (.var 3) (.neg (.var 1))) (.add (.var 3) (.neg (.var 1)))) (.mul (.add (.var 4) (.neg (.var 2))) (.add (.var 4) (.neg (.var 2)))))) (.mul (.add (.var 0) (.neg (.add (.mul (.var 1) (.var 1)) (.mul (.var 2) (.var 2))))) (.add (.var 0) (.neg (.add (.mul (.var 3) (.var 3)) (.mul (.var 4) (.var 4)))))))) fun v => by qringc
theorem jc_nsofR (r : R) : R.Eqv (normSq (ofR r)) (r * r) :=
  RE.eqv [r] (e1 := (.add (.mul (.var 0) (.var 0)) (.mul (.const 0) (.const 0)))) (e2 := (.mul (.var 0) (.var 0)))
    fun v => by qringc
theorem jc_sum (S w : Cx) (M : Nat) :
    R.Eqv (R.ofQ (mq M) * normSq (S + w) + normSq (S + -(ofR (R.ofQ (mq M)) * w)))
      (R.ofQ (mq (M + 1)) * (normSq S + R.ofQ (mq M) * normSq w)) :=
  RE.eqv [S.re, S.im, w.re, w.im]
    (e1 := (.add (.mul (.const (mq M)) (.add (.mul (.add (.var 0) (.var 2)) (.add (.var 0) (.var 2))) (.mul (.add (.var 1) (.var 3)) (.add (.var 1) (.var 3))))) (.add (.mul (.add (.var 0) (.neg (.add (.mul (.const (mq M)) (.var 2)) (.neg (.mul (.const 0) (.var 3)))))) (.add (.var 0) (.neg (.add (.mul (.const (mq M)) (.var 2)) (.neg (.mul (.const 0) (.var 3))))))) (.mul (.add (.var 1) (.neg (.add (.mul (.const (mq M)) (.var 3)) (.mul (.const 0) (.var 2))))) (.add (.var 1) (.neg (.add (.mul (.const (mq M)) (.var 3)) (.mul (.const 0) (.var 2)))))))))
    (e2 := (.mul (.const (mq (M + 1))) (.add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.const (mq M)) (.add (.mul (.var 2) (.var 2)) (.mul (.var 3) (.var 3))))))) fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, mq, ofInt, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)
theorem jc_nsneg (a : Cx) : R.Eqv (normSq (ofR (R.ofQ 0) + -a)) (normSq a) :=
  RE.eqv [a.re, a.im]
    (e1 := (.add (.mul (.add (.const 0) (.neg (.var 0))) (.add (.const 0) (.neg (.var 0)))) (.mul (.add (.const 0) (.neg (.var 1))) (.add (.const 0) (.neg (.var 1))))))
    (e2 := (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))) fun v => by qringc
theorem jc_bl0 (r2 : R) (a : Cx) : Eqv (ofR r2 + -(conj a * ofR (R.ofQ 0))) (ofR r2) :=
  ⟨RE.eqv [r2, a.re, a.im]
    (e1 := (.add (.var 0) (.neg (.add (.mul (.var 1) (.const 0)) (.neg (.mul (.neg (.var 2)) (.const 0)))))))
    (e2 := (.var 0)) fun v => by first | qr2 | qrh2 | qringc,
  RE.eqv [r2, a.re, a.im]
    (e1 := (.add (.const 0) (.neg (.add (.mul (.var 1) (.const 0)) (.mul (.neg (.var 2)) (.const 0))))))
    (e2 := (.const 0)) fun v => by first | qr2 | qrh2 | qringc⟩
theorem jc_0add (z : Cx) : Eqv (ofR (R.ofQ 0) + z) z :=
  ⟨RE.eqv [z.re, z.im]
    (e1 := (.add (.const 0) (.var 0)))
    (e2 := (.var 0)) fun v => by first | qr2 | qrh2 | qringc,
  RE.eqv [z.re, z.im]
    (e1 := (.add (.const 0) (.var 1)))
    (e2 := (.var 1)) fun v => by first | qr2 | qrh2 | qringc⟩
theorem jc_m1 (P : Cx) : Eqv (P * ofR (R.ofQ 1)) P :=
  ⟨RE.eqv [P.re, P.im]
    (e1 := (.add (.mul (.var 0) (.const 1)) (.neg (.mul (.var 1) (.const 0)))))
    (e2 := (.var 0)) fun v => by first | qr2 | qrh2 | qringc,
  RE.eqv [P.re, P.im]
    (e1 := (.add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.const 1))))
    (e2 := (.var 1)) fun v => by first | qr2 | qrh2 | qringc⟩

/-- `(α + βx) p(x)`. -/
def pmulAB (α β : Cx) (p : List Cx) : List Cx := padd (pscale α p) (pscale β (ofR (R.ofQ 0) :: p))

theorem peval_pmulAB (α β : Cx) (p : List Cx) (x : Cx) :
    Eqv (peval (pmulAB α β p) x) ((α + β * x) * peval p x) :=
  eqv_trans (peval_padd _ _ x) (eqv_trans (add_respects (peval_pscale _ _ x) (peval_pscale _ _ x)) (jc_ab _ _ _ _))

theorem pmulAB_length (α β : Cx) (p : List Cx) : (pmulAB α β p).length = p.length + 1 := by
  unfold pmulAB; rw [padd_length, pscale_length, pscale_length]; exact Nat.max_eq_right (Nat.le_succ _)

/-- `Π_{a ∈ L} (R² − āx)`. -/
def blP (r2 : R) : List Cx → Cx → Cx
  | [], _ => ofR (R.ofQ 1)
  | a :: L, x => (ofR r2 + -(conj a * x)) * blP r2 L x

/-- The coefficients of `Π_{a ∈ L}(R² − āx) · p(x)`. -/
def blList (r2 : R) : List Cx → List Cx → List Cx
  | [], p => p
  | a :: L, p => pmulAB (ofR r2) (-conj a) (blList r2 L p)

theorem peval_blList (r2 : R) (p : List Cx) (x : Cx) : ∀ L,
    Eqv (peval (blList r2 L p) x) (blP r2 L x * peval p x)
  | [] => eqv_symm (one_mul_eqv' _)
  | a :: L => eqv_trans (peval_pmulAB _ _ _ x) (eqv_trans (mul_respects (jc_bl _ _ _) (peval_blList r2 p x L))
      (bc_assoc _ _ _))

theorem blList_length (r2 : R) (p : List Cx) : ∀ L, (blList r2 L p).length = L.length + p.length
  | [] => by show p.length = 0 + p.length; omega
  | a :: L => by
    show (pmulAB _ _ _).length = _
    rw [pmulAB_length, blList_length r2 p L]; show _ = L.length + 1 + p.length; omega

theorem plin_length : ∀ zs : List Cx, (plin zs).length = zs.length + 1
  | [] => rfl
  | z :: zs => by show (pmulLin _ _).length = _; rw [pmulLin_length, plin_length zs]; rfl

/-- `sublist_split` with the length of the complement. -/
theorem sublist_splitL {L zs : List Cx} (h : L.Sublist zs) :
    ∃ L' : List Cx, L.length + L'.length = zs.length ∧ ∀ x, Eqv (prodLin zs x) (prodLin L x * prodLin L' x) := by
  induction h with
  | slnil => exact ⟨[], rfl, fun x => eqv_symm (mul_one_eqv _)⟩
  | cons a _ ih =>
    obtain ⟨L', hl, h⟩ := ih
    exact ⟨a :: L', by simp; omega, fun x => eqv_trans (mul_respects (eqv_refl _) (h x)) (jl1 x a _ _)⟩
  | cons₂ a _ ih =>
    obtain ⟨L', hl, h⟩ := ih
    exact ⟨L', by simp; omega, fun x => eqv_trans (mul_respects (eqv_refl _) (h x)) (jl2 x a _ _)⟩

section
variable {m : Nat}

/-- **The mean value at roots of unity**: `Σ_{j<2^m} p(rω^j) = 2^m p(0)`. -/
theorem mean_val (p : List Cx) (hp : p.length ≤ 2 ^ m) (r : R) :
    Eqv (esum (fun j => peval p (ofR r * pow (ωm m) j)) (2 ^ m))
      (ofR (R.ofQ (mq (2 ^ m))) * peval p (ofR (R.ofQ 0))) := by
  obtain ⟨K, hK⟩ : ∃ K, 2 ^ m = K + 1 := ⟨2 ^ m - 1, by have := @Nat.one_le_two_pow m; omega⟩
  have e1 : ∀ j, j < 2 ^ m → Eqv (peval p (ofR r * pow (ωm m) j))
      (esum (fun k => bcc (pcoef p) r k * pow (ωm m) (k * j)) (K + 1)) := fun j _ =>
    eqv_trans (peval_dsum p _ K (by omega)) (eqv_trans (dsum_esum _ K) (esum_respects' (fun k _ => bc_term _ m r j k)))
  refine eqv_trans (esum_respects' e1) (eqv_trans (bc_sum_swap (K := K) (fun k j => pow (ωm m) (k * j)) _ _) ?_)
  refine eqv_trans (esum_single1 (l := 0) (by omega) (fun k hk hk0 => eqv_trans (mul_respects (eqv_refl _)
    (dft_zero m k (fun hd => by have := Nat.le_of_dvd (by omega) hd; omega))) (mul_zero_eqv _))) ?_
  exact eqv_trans (mul_respects (jc_m1 _) (dft_full (Nat.dvd_zero _))) (eqv_trans (mul_comm _ _)
    (mul_respects (eqv_refl _) (eqv_symm (peval_zero p))))

end

/-- **`‖Σ_{j<M} z_j‖² ≤ M² Y`** when every `‖z_j‖² ≤ Y`. -/
theorem ns_sum_le {z : Nat → Cx} {Y : R} (hY : R.Le (R.ofQ 0) Y) : ∀ M, (∀ j, j < M → R.Le (normSq (z j)) Y) →
    R.Le (normSq (esum z M)) (R.ofQ (mq M) * R.ofQ (mq M) * Y)
  | 0, _ => R.le_of_eqv_of_le (jc_nsofR _) (R.le_of_eqv (RE.eqv [Y] (e1 := .mul (.const 0) (.const 0))
      (e2 := .mul (.mul (.const (mq 0)) (.const (mq 0))) (.var 0)) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)))
  | M + 1, h => by
    have ih := ns_sum_le hY M (fun j hj => h j (by omega))
    have hw := h M (by omega)
    have e := jc_sum (esum z M) (z M) M
    have hn := R.mul_self_nonneg ((esum z M + -(ofR (R.ofQ (mq M)) * z M)).re)
    have hn2 := R.mul_self_nonneg ((esum z M + -(ofR (R.ofQ (mq M)) * z M)).im)
    have key : R.Le (R.ofQ (mq M) * normSq (esum z (M + 1)))
        (R.ofQ (mq M) * (R.ofQ (mq (M + 1)) * R.ofQ (mq (M + 1)) * Y)) := by
      refine R.le_trans (R.le_of_le_of_eqv (R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (mq M) * normSq (esum z (M + 1))]
        (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qringc))
        (R.add_le_add (R.le_refl _) (R.add_nn hn hn2))) e) ?_
      refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.add_le_add ih
        (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hw))) (R.le_of_eqv ?_)
      exact RE.eqv [Y] (e1 := .mul (.const (mq (M + 1))) (.add (.mul (.mul (.const (mq M)) (.const (mq M))) (.var 0))
        (.mul (.const (mq M)) (.var 0))))
        (e2 := .mul (.const (mq M)) (.mul (.mul (.const (mq (M + 1))) (.const (mq (M + 1)))) (.var 0))) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt]; first | iring | (push_cast; iring)
    rcases M with _ | N
    · refine R.le_of_eqv_of_le (normSq_respects (jc_0add _)) (R.le_trans (h 0 (by omega)) (R.le_of_eqv
        (RE.eqv [Y] (e1 := .var 0) (e2 := .mul (.mul (.const (mq (0 + 1))) (.const (mq (0 + 1)))) (.var 0)) fun v => by
          simp only [RE.ev]; unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt]; first | iring | (push_cast; iring))))
    · exact R.le_of_sub_nonneg (nonneg_of_mq_mul (N := N) (R.le_of_le_of_eqv (R.sub_nonneg key)
        (RE.eqv [normSq (esum z (N + 1 + 1)), R.ofQ (mq (N + 1 + 1)) * R.ofQ (mq (N + 1 + 1)) * Y]
          (e1 := .add (.mul (.const (mq (N + 1))) (.var 1)) (.neg (.mul (.const (mq (N + 1))) (.var 0))))
          (e2 := .mul (.const (mq (N + 1))) (.add (.var 1) (.neg (.var 0)))) fun v => by qringc)))

theorem normSq_nn (z : Cx) : R.Le (R.ofQ 0) (normSq z) := R.add_nn (R.mul_self_nonneg _) (R.mul_self_nonneg _)

theorem normSq_ee (t : R) : R.Eqv (normSq (ee t)) (R.ofQ 1) :=
  R.eqv_trans (normSq_exp _) (R.eqv_trans (R.exp_respects (RE.eqv [R.pi, t]
    (e1 := .add (.add (.mul (.const 0) (.var 1)) (.neg (.mul (.mul (.const 2) (.var 0)) (.const 0))))
      (.add (.mul (.const 0) (.var 1)) (.neg (.mul (.mul (.const 2) (.var 0)) (.const 0)))))
    (e2 := .const 0) fun v => by qr2)) R.exp_zero)

theorem ns_ωpt (m : Nat) (r : R) (j : Nat) : R.Eqv (normSq (ofR r * pow (ωm m) j)) (r * r) :=
  R.eqv_trans (normSq_mul _ _) (R.eqv_trans (R.mul_respects (jc_nsofR r) (R.eqv_trans (normSq_respects (pow_ee _ j))
    (normSq_ee _))) (RE.eqv [r] (e1 := .mul (.mul (.var 0) (.var 0)) (.const 1)) (e2 := .mul (.var 0) (.var 0))
      fun v => by qringc))

/-- **On the circle**, `|Π_L (R² − āu)|² = R^{2|L|} |Π_L (u − a)|²`. -/
theorem blP_circle {r2 : R} {u : Cx} (hu : R.Eqv (normSq u) r2) : ∀ L,
    R.Eqv (normSq (blP r2 L u)) (R.pw r2 L.length * normSq (prodLin L u))
  | [] => RE.eqv [normSq (ofR (R.ofQ 1))] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) fun v => by qringc
  | a :: L => by
    have ih := blP_circle hu L
    have hf : R.Eqv (normSq (ofR r2 + -(conj a * u))) (r2 * normSq (u + -a)) :=
      R.eqv_trans (jc_blid _ _ _) (R.eqv_trans (R.add_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _)
        (R.add_respects (R.eqv_refl _) (R.neg_respects hu)))) (RE.eqv [r2, normSq (u + -a), normSq a]
          (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.add (.var 0) (.neg (.var 2))) (.add (.var 0) (.neg (.var 0)))))
          (e2 := .mul (.var 0) (.var 1)) fun v => by qringc))
    refine R.eqv_trans (normSq_mul _ _) (R.eqv_trans (R.mul_respects hf ih) (R.eqv_trans ?_
      (R.mul_respects (R.eqv_refl _) (R.eqv_symm (normSq_mul _ _)))))
    show R.Eqv _ (R.pw r2 L.length * r2 * (normSq (u + -a) * normSq (prodLin L u)))
    exact RE.eqv [r2, normSq (u + -a), R.pw r2 L.length, normSq (prodLin L u)]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
      (e2 := .mul (.mul (.var 2) (.var 0)) (.mul (.var 1) (.var 3))) fun v => by qringc

theorem blP_zero (r2 : R) : ∀ L, R.Eqv (normSq (blP r2 L (ofR (R.ofQ 0)))) (R.pw (r2 * r2) L.length)
  | [] => R.eqv_trans (jc_nsofR _) (RE.eqv [] (e1 := .mul (.const 1) (.const 1)) (e2 := .const 1) fun v => by
      first | qr2 | qrh2 | qringc)
  | a :: L => R.eqv_trans (normSq_mul _ _) (R.eqv_trans (R.mul_respects (R.eqv_trans (normSq_respects (jc_bl0 _ _))
      (jc_nsofR _)) (blP_zero r2 L)) (R.mul_comm _ _))

theorem prodLin_zero_le {ρ2 : R} (hρ0 : R.Le (R.ofQ 0) ρ2) : ∀ L : List Cx, (∀ w, w ∈ L → R.Le (normSq w) ρ2) →
    R.Le (normSq (prodLin L (ofR (R.ofQ 0)))) (R.pw ρ2 L.length)
  | [], _ => R.le_of_eqv_of_le (jc_nsofR _) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const 1) (.const 1))
      (e2 := .const 1) fun v => by first | qr2 | qrh2 | qringc))
  | a :: L, h => R.le_of_eqv_of_le (R.eqv_trans (normSq_mul _ _) (R.mul_respects (jc_nsneg a) (R.eqv_refl _)))
      (R.le_of_le_of_eqv (rmul_le2 (h a List.mem_cons_self) (prodLin_zero_le hρ0 L (fun w hw => h w (List.mem_cons_of_mem _ hw)))
        hρ0 (normSq_nn _)) (R.mul_comm _ _))

/-- **Jensen's inequality on a circle**: `(R⁴)^{|L|} |p(0)|² ≤ (ρ²)^{|L|} (R²)^{|L|} M_b`. -/
theorem jensen_circ {p : List Cx} {n m : Nat} (hlen : p.length = n + 1) (hlead : Eqv (pcoef p n) (ofR (R.ofQ 1)))
    (hM : n + 1 ≤ 2 ^ m) {R0 Mb ρ2 : R} (hMb0 : R.Le (R.ofQ 0) Mb)
    (hMb : ∀ j, j < 2 ^ m → R.Le (normSq (peval p (ofR R0 * pow (ωm m) j))) Mb)
    {L : List Cx} (hL : L.Sublist (pfactor n p hlen hlead).1) (hρ0 : R.Le (R.ofQ 0) ρ2)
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
    rw [blList_length, plin_length]; omega
  have hY0 : R.Le (R.ofQ 0) (R.pw (R0 * R0) L.length * Mb) :=
    R.mul_nonneg (R.pw_nonneg (R.mul_self_nonneg _) _) hMb0
  have hY : ∀ j, j < 2 ^ m → R.Le (normSq (peval (blList (R0 * R0) L (plin L')) (ofR R0 * pow (ωm m) j)))
      (R.pw (R0 * R0) L.length * Mb) := fun j hj => by
    refine R.le_of_eqv_of_le (R.eqv_trans (normSq_respects (hq _)) (R.eqv_trans (normSq_mul _ _)
      (R.mul_respects (blP_circle (ns_ωpt m R0 j) L) (R.eqv_refl _)))) ?_
    refine R.le_of_eqv_of_le (RE.eqv [R.pw (R0 * R0) L.length, normSq (prodLin L (ofR R0 * pow (ωm m) j)),
      normSq (prodLin L' (ofR R0 * pow (ωm m) j))] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2))
      (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) fun v => by qringc)
      (R.mul_le_mul_left' (R.pw_nonneg (R.mul_self_nonneg _) _) (R.le_of_eqv_of_le (R.eqv_symm (R.eqv_trans
        (normSq_respects (hp _)) (normSq_mul _ _))) (hMb j hj)))
  have hsum := ns_sum_le hY0 (2 ^ m) hY
  have hmean := normSq_respects (mean_val (m := m) _ hqlen R0)
  obtain ⟨N, hN⟩ : ∃ N, 2 ^ m = N + 1 := ⟨2 ^ m - 1, by have := @Nat.one_le_two_pow m; omega⟩
  rw [hN] at hsum hmean
  have hq0 : R.Le (normSq (peval (blList (R0 * R0) L (plin L')) (ofR (R.ofQ 0)))) (R.pw (R0 * R0) L.length * Mb) := by
    have h1 := R.le_of_eqv_of_le (R.eqv_symm (R.eqv_trans hmean (R.eqv_trans (normSq_mul _ _)
      (R.mul_respects (jc_nsofR _) (R.eqv_refl _))))) hsum
    have h2 := R.sub_nonneg h1
    refine R.le_of_sub_nonneg (nonneg_of_mq_mul (N := N) (nonneg_of_mq_mul (N := N) (R.le_of_le_of_eqv h2 ?_)))
    exact RE.eqv [normSq (peval (blList (R0 * R0) L (plin L')) (ofR (R.ofQ 0))), R.pw (R0 * R0) L.length * Mb]
      (e1 := .add (.mul (.mul (.const (mq (N + 1))) (.const (mq (N + 1)))) (.var 1))
        (.neg (.mul (.mul (.const (mq (N + 1))) (.const (mq (N + 1)))) (.var 0))))
      (e2 := .mul (.const (mq (N + 1))) (.mul (.const (mq (N + 1))) (.add (.var 1) (.neg (.var 0))))) fun v => by qringc
  have hq0e : R.Eqv (normSq (peval (blList (R0 * R0) L (plin L')) (ofR (R.ofQ 0))))
      (R.pw (R0 * R0 * (R0 * R0)) L.length * normSq (prodLin L' (ofR (R.ofQ 0)))) :=
    R.eqv_trans (normSq_respects (hq _)) (R.eqv_trans (normSq_mul _ _) (R.mul_respects (blP_zero _ L) (R.eqv_refl _)))
  have hp0 : R.Le (normSq (peval p (ofR (R.ofQ 0)))) (R.pw ρ2 L.length * normSq (prodLin L' (ofR (R.ofQ 0)))) :=
    R.le_of_eqv_of_le (R.eqv_trans (normSq_respects (hp _)) (normSq_mul _ _))
      (R.mul_le_mul_nonneg (prodLin_zero_le hρ0 L hLρ) (normSq_nn _))
  have hA0 := R.pw_nonneg (R.mul_nonneg (R.mul_self_nonneg R0) (R.mul_self_nonneg R0)) L.length
  refine R.le_trans (R.mul_le_mul_left' hA0 hp0) (R.le_trans (R.le_of_eqv ?_) (R.mul_le_mul_left'
    (R.pw_nonneg hρ0 _) (R.le_of_eqv_of_le (R.eqv_symm hq0e) hq0)))
  exact RE.eqv [R.pw (R0 * R0 * (R0 * R0)) L.length, R.pw ρ2 L.length, normSq (prodLin L' (ofR (R.ofQ 0)))]
    (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.var 1) (.mul (.var 0) (.var 2))) fun v => by qringc

/-- **The circle Jensen count**: at most `B` roots with `|a|² ≤ ρ²` when
  `(ρ²)^{B+1}(R²)^{B+1} M_b < (R⁴)^{B+1} m₀` and `m₀ ≤ |p(0)|²`. -/
theorem jensen_circ_count {p : List Cx} {n m : Nat} (hlen : p.length = n + 1) (hlead : Eqv (pcoef p n) (ofR (R.ofQ 1)))
    (hM : n + 1 ≤ 2 ^ m) {R0 Mb ρ2 m0 : R} (hMb0 : R.Le (R.ofQ 0) Mb)
    (hMb : ∀ j, j < 2 ^ m → R.Le (normSq (peval p (ofR R0 * pow (ωm m) j))) Mb)
    (hρ0 : R.Le (R.ofQ 0) ρ2) (hm0 : R.Le m0 (normSq (peval p (ofR (R.ofQ 0))))) {B : Nat}
    (hB : R.Lt (R.pw ρ2 (B + 1) * (R.pw (R0 * R0) (B + 1) * Mb)) (R.pw (R0 * R0 * (R0 * R0)) (B + 1) * m0))
    {L : List Cx} (hL : L.Sublist (pfactor n p hlen hlead).1) (hLρ : ∀ w, w ∈ L → R.Le (normSq w) ρ2) :
    L.length ≤ B := by
  rcases Nat.lt_or_ge L.length (B + 1) with h | h
  · omega
  · exfalso
    have hl : (L.take (B + 1)).length = B + 1 := by rw [List.length_take]; omega
    have j := jensen_circ hlen hlead hM hMb0 hMb ((List.take_sublist (B + 1) L).trans hL) hρ0
      (fun w hw => hLρ w (List.mem_of_mem_take hw))
    rw [hl] at j
    exact R.not_lt_of_le (R.le_trans (R.mul_le_mul_left' (R.pw_nonneg (R.mul_nonneg (R.mul_self_nonneg R0)
      (R.mul_self_nonneg R0)) _) hm0) j) hB

end Cx

end TDLean.Constructive

import TDLean.Millennium.BSDRVZK3
import TDLean.Constructive.CxIntMono

/-!
# Route T, M1, piece (b3) groundwork: the `K_{1/2}` values dominate every truncation, choice-free

The interchange `∫ Σ_n Σ_k = Σ_n Σ_k ∫` for the `k ≠ 0` Poisson terms of the class Mellin integral needs, for each
term, a bound on `∫_{−N}^{N}` that is uniform in `N` and summable over `(n, k)`. Since the integrand
`f(u) = e^{−u/2 − π(α² eᵘ + β² e^{−u})}` is positive, the truncations increase with `N`, and by `BSDRVZK3.rkK_lim`
they increase to `e^{−2παβ}/β`:

* **`0 ≤ β ∫_{−N}^{N} f ≤ β ∫_{−N'}^{N'} f`** for `1 ≤ N ≤ N'` (`rkK_mono`, `rkK_nonneg`);
* **`β ∫_{−N}^{N} f ≤ e^{−2παβ}`** for every `N ≥ 1` (`rkK_le`) — so the `(n, k)` term is dominated by
  `e^{−2π α_n β_k}/β_k` at every truncation, and the tails are the tails of `Σ e^{−2π|k||y_n|}/|k|`.

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.RVZ

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false

theorem rk_ucOn_mono {f : R → R} {M M' : Nat} {ω : Nat → Nat} (hf : R.UCOn f M' ω) (h : M ≤ M') : R.UCOn f M ω :=
  fun k x y hx hy hxy => hf k x y (R.le_trans hx (rk_mqN_le h)) (R.le_trans hy (rk_mqN_le h)) hxy

theorem rk_ucOn_zero (M : Nat) : R.UCOn (fun _ => R.ofQ 0) M (fun k => k) := fun k _ _ _ _ _ =>
  R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqv [] (e1 := .add (.const 0) (.neg (.const 0)))
    (e2 := .const 0) fun v => by qr2)) R.abs_zero_eqv)) (R.ofQ_le (invSucc_nonneg k))

theorem rk_negmq_abs_le' {n M : Nat} (h : n ≤ M) : Q.Le (Q.abs (-(mq n))) (mq M) :=
  Q.le_trans (negmq_abs_le n) (ofInt_le (Int.ofNat_le.2 h))

theorem rkf_nonneg (α β u : R) : R.Le (R.ofQ 0) (rkf α β u) := R.exp_nonneg _

/-- The integral does not depend on the uniform-continuity data. -/
theorem rk_int_indep {f : R → R} {M M' : Nat} {ω ω' : Nat → Nat} (hf : R.UCOn f M ω) (hf' : R.UCOn f M' ω') {a b : Q}
    (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) (ha' : Q.Le (Q.abs a) (mq M')) (hb' : Q.Le (Q.abs b) (mq M')) :
    R.Eqv (R.integral hf ha hb) (R.integral hf' ha' hb') :=
  R.integral_unique (R.integral_spec hf ha hb) (R.integral_spec hf' ha' hb')

/-- A nonnegative integrand has a nonnegative integral. -/
theorem rk_int_nonneg {f : R → R} {M : Nat} {ω : Nat → Nat} (hf : R.UCOn f M ω) (h0 : ∀ x, R.Le (R.ofQ 0) (f x))
    (hM : 1 ≤ M) {a b : Q} (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M)) (hab : Q.Le a b) :
    R.Le (R.ofQ 0) (R.integral hf ha hb) :=
  R.le_trans (R.le_of_eqv (R.eqv_symm (rk_integral_zero (rk_ucOn_zero M) (fun _ => R.eqv_refl _) hM ha hb)))
    (R.integral_mono (rk_ucOn_zero M) hf ha hb hab h0)

theorem rk_mq_lt {N N' : Nat} (h : N < N') : Q.Lt (mq N) (mq N') := by
  unfold Q.Lt mq ofInt; simp only [show (1 : Q).den = 1 from rfl]; push_cast; omega

theorem rk_negmq_lt {N N' : Nat} (h : N < N') : Q.Lt (-(mq N')) (-(mq N)) := by
  unfold Q.Lt mq ofInt; simp only [neg_num, neg_den, show (1 : Q).den = 1 from rfl]; push_cast; omega

theorem rk_negmq_lt_mq (N : Nat) (h : 1 ≤ N) : Q.Lt (-(mq N)) (mq N) := by
  unfold Q.Lt mq ofInt; simp only [neg_num, neg_den, show (1 : Q).den = 1 from rfl]; push_cast; omega

/-- **The truncations increase**: `∫_{−N}^{N} f ≤ ∫_{−N'}^{N'} f` for `1 ≤ N < N'` and a nonnegative `f`. -/
theorem rk_int_mono_strict {f : R → R} {N N' : Nat} {ω ω' : Nat → Nat} (hf : R.UCOn f N ω) (hf' : R.UCOn f N' ω')
    (hfe : ∀ x y, R.Eqv x y → R.Eqv (f x) (f y)) (h0 : ∀ x, R.Le (R.ofQ 0) (f x)) (hN : 1 ≤ N) (hNN : N < N') :
    R.Le (R.integral hf (negmq_abs_le N) (mq_abs_le N)) (R.integral hf' (negmq_abs_le N') (mq_abs_le N')) := by
  have hN' : 1 ≤ N' := Nat.le_trans hN (Nat.le_of_lt hNN)
  have aN := rk_negmq_abs_le' (Nat.le_of_lt hNN)
  have bN := mq_abs_le' (Nat.le_of_lt hNN)
  -- `∫_{−N'}^{N'} = ∫_{−N'}^{N} + ∫_{N}^{N'}` and `∫_{−N'}^{N} = ∫_{−N'}^{−N} + ∫_{−N}^{N}`
  have s1 := R.integral_add hf' hfe (negmq_abs_le N') bN (mq_abs_le N')
    (Q.lt_of_lt_of_le (rk_negmq_lt hNN) (Q.le_of_lt (rk_negmq_lt_mq N hN))) (rk_mq_lt hNN)
  have s2 := R.integral_add hf' hfe (negmq_abs_le N') aN bN (rk_negmq_lt hNN) (rk_negmq_lt_mq N hN)
  have p1 := rk_int_nonneg hf' h0 hN' (negmq_abs_le N') aN (Q.le_of_lt (rk_negmq_lt hNN))
  have p2 := rk_int_nonneg hf' h0 hN' bN (mq_abs_le N') (Q.le_of_lt (rk_mq_lt hNN))
  have e := rk_int_indep hf hf' (negmq_abs_le N) (mq_abs_le N) aN bN
  refine R.le_of_eqv_of_le e (R.le_of_le_of_eqv ?_ (R.eqv_symm (R.eqv_trans s1 (R.add_respects s2 (R.eqv_refl _)))))
  generalize R.integral hf' aN bN = I at *
  generalize R.integral hf' (negmq_abs_le N') aN = P at *
  generalize R.integral hf' bN (mq_abs_le N') = P' at *
  refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add (R.add_le_add p1 (R.le_refl I)) p2)
  exact RE.eqv [I] (e1 := .var 0) (e2 := .add (.add (.const 0) (.var 0)) (.const 0)) fun v => by qringc

section
variable {α β : R} {A : Nat} (hα0 : R.Le (R.ofQ (invSucc A)) α) (hα : R.Le (R.abs α) (R.ofQ (mq A)))
  (hβ0 : R.Le (R.ofQ (invSucc A)) β) (hβ : R.Le (R.abs β) (R.ofQ (mq A)))

include hβ0 in
theorem rk_beta_nonneg : R.Le (R.ofQ 0) β := R.le_trans (R.ofQ_le (invSucc_nonneg A)) hβ0

include hβ0 in
/-- **`β ∫_{−N}^{N} f ≥ 0`**. -/
theorem rkK_nonneg {N : Nat} (hN : 1 ≤ N) {ω : Nat → Nat} (hf : R.UCOn (rkf α β) N ω) :
    R.Le (R.ofQ 0) (β * R.integral hf (negmq_abs_le N) (mq_abs_le N)) :=
  R.mul_nonneg (rk_beta_nonneg hβ0) (rk_int_nonneg hf (rkf_nonneg α β) hN _ _
    (Q.le_of_lt (rk_negmq_lt_mq N hN)))

include hβ0 in
/-- **`β ∫_{−N}^{N} f ≤ β ∫_{−N'}^{N'} f`** for `1 ≤ N ≤ N'`. -/
theorem rkK_mono {N N' : Nat} (hN : 1 ≤ N) (hNN : N ≤ N') {ω ω' : Nat → Nat} (hf : R.UCOn (rkf α β) N ω)
    (hf' : R.UCOn (rkf α β) N' ω') :
    R.Le (β * R.integral hf (negmq_abs_le N) (mq_abs_le N)) (β * R.integral hf' (negmq_abs_le N') (mq_abs_le N')) := by
  cases Nat.lt_or_ge N N' with
  | inl hlt => exact R.mul_le_mul_left' (rk_beta_nonneg hβ0) (rk_int_mono_strict hf hf' (fun _ _ h => rkf_resp α β h)
      (rkf_nonneg α β) hN hlt)
  | inr hge =>
    have e : N = N' := Nat.le_antisymm hNN hge
    subst e
    exact R.le_of_eqv (R.mul_respects (R.eqv_refl _) (rk_int_indep hf hf' _ _ _ _))

include hα0 hα hβ0 hβ in
/-- **Every truncation is dominated by the limit**: `β ∫_{−N}^{N} f ≤ e^{−2παβ}` for every `N ≥ 1`. -/
theorem rkK_le {N : Nat} (hN : 1 ≤ N) {ω : Nat → Nat} (hf : R.UCOn (rkf α β) N ω) :
    R.Le (β * R.integral hf (negmq_abs_le N) (mq_abs_le N)) (R.exp (-rkc α β)) := by
  refine R.le_of_le_add_small (c := 1) fun n => ?_
  obtain ⟨N0, hN0⟩ := rkK_lim hα0 hα hβ0 hβ n
  have hN' : 1 ≤ N0 + N := Nat.le_trans hN (Nat.le_add_left N N0)
  obtain ⟨_, hf'⟩ := rkf_ucOn (α := α) (β := β) hα hβ hN'
  have hL := hN0 (N0 + N) (Nat.le_add_right _ _) hf'
  have hm := rkK_mono hβ0 hN (Nat.le_add_left N N0) hf hf'
  refine R.le_trans hm ?_
  generalize β * R.integral hf' (negmq_abs_le (N0 + N)) (mq_abs_le (N0 + N)) = D at hL
  have h1 : R.Le D (R.exp (-rkc α β) + R.abs (D + -R.exp (-rkc α β))) :=
    R.le_trans (R.le_of_eqv (RE.eqv [D, R.exp (-rkc α β)] (e1 := .var 0)
      (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) fun v => by qring))
      (R.add_le_add (R.le_refl _) (R.le_abs_self' _))
  refine R.le_trans h1 (R.add_le_add (R.le_refl _) (R.le_trans hL (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .const (invSucc n)) (e2 := .const (ofInt ((1 : Nat) : Int) * invSucc n)) fun v => by rkq

end

end TDLean.Millennium.BSD.RVZ

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_ucOn_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rk_ucOn_mono

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_ucOn_zero' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rk_ucOn_zero

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_negmq_abs_le'' depends on axioms: [propext] -/
#guard_msgs in
#print axioms rk_negmq_abs_le'

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkf_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkf_nonneg

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_int_indep' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rk_int_indep

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_int_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rk_int_nonneg

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_mq_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rk_mq_lt

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_negmq_lt' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rk_negmq_lt

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_negmq_lt_mq' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rk_negmq_lt_mq

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_int_mono_strict' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rk_int_mono_strict

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rk_beta_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rk_beta_nonneg

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkK_nonneg' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkK_nonneg

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkK_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkK_mono

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.rkK_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms rkK_le

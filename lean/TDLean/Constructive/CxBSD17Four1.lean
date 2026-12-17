/-
  TDLean.Constructive.CxBSD17Four1 -- **BSD rank 2, `y² = x³ − 17x`: roots of unity of order `4`, `17`, `68`**
  (generic lemmas for the Fourier transform of the weight table `Cx.T17`), choice-free.

  * `e_q(a) e_q(b) = e_q(a + b)` (`Cx.eQ_mul17`), and the CRT split
    **`e(n/68) = e((n mod 4)/4) · e((13n mod 17)/17)`** (`Cx.eQ68_split17`);
  * the fourth roots `e(t/4) = 1, i, −1, −i` (`Cx.eQ3_val17`);
  * **`Σ_{t<17} e(t/17) = 0`** (`Cx.sum_e17`): `e(1/17)S = S`, and `e(1/17) − 1` is apart from `0`
    since `Im e(1/17) = sin(2π/17) ≥ 3/17` (from `3 ≤ π ≤ 4` and `sin t ≥ t/2` on `[0, 1]`);
  * a weight constant off `0`: **`Σ_{t<17} f(t) e(t/17) = f(0) − f(1)`** when `f(t) = f(1)` for `0 < t < 17`
    (`Cx.sum_fconst17`);
  * the CRT reindexing **`Σ_{r<68} F(r mod 4, r mod 17) = Σ_{u<4} Σ_{v<17} F(u, v)`** (`Cx.crt68_17`) and its
    product form on `(ℤ/68)²` (`Cx.crt_prod17`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxBSD17Defs
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Products of roots of unity -/

/-- `e_q(a) e_q(b) = e_q(a + b)`. -/
theorem eQ_mul17 (p a b : Nat) : Eqv (eQ p a * eQ p b) (eQ p (a + b)) := by
  unfold eQ
  exact eqv_trans (ee_add _ _) (ee_respects (RE.eqv [] (e1 := .add (.const (mq a * invSucc p)) (.const (mq b * invSucc p)))
    (e2 := .const (mq (a + b) * invSucc p)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc
      simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul, Int.natCast_add]; push_cast; iring))

/-- `e_q(a) e_q(b) = e_q((a + b) mod q)`. -/
theorem eQ_mulm17 (p a b : Nat) : Eqv (eQ p a * eQ p b) (eQ p ((a + b) % (p + 1))) :=
  eqv_trans (eQ_mul17 p a b) (eQ_mod p _)

/-- `e(a/4) e(b/17) = e((17a + 4b)/68)`. -/
theorem eQ417 (a b : Nat) : Eqv (eQ 3 a * eQ 16 b) (eQ 67 (17 * a + 4 * b)) := by
  unfold eQ
  exact eqv_trans (ee_add _ _) (ee_respects (RE.eqv [] (e1 := .add (.const (mq a * invSucc 3)) (.const (mq b * invSucc 16)))
    (e2 := .const (mq (17 * a + 4 * b) * invSucc 67)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc
      simp only [add_num, add_den, mul_num, mul_den, Int.natCast_mul, Int.natCast_add]; push_cast; iring))

/-- **CRT**: `e(n/68) = e((n mod 4)/4) e((13n mod 17)/17)`. -/
theorem eQ68_split17 (n : Nat) : Eqv (eQ 67 n) (eQ 3 (n % 4) * eQ 16 ((13 * n) % 17)) := by
  refine eqv_trans (eQ_mod 67 n) (eqv_symm (eqv_trans (eQ417 _ _) (eqv_trans (eQ_mod 67 _) ?_)))
  rw [show (17 * (n % 4) + 4 * ((13 * n) % 17)) % (67 + 1) = n % (67 + 1) by omega]
  exact eqv_refl _

/-! ## The fourth roots of unity -/

theorem eQ3_zero17 : Eqv (eQ 3 0) (ofR (R.ofQ 1)) :=
  eqv_trans (ee_respects (R.ofQ_eqv (by unfold Q.Eqv mq ofInt invSucc; decide))) ee_zero

theorem eQ3_one17 : Eqv (eQ 3 1) I := by
  have h : R.Eqv (R.ofQ 2 * R.pi * R.ofQ (mq 1 * invSucc 3)) R.piHalf :=
    RE.eqv [R.piHalf] (e1 := .mul (.mul (.const 2) (.add (.var 0) (.var 0))) (.const (mq 1 * invSucc 3)))
      (e2 := .var 0) fun v => by
        simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt, invSucc,
          show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
          show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl, Int.natCast_mul]; push_cast; iring
  exact eqv_trans (ee_trig _) ⟨R.eqv_trans (R.cos_respects h) R.cos_piHalf, R.eqv_trans (R.sin_respects h) R.sin_piHalf⟩

theorem eQ3_two17 : Eqv (eQ 3 2) (-ofR (R.ofQ 1)) :=
  eqv_trans (ee_respects (R.ofQ_eqv (by unfold Q.Eqv; decide))) ωm_one

theorem eQ3_three17 : Eqv (eQ 3 3) (-I) :=
  eqv_trans (eqv_symm (eQ_mul17 3 2 1)) (eqv_trans (mul_respects eQ3_two17 eQ3_one17)
    (CE.eqv [I] (e1 := .mul (.neg (.const 1)) (.var 0)) (e2 := .neg (.var 0)) (fun v => by cering) (fun v => by cering)))

/-! ## `Σ_{t<17} e(t/17) = 0` -/

theorem sh_alg17 (S S' a b : Cx) (h : Eqv (S + a) (b + S')) (hab : Eqv a b) : Eqv S' S :=
  eqv_trans (CE.eqv [S', b] (e1 := .var 0) (e2 := .add (.add (.var 1) (.var 0)) (.neg (.var 1)))
      (fun v => by cering) (fun v => by cering))
    (eqv_trans (add_respects (eqv_symm h) (eqv_refl _)) (eqv_trans (add_respects (add_respects (eqv_refl _) hab)
      (eqv_refl _)) (CE.eqv [S, b] (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 1))) (e2 := .var 0)
        (fun v => by cering) (fun v => by cering))))

/-- `e(1/17) S = S`. -/
theorem rot_e17 : Eqv (eQ 16 1 * esum (eQ 16) 17) (esum (eQ 16) 17) := by
  refine eqv_trans (mul_esum' _ _ 17) (eqv_trans (esum_respects' (g := fun i => eQ 16 (i + 1)) fun i _ => ?_) ?_)
  · show Eqv _ (eQ 16 (i + 1)); rw [show i + 1 = 1 + i from Nat.add_comm _ _]; exact eQ_mul17 16 1 i
  · exact sh_alg17 _ _ _ _ (esum_shift1 (eQ 16) 17) (eQ_mod 16 17)

theorem zero_alg17 (w S : Cx) (h : Eqv (w * S) S) : Eqv ((w + -ofR (R.ofQ 1)) * S) (ofR (R.ofQ 0)) :=
  eqv_trans (CE.eqv [w, S] (e1 := .mul (.add (.var 0) (.neg (.const 1))) (.var 1))
      (e2 := .add (.mul (.var 0) (.var 1)) (.neg (.var 1))) (fun v => by cering) (fun v => by cering))
    (eqv_trans (add_respects h (eqv_refl _)) (CE.eqv [S] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0)
      (fun v => by cering) (fun v => by cering)))

theorem inv_alg17 (a b S : Cx) (h : Eqv (a * b) (ofR (R.ofQ 1))) : Eqv S (b * (a * S)) :=
  eqv_trans (CE.eqv [S] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0)) (fun v => by cering) (fun v => by cering))
    (eqv_trans (mul_respects (eqv_symm h) (eqv_refl _)) (CE.eqv [a, b, S] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2))
      (e2 := .mul (.var 1) (.mul (.var 0) (.var 2))) (fun v => by cering) (fun v => by cering)))

/-- The angle `2π/17`. -/
abbrev th17 : R := R.ofQ 2 * R.pi * R.ofQ (mq 1 * invSucc 16)

theorem th17_ge : R.Le (R.ofQ ⟨6, 17, by decide⟩) th17 := by
  have e : R.Eqv (R.ofQ (2 * (mq 1 * invSucc 16)) * R.pi) th17 :=
    RE.eqv [R.pi] (e1 := .mul (.const (2 * (mq 1 * invSucc 16))) (.var 0))
      (e2 := .mul (.mul (.const 2) (.var 0)) (.const (mq 1 * invSucc 16))) fun v => by qringc
  refine R.le_trans ?_ (R.le_of_le_of_eqv (R.mul_le_mul_ofQ (by unfold Q.Le mq ofInt invSucc; decide) three_le_pi) e)
  exact R.le_of_eqv (RE.eqv [] (e1 := .const ⟨6, 17, by decide⟩) (e2 := .mul (.const (2 * (mq 1 * invSucc 16))) (.const (mq 3)))
    fun v => by simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; decide)

theorem th17_le : R.Le th17 (R.ofQ 1) := by
  have e : R.Eqv th17 (R.ofQ (2 * (mq 1 * invSucc 16)) * R.pi) :=
    RE.eqv [R.pi] (e2 := .mul (.const (2 * (mq 1 * invSucc 16))) (.var 0))
      (e1 := .mul (.mul (.const 2) (.var 0)) (.const (mq 1 * invSucc 16))) fun v => by qringc
  refine R.le_of_eqv_of_le e (R.le_trans (R.mul_le_mul_ofQ (by unfold Q.Le mq ofInt invSucc; decide) pi_le_cert) ?_)
  exact R.le_of_eqv_of_le (RE.eqv [] (e1 := .mul (.const (2 * (mq 1 * invSucc 16))) (.const (qpiU + qpiU)))
    (e2 := .const (2 * (mq 1 * invSucc 16) * (qpiU + qpiU))) fun _ => Q.eqv_refl _)
    (R.ofQ_le (by unfold Q.Le mq ofInt invSucc; decide))

/-- `e(1/17) − 1` is apart from `0`: `‖e(1/17) − 1‖ ≥ Im e(1/17) = sin(2π/17) ≥ 3/17`. -/
def ap17 : Apart0 (eQ 16 1 + -ofR (R.ofQ 1)) := by
  have he : Eqv ((⟨R.cos th17, R.sin th17⟩ : Cx) + -ofR (R.ofQ 1)) (eQ 16 1 + -ofR (R.ofQ 1)) :=
    add_respects (eqv_symm (ee_trig (R.ofQ (mq 1 * invSucc 16)))) (eqv_refl _)
  refine Apart0.congr ⟨5, ?_⟩ he
  have hs := R.sin_ge_half_real (a := ⟨6, 17, by decide⟩) (by unfold Q.Le; decide) (by unfold Q.Le; decide) th17_ge th17_le
  refine R.le_trans (R.ofQ_le (by unfold Q.Le invSucc qhalf; decide)) (R.le_trans hs ?_)
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.sin th17] (e1 := .var 0) (e2 := .add (.const 0) (.add (.var 0) (.neg (.const 0))))
    fun v => by qringc)) (R.add_le_add (R.abs_nonneg _) (R.le_abs_self' _))

/-- **`Σ_{t<17} e(t/17) = 0`.** -/
theorem sum_e17 : Eqv (esum (eQ 16) 17) (ofR (R.ofQ 0)) :=
  eqv_trans (inv_alg17 _ _ _ (mul_inv _ ap17)) (eqv_trans (mul_respects (eqv_refl _) (zero_alg17 _ _ rot_e17))
    (mul_zero_eqv _))

/-! ## A weight constant off `0` -/

theorem ofZ_sub17 (a b : Int) : Eqv (ofZ (a - b)) (ofZ a + -ofZ b) :=
  eqv_trans (eqv_symm (ofZ_add a (-b))) (add_respects (eqv_refl _) (ofZ_negE b))

theorem fc_alg17 (A B E : Cx) (hE : Eqv E (ofR (R.ofQ 0))) (A1 : Cx) (h1 : Eqv A1 (ofR (R.ofQ 1))) :
    Eqv (A * A1 + B * E) A :=
  eqv_trans (add_respects (mul_respects (eqv_refl _) h1) (mul_respects (eqv_refl _) hE))
    (CE.eqv [A, B] (e1 := .add (.mul (.var 0) (.const 1)) (.mul (.var 1) (.const 0))) (e2 := .var 0)
      (fun v => by cering) (fun v => by cering))

/-- **`Σ_{t<17} f(t) e(t/17) = f(0) − f(1)`** when `f` is constant on `[1, 17)`. -/
theorem sum_fconst17 (f : Nat → Int) (hf : ∀ t, t < 17 → 0 < t → f t = f 1) :
    Eqv (esum (fun t => ofZ (f t) * eQ 16 t) 17) (ofZ (f 0 - f 1)) := by
  have e1 : Eqv (esum (fun t => ofZ (f t) * eQ 16 t) 17)
      (esum (fun t => ofZ ((if 0 = t then f 0 - f 1 else 0) + f 1) * eQ 16 t) 17) :=
    esum_respects' fun t ht => by
      rcases Nat.eq_zero_or_pos t with h | h
      · subst h; rw [if_pos rfl, Int.sub_add_cancel]; exact eqv_refl _
      · rw [if_neg (Nat.ne_of_lt h), Int.zero_add, hf t ht h]; exact eqv_refl _
  refine eqv_trans e1 (eqv_trans (esum_ofZ_add _ _ _ 17) (eqv_trans (add_respects
    (esum_ofZ_delta (f 0 - f 1) (eQ 16) 17 (by decide)) (eqv_symm (mul_esum' _ _ 17))) ?_))
  exact fc_alg17 _ _ _ sum_e17 _ (eqv_trans (ee_respects (R.ofQ_eqv (by unfold Q.Eqv mq ofInt invSucc; decide))) ee_zero)

/-- `Σ_{t<4} f(t) e(t/4) = (f0 − f2) + (f1 − f3) i`. -/
theorem sum_four17 (f : Nat → Int) :
    Eqv (esum (fun t => ofZ (f t) * eQ 3 t) 4) (ofZ (f 0 - f 2) + ofZ (f 1 - f 3) * I) := by
  show Eqv ((((ofR (R.ofQ 0) + ofZ (f 0) * eQ 3 0) + ofZ (f 1) * eQ 3 1) + ofZ (f 2) * eQ 3 2) + ofZ (f 3) * eQ 3 3) _
  refine eqv_trans (add_respects (add_respects (add_respects (add_respects (eqv_refl _)
    (mul_respects (eqv_refl _) eQ3_zero17)) (mul_respects (eqv_refl _) eQ3_one17))
    (mul_respects (eqv_refl _) eQ3_two17)) (mul_respects (eqv_refl _) eQ3_three17))
    (eqv_trans ?_ (eqv_symm (add_respects (ofZ_sub17 _ _) (mul_respects (ofZ_sub17 _ _) (eqv_refl _)))))
  exact CE.eqv [ofZ (f 0), ofZ (f 1), ofZ (f 2), ofZ (f 3), I]
    (e1 := .add (.add (.add (.add (.const 0) (.mul (.var 0) (.const 1))) (.mul (.var 1) (.var 4)))
      (.mul (.var 2) (.neg (.const 1)))) (.mul (.var 3) (.neg (.var 4))))
    (e2 := .add (.add (.var 0) (.neg (.var 2))) (.mul (.add (.var 1) (.neg (.var 3))) (.var 4)))
    (fun v => by cering) (fun v => by cering)

/-! ## CRT reindexing -/

/-- `Σ_{a<A} Σ_{b<B} F(Ba + b) = Σ_{r<BA} F r`. -/
theorem esum_blk17 (F : Nat → Cx) (B : Nat) : ∀ A,
    Eqv (esum (fun a => esum (fun b => F (B * a + b)) B) A) (esum F (B * A))
  | 0 => by rw [Nat.mul_zero]; exact eqv_refl _
  | A + 1 => by
    rw [Nat.mul_succ]
    exact eqv_trans (add_respects (esum_blk17 F B A) (eqv_refl _)) (eqv_symm (esum_add F (B * A) B))

theorem crt_fib17 : ∀ t, t < 68 → fibZ (fun _ => 1) (fun r => 17 * (r % 4) + r % 17) 68 t = 1 := by decide +kernel

theorem one_mul17 (X : Cx) : Eqv (ofZ 1 * X) X := eqv_trans (mul_respects ofZ_one (eqv_refl _)) (one_mul_eqv' _)

/-- **CRT**: `Σ_{r<68} F(r mod 4, r mod 17) = Σ_{u<4} Σ_{v<17} F(u, v)`. -/
theorem crt68_17 (F : Nat → Nat → Cx) :
    Eqv (esum (fun r => F (r % 4) (r % 17)) 68) (esum (fun u => esum (fun v => F u v) 17) 4) := by
  have h1 := esum_fiber (fun _ => 1) (fun r => 17 * (r % 4) + r % 17) (fun t => F (t / 17) (t % 17)) 68 68
    (fun r _ => show 17 * (r % 4) + r % 17 < 68 by omega)
  have h2 := esum_blk17 (fun t => F (t / 17) (t % 17)) 17 4
  refine eqv_trans ?_ (eqv_trans h1 (eqv_trans ?_ (eqv_trans (eqv_symm h2) ?_)))
  · refine esum_respects' fun r _ => ?_
    show Eqv _ (ofZ 1 * F ((17 * (r % 4) + r % 17) / 17) ((17 * (r % 4) + r % 17) % 17))
    rw [show (17 * (r % 4) + r % 17) / 17 = r % 4 by omega, show (17 * (r % 4) + r % 17) % 17 = r % 17 by omega]
    exact eqv_symm (one_mul17 _)
  · refine esum_respects' fun t ht => ?_
    show Eqv (ofZ (fibZ _ _ 68 t) * _) _
    rw [crt_fib17 t ht]; exact one_mul17 _
  · refine esum_respects' fun u _ => esum_respects' fun v hv => ?_
    show Eqv (F ((17 * u + v) / 17) ((17 * u + v) % 17)) _
    rw [show (17 * u + v) / 17 = u by omega, show (17 * u + v) % 17 = v by omega]
    exact eqv_refl _

/-- **CRT on `(ℤ/68)²`, product form.** -/
theorem crt_prod17 (A B : Nat → Nat → Cx) :
    Eqv (esum (fun r => esum (fun s => A (r % 4) (s % 4) * B (r % 17) (s % 17)) 68) 68)
      (esum (fun u => esum (fun u' => A u u') 4) 4 * esum (fun v => esum (fun v' => B v v') 17) 17) := by
  refine eqv_trans (esum_respects' fun r _ => crt68_17 (fun u' v' => A (r % 4) u' * B (r % 17) v'))
    (eqv_trans (crt68_17 (fun u v => esum (fun u' => esum (fun v' => A u u' * B v v') 17) 4)) ?_)
  refine eqv_symm (eqv_trans (esum_mul_esum _ _ 17 4) (esum_respects' fun u _ => esum_respects' fun v _ => ?_))
  exact esum_mul_esum _ _ 17 4

/-! ## The small transforms by fibres -/

/-- The phase index `ku + lu' mod 4` of `n = 4u + u'`. -/
def sg4_17 (k l n : Nat) : Nat := (k * (n / 4) + l * (n % 4)) % 4
/-- The weight `p(u, u')` of `n = 4u + u'`. -/
def wP17 (p : Nat → Nat → Int) (n : Nat) : Int := p (n / 4) (n % 4)
/-- `Re Σ_{u,u'<4} p(u,u') i^{ku + lu'}`. -/
def Pre17 (p : Nat → Nat → Int) (k l : Nat) : Int :=
  fibZ (wP17 p) (sg4_17 k l) 16 0 - fibZ (wP17 p) (sg4_17 k l) 16 2
/-- `Im Σ_{u,u'<4} p(u,u') i^{ku + lu'}`. -/
def Pim17 (p : Nat → Nat → Int) (k l : Nat) : Int :=
  fibZ (wP17 p) (sg4_17 k l) 16 1 - fibZ (wP17 p) (sg4_17 k l) 16 3

/-- **The transform mod 4**: `Σ_{u,u'<4} p(u,u') e(ku/4) e(lu'/4) = Pre + Pim·i`. -/
theorem phat17 (p : Nat → Nat → Int) (k l : Nat) :
    Eqv (esum (fun u => esum (fun u' => ofZ (p u u') * (eQ 3 ((k * u) % 4) * eQ 3 ((l * u') % 4))) 4) 4)
      (ofZ (Pre17 p k l) + ofZ (Pim17 p k l) * I) := by
  have h2 := esum_blk17 (fun n => ofZ (wP17 p n) * eQ 3 (sg4_17 k l n)) 4 4
  have h3 := esum_fiber (wP17 p) (sg4_17 k l) (eQ 3) 4 16 (fun r _ => Nat.mod_lt _ (by decide))
  refine eqv_trans ?_ (eqv_trans h2 (eqv_trans h3 (sum_four17 _)))
  refine esum_respects' fun u _ => esum_respects' fun u' hu' => ?_
  show Eqv _ (ofZ (p ((4 * u + u') / 4) ((4 * u + u') % 4)) *
    eQ 3 ((k * ((4 * u + u') / 4) + l * ((4 * u + u') % 4)) % 4))
  rw [show (4 * u + u') / 4 = u by omega, show (4 * u + u') % 4 = u' by omega]
  refine mul_respects (eqv_refl _) (eqv_trans (eQ_mulm17 3 _ _) ?_)
  rw [← Nat.add_mod]; exact eqv_refl _

/-- The phase index `13(kv + lv') mod 17` of `m = 17v + v'`. -/
def sg17_17 (k l m : Nat) : Nat := (13 * k * (m / 17) + 13 * l * (m % 17)) % 17
/-- The weight `q(v, v')` of `m = 17v + v'`. -/
def wQ17 (q : Nat → Nat → Int) (m : Nat) : Int := q (m / 17) (m % 17)

/-- **The transform mod 17**: `Σ_{v,v'<17} q(v,v') e(13kv/17) e(13lv'/17) = f(0) − f(1)` when the fibre sums `f`
are constant off `0`. -/
theorem rhat17 (q : Nat → Nat → Int) (k l : Nat)
    (hf : ∀ t, t < 17 → 0 < t → fibZ (wQ17 q) (sg17_17 k l) 289 t = fibZ (wQ17 q) (sg17_17 k l) 289 1) :
    Eqv (esum (fun v => esum (fun v' => ofZ (q v v') * (eQ 16 ((13 * k * v) % 17) * eQ 16 ((13 * l * v') % 17))) 17) 17)
      (ofZ (fibZ (wQ17 q) (sg17_17 k l) 289 0 - fibZ (wQ17 q) (sg17_17 k l) 289 1)) := by
  have h2 := esum_blk17 (fun n => ofZ (wQ17 q n) * eQ 16 (sg17_17 k l n)) 17 17
  have h3 := esum_fiber (wQ17 q) (sg17_17 k l) (eQ 16) 17 289 (fun r _ => Nat.mod_lt _ (by decide))
  refine eqv_trans ?_ (eqv_trans h2 (eqv_trans h3 (sum_fconst17 _ hf)))
  refine esum_respects' fun u _ => esum_respects' fun u' hu' => ?_
  show Eqv _ (ofZ (q ((17 * u + u') / 17) ((17 * u + u') % 17)) *
    eQ 16 ((13 * k * ((17 * u + u') / 17) + 13 * l * ((17 * u + u') % 17)) % 17))
  rw [show (17 * u + u') / 17 = u by omega, show (17 * u + u') % 17 = u' by omega]
  refine mul_respects (eqv_refl _) (eqv_trans (eQ_mulm17 16 _ _) ?_)
  rw [← Nat.add_mod]; exact eqv_refl _

/-! ## The transforms of `Re χ̄`, `Im χ̄` mod 17, as literal tables -/

/-- `Ri17` transposed. -/
def qRi17 (v w : Nat) : Int := Ri17 w v

/-- Rows of `R̂r(k,l)/17 + 1` in base 3. -/
def RhRow17 : List Nat := [129140161, 107023886, 74074766, 53409758, 61203614, 22028798, 63127310, 7235678,
  63886766, 63886766, 7235678, 63127310, 22028798, 61203614, 53409758, 74074766, 107023886]
/-- Rows of `R̂i(k,l)/17 + 1` in base 3 (for the transposed `Im χ̄`). -/
def RhiRow17 : List Nat := [64570081, 54814585, 106730173, 21276961, 78317797, 51695869, 98582041, 70402945,
  114050845, 15089317, 58737217, 30558121, 77444293, 50822365, 107863201, 22409989, 74325577]

/-- The table value `17·(digit − 1)`. -/
def Rh17 (row : List Nat) (k l : Nat) : Int := 17 * ((((row.getD k 0 / 3 ^ l) % 3 : Nat) : Int) - 1)

/-- The fibre sums of `q` at `(k, l)` are constant off `0`, with jump `Rh17 row k l`. -/
abbrev RhOK17 (q : Nat → Nat → Int) (row : List Nat) (k l : Nat) : Prop :=
  (∀ t, t < 17 → 0 < t → fibZ (wQ17 q) (sg17_17 k l) 289 t = fibZ (wQ17 q) (sg17_17 k l) 289 1) ∧
    fibZ (wQ17 q) (sg17_17 k l) 289 0 - fibZ (wQ17 q) (sg17_17 k l) 289 1 = Rh17 row k l

theorem rhat_tab17 (q : Nat → Nat → Int) (row : List Nat) (k l : Nat) (h : RhOK17 q row k l) :
    Eqv (esum (fun v => esum (fun v' => ofZ (q v v') * (eQ 16 ((13 * k * v) % 17) * eQ 16 ((13 * l * v') % 17))) 17) 17)
      (ofZ (Rh17 row k l)) := by
  have e := rhat17 q k l h.1
  rw [h.2] at e
  exact e

end Cx

end TDLean.Constructive

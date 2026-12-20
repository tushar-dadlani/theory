/-
  TDLean.Constructive.CxDBNStep -- **W1211: the cosine step on real polynomials shrinks the zero strip** (de Bruijn
  plan, Part A, second module).

  For a coefficient list `p` put `cos(λD)p = (p(· + iλ) + p(· − iλ))/2` (`Cx.dbStep`, by Taylor shifts). It keeps the
  length, the leading coefficient and reality (`Cx.PReal p`: `p(z̄) = conj p(z)`). Write `Cx.PStrip p E` for
  *every complex zero of `p` has `(Im z)² ≤ E`* (a negative statement, like `Cx.JHyp`; zeros are not data).

  * `Cx.dbn_lt_gap`: `x < y` gives a rational `1/(c+1)` with `x + 1/(c+1) ≤ y`;
  * `Cx.dbn_sign`: `(Im z)² ≥ 1/(c+1)` gives `Im z ≥ 1/(a+1)` or `−Im z ≥ 1/(a+1)` (by cotransitivity);
  * **`Cx.dbn_step`**: for a monic real `p` with `PStrip p E`, `λ ≥ 1/(b+1)`, `E' ≥ 0` and `E ≤ E' + λ²`,
    `PStrip (cos(λD)p) E'`. The roots of `p` are computed by `Cx.pfactor` inside the proof and fed to the pairing
    inequality `Cx.dbn_nzQ` (W1210); points below the axis are reflected by reality;
  * **`Cx.dbn_iter`**: `k` steps (`Cx.dbIter`): `PStrip p E`, `E' ≥ 0`, `E ≤ E' + kλ²` give
    `PStrip (cos(λD)^k p) E'`. With `kλ² = 2t` this is de Bruijn's strip `(Im z)² ≤ max(E − 2t, 0)` for the
    `k`-fold cosine flow of a real polynomial (de Bruijn 1950; the polynomial case).

  A statement about polynomials. Nothing here concerns `ζ`; RH is open. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxDBNPair
import TDLean.Constructive.CxZPtGen
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-- `cering` that also accepts identities closed before the final `ring`. -/
macro "dbc" : tactic =>
  `(tactic| (simp only [CE.ri, RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; (try push_cast); (try iring)))

namespace Cx

/-! ## Rational gaps and the sign of `Im z` -/

theorem dbn_qfalse (c : Nat) (h : Q.Le (invSucc c) (invSucc (c + 1) * invSucc (c + 1))) : False := by
  unfold Q.Le invSucc at h; simp only [mul_num, mul_den] at h
  have k1 : (1 : Int) ≤ (c : Int) + 1 + 1 := by omega
  have k2 : (0 : Int) ≤ (c : Int) + 1 + 1 := by omega
  have h1' := Int.mul_le_mul_of_nonneg_right k1 k2
  push_cast at h; omega

theorem dbn_qpos {g : Q} (h : Q.Lt 0 g) : Q.Le (invSucc g.den) g := by
  unfold Q.Lt at h; unfold Q.Le invSucc
  simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at h
  have h1 : (1 : Int) ≤ g.num := by omega
  have h2 : (0 : Int) ≤ ((g.den + 1 : Nat) : Int) := by omega
  have h3 := Int.mul_le_mul_of_nonneg_right h1 h2
  push_cast at h3 ⊢; omega

theorem dbn_qsub {a b : Q} (h : Q.Lt a b) : Q.Lt 0 (b + -a) := by
  unfold Q.Lt at h ⊢
  simp only [add_num, add_den, neg_num, neg_den, Int.neg_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl] at h ⊢
  push_cast at h ⊢; omega

/-- **A strict inequality has a rational gap**: `x < y` gives `x + 1/(c+1) ≤ y` for some `c`. -/
theorem dbn_lt_gap {x y : R} (h : R.Lt x y) : ∃ c, R.Le (x + R.ofQ (invSucc c)) y := by
  have hg := dbn_qpos (dbn_qsub h.witness)
  refine ⟨(y.seq h.n + -(x.seq h.n + (invSucc h.n + invSucc h.n))).den, ?_⟩
  have s1 := R.add_le_add (R.upper_seq x h.n) (R.ofQ_le hg)
  refine R.le_trans s1 (R.le_of_eqv_of_le ?_ (R.lower_seq y h.n))
  exact RE.eqv [] (e1 := .add (.add (.const (x.seq h.n)) (.const (invSucc h.n)))
      (.const (y.seq h.n + -(x.seq h.n + (invSucc h.n + invSucc h.n)))))
    (e2 := .add (.const (y.seq h.n)) (.neg (.const (invSucc h.n)))) fun v => by dbq

/-- **The sign of `y` from a lower bound for `y²`** (cotransitivity twice). -/
theorem dbn_sign {y : R} {c : Nat} (h : R.Le (R.ofQ (invSucc c)) (y * y)) :
    (∃ a, R.Le (R.ofQ (invSucc a)) y) ∨ (∃ a, R.Le (R.ofQ (invSucc a)) (-y)) := by
  rcases (ltQ_margin (c + 1)).cotrans y with h1 | h1
  · exact Or.inl ⟨_, jg_le_of_lt h1⟩
  rcases (ltQ_margin (c + 1)).cotrans (-y) with h2 | h2
  · exact Or.inr ⟨_, jg_le_of_lt h2⟩
  exfalso
  have hb1 : R.Le (R.ofQ 0) (R.ofQ (invSucc (c + 1)) + -y) :=
    R.le_of_eqv_of_le (RE.eqv [y] (e1 := .const 0) (e2 := .add (.var 0) (.neg (.var 0))) fun v => by dbq)
      (R.add_le_add (jg_le_of_lt h1) (R.le_refl (-y)))
  have hb2 : R.Le (R.ofQ 0) (R.ofQ (invSucc (c + 1)) + y) :=
    R.le_of_eqv_of_le (RE.eqv [y] (e1 := .const 0) (e2 := .add (.neg (.var 0)) (.var 0)) fun v => by dbq)
      (R.add_le_add (jg_le_of_lt h2) (R.le_refl y))
  have hp := R.mul_nonneg hb1 hb2
  have hs : R.Le (y * y) (R.ofQ (invSucc (c + 1) * invSucc (c + 1))) := by
    have h3 := R.add_le_add hp (R.le_refl (y * y))
    refine R.le_of_eqv_of_le (RE.eqv [y] (e1 := .mul (.var 0) (.var 0))
      (e2 := .add (.const 0) (.mul (.var 0) (.var 0))) fun v => by dbq) (R.le_of_le_of_eqv h3 ?_)
    exact RE.eqv [y] (e1 := .add (.mul (.add (.const (invSucc (c + 1))) (.neg (.var 0)))
        (.add (.const (invSucc (c + 1))) (.var 0))) (.mul (.var 0) (.var 0)))
      (e2 := .const (invSucc (c + 1) * invSucc (c + 1))) fun v => by dbq
  exact dbn_qfalse c (R.ofQ_le_reflect (R.le_trans h hs))

/-! ## The cosine step on coefficient lists -/

/-- **`cos(λD)p = (p(· + iλ) + p(· − iλ))/2`** on coefficient lists. -/
def dbStep (l : R) (p : List Cx) : List Cx :=
  pscale (ofR (R.ofQ (invSucc 1))) (padd (pshift p (dbI l)) (pshift p (dbI (-l))))

/-- `p` is real: `p(z̄) = conj p(z)`. -/
def PReal (p : List Cx) : Prop := ∀ x, Eqv (peval p (conj x)) (conj (peval p x))

/-- **Every zero of `p` has `(Im z)² ≤ E`.** -/
def PStrip (p : List Cx) (E : R) : Prop := ∀ z, Eqv (peval p z) (ofR (R.ofQ 0)) → R.Le (z.im * z.im) E

theorem dbStep_eval (l : R) (p : List Cx) (x : Cx) :
    Eqv (peval (dbStep l p) x) (ofR (R.ofQ (invSucc 1)) * (peval p (dbI l + x) + peval p (dbI (-l) + x))) :=
  eqv_trans (peval_pscale _ _ x) (mul_respects (eqv_refl _) (eqv_trans (peval_padd _ _ x)
    (add_respects (peval_pshift p _ x) (peval_pshift p _ x))))

theorem dbStep_length (l : R) (p : List Cx) : (dbStep l p).length = p.length := by
  unfold dbStep; rw [pscale_length, padd_length, pshift_length, pshift_length]; exact Nat.max_self _

theorem dbStep_lead (l : R) {n : Nat} {p : List Cx} (hlen : p.length = n + 1)
    (hlead : Eqv (pcoef p n) (ofR (R.ofQ 1))) : Eqv (pcoef (dbStep l p) n) (ofR (R.ofQ 1)) := by
  refine eqv_trans (pcoef_pscale _ _ n) (eqv_trans (mul_respects (eqv_refl _) (eqv_trans (pcoef_padd _ _ n)
    (add_respects (eqv_trans (pshift_lead _ p n hlen) hlead) (eqv_trans (pshift_lead _ p n hlen) hlead)))) ?_)
  exact CE.eqv [] (e1 := .mul (.const (invSucc 1)) (.add (.const 1) (.const 1))) (e2 := .const 1)
    (fun v => by dbc) (fun v => by dbc)

theorem dbn_cshift (l : R) (x : Cx) : Eqv (conj (dbI (-l) + x)) (dbI l + conj x) :=
  ⟨RE.eqv [x.re, x.im, l] (e1 := (.add (.const 0) (.var 0))) (e2 := (.add (.const 0) (.var 0))) fun v => by dbq,
   RE.eqv [x.re, x.im, l] (e1 := (.neg (.add (.neg (.var 2)) (.var 1)))) (e2 := (.add (.var 2) (.neg (.var 1)))) fun v => by dbq⟩

theorem dbn_cshift' (l : R) (x : Cx) : Eqv (conj (dbI l + x)) (dbI (-l) + conj x) := by
  refine eqv_trans (dbn_conj_resp (add_respects (⟨R.eqv_refl _, R.eqv_symm (R.neg_neg_eqv l)⟩ : Eqv (dbI l) (dbI (-(-l))))
    (eqv_refl x))) (dbn_cshift (-l) x)

/-- **The cosine step keeps reality.** -/
theorem dbStep_real (l : R) {p : List Cx} (hr : PReal p) : PReal (dbStep l p) := fun x => by
  refine eqv_trans (dbStep_eval l p (conj x)) ?_
  have e1 : Eqv (peval p (dbI l + conj x)) (conj (peval p (dbI (-l) + x))) :=
    eqv_trans (peval_respects_arg p (eqv_symm (dbn_cshift l x))) (hr _)
  have e2 : Eqv (peval p (dbI (-l) + conj x)) (conj (peval p (dbI l + x))) :=
    eqv_trans (peval_respects_arg p (eqv_symm (dbn_cshift' l x))) (hr _)
  refine eqv_trans (mul_respects (eqv_refl _) (add_respects e1 e2)) ?_
  refine eqv_trans ?_ (dbn_conj_resp (eqv_symm (dbStep_eval l p x)))
  exact CE.eqv [peval p (dbI l + x), peval p (dbI (-l) + x)]
    (e1 := .mul (.const (invSucc 1)) (.add (.conj (.var 1)) (.conj (.var 0))))
    (e2 := .conj (.mul (.const (invSucc 1)) (.add (.var 0) (.var 1)))) (fun v => by cering) (fun v => by cering)

/-! ## The step theorem -/

theorem dbn_zero_split {l : R} {p : List Cx} {z : Cx} (hz : Eqv (peval (dbStep l p) z) (ofR (R.ofQ 0))) :
    Eqv (peval p (z + dbI l) + peval p (z + dbI (-l))) (ofR (R.ofQ 0)) := by
  have e := eqv_trans (eqv_symm (dbStep_eval l p z)) hz
  have e2 : Eqv (peval p (dbI l + z) + peval p (dbI (-l) + z)) (ofR (R.ofQ 0)) := by
    refine eqv_trans (CE.eqv [peval p (dbI l + z) + peval p (dbI (-l) + z)] (e1 := .var 0)
      (e2 := .mul (.const 2) (.mul (.const (invSucc 1)) (.var 0))) (fun v => by cering) (fun v => by cering))
      (eqv_trans (mul_respects (eqv_refl _) e) ?_)
    exact CE.eqv [] (e1 := .mul (.const 2) (.const 0)) (e2 := .const 0) (fun v => by dbc) (fun v => by dbc)
  exact eqv_trans (add_respects (peval_respects_arg p (add_comm _ _)) (peval_respects_arg p (add_comm _ _))) e2

theorem dbn_conj_zero {l : R} {p : List Cx} (hr : PReal p) {z : Cx}
    (h0 : Eqv (peval p (z + dbI l) + peval p (z + dbI (-l))) (ofR (R.ofQ 0))) :
    Eqv (peval p (conj z + dbI l) + peval p (conj z + dbI (-l))) (ofR (R.ofQ 0)) := by
  have b1 : Eqv (conj z + dbI l) (conj (z + dbI (-l))) :=
    ⟨RE.eqv [z.re, z.im, l] (e1 := (.add (.var 0) (.const 0))) (e2 := (.add (.var 0) (.const 0))) fun v => by dbq,
     RE.eqv [z.re, z.im, l] (e1 := (.add (.neg (.var 1)) (.var 2))) (e2 := (.neg (.add (.var 1) (.neg (.var 2))))) fun v => by dbq⟩
  have b2 : Eqv (conj z + dbI (-l)) (conj (z + dbI l)) :=
    ⟨RE.eqv [z.re, z.im, l] (e1 := (.add (.var 0) (.const 0))) (e2 := (.add (.var 0) (.const 0))) fun v => by dbq,
     RE.eqv [z.re, z.im, l] (e1 := (.add (.neg (.var 1)) (.neg (.var 2)))) (e2 := (.neg (.add (.var 1) (.var 2)))) fun v => by dbq⟩
  refine eqv_trans (add_respects (eqv_trans (peval_respects_arg p b1) (hr _))
    (eqv_trans (peval_respects_arg p b2) (hr _))) ?_
  refine eqv_trans (CE.eqv [peval p (z + dbI l), peval p (z + dbI (-l))]
    (e1 := .add (.conj (.var 1)) (.conj (.var 0))) (e2 := .conj (.add (.var 0) (.var 1)))
    (fun v => by cering) (fun v => by cering)) (eqv_trans (dbn_conj_resp h0) ?_)
  exact ⟨R.eqv_refl _, RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by dbq⟩

/-- **The cosine step shrinks the strip**: for a monic real `p` of degree `n` whose zeros satisfy `(Im z)² ≤ E`,
  and `λ ≥ 1/(b+1)`, `E' ≥ 0`, `E ≤ E' + λ²`, every zero of `cos(λD)p` satisfies `(Im z)² ≤ E'`. -/
theorem dbn_step {n : Nat} {p : List Cx} (hlen : p.length = n + 1) (hlead : Eqv (pcoef p n) (ofR (R.ofQ 1)))
    (hr : PReal p) {E E' l : R} {b : Nat} (hs : PStrip p E) (hl : R.Le (R.ofQ (invSucc b)) l)
    (hE0 : R.Le (R.ofQ 0) E') (hEE : R.Le E (E' + l * l)) : PStrip (dbStep l p) E' := by
  intro z hz
  have hf := (pfactor n p hlen hlead).2.2
  have hE : ∀ w, w ∈ (pfactor n p hlen hlead).1 → R.Le (w.im * w.im) E :=
    fun w hw => hs w (pfactor_root hlen hlead hw)
  have h0 := dbn_zero_split hz
  refine R.le_of_not_lt fun hlt => ?_
  obtain ⟨c, hc⟩ := dbn_lt_gap hlt
  have hy2 : R.Le (R.ofQ (invSucc c)) (z.im * z.im) :=
    R.le_trans (dbn_le_add_left hE0) hc
  have hg : R.Le (E + R.ofQ (invSucc c)) (z.im * z.im + l * l) := by
    refine R.le_trans (R.add_le_add hEE (R.le_refl _)) (R.le_of_eqv_of_le ?_ (R.add_le_add hc (R.le_refl (l * l))))
    exact RE.eqv [E', l * l, R.ofQ (invSucc c)] (e1 := .add (.add (.var 0) (.var 1)) (.var 2))
      (e2 := .add (.add (.var 0) (.var 2)) (.var 1)) fun v => by dbq
  rcases dbn_sign hy2 with ⟨a, ha⟩ | ⟨a, ha⟩
  · exact dbn_nzQ hf hr hE ha hl hg h0
  · have hg' : R.Le (E + R.ofQ (invSucc c)) ((conj z).im * (conj z).im + l * l) :=
      R.le_of_le_of_eqv hg (R.add_respects (RE.eqv [z.im] (e1 := .mul (.var 0) (.var 0))
        (e2 := .mul (.neg (.var 0)) (.neg (.var 0))) fun v => by dbq) (R.eqv_refl _))
    exact dbn_nzQ (z := conj z) hf hr hE ha hl hg' (dbn_conj_zero hr h0)

/-! ## Iteration -/

/-- `cos(λD)^k p`. -/
def dbIter (l : R) : Nat → List Cx → List Cx
  | 0, p => p
  | k + 1, p => dbStep l (dbIter l k p)

theorem dbIter_length (l : R) (p : List Cx) : ∀ k, (dbIter l k p).length = p.length
  | 0 => rfl
  | k + 1 => by show (dbStep l (dbIter l k p)).length = p.length; rw [dbStep_length, dbIter_length l p k]

theorem dbIter_lead (l : R) {n : Nat} {p : List Cx} (hlen : p.length = n + 1)
    (hlead : Eqv (pcoef p n) (ofR (R.ofQ 1))) : ∀ k, Eqv (pcoef (dbIter l k p) n) (ofR (R.ofQ 1))
  | 0 => hlead
  | k + 1 => dbStep_lead l (by rw [dbIter_length]; exact hlen) (dbIter_lead l hlen hlead k)

theorem dbIter_real (l : R) {p : List Cx} (hr : PReal p) : ∀ k, PReal (dbIter l k p)
  | 0 => hr
  | k + 1 => dbStep_real l (dbIter_real l hr k)

theorem dbn_strip_mono {p : List Cx} {E E' : R} (hs : PStrip p E) (h : R.Le E E') : PStrip p E' :=
  fun z hz => R.le_trans (hs z hz) h

/-- **de Bruijn's strip for the `k`-fold cosine flow of a real polynomial**: `PStrip p E`, `λ ≥ 1/(b+1)`, `E' ≥ 0`
  and `E ≤ E' + kλ²` give `PStrip (cos(λD)^k p) E'`. -/
theorem dbn_iter {n : Nat} {p : List Cx} (hlen : p.length = n + 1) (hlead : Eqv (pcoef p n) (ofR (R.ofQ 1)))
    (hr : PReal p) {E l : R} {b : Nat} (hs : PStrip p E) (hl : R.Le (R.ofQ (invSucc b)) l) :
    ∀ (k : Nat) (E' : R), R.Le (R.ofQ 0) E' → R.Le E (E' + R.ofQ (mq k) * (l * l)) → PStrip (dbIter l k p) E'
  | 0, E', _, hEE => dbn_strip_mono hs (R.le_of_le_of_eqv hEE (RE.eqv [E', l * l]
      (e1 := .add (.var 0) (.mul (.const (mq 0)) (.var 1))) (e2 := .var 0) fun v => by dbq))
  | k + 1, E', hE0, hEE => by
    have hE1 : R.Le (R.ofQ 0) (E' + l * l) := R.add_nonneg' hE0 (R.mul_self_nonneg l)
    have ih := dbn_iter hlen hlead hr hs hl k (E' + l * l) hE1 (R.le_of_le_of_eqv hEE (RE.eqv [E', l * l]
      (e1 := .add (.var 0) (.mul (.const (mq (k + 1))) (.var 1)))
      (e2 := .add (.add (.var 0) (.var 1)) (.mul (.const (mq k)) (.var 1))) fun v => by dbq))
    exact dbn_step (by rw [dbIter_length]; exact hlen) (dbIter_lead l hlen hlead k) (dbIter_real l hr k) ih hl hE0
      (R.le_refl _)

end Cx

end TDLean.Constructive

import TDLean.Millennium.BSDRVZI1

/-!
# Route T, M1 (piece J4), part 2: one row of `jV` is a pair of geometric series, choice-free

For the dual phase row `c` of `BSDRVZP1` (modulus `N = P + 1`) and a height `α`, put `x = c/N`, `h = 2π α/N` and

    u = e^{2πi x − h},   u' = e^{−2πi x − h}            (`ieU`, `ieU'`).

Then the row term is `φ_m e^{−2π α β_m} = −i (u^{m+1} − u'^{m+1})` (`ie_term`), and the row value of `jV`
(`rsV`) is **`−i (u Σ uⁿ − u' Σ u'ⁿ)`** (`ie_row`), or `0` off the class (`ie_row0`).

Nothing here uses `Classical.choice`.
-/

namespace TDLean.Millennium.BSD.RVZ

open TDLean.Constructive TDLean.Constructive.Cx Q
open TDLean.Millennium.BSD.SX TDLean.Millennium.BSD.SX.CS

set_option linter.style.longLine false
set_option linter.unusedSimpArgs false

/-- `u = e^{2πi c/N − 2π α/N}`. -/
abbrev ieU (P c : Nat) (α : R) : Cx := exp (c2pi * ofR (R.ofQ (mq c * invSucc P)) + ofR (-rkc α (rpB P 0)))

/-- `u' = e^{−2πi c/N − 2π α/N}`. -/
abbrev ieU' (P c : Nat) (α : R) : Cx := exp (c2pi * ofR (R.ofQ (-(mq c * invSucc P))) + ofR (-rkc α (rpB P 0)))

theorem ie_ofR_rkc (α β : R) : Eqv (ofR (-rkc α β)) (-(ofR (R.ofQ (mq 2)) * (piC * (ofR α * ofR β)))) := by
  unfold rkc
  refine eqv_trans (ofR_negA _) (neg_respects (eqv_trans (ofR_mul' _ _) (mul_respects (eqv_refl _)
    (eqv_trans (ofR_mul' _ _) (mul_respects (eqv_refl _) (ofR_mul' _ _))))))

theorem ie_rpB (P m : Nat) : Eqv (ofR (rpB P m)) (ofR (R.ofQ (mq (m + 1) * invSucc P))) := eqv_refl _

/-- The exponent of `u^{m+1}`. -/
theorem ie_expo (P m : Nat) (α : R) (X Y : Q) (hXY : Q.Eqv (mq (m + 1) * X) Y) :
    Eqv (ofR (R.ofQ (mq (m + 1))) * (c2pi * ofR (R.ofQ X) + ofR (-rkc α (rpB P 0))))
      (c2pi * ofR (R.ofQ Y) + ofR (-rkc α (rpB P m))) := by
  refine eqv_trans (mul_respects (eqv_refl _) (add_respects (eqv_refl _) (ie_ofR_rkc _ _)))
    (eqv_trans ?_ (add_respects (eqv_refl _) (eqv_symm (ie_ofR_rkc _ _))))
  have hY : Eqv (ofR (R.ofQ Y)) (ofR (R.ofQ (mq (m + 1) * X))) := ⟨R.ofQ_eqv (Q.eqv_symm hXY), R.eqv_refl _⟩
  refine eqv_trans ?_ (add_respects (mul_respects (eqv_refl _) (eqv_symm hY)) (eqv_refl _))
  unfold rpB
  exact CE.eqv [c2pi, piC, ofR α]
    (e1 := .mul (.const (mq (m + 1))) (.add (.mul (.var 0) (.const X))
      (.neg (.mul (.const (mq 2)) (.mul (.var 1) (.mul (.var 2) (.const (mq (0 + 1) * invSucc P))))))))
    (e2 := .add (.mul (.var 0) (.const (mq (m + 1) * X)))
      (.neg (.mul (.const (mq 2)) (.mul (.var 1) (.mul (.var 2) (.const (mq (m + 1) * invSucc P)))))))
    (fun _ => by hkce) (fun _ => by hkce)

/-- `u^{m+1} = e((m+1)c/N) e^{−2π α β_m}`. -/
theorem ie_powU (P c m : Nat) (α : R) :
    Eqv (pow (ieU P c α) (m + 1)) (eQ P ((m + 1) * c) * ofR (R.exp (-rkc α (rpB P m)))) := by
  refine eqv_trans (pow_exp _ _) (eqv_trans (exp_respects (ie_expo P m α _ _ ?_))
    (eqv_trans (exp_add _ _) (mul_respects (eqv_refl _) (exp_ofR _))))
  unfold Q.Eqv; simp only [mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul]; push_cast; ring

/-- `u'^{m+1} = e(P(m+1)c/N) e^{−2π α β_m}` (`P ≡ −1 mod N`). -/
theorem ie_powU' (P c m : Nat) (α : R) :
    Eqv (pow (ieU' P c α) (m + 1)) (eQ P (P * ((m + 1) * c)) * ofR (R.exp (-rkc α (rpB P m)))) := by
  refine eqv_trans (pow_exp _ _) (eqv_trans (exp_respects (ie_expo P m α _ (-(mq ((m + 1) * c) * invSucc P)) ?_)) ?_)
  · unfold Q.Eqv; simp only [mul_num, mul_den, neg_num, neg_den, mq, ofInt, invSucc, Int.natCast_mul]; push_cast; ring
  have hT := ee_int ((m + 1) * c : Nat)
  refine eqv_trans (eqv_symm (mul_one_eqv' _)) (eqv_trans (mul_respects (eqv_refl _) (eqv_symm hT))
    (eqv_trans (eqv_symm (exp_add _ _)) (eqv_trans (exp_respects ?_) (eqv_trans (exp_add _ _)
      (mul_respects (eqv_refl _) (exp_ofR _))))))
  exact CE.eqv [c2pi, ofR (-rkc α (rpB P m))]
    (e1 := .add (.add (.mul (.var 0) (.const (-(mq ((m + 1) * c) * invSucc P)))) (.var 1))
      (.mul (.var 0) (.const (ofInt (((m + 1) * c : Nat) : Int)))))
    (e2 := .add (.mul (.var 0) (.const (mq (P * ((m + 1) * c)) * invSucc P))) (.var 1))
    (fun _ => by hkce) (fun _ => by hkce)

/-- **The row term**: `φ_m e^{−2π α β_m} = −i (u^{m+1} − u'^{m+1})`. -/
theorem ie_term (P c m : Nat) (α : R) :
    Eqv (rpPh P c m * ofR (R.exp (-rkc α (rpB P m))))
      (-I * (pow (ieU P c α) (m + 1) + -pow (ieU' P c α) (m + 1))) := by
  refine eqv_trans ?_ (mul_respects (eqv_refl _) (add_respects (eqv_symm (ie_powU P c m α))
    (neg_respects (eqv_symm (ie_powU' P c m α)))))
  unfold rpPh
  exact CE.eqv [eQ P ((m + 1) * c), eQ P (P * ((m + 1) * c)), ofR (R.exp (-rkc α (rpB P m)))]
    (e1 := .mul (.neg (.mul .ci (.add (.var 0) (.neg (.var 1))))) (.var 2))
    (e2 := .mul (.neg .ci) (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 2)))))
    (fun _ => by hkce) (fun _ => by hkce)

/-- Partial sums of the row: `Σ_{m ≤ N} −i (u^{m+1} − u'^{m+1}) = −i (u Σ_{n ≤ N} uⁿ − u' Σ_{n ≤ N} u'ⁿ)`. -/
theorem ie_esum_geo (u u' : Cx) : ∀ N,
    Eqv (esum (fun m => -I * (pow u (m + 1) + -pow u' (m + 1))) (N + 1))
      (-I * (u * psumN (fun _ => ofR (R.ofQ 1)) u N + -(u' * psumN (fun _ => ofR (R.ofQ 1)) u' N)))
  | 0 => by
    show Eqv (ofR (R.ofQ 0) + -I * (pow u 0 * u + -(pow u' 0 * u')))
      (-I * (u * (ofR (R.ofQ 1) * pow u 0) + -(u' * (ofR (R.ofQ 1) * pow u' 0))))
    exact CE.eqv [u, u'] (e1 := .add (.const 0) (.mul (.neg .ci) (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 1) (.var 1))))))
      (e2 := .mul (.neg .ci) (.add (.mul (.var 0) (.mul (.const 1) (.const 1))) (.neg (.mul (.var 1) (.mul (.const 1) (.const 1))))))
      (fun _ => by hkce) (fun _ => by hkce)
  | N + 1 => by
    have ih := ie_esum_geo u u' N
    show Eqv (esum (fun m => -I * (pow u (m + 1) + -pow u' (m + 1))) (N + 1) + -I * (pow u (N + 1) * u + -(pow u' (N + 1) * u')))
      (-I * (u * (psumN (fun _ => ofR (R.ofQ 1)) u N + ofR (R.ofQ 1) * pow u (N + 1)) +
        -(u' * (psumN (fun _ => ofR (R.ofQ 1)) u' N + ofR (R.ofQ 1) * pow u' (N + 1)))))
    refine eqv_trans (add_respects ih (eqv_refl _)) ?_
    exact CE.eqv [u, u', psumN (fun _ => ofR (R.ofQ 1)) u N, psumN (fun _ => ofR (R.ofQ 1)) u' N, pow u (N + 1), pow u' (N + 1)]
      (e1 := .add (.mul (.neg .ci) (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))))
        (.mul (.neg .ci) (.add (.mul (.var 4) (.var 0)) (.neg (.mul (.var 5) (.var 1))))))
      (e2 := .mul (.neg .ci) (.add (.mul (.var 0) (.add (.var 2) (.mul (.const 1) (.var 4))))
        (.neg (.mul (.var 1) (.add (.var 3) (.mul (.const 1) (.var 5)))))))
      (fun _ => by hkce) (fun _ => by hkce)

theorem ie_norm_negI : R.Le (norm (-I)) (R.ofQ (mq 1)) := R.le_of_eqv_of_le (norm_neg _) norm_I

/-- **The limit of a row of the form `−i (u^{m+1} − u'^{m+1})`.** -/
theorem ie_geo_lim {f : Nat → Cx} {K j : Nat} (hf : DBound f K j) {u u' : Cx} {B m B' m' : Nat}
    (hu : hkGeoH u B m) (hu' : hkGeoH u' B' m') (ht : ∀ n, Eqv (f n) (-I * (pow u (n + 1) + -pow u' (n + 1)))) :
    Eqv (dLim f hf) (-I * (u * hkS u hu + -(u' * hkS u' hu'))) := by
  refine cv_unique (cv_comp (cv_dLim hf) (fun N => N + 1) (fun N => Nat.le_succ N)) (cv_mul _ ie_norm_negI
    (cv_add (cv_mul _ (hkGeoH_norm hu) (cv_hkS hu)) (cv_neg (cv_mul _ (hkGeoH_norm hu') (cv_hkS hu'))))) fun N => ?_
  exact eqv_trans (esum_respects' fun n _ => ht n) (ie_esum_geo u u' N)

/-- A row with vanishing terms has value `0`. -/
theorem ie_zero_lim {f : Nat → Cx} {K j : Nat} (hf : DBound f K j) (ht : ∀ n, Eqv (f n) (ofR (R.ofQ 0))) :
    Eqv (dLim f hf) (ofR (R.ofQ 0)) := by
  refine cv_unique (cv_dLim hf) (cv_const (ofR (R.ofQ 0))) fun N => ?_
  induction N with
  | zero => exact eqv_refl _
  | succ N ih => exact eqv_trans (add_respects ih (ht N)) (CE.eqv [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0)
      (fun _ => by hkce) (fun _ => by hkce))

/-- **A row of `jV` on the class**: `rsV_j = −i (u Σ uⁿ − u' Σ u'ⁿ)`, `c = r₀(σ(j+1))`. -/
theorem ie_row (Q a b : Nat) (sg : Bool) (j : Nat) (h1 : jInd Q b (jS Q sg (j + 1)) = 1) {B m B' m' : Nat}
    (hu : hkGeoH (ieU (jP Q) (jR0 Q a (jS Q sg (j + 1))) (jα j)) B m)
    (hu' : hkGeoH (ieU' (jP Q) (jR0 Q a (jS Q sg (j + 1))) (jα j)) B' m') :
    Eqv (rsV (jP Q) jα0 (jφ_bd Q a b sg) j)
      (-I * (ieU (jP Q) (jR0 Q a (jS Q sg (j + 1))) (jα j) * hkS _ hu +
        -(ieU' (jP Q) (jR0 Q a (jS Q sg (j + 1))) (jα j) * hkS _ hu'))) := by
  unfold rsV
  refine ie_geo_lim _ hu hu' fun n => ?_
  unfold rsI jφ
  rw [h1]
  refine eqv_trans ?_ (ie_term (jP Q) (jR0 Q a (jS Q sg (j + 1))) n (jα j))
  exact CE.eqv [rpPh (jP Q) (jR0 Q a (jS Q sg (j + 1))) n, ofR (R.exp (-rkc (jα j) (rpB (jP Q) n)))]
    (e1 := .mul (.mul (.const (ofInt 1)) (.var 0)) (.var 1)) (e2 := .mul (.var 0) (.var 1))
    (fun _ => by hkce) (fun _ => by hkce)

/-- **A row of `jV` off the class** has value `0`. -/
theorem ie_row0 (Q a b : Nat) (sg : Bool) (j : Nat) (h0 : jInd Q b (jS Q sg (j + 1)) = 0) :
    Eqv (rsV (jP Q) jα0 (jφ_bd Q a b sg) j) (ofR (R.ofQ 0)) := by
  unfold rsV
  refine ie_zero_lim _ fun n => ?_
  unfold rsI jφ
  rw [h0]
  exact CE.eqv [rpPh (jP Q) (jR0 Q a (jS Q sg (j + 1))) n, ofR (R.exp (-rkc (jα j) (rpB (jP Q) n)))]
    (e1 := .mul (.mul (.const (ofInt 0)) (.var 0)) (.var 1)) (e2 := .const 0)
    (fun _ => by hkce) (fun _ => by hkce)

end TDLean.Millennium.BSD.RVZ
-- guards --

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_ofR_rkc' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_ofR_rkc

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_rpB' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_rpB

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_expo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_expo

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_powU' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_powU

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_powU'' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_powU'

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_term' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_term

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_esum_geo' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_esum_geo

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_norm_negI' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_norm_negI

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_geo_lim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_geo_lim

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_zero_lim' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_zero_lim

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_row' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_row

open TDLean.Millennium.BSD.RVZ in
/-- info: 'TDLean.Millennium.BSD.RVZ.ie_row0' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms ie_row0

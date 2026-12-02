/-
  TDLean.Millennium.BSDHecke1 -- **the Hecke relation for the cusp values `κ` of `32a2` at an inert prime**,
  choice-free.

  Let `ℓ = L + 1 ≡ 3 (mod 4)` be prime, so that `a_ℓ(32a2) = 0`, `a_{ℓm} = 0` for `ℓ ∤ m` and
  `a_{ℓ²m} = −ℓ a_m` (`aH_zero`, `aH_sq`, from the CM theta series `BSDThetaCoeff.tcP3_zero/tcP3_mul`).
  For the Eichler integral `R(w) = Σ_m a_{m+1}/(m+1) e^{−π(m+1)w/2}` of `32a2` (`RZ41`, rotated coordinate):

  * **`heckeR`**: `Σ_{b<ℓ} R((w − 4bi)/ℓ) = −R(ℓw)` -- termwise, the `b`-sum of `e^{−Λₘ(w−4bi)/ℓ}` is
    `ℓ [ℓ ∣ m+1] e^{−Λₘ w/ℓ}` (`rs_dvdH`, `rs_ndvdH`: sums of `ℓ`-th roots of unity), only the indices
    `m + 1 = ℓ²(j+1)` survive (`fH_zero`), and these are `−(j-th term of R(ℓw))` (`fH_sg`); the reindexing is
    `Cx.dLim_sparse`;
  * **`heckeK`**: letting `w → 4a/n` (`t → 0⁺`, the cusp limits `cuspP`) and cancelling `Φ̂` (`Re Φ̂ ≥ 1/4`,
    `normSPh_geP`): for every `n = N + 1 ≥ 1` and every `a`,
      `Σ_{b<ℓ} κ(4(a + nb)/(nℓ)) = −κ(4ℓa/n)`   in `ℤ[i]`.

  This is the Hecke relation `Σ_{b mod ℓ} F((τ + b)/ℓ) = −F(ℓτ)` (`T_ℓ F = a_ℓ F = 0`) at the cusps.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDnGauss1
import TDLean.Millennium.BSDThetaCoeff
import TDLean.Constructive.CxSparse
import TDLean.Constructive.CxBSDpFour2
import TDLean.Constructive.CxRootsUnity

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q
open TDLean.Factor.EuclidLoop (IsPrime)

set_option linter.unusedSimpArgs false

/-! ## 1. The coefficients of `32a2` at an inert prime -/

theorem aH_zero {l n : Nat} (hl : IsPrime l) (h3 : l % 4 = 3) (hn : 0 < n) (h1 : l ∣ n)
    (h2 : ¬ l * l ∣ n) : CF.aN CF.W32 n = 0 := by
  obtain ⟨m, rfl⟩ := h1
  have hm : ¬ l ∣ m := fun ⟨c, hc⟩ => h2 ⟨c, by rw [hc, Nat.mul_assoc]⟩
  rw [CF.aN_W32_eq _ hn, CF.thetaCoeff_eq_tcP]
  exact CF.tcP3_zero hl h3 hm

theorem aH_sq {l j : Nat} (hl : IsPrime l) (h3 : l % 4 = 3) (hj : 0 < j) :
    CF.aN CF.W32 (l * l * j) = -(l : Int) * CF.aN CF.W32 j := by
  have hl0 : 0 < l := by have := hl.1; omega
  have hp : 0 < l * l * j := Nat.mul_pos (Nat.mul_pos hl0 hl0) hj
  rw [CF.aN_W32_eq _ hp, CF.aN_W32_eq _ hj, CF.thetaCoeff_eq_tcP, CF.thetaCoeff_eq_tcP]
  exact CF.tcP3_mul hl h3 j

/-! ## 2. The points and the exponent -/

/-- `w_b = (w − 4bi)/ℓ` for `w = t + iy`, `ℓ = L + 1`. -/
def wbH (L : Nat) (t y : R) (b : Nat) : Cx :=
  ⟨t * R.ofQ (invSucc L), (y + -R.ofQ (mq (4 * b))) * R.ofQ (invSucc L)⟩

/-- `ℓ w`. -/
def wlH (L : Nat) (t y : R) : Cx := ⟨R.ofQ (mq (L + 1)) * t, R.ofQ (mq (L + 1)) * y⟩

theorem expoH (L m b : Nat) (t y : R) :
    Eqv (-(ofR (LamZ41 m)) * wbH L t y b)
      (-(ofR (LamZ41 m)) * wbH L t y 0 + c2pi * ofR (R.ofQ (mq ((m + 1) * b) * invSucc L))) :=
  ⟨RE.eqv [R.pi, t, y]
      (e1 := .add (.mul (.neg (.mul (.var 0) (.const (mq (m + 1) * invSucc 1)))) (.mul (.var 1) (.const (invSucc L))))
        (.neg (.mul (.neg (.const 0)) (.mul (.add (.var 2) (.neg (.const (mq (4 * b))))) (.const (invSucc L))))))
      (e2 := .add (.add (.mul (.neg (.mul (.var 0) (.const (mq (m + 1) * invSucc 1)))) (.mul (.var 1) (.const (invSucc L))))
        (.neg (.mul (.neg (.const 0)) (.mul (.add (.var 2) (.neg (.const (mq (4 * 0))))) (.const (invSucc L))))))
        (.add (.mul (.const 0) (.const (mq ((m + 1) * b) * invSucc L)))
          (.neg (.mul (.mul (.const 2) (.var 0)) (.const 0))))) fun v => by qrc,
   RE.eqv [R.pi, t, y]
      (e1 := .add (.mul (.neg (.mul (.var 0) (.const (mq (m + 1) * invSucc 1))))
          (.mul (.add (.var 2) (.neg (.const (mq (4 * b))))) (.const (invSucc L))))
        (.mul (.neg (.const 0)) (.mul (.var 1) (.const (invSucc L)))))
      (e2 := .add (.add (.mul (.neg (.mul (.var 0) (.const (mq (m + 1) * invSucc 1))))
          (.mul (.add (.var 2) (.neg (.const (mq (4 * 0))))) (.const (invSucc L))))
        (.mul (.neg (.const 0)) (.mul (.var 1) (.const (invSucc L)))))
        (.add (.mul (.const 0) (.const 0))
          (.mul (.mul (.const 2) (.var 0)) (.const (mq ((m + 1) * b) * invSucc L))))) fun v => by
        simp only [RE.ev]; generalize v 0 = x; generalize v 1 = y; generalize v 2 = z
        unfold Q.Eqv mq ofInt invSucc
        simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, Int.natCast_mul,
          show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl,
          show (0 : Q).den = 1 from rfl]; push_cast; ring⟩

theorem expwH (L m b : Nat) (t y : R) :
    Eqv (exp (-(ofR (LamZ41 m)) * wbH L t y b))
      (exp (-(ofR (LamZ41 m)) * wbH L t y 0) * eQ L ((m + 1) * b)) :=
  eqv_trans (exp_respects (expoH L m b t y)) (exp_add _ _)

/-! ## 3. Sums of roots of unity -/

theorem ndvd_intH {l n : Nat} (h : n % l ≠ 0) : ¬ (l : Int) ∣ (n : Int) := fun hd => by
  have e := Int.emod_eq_zero_of_dvd hd
  rw [← Int.natCast_mod] at e
  omega

theorem rs_dvdH (L n : Nat) (h : n % (L + 1) = 0) :
    Eqv (esum (fun b => eQ L (n * b)) (L + 1)) (ofR (R.ofQ (mq (L + 1)))) := by
  refine eqv_trans (esum_respects' fun b _ => ?_) (esum_cones (L + 1))
  refine eqv_trans (eQ_mod L (n * b)) ?_
  have : n * b % (L + 1) = 0 := by rw [Nat.mul_mod, h, Nat.zero_mul, Nat.zero_mod]
  rw [this]; exact eQ_zeroP L

theorem rs_ndvdH {L n : Nat} (hl : IsPrime (L + 1)) (h3 : (L + 1) % 4 = 3) (h : n % (L + 1) ≠ 0) :
    Eqv (esum (fun b => eQ L (n * b)) (L + 1)) (ofR (R.ofQ 0)) := by
  have hq : L = 2 ∨ L = 4 ∨ 6 ≤ L := by
    rcases Nat.lt_or_ge L 3 with h' | h'
    · exact Or.inl (by omega)
    · exact Or.inr (Or.inr (by omega))
  have hp := perm_modN hl (eQ L) n 0 (ndvd_intH h)
  refine eqv_trans ?_ (eqv_trans hp (sum_eP L hq))
  refine esum_respects' fun b _ => ?_
  rw [Nat.add_zero]; exact eQ_mod L (n * b)

/-! ## 4. The termwise Hecke relation -/

/-- The `m`-th coefficient of `Σ_b R(w_b)`. -/
abbrev fH (L : Nat) (t y : R) (m : Nat) : Cx := esum (fun b => rtZ41 (CF.aN CF.W32) m (wbH L t y b)) (L + 1)

theorem termH (L m b : Nat) (t y : R) :
    Eqv (rtZ41 (CF.aN CF.W32) m (wbH L t y b)) (rtZ41 (CF.aN CF.W32) m (wbH L t y 0) * eQ L ((m + 1) * b)) :=
  eqv_trans (mul_respects (eqv_refl _) (expwH L m b t y)) (eqv_symm (mul_assoc _ _ _))

theorem fH_eq (L m : Nat) (t y : R) :
    Eqv (fH L t y m) (rtZ41 (CF.aN CF.W32) m (wbH L t y 0) * esum (fun b => eQ L ((m + 1) * b)) (L + 1)) :=
  eqv_trans (esum_respects' fun b _ => termH L m b t y) (eqv_symm (mul_esum' _ _ _))

/-- The support `σ j + 1 = ℓ²(j + 1)`. -/
abbrev sgH (L j : Nat) : Nat := (L + 1) * (L + 1) * j + L * (L + 2)

theorem sgH_succ (L j : Nat) : sgH L j + 1 = (L + 1) * (L + 1) * (j + 1) := by
  unfold sgH; ring

theorem sgH_mono (L : Nat) : ∀ j, sgH L j < sgH L (j + 1) := fun j => by
  unfold sgH
  have : 0 < (L + 1) * (L + 1) := Nat.mul_pos (Nat.succ_pos L) (Nat.succ_pos L)
  generalize (L + 1) * (L + 1) = A at *
  rw [show A * (j + 1) = A * j + A from Nat.mul_succ A j]
  omega

theorem fH_zero {L : Nat} (hl : IsPrime (L + 1)) (h3 : (L + 1) % 4 = 3) (t y : R) (n : Nat)
    (hn : ∀ j, sgH L j ≠ n) : Eqv (fH L t y n) (ofR (R.ofQ 0)) := by
  refine eqv_trans (fH_eq L n t y) ?_
  by_cases hd : (n + 1) % (L + 1) = 0
  · have h2 : ¬ (L + 1) * (L + 1) ∣ n + 1 := by
      intro ⟨k, hk⟩
      rcases Nat.eq_zero_or_pos k with h0 | hpos
      · subst h0; rw [Nat.mul_zero] at hk; omega
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        exact hn j (by have := sgH_succ L j; omega)
    have ha := aH_zero hl h3 (Nat.succ_pos n) (Nat.dvd_of_mod_eq_zero hd) h2
    refine eqv_trans (mul_respects (eqv_trans (mul_respects (eqv_trans (mul_respects (by rw [ha]; exact eqv_refl _)
      (eqv_refl _)) (ofZ_zero_mul _)) (eqv_refl _)) (zero_mul_eqv _)) (eqv_refl _)) (zero_mul_eqv _)
  · exact eqv_trans (mul_respects (eqv_refl _) (rs_ndvdH hl h3 hd)) (mul_zero_eqv _)

theorem expo_sgH (L j : Nat) (t y : R) :
    Eqv (-(ofR (LamZ41 (sgH L j))) * wbH L t y 0) (-(ofR (LamZ41 j)) * wlH L t y) :=
  ⟨RE.eqv [R.pi, t, y]
      (e1 := .add (.mul (.neg (.mul (.var 0) (.const (mq (sgH L j + 1) * invSucc 1)))) (.mul (.var 1) (.const (invSucc L))))
        (.neg (.mul (.neg (.const 0)) (.mul (.add (.var 2) (.neg (.const (mq (4 * 0))))) (.const (invSucc L))))))
      (e2 := .add (.mul (.neg (.mul (.var 0) (.const (mq (j + 1) * invSucc 1)))) (.mul (.const (mq (L + 1))) (.var 1)))
        (.neg (.mul (.neg (.const 0)) (.mul (.const (mq (L + 1))) (.var 2))))) fun v => by
        simp only [RE.ev]; generalize v 0 = x; generalize v 1 = y; generalize v 2 = z
        unfold Q.Eqv mq ofInt invSucc sgH
        simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, Int.natCast_mul,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; ring,
   RE.eqv [R.pi, t, y]
      (e1 := .add (.mul (.neg (.mul (.var 0) (.const (mq (sgH L j + 1) * invSucc 1))))
          (.mul (.add (.var 2) (.neg (.const (mq (4 * 0))))) (.const (invSucc L))))
        (.mul (.neg (.const 0)) (.mul (.var 1) (.const (invSucc L)))))
      (e2 := .add (.mul (.neg (.mul (.var 0) (.const (mq (j + 1) * invSucc 1)))) (.mul (.const (mq (L + 1))) (.var 2)))
        (.mul (.neg (.const 0)) (.mul (.const (mq (L + 1))) (.var 1)))) fun v => by
        simp only [RE.ev]; generalize v 0 = x; generalize v 1 = y; generalize v 2 = z
        unfold Q.Eqv mq ofInt invSucc sgH
        simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, Int.natCast_mul,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; push_cast; ring⟩

theorem fH_sg {L : Nat} (hl : IsPrime (L + 1)) (h3 : (L + 1) % 4 = 3) (t y : R) (j : Nat) :
    Eqv (fH L t y (sgH L j)) (-(rtZ41 (CF.aN CF.W32) j (wlH L t y))) := by
  refine eqv_trans (fH_eq L (sgH L j) t y) ?_
  have hs : (sgH L j + 1) % (L + 1) = 0 := by
    rw [sgH_succ, Nat.mul_assoc, Nat.mul_mod_right]
  refine eqv_trans (mul_respects (eqv_refl _) (rs_dvdH L _ hs)) ?_
  have hA : CF.aN CF.W32 (sgH L j + 1) = -((L + 1 : Nat) : Int) * CF.aN CF.W32 (j + 1) := by
    rw [sgH_succ]; exact aH_sq hl h3 (Nat.succ_pos j)
  show Eqv (ofZ (CF.aN CF.W32 (sgH L j + 1)) * ofR (R.ofQ (invSucc (sgH L j))) *
      exp (-(ofR (LamZ41 (sgH L j))) * wbH L t y 0) * ofR (R.ofQ (mq (L + 1))))
    (-(ofZ (CF.aN CF.W32 (j + 1)) * ofR (R.ofQ (invSucc j)) * exp (-(ofR (LamZ41 j)) * wlH L t y)))
  rw [hA]
  refine eqv_trans (mul_respects (mul_respects (eqv_refl _) (exp_respects (expo_sgH L j t y))) (eqv_refl _)) ?_
  generalize exp (-(ofR (LamZ41 j)) * wlH L t y) = E
  generalize CF.aN CF.W32 (j + 1) = A
  exact CE.eqv [E] (e1 := .mul (.mul (.mul (.const (ofInt (-((L + 1 : Nat) : Int) * A))) (.const (invSucc (sgH L j))))
      (.var 0)) (.const (mq (L + 1))))
    (e2 := .neg (.mul (.mul (.const (ofInt A)) (.const (invSucc j))) (.var 0)))
    (fun v => by unfold sgH; cering) (fun v => by unfold sgH; cering)

/-! ## 5. The Hecke relation for the Eichler integral -/

/-- **The Hecke relation at an inert prime** `ℓ = L + 1 ≡ 3 (mod 4)` (`a_ℓ(32a2) = 0`), in the rotated
  coordinate: `Σ_{b<ℓ} R((w − 4bi)/ℓ) = −R(ℓ w)`, `w = t + iy`. -/
theorem heckeR {L : Nat} (hl : IsPrime (L + 1)) (h3 : (L + 1) % 4 = 3) (t y : R) (k k' : Nat)
    (hk : R.Le (R.ofQ (invSucc k)) (t * R.ofQ (invSucc L)))
    (hk' : R.Le (R.ofQ (invSucc k')) (R.ofQ (mq (L + 1)) * t)) :
    Eqv (esum (fun b => RZ41 (CF.aN CF.W32) aN_W32_bd k (wbH L t y b)) (L + 1))
      (-(RZ41 (CF.aN CF.W32) aN_W32_bd k' (wlH L t y))) := by
  have hf : ∀ b, DBound (fun m => rtZ41 (CF.aN CF.W32) m (wbH L t y b)) (KZ41 256 k) 0 :=
    fun b m => rtZ41_norm aN_W32_bd m k hk
  have e1 : Eqv (esum (fun b => RZ41 (CF.aN CF.W32) aN_W32_bd k (wbH L t y b)) (L + 1))
      (esum (fun b => dLim _ (hf b)) (L + 1)) :=
    esum_respects' fun b _ => RZ41_eq (w := wbH L t y b) aN_W32_bd hk
  have hF := dbound_esum hf (L + 1)
  have hl' : DBound (fun j => rtZ41 (CF.aN CF.W32) j (wlH L t y)) (KZ41 256 k') 0 :=
    fun j => rtZ41_norm aN_W32_bd j k' hk'
  have hng : DBound (fun j => -(rtZ41 (CF.aN CF.W32) j (wlH L t y))) ((L + 1) * KZ41 256 k) 0 :=
    dbound_sparse (sgH_mono L) hF (fun j => eqv_symm (fH_sg hl h3 t y j))
  have e2 : Eqv (dLim (fun j => -(rtZ41 (CF.aN CF.W32) j (wlH L t y))) hng) (dLim _ hF) :=
    dLim_sparse (sgH_mono L) hF hng (fun j => eqv_symm (fH_sg hl h3 t y j)) (fun n hn => fH_zero hl h3 t y n hn)
  have e3 := esum_dLim hf (L + 1)
  have e4 := dLim_neg hl' hng
  have e5 : Eqv (-(dLim (fun j => rtZ41 (CF.aN CF.W32) j (wlH L t y)) hl'))
      (-(RZ41 (CF.aN CF.W32) aN_W32_bd k' (wlH L t y))) :=
    neg_respects (eqv_symm (RZ41_eq (w := wlH L t y) aN_W32_bd hk'))
  exact eqv_trans e1 (eqv_trans e3 (eqv_trans (eqv_symm e2) (eqv_trans e4 e5)))

/-! ## 6. Gaussian-integer sums -/

/-- Sum in `ℤ[i]`. -/
def gaddH (u v : K41.GI) : K41.GI := (u.1 + v.1, u.2 + v.2)

/-- `Σ_{b<n} f b` in `ℤ[i]`. -/
def gsumH (f : Nat → K41.GI) : Nat → K41.GI
  | 0 => (0, 0)
  | n + 1 => gaddH (gsumH f n) (f n)

theorem gZ41_addH (u v : K41.GI) : Eqv (gZ41 (gaddH u v)) (gZ41 u + gZ41 v) :=
  ⟨RE.eqv [] (e1 := .const (ofInt (u.1 + v.1))) (e2 := .add (.const (ofInt u.1)) (.const (ofInt v.1)))
      fun v' => by simp only [RE.ev]; exact Q.eqv_symm (ofInt_add _ _),
   RE.eqv [] (e1 := .const (ofInt (u.2 + v.2))) (e2 := .add (.const (ofInt u.2)) (.const (ofInt v.2)))
      fun v' => by simp only [RE.ev]; exact Q.eqv_symm (ofInt_add _ _)⟩

theorem gsH_mul (f : Nat → K41.GI) (Φ : Cx) :
    ∀ n, Eqv (gZ41 (gsumH f n) * Φ) (esum (fun b => gZ41 (f b) * Φ) n)
  | 0 => eqv_trans (mul_respects ⟨R.eqv_refl _, R.eqv_refl _⟩ (eqv_refl _)) (zero_mul_eqv Φ)
  | n + 1 => by
    refine eqv_trans (mul_respects (gZ41_addH _ _) (eqv_refl _)) (eqv_trans ?_
      (add_respects (gsH_mul f Φ n) (eqv_refl _)))
    exact CE.eqv [gZ41 (gsumH f n), gZ41 (f n), Φ] (e1 := .mul (.add (.var 0) (.var 1)) (.var 2))
      (e2 := .add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2))) (fun v => by cering) (fun v => by cering)

/-! ## 7. The cusp limits: the Hecke relation for `κ` -/

/-- The modulus `q + 1 = nℓ`, `n = N + 1`, `ℓ = L + 1`. -/
abbrev qmodH (N L : Nat) : Nat := N * (L + 1) + L

theorem qH_succ (N L : Nat) : qmodH N L + 1 = (N + 1) * (L + 1) := by unfold qmodH; ring

theorem wbH_cusp (N L a b : Nat) (s : R) :
    Eqv (wbH L s (R.ofQ (-(mq (4 * a) * invSucc N))) b)
      ⟨s * R.ofQ (invSucc L), R.ofQ (-(mq (4 * (a + (N + 1) * b)) * invSucc (qmodH N L)))⟩ :=
  ⟨R.eqv_refl _, RE.eqv []
    (e1 := .mul (.add (.const (-(mq (4 * a) * invSucc N))) (.neg (.const (mq (4 * b))))) (.const (invSucc L)))
    (e2 := .const (-(mq (4 * (a + (N + 1) * b)) * invSucc (qmodH N L)))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc qmodH
      simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, Int.natCast_mul]; push_cast; ring⟩

theorem wlH_cusp (N L a : Nat) (s : R) :
    Eqv (wlH L s (R.ofQ (-(mq (4 * a) * invSucc N))))
      ⟨R.ofQ (mq (L + 1)) * s, R.ofQ (-(mq (4 * ((L + 1) * a)) * invSucc N))⟩ :=
  ⟨R.eqv_refl _, RE.eqv []
    (e1 := .mul (.const (mq (L + 1))) (.const (-(mq (4 * a) * invSucc N))))
    (e2 := .const (-(mq (4 * ((L + 1) * a)) * invSucc N))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc
      simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, Int.natCast_mul]; push_cast; ring⟩

/-- One modulus for finitely many cusps `4g(b)/(q+1)`, `b < n`. -/
theorem cusp_unifH (q e : Nat) (g : Nat → Nat) : ∀ n, ∃ T : Nat, ∀ b, b < n →
    ∀ (t : R) (k : Nat), R.Le (R.ofQ (invSucc k)) t → R.Le t (R.ofQ (invSucc T)) →
    R.Le (norm (RZ41 (CF.aN CF.W32) aN_W32_bd k ⟨t, R.ofQ (-(mq (4 * g b) * invSucc q))⟩ +
      -(gZ41 (K41.kappa (g b) (q + 1)) * PhZ41))) (R.ofQ (invSucc e))
  | 0 => ⟨0, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | n + 1 => by
    obtain ⟨T1, h1⟩ := cusp_unifH q e g n
    obtain ⟨T2, h2⟩ := cuspP q (g n) e
    refine ⟨T1 + T2, fun b hb t k hk ht => ?_⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hb) with h | h
    · exact h1 b h t k hk (R.le_trans ht (R.ofQ_le (invSucc_anti (Nat.le_add_right _ _))))
    · subst h; exact h2 t k hk (R.le_trans ht (R.ofQ_le (invSucc_anti (Nat.le_add_left _ _))))

theorem esum_subH (f g : Nat → Cx) : ∀ n, Eqv (esum (fun b => f b + -g b) n) (esum f n + -esum g n)
  | 0 => CE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.neg (.const 0))) (fun v => by cering') (fun v => by cering')
  | n + 1 => by
    refine eqv_trans (add_respects (esum_subH f g n) (eqv_refl _)) ?_
    exact CE.eqv [esum f n, esum g n, f n, g n]
      (e1 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 2) (.neg (.var 3))))
      (e2 := .add (.add (.var 0) (.var 2)) (.neg (.add (.var 1) (.var 3)))) (fun v => by cering) (fun v => by cering)

theorem lim_algH {n : Nat} (Rb Kb : Nat → Cx) (R' K' : Cx) (hH : Eqv (esum Rb n) (-R')) :
    Eqv (esum Kb n + K') (-(esum (fun b => Rb b + -Kb b) n + (R' + -K'))) := by
  refine eqv_symm (eqv_trans (neg_respects (add_respects (eqv_trans (esum_subH Rb Kb n)
    (add_respects hH (eqv_refl _))) (eqv_refl _))) ?_)
  exact CE.eqv [esum Kb n, K', R'] (e1 := .neg (.add (.add (.neg (.var 2)) (.neg (.var 0))) (.add (.var 2) (.neg (.var 1)))))
    (e2 := .add (.var 0) (.var 1)) (fun v => by cering) (fun v => by cering)

theorem heckeK_hM (L T : Nat) : T + 1 ≤ (L + 1) * (T + 1) + L := by
  have := Nat.le_mul_of_pos_left (T + 1) (show 0 < L + 1 from Nat.succ_pos L); omega

theorem heckeK_hMM (L M : Nat) : M ≤ M * (L + 1) + L := by
  have := Nat.le_mul_of_pos_right M (show 0 < L + 1 from Nat.succ_pos L); omega

/-- **The cusp-limit estimate**: `‖Σ_{b<ℓ} κ(4(a+nb)/(nℓ)) Φ̂ + κ(4ℓa/n) Φ̂‖ ≤ 1/(e+1)`. -/
theorem heckeK_small {L : Nat} (hl : IsPrime (L + 1)) (h3 : (L + 1) % 4 = 3) (N a e : Nat) :
    R.Le (norm (esum (fun b => gZ41 (K41.kappa (a + (N + 1) * b) (qmodH N L + 1)) * PhZ41) (L + 1) +
      gZ41 (K41.kappa ((L + 1) * a) (N + 1)) * PhZ41)) (R.ofQ (invSucc e)) := by
  obtain ⟨T1, h1⟩ := cusp_unifH (qmodH N L) ((L + 1) * (2 * e + 2)) (fun b => a + (N + 1) * b) (L + 1)
  obtain ⟨T2, h2⟩ := cuspP N ((L + 1) * a) (2 * e + 1)
  have hM := heckeK_hM L (T1 + T2)
  have hMM := heckeK_hMM L ((L + 1) * (T1 + T2 + 1) + L)
  generalize hMd : (L + 1) * (T1 + T2 + 1) + L = M at hM hMM
  have hk : R.Le (R.ofQ (invSucc (M * (L + 1) + L))) (R.ofQ (invSucc M) * R.ofQ (invSucc L)) :=
    R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (M * (L + 1) + L)))
      (e2 := .mul (.const (invSucc M)) (.const (invSucc L))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [mul_num, mul_den]; push_cast; ring)
  have hT1 : T1 ≤ M * (L + 1) + L := Nat.le_trans (Nat.le_trans (Nat.le_add_right T1 (T2 + 1)) hM) hMM
  have ht1 : R.Le (R.ofQ (invSucc M) * R.ofQ (invSucc L)) (R.ofQ (invSucc T1)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (invSucc M)) (.const (invSucc L)))
      (e2 := .const (invSucc (M * (L + 1) + L))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [mul_num, mul_den]; push_cast; ring))
      (R.ofQ_le (invSucc_anti hT1))
  have hk' : R.Le (R.ofQ (invSucc (T1 + T2 + 1))) (R.ofQ (mq (L + 1)) * R.ofQ (invSucc M)) := by
    rw [← hMd]
    exact R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc (T1 + T2 + 1)))
      (e2 := .mul (.const (mq (L + 1))) (.const (invSucc ((L + 1) * (T1 + T2 + 1) + L)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; ring)
  have hT2 : T2 ≤ T1 + T2 + 1 := Nat.le_trans (Nat.le_add_left T2 T1) (Nat.le_succ _)
  have ht2 : R.Le (R.ofQ (mq (L + 1)) * R.ofQ (invSucc M)) (R.ofQ (invSucc T2)) := by
    rw [← hMd]
    exact R.le_trans (R.le_of_eqv (RE.eqv [] (e2 := .const (invSucc (T1 + T2 + 1)))
      (e1 := .mul (.const (mq (L + 1))) (.const (invSucc ((L + 1) * (T1 + T2 + 1) + L)))) fun v => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; push_cast; ring))
      (R.ofQ_le (invSucc_anti hT2))
  have hH := heckeR hl h3 (R.ofQ (invSucc M)) (R.ofQ (-(mq (4 * a) * invSucc N))) _ _ hk hk'
  have hal := lim_algH (fun b => RZ41 (CF.aN CF.W32) aN_W32_bd (M * (L + 1) + L)
      (wbH L (R.ofQ (invSucc M)) (R.ofQ (-(mq (4 * a) * invSucc N))) b))
    (fun b => gZ41 (K41.kappa (a + (N + 1) * b) (qmodH N L + 1)) * PhZ41) _
    (gZ41 (K41.kappa ((L + 1) * a) (N + 1)) * PhZ41) hH
  refine R.le_trans (R.le_of_eqv (R.eqv_trans (norm_respects hal) (norm_neg _))) ?_
  refine R.le_trans (norm_add_le _ _) ?_
  have hE := esum_normP (fun b => RZ41 (CF.aN CF.W32) aN_W32_bd (M * (L + 1) + L)
      (wbH L (R.ofQ (invSucc M)) (R.ofQ (-(mq (4 * a) * invSucc N))) b) +
      -(gZ41 (K41.kappa (a + (N + 1) * b) (qmodH N L + 1)) * PhZ41))
    (R.ofQ (invSucc ((L + 1) * (2 * e + 2)))) (L + 1) (fun b hb => R.le_trans (R.le_of_eqv (norm_respects
      (add_respects (RZ41_respects _ aN_W32_bd _ (wbH_cusp N L a b _)) (eqv_refl _))))
      (h1 b hb _ _ hk ht1)) (L + 1) (Nat.le_refl _)
  have hF := R.le_trans (R.le_of_eqv (norm_respects (add_respects (RZ41_respects _ aN_W32_bd _
      (wlH_cusp N L a (R.ofQ (invSucc M)))) (eqv_refl _)))) (h2 _ _ hk' ht2)
  refine R.le_trans (R.add_le_add hE hF) ?_
  refine R.le_trans (R.add_le_add (R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .mul (.const (mq (L + 1))) (.const (invSucc ((L + 1) * (2 * e + 2)))))
    (e2 := .const (mq (L + 1) * invSucc ((L + 1) * (2 * e + 2)))) fun _ => Q.eqv_refl _))
    (R.ofQ_le (qfinP (L + 1) e))) (R.le_refl _)) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .add (.const (invSucc (2 * e + 1))) (.const (invSucc (2 * e + 1))))
    (e2 := .const (invSucc e)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [add_num, add_den]; push_cast; ring

theorem gi_negH {s1 s2 k1 k2 : Int} (h : gaddH (s1, s2) (k1, k2) = (0, 0)) : (s1, s2) = (-k1, -k2) := by
  unfold gaddH at h
  simp only [Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have e1 : s1 = -k1 := by omega
  have e2 : s2 = -k2 := by omega
  rw [e1, e2]

/-- **The Hecke relation for the cusp values `κ` of `32a2`** at an inert prime `ℓ = L + 1 ≡ 3 (mod 4)`:
  for every `n = N + 1 ≥ 1` and every `a`,
    `Σ_{b<ℓ} κ(4(a + nb)/(nℓ)) = −κ(4ℓa/n)`. -/
theorem heckeK {L : Nat} (hl : IsPrime (L + 1)) (h3 : (L + 1) % 4 = 3) (N a : Nat) :
    gsumH (fun b => K41.kappa (a + (N + 1) * b) ((N + 1) * (L + 1))) (L + 1) =
      (-(K41.kappa ((L + 1) * a) (N + 1)).1, -(K41.kappa ((L + 1) * a) (N + 1)).2) := by
  rw [← qH_succ N L]
  have hsmall : ∀ e, R.Le (norm (gZ41 (gaddH (gsumH (fun b => K41.kappa (a + (N + 1) * b) (qmodH N L + 1)) (L + 1))
      (K41.kappa ((L + 1) * a) (N + 1))) * PhZ41)) (R.ofQ (invSucc e)) := fun e => by
    refine R.le_trans (R.le_of_eqv (norm_respects ?_)) (heckeK_small hl h3 N a e)
    exact eqv_trans (mul_respects (gZ41_addH _ _) (eqv_refl _)) (eqv_trans (CE.eqv
      [gZ41 (gsumH (fun b => K41.kappa (a + (N + 1) * b) (qmodH N L + 1)) (L + 1)),
        gZ41 (K41.kappa ((L + 1) * a) (N + 1)), PhZ41]
      (e1 := .mul (.add (.var 0) (.var 1)) (.var 2)) (e2 := .add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2)))
      (fun v => by cering) (fun v => by cering)) (add_respects (gsH_mul _ _ _) (eqv_refl _)))
  have hz := eqv_zero_of_smallZ41 hsmall
  generalize gsumH (fun b => K41.kappa (a + (N + 1) * b) (qmodH N L + 1)) (L + 1) = S at hz
  generalize K41.kappa ((L + 1) * a) (N + 1) = K at hz
  have hD : gaddH S K = (0, 0) := by
    by_cases h : gaddH S K = (0, 0)
    · exact h
    · exact absurd hz fun h' => (⟨3, normSPh_geP _ h⟩ : Apart0 _).not_eqv h'
  obtain ⟨s1, s2⟩ := S
  obtain ⟨k1, k2⟩ := K
  exact gi_negH hD

end TDLean.Millennium.BSD.MCx

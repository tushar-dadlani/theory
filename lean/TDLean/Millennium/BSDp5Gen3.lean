/-
  TDLean.Millennium.BSDp5Gen3 -- **BSD rank 1 for `E_p : y² = x³ − p²x`, `p ≡ 5 (mod 8)`: a sharper
  certificate `Re I'(1) ≥ T` for larger `p`** (choice-free `L'(E_p, 1)`, generic part 3).

  `BSDp5Gen1` bounds every head term with `aₙ < 0` through `u ≤ e^{u−1}`, i.e. by `−|aₙ| e^{−1} T_λ(2)`,
  `T(2) ≈ ι²`, and drops the terms with `aₙ > 0`. For `p ≥ 61` the losses at small `n` (`ι ≈ 0.9 p/n`) exceed
  the first term. Here, with a table `tb` of rows `(n, dₙ, jₙ)` (`dₙ ≤ aₙ`, `tbD`, `tbJ`):
  * **`termLin`**: any pointwise bound `α e^{k₁u − Y} − β e^{k₂u − Y} ≤ c(m+1) u e^{u − Y}` integrates to
    `α T(k₁) − β T(k₂) ≤ Re ∫ gDP p c m`;
  * **`termNegQ`** (`dₙ < 0`): from `u ≤ j + e^{−(j+1)} eᵘ` (`t_le_shiftN`), the term is
    `≥ −|dₙ|·(j·ιε + e^{−(j+1)}·ι(ε + ιε))`, `e^{−(j+1)} ≤ 0.36788^{j+1}` (`hEinv`) — the optimal shift
    `j ≈ ln ι` replaces `ι²` by `ι ln ι`;
  * **`termPosQ`** (`dₙ > 0`): from `u ≥ A + ½ − ½e^{2A−2u}`, `A = j/2`, the term is
    `≥ dₙ·((A + ½)·T₁ₗₒ − ½·2.7183^{j}·ε)`, `T(1) = ιe^{−λ} ≥ T₁ₗₒ = 0.90025·p/n·(1 − 1.1108·n/p)` (`T1_geg`);
  * `hlowG`: `dₙ ≤ cP p n` for `1 ≤ n ≤ 4I` from finite checks (`sgnL`, one `decide +kernel` per block);
  * **`LamPD_one_ge3`**: `Re Λ'(1) ≥ 2T` as soon as the rational `Cc3 … = Lw3 N − Kt·A·r^{N+2}` is `≥ T`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDp5Gen1
import TDLean.Millennium.BSDp5Gen2

namespace TDLean.Millennium.BSD.MCx

open TDLean.Constructive TDLean.Constructive.Cx Q

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

/-! ## Rational constants -/

/-- `j/2`. -/
abbrev hq (j : Nat) : Q := mq j * invSucc 1

/-- `e ≤ 2.7183`. -/
def eHi3 : Q := ⟨27183, 10000, by decide⟩

set_option maxRecDepth 100000 in
theorem heHi3 : R.Le (R.exp (R.ofQ 1)) (R.ofQ eHi3) :=
  R.le_trans (R.exp_ofQ_le 1 (K := 20) (by decide)) (R.ofQ_le (by unfold eHi3; decide +kernel))

/-- `e^{k x} ≤ Hᵏ` from `eˣ ≤ H`. -/
theorem exp_pow_le {x H : Q} (h : R.Le (R.exp (R.ofQ x)) (R.ofQ H)) (hH : Q.Le 0 H) :
    ∀ k : Nat, R.Le (R.exp (R.ofQ (mq k * x))) (R.ofQ (pwQ H k))
  | 0 => R.le_of_eqv (R.eqv_trans (R.exp_respects (RE.eqv [] (e1 := .const (mq 0 * x)) (e2 := .const 0)
      fun v => by qrc)) R.exp_zero)
  | k + 1 => R.le_trans (R.le_of_eqv (R.eqv_trans (R.exp_respects (RE.eqv [] (e1 := .const (mq (k + 1) * x))
      (e2 := .add (.const (mq k * x)) (.const x)) fun v => by qrc)) (R.exp_add _ _)))
      (R.le_trans (rmul_le2 (exp_pow_le h hH k) h (R.ofQ_le (pwQ_nonneg hH k)) (R.exp_nonneg _))
        (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (pwQ H k)) (.const H)) (e2 := .const (pwQ H (k + 1)))
          fun _ => Q.eqv_refl _)))

theorem E117_nonneg : Q.Le 0 E117 := by unfold E117; decide

/-- `e^{−(j+1)} ≤ 0.36788^{j+1}`. -/
theorem hEinv (j : Nat) : R.Le (R.exp (-R.ofQ (mq (j + 1)))) (R.ofQ (pwQ E117 (j + 1))) := by
  have hx : R.Le (R.exp (R.ofQ (-1))) (R.ofQ E117) :=
    R.le_trans (R.le_of_eqv (R.exp_respects (RE.eqv [] (e1 := .const (-1)) (e2 := .neg (.const 1))
      fun v => by qrc))) einv_le17
  exact R.le_trans (R.le_of_eqv (R.exp_respects (RE.eqv [] (e1 := .neg (.const (mq (j + 1))))
    (e2 := .const (mq (j + 1) * -1)) fun v => by qrc))) (exp_pow_le hx E117_nonneg (j + 1))

/-- `e^{2·(j/2)} ≤ 2.7183ʲ`. -/
theorem hE2j (j : Nat) : R.Le (R.exp (R.ofQ (mq 2) * R.ofQ (hq j))) (R.ofQ (pwQ eHi3 j)) :=
  R.le_trans (R.le_of_eqv (R.exp_respects (RE.eqv [] (e1 := .mul (.const (mq 2)) (.const (hq j)))
    (e2 := .const (mq j * 1)) fun v => by qrc))) (exp_pow_le heHi3 (by unfold eHi3; decide) j)

theorem hq_nonneg (j : Nat) : Q.Le 0 (hq j + qhf5) :=
  Q.add_nonneg (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)) (by decide)

/-! ## Pointwise bounds -/

/-- `t ≤ j + Ê eᵗ` from `e^{−(j+1)} ≤ Ê` (`1 + y ≤ eʸ` at `y = t − j − 1`). -/
theorem t_le_shiftN (j : Nat) {Eh : Q} (hE : R.Le (R.exp (-R.ofQ (mq (j + 1)))) (R.ofQ Eh)) (t : R) :
    R.Le t (R.ofQ (mq j) + R.ofQ Eh * R.exp t) := by
  have h1 := one_add_le_exp' (t + -R.ofQ (mq (j + 1)))
  have e1 : R.Eqv (R.exp (t + -R.ofQ (mq (j + 1)))) (R.exp (-R.ofQ (mq (j + 1))) * R.exp t) :=
    R.eqv_trans (R.exp_respects (RE.eqv [t] (e1 := .add (.var 0) (.neg (.const (mq (j + 1)))))
      (e2 := .add (.neg (.const (mq (j + 1)))) (.var 0)) fun v => by qrc)) (R.exp_add _ _)
  have h2 := R.le_trans h1 (R.le_trans (R.le_of_eqv e1) (R.mul_le_mul_nonneg hE (R.exp_nonneg _)))
  refine R.le_trans (R.le_of_eqv (RE.eqv [t] (e1 := .var 0)
    (e2 := .add (.const (mq j)) (.add (.const 1) (.add (.var 0) (.neg (.const (mq (j + 1)))))))
    fun v => by qrc)) (R.add_le_add (R.le_refl _) h2)

/-- The pointwise bound for `c ≥ −t`. -/
theorem ptNeg (cm : Int) (tt j : Nat) {Eh : Q} (hE : R.Le (R.exp (-R.ofQ (mq (j + 1)))) (R.ofQ Eh))
    (hct : -((tt : Nat) : Int) ≤ cm) (t Y : R) (ht : R.Le (R.ofQ 0) t) :
    R.Le (R.ofQ (-(mq tt * mq j)) * R.exp (R.ofQ (ofInt 1) * t + -Y) +
      -(R.ofQ (mq tt * Eh) * R.exp (R.ofQ (ofInt 2) * t + -Y)))
      (R.ofQ (ofInt cm) * (t * R.exp (t + -Y))) := by
  have e1 : R.Eqv (R.exp (R.ofQ (ofInt 1) * t + -Y)) (R.exp (t + -Y)) :=
    R.exp_respects (RE.eqv [t, Y] (e1 := .add (.mul (.const (ofInt 1)) (.var 0)) (.neg (.var 1)))
      (e2 := .add (.var 0) (.neg (.var 1))) fun v => by qrc)
  have e2 : R.Eqv (R.exp (R.ofQ (ofInt 2) * t + -Y)) (R.exp t * R.exp (t + -Y)) :=
    R.eqv_trans (R.exp_respects (RE.eqv [t, Y] (e1 := .add (.mul (.const (ofInt 2)) (.var 0)) (.neg (.var 1)))
      (e2 := .add (.var 0) (.add (.var 0) (.neg (.var 1)))) fun v => by qrc)) (R.exp_add _ _)
  have hX := R.exp_nonneg (t + -Y)
  have h0 := t_le_shiftN j hE t
  have h1 : R.Le (t * R.exp (t + -Y)) ((R.ofQ (mq j) + R.ofQ Eh * R.exp t) * R.exp (t + -Y)) :=
    R.mul_le_mul_nonneg h0 hX
  have h2 := R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg tt)) h1)
  have hq : Q.Le (-mq tt) (ofInt cm) := by
    unfold Q.Le mq ofInt; simp only [neg_num, neg_den]; push_cast; omega
  have h3 : R.Le (R.ofQ (-mq tt) * (t * R.exp (t + -Y))) (R.ofQ (ofInt cm) * (t * R.exp (t + -Y))) :=
    R.mul_le_mul_nonneg (R.ofQ_le hq) (R.mul_nonneg ht hX)
  refine R.le_trans (R.le_of_eqv (R.add_respects (R.mul_respects (R.eqv_refl _) e1)
    (R.neg_respects (R.mul_respects (R.eqv_refl _) e2)))) ?_
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h2 (R.le_trans (R.le_of_eqv ?_) h3))
  · exact RE.eqv [R.exp (t + -Y), R.exp t]
      (e1 := .add (.mul (.const (-(mq tt * mq j))) (.var 0)) (.neg (.mul (.const (mq tt * Eh)) (.mul (.var 1) (.var 0)))))
      (e2 := .neg (.mul (.const (mq tt)) (.mul (.add (.const (mq j)) (.mul (.const Eh) (.var 1))) (.var 0))))
      fun v => by qrc
  · exact RE.eqv [t, R.exp (t + -Y)] (e1 := .neg (.mul (.const (mq tt)) (.mul (.var 0) (.var 1))))
      (e2 := .mul (.const (-mq tt)) (.mul (.var 0) (.var 1))) fun v => by qrc

/-- The pointwise bound for `c ≥ s ≥ 0`. -/
theorem ptPos (cm : Int) (s : Nat) (A : Q) (hct : ((s : Nat) : Int) ≤ cm) (t Y : R) (ht : R.Le (R.ofQ 0) t) :
    R.Le (R.ofQ (mq s * (A + qhf5)) * R.exp (R.ofQ (ofInt 1) * t + -Y) +
      -((R.ofQ (mq s * qhf5) * R.exp (R.ofQ (mq 2) * R.ofQ A)) * R.exp (R.ofQ (ofInt (-1)) * t + -Y)))
      (R.ofQ (ofInt cm) * (t * R.exp (t + -Y))) := by
  have e1 : R.Eqv (R.exp (R.ofQ (ofInt 1) * t + -Y)) (R.exp (t + -Y)) :=
    R.exp_respects (RE.eqv [t, Y] (e1 := .add (.mul (.const (ofInt 1)) (.var 0)) (.neg (.var 1)))
      (e2 := .add (.var 0) (.neg (.var 1))) fun v => by qrc)
  have e2 : R.Eqv (R.exp (R.ofQ (ofInt (-1)) * t + -Y)) (R.exp (-(R.ofQ (mq 2) * t)) * R.exp (t + -Y)) :=
    R.eqv_trans (R.exp_respects (RE.eqv [t, Y] (e1 := .add (.mul (.const (ofInt (-1))) (.var 0)) (.neg (.var 1)))
      (e2 := .add (.neg (.mul (.const (mq 2)) (.var 0))) (.add (.var 0) (.neg (.var 1)))) fun v => by qrc))
      (R.exp_add _ _)
  have hX := R.exp_nonneg (t + -Y)
  have h := t_ge_shift (R.ofQ A) t (R.exp (t + -Y)) hX
  have h2 := R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg s)) h
  have hq : Q.Le (mq s) (ofInt cm) := by
    unfold Q.Le mq ofInt; push_cast; omega
  have h3 : R.Le (R.ofQ (mq s) * (t * R.exp (t + -Y))) (R.ofQ (ofInt cm) * (t * R.exp (t + -Y))) :=
    R.mul_le_mul_nonneg (R.ofQ_le hq) (R.mul_nonneg ht hX)
  refine R.le_trans (R.le_of_eqv (R.add_respects (R.mul_respects (R.eqv_refl _) e1)
    (R.neg_respects (R.mul_respects (R.eqv_refl _) e2)))) ?_
  refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h2 h3)
  exact RE.eqv [R.exp (t + -Y), R.exp (R.ofQ (mq 2) * R.ofQ A), R.exp (-(R.ofQ (mq 2) * t))]
    (e1 := .add (.mul (.const (mq s * (A + qhf5))) (.var 0))
      (.neg (.mul (.mul (.const (mq s * qhf5)) (.var 1)) (.mul (.var 2) (.var 0)))))
    (e2 := .mul (.const (mq s)) (.add (.mul (.add (.const A) (.const qhf5)) (.var 0))
      (.neg (.mul (.mul (.const qhf5) (.var 1)) (.mul (.var 2) (.var 0)))))) fun v => by qrc

/-! ## Integrating a pointwise bound -/

section Lin

variable (p : Nat) (c : Nat → Int) {B : Nat} (hc : CBd c B)

/-- **A pointwise bound integrates**: `α T(k₁) − β T(k₂) ≤ Re ∫ gDP p c m`. -/
theorem termLin (m : Nat) (α β : R) (k1 k2 : Int)
    (hpt : ∀ t Y : R, R.Le (R.ofQ 0) t →
      R.Le (α * R.exp (R.ofQ (ofInt k1) * t + -Y) + -(β * R.exp (R.ofQ (ofInt k2) * t + -Y)))
        (R.ofQ (ofInt (c (m + 1))) * (t * R.exp (t + -Y)))) :
    R.Le (α * (TT (LbP p m) (hlamP p m) k1).re + -(β * (TT (LbP p m) (hlamP p m) k2).re))
      (termDP p c hc m).re := by
  have hU1 := eE_locuc (vZ k1) (ofR (R.exp (LbP p m)))
  have hD1 := eE_rdecay (lam := ofR (R.exp (LbP p m))) (norm_le_cxM (vZ k1)) (hlamP p m)
  have hU0 := eE_locuc (vZ k2) (ofR (R.exp (LbP p m)))
  have hD0 := eE_rdecay (lam := ofR (R.exp (LbP p m))) (norm_le_cxM (vZ k2)) (hlamP p m)
  have hU1c := locuc_cmul (ofR α) hU1
  have hD1c := rdecay_cmul' (ofR α) hD1
  have hU0c := locuc_cmul (ofR β) hU0
  have hD0c := rdecay_cmul' (ofR β) hD0
  have hUn := locuc_negf hU0c
  have hDn := rdecay_negf hD0c
  have hUs := locuc_add hU1c hUn
  have hDs := rdecay_add hD1c hDn
  have e := eqv_trans (HInt_add hU1c hD1c hUn hDn hUs hDs) (add_respects (HInt_cmul _ hU1 hD1 hU1c hD1c)
    (eqv_trans (HInt_neg hU0c hD0c hUn hDn) (neg_respects (HInt_cmul _ hU0 hD0 hU0c hD0c))))
  have hm := HInt_re_mono hUs hDs (gDP_locuc p hc m) (rdecay_m (gDP_tpb p hc) m) fun u hu => by
    have hg := (gDP_real p c m u).1
    refine R.le_of_le_of_eqv ?_ (R.eqv_symm hg)
    have hc1 := (add_respects (mul_respects (eqv_refl (ofR α)) (eE_abs k1 (R.exp (LbP p m)) hu))
      (neg_respects (mul_respects (eqv_refl (ofR β)) (eE_abs k2 (R.exp (LbP p m)) hu)))).1
    refine R.le_of_eqv_of_le (R.eqv_trans hc1 (R.add_respects (re_ofR_mul _ _)
      (R.neg_respects (re_ofR_mul _ _)))) ?_
    exact hpt (R.abs u) _ (R.abs_nonneg u)
  refine R.le_trans (R.le_of_eqv ?_) (R.le_of_eqv_of_le (R.eqv_symm e.1) hm)
  exact R.eqv_symm (R.add_respects (re_ofR_mul _ _) (R.neg_respects (re_ofR_mul _ _)))

end Lin

/-! ## The sharper term bounds -/

section Gen

variable (q : Nat)

/-- `T(1) ≥ T₁ₗₒ = 0.90025·p/(m+1)·(1 − 1.1108·(m+1)/p)`. -/
abbrev T1lo (m : Nat) : Q := (mq (q + 1) * ilo17 * invSucc m) * (1 + -(qbU * (mq (m + 1) * invSucc q)))

theorem T1_geg (m : Nat) : R.Le (R.ofQ (T1lo q m)) (TT (LbP (q + 1) m) (hlamP (q + 1) m) 1).re := by
  have hi : R.Le (R.ofQ (mq (q + 1) * ilo17 * invSucc m)) (R.exp (-LbP (q + 1) m)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq (q + 1) * ilo17 * invSucc m))
      (e2 := .mul (.const ilo17) (.mul (.const (mq (q + 1))) (.const (invSucc m)))) fun v => by qrc))
      (R.le_trans (R.mul_le_mul_nonneg iota0_ge (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _))
        (R.ofQ_le (invSucc_nonneg _)))) (R.le_of_eqv (R.eqv_symm (expLbPg_neg q m))))
  have hy : R.Le (R.exp (LbP (q + 1) m)) (R.ofQ (qbU * (mq (m + 1) * invSucc q))) :=
    R.le_trans (R.le_of_eqv (expLbPg q m)) (R.le_trans (R.mul_le_mul_nonneg expLB_le'
      (R.mul_nonneg (R.ofQ_le (invSucc_nonneg _)) (R.ofQ_le (ofInt_nonneg _)))) (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const qbU) (.mul (.const (invSucc q)) (.const (mq (m + 1)))))
        (e2 := .const (qbU * (mq (m + 1) * invSucc q))) fun v => by qrc)))
  have he : R.Le (R.ofQ (1 + -(qbU * (mq (m + 1) * invSucc q)))) (R.exp (-R.exp (LbP (q + 1) m))) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (1 + -(qbU * (mq (m + 1) * invSucc q))))
      (e2 := .add (.const 1) (.neg (.const (qbU * (mq (m + 1) * invSucc q))))) fun _ => Q.eqv_refl _))
      (R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg hy)) (one_add_le_exp' _))
  have hi0 : Q.Le 0 (mq (q + 1) * ilo17 * invSucc m) :=
    Q.mul_nonneg (Q.mul_nonneg (ofInt_nonneg _) (by unfold ilo17; decide)) (invSucc_nonneg _)
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (T1lo q m))
    (e2 := .mul (.const (mq (q + 1) * ilo17 * invSucc m)) (.const (1 + -(qbU * (mq (m + 1) * invSucc q)))))
    fun _ => Q.eqv_refl _)) ?_
  refine R.le_trans (R.mul_le_mul_left' (R.ofQ_le hi0) he) (R.le_trans (R.mul_le_mul_nonneg hi
    (R.exp_nonneg _)) (R.le_of_eqv (R.eqv_symm (TT1 (LbP (q + 1) m) (hlamP (q + 1) m)))))

section Cert

variable (c : Nat → Int) {B : Nat} (hc : CBd c B)

/-- **A term with `c(m+1) ≥ −t`, shifted**: `≥ −t·(j·ιε + Ê·ι(ε + ιε))` for `e^{−(j+1)} ≤ Ê`. -/
theorem termNegQ {r : Q} (hG : R.Le (Gkg q 1) (R.ofQ r)) (hr : Q.Le 0 r) (m tt j : Nat) {Eh : Q}
    (hE : R.Le (R.exp (-R.ofQ (mq (j + 1)))) (R.ofQ Eh)) (hEh : Q.Le 0 Eh)
    (hct : -((tt : Nat) : Int) ≤ c (m + 1)) :
    R.Le (R.ofQ (-(mq tt * (mq j * TU 0 (Umg q m) (pwQ r (m + 1)) + Eh * TU 1 (Umg q m) (pwQ r (m + 1))))))
      (termDP (q + 1) c hc m).re := by
  have hL := termLin (q + 1) c hc m (R.ofQ (-(mq tt * mq j))) (R.ofQ (mq tt * Eh)) 1 2
    (fun t Y ht => ptNeg (c (m + 1)) tt j hE hct t Y ht)
  have hT1 : R.Le (TT (LbP (q + 1) m) (hlamP (q + 1) m) 1).re (R.ofQ (TU 0 (Umg q m) (pwQ r (m + 1)))) :=
    TT_up (LbP (q + 1) m) (hlamP (q + 1) m) (iotaUg q m) (epsUg q hG hr m) (Umg_nonneg q m)
      (pwQ_nonneg hr (m + 1)) 0
  have hT2 : R.Le (TT (LbP (q + 1) m) (hlamP (q + 1) m) 2).re (R.ofQ (TU 1 (Umg q m) (pwQ r (m + 1)))) :=
    TT_up (LbP (q + 1) m) (hlamP (q + 1) m) (iotaUg q m) (epsUg q hG hr m) (Umg_nonneg q m)
      (pwQ_nonneg hr (m + 1)) 1
  generalize (TT (LbP (q + 1) m) (hlamP (q + 1) m) 1).re = T1 at hL hT1
  generalize (TT (LbP (q + 1) m) (hlamP (q + 1) m) 2).re = T2 at hL hT2
  generalize TU 0 (Umg q m) (pwQ r (m + 1)) = U1 at hT1 ⊢
  generalize TU 1 (Umg q m) (pwQ r (m + 1)) = U2 at hT2 ⊢
  have ha : Q.Le 0 (mq tt * mq j) := Q.mul_nonneg (ofInt_nonneg _) (ofInt_nonneg _)
  have hb : Q.Le 0 (mq tt * Eh) := Q.mul_nonneg (ofInt_nonneg _) hEh
  refine R.le_trans ?_ hL
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-(mq tt * (mq j * U1 + Eh * U2))))
    (e2 := .add (.neg (.mul (.const (mq tt * mq j)) (.const U1))) (.neg (.mul (.const (mq tt * Eh)) (.const U2))))
    fun v => by qrc)) ?_
  refine R.le_trans (R.add_le_add (R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le ha) hT1))
    (R.neg_le_neg (R.mul_le_mul_left' (R.ofQ_le hb) hT2))) ?_
  exact R.le_of_eqv (RE.eqv [T1, T2]
    (e1 := .add (.neg (.mul (.const (mq tt * mq j)) (.var 0))) (.neg (.mul (.const (mq tt * Eh)) (.var 1))))
    (e2 := .add (.mul (.const (-(mq tt * mq j))) (.var 0)) (.neg (.mul (.const (mq tt * Eh)) (.var 1))))
    fun v => by qrc)

/-- **A term with `c(m+1) ≥ s ≥ 0`**: `≥ s·((A + ½)·T₁ₗₒ − ½·E₂·ε)` for `e^{2A} ≤ E₂`. -/
theorem termPosQ {r : Q} (hG : R.Le (Gkg q 1) (R.ofQ r)) (hr : Q.Le 0 r) (m s : Nat) {A E2 : Q}
    (hA : Q.Le 0 (A + qhf5)) (hE2 : R.Le (R.exp (R.ofQ (mq 2) * R.ofQ A)) (R.ofQ E2))
    (hct : ((s : Nat) : Int) ≤ c (m + 1)) :
    R.Le (R.ofQ (mq s * (A + qhf5) * T1lo q m + -(mq s * qhf5 * E2 * pwQ r (m + 1))))
      (termDP (q + 1) c hc m).re := by
  have hL := termLin (q + 1) c hc m (R.ofQ (mq s * (A + qhf5)))
    (R.ofQ (mq s * qhf5) * R.exp (R.ofQ (mq 2) * R.ofQ A)) 1 (-1)
    (fun t Y ht => ptPos (c (m + 1)) s A hct t Y ht)
  have hT1 := T1_geg q m
  have hTm : R.Le (TT (LbP (q + 1) m) (hlamP (q + 1) m) (-1)).re (R.ofQ (pwQ r (m + 1))) :=
    R.le_trans (TTm1_le (LbP (q + 1) m) (hlamP (q + 1) m)) (epsUg q hG hr m)
  have hTm0 := TT_nonneg (LbP (q + 1) m) (hlamP (q + 1) m) (-1)
  have hs0 : Q.Le 0 (mq s * qhf5) := Q.mul_nonneg (ofInt_nonneg _) (by decide)
  have hE20 : R.Le (R.ofQ 0) (R.ofQ E2) := R.le_trans (R.exp_nonneg _) hE2
  have hB := R.mul_le_mul_left' (R.ofQ_le hs0) hE2
  have hB2 := rmul_le2 hB hTm (R.mul_nonneg (R.ofQ_le hs0) hE20) hTm0
  have hα : Q.Le 0 (mq s * (A + qhf5)) := Q.mul_nonneg (ofInt_nonneg _) hA
  have hA1 := R.mul_le_mul_left' (R.ofQ_le hα) hT1
  refine R.le_trans ?_ hL
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (mq s * (A + qhf5) * T1lo q m +
      -(mq s * qhf5 * E2 * pwQ r (m + 1))))
    (e2 := .add (.mul (.const (mq s * (A + qhf5))) (.const (T1lo q m)))
      (.neg (.mul (.mul (.const (mq s * qhf5)) (.const E2)) (.const (pwQ r (m + 1)))))) fun _ => Q.eqv_refl _))
    (R.add_le_add hA1 (R.neg_le_neg hB2))

/-! ## The table and the head -/

/-- `dₙ` of a row table `(n, dₙ, jₙ)` (`0` if absent). -/
def tbD : List (Nat × Int × Nat) → Nat → Int
  | [], _ => 0
  | (k, d, _) :: l, n => if k = n then d else tbD l n

/-- `jₙ` of a row table. -/
def tbJ : List (Nat × Int × Nat) → Nat → Nat
  | [], _ => 0
  | (k, _, j) :: l, n => if k = n then j else tbJ l n

/-- The head bound of the term `m` (`n = m + 1`). -/
def hd3 (r : Q) (tb : List (Nat × Int × Nat)) (m : Nat) : Q :=
  if tbD tb (m + 1) < 0 then
    -(mq (-(tbD tb (m + 1))).toNat * (mq (tbJ tb (m + 1)) * TU 0 (Umg q m) (pwQ r (m + 1)) +
      pwQ E117 (tbJ tb (m + 1) + 1) * TU 1 (Umg q m) (pwQ r (m + 1))))
  else
    mq (tbD tb (m + 1)).toNat * (hq (tbJ tb (m + 1)) + qhf5) * T1lo q m +
      -(mq (tbD tb (m + 1)).toNat * qhf5 * pwQ eHi3 (tbJ tb (m + 1)) * pwQ r (m + 1))

theorem termTb {r : Q} (hG : R.Le (Gkg q 1) (R.ofQ r)) (hr : Q.Le 0 r) (tb : List (Nat × Int × Nat))
    (m : Nat) (hd : tbD tb (m + 1) ≤ c (m + 1)) :
    R.Le (R.ofQ (hd3 q r tb m)) (termDP (q + 1) c hc m).re := by
  unfold hd3
  by_cases hn : tbD tb (m + 1) < 0
  · rw [if_pos hn]
    exact termNegQ q c hc hG hr m _ _ (hEinv _) (pwQ_nonneg E117_nonneg _) (by omega)
  · rw [if_neg hn]
    exact termPosQ q c hc hG hr m _ (hq_nonneg _) (hE2j _) (by omega)

/-- The lower bounds of the partial sums. -/
def Lw3 (r : Q) (tb : List (Nat × Int × Nat)) (F0 : Q) : Nat → Q
  | 0 => F0
  | N + 1 => if tbD tb (N + 1 + 1) = 0 then Lw3 r tb F0 N else Lw3 r tb F0 N + hd3 q r tb (N + 1)

theorem head_sum3 {r : Q} (hG : R.Le (Gkg q 1) (R.ofQ r)) (hr : Q.Le 0 r) (tb : List (Nat × Int × Nat))
    {F0 : Q} (h0 : R.Le (R.ofQ F0) (termDP (q + 1) c hc 0).re) (N0 : Nat)
    (hlow : ∀ n, 2 ≤ n → n ≤ N0 + 1 → tbD tb n ≤ c n) :
    ∀ N, N ≤ N0 → R.Le (R.ofQ (Lw3 q r tb F0 N)) (dsum (termDP (q + 1) c hc) N).re
  | 0, _ => h0
  | N + 1, h => by
    have ih := head_sum3 hG hr tb h0 N0 hlow N (by omega)
    have hl := hlow (N + 1 + 1) (by omega) (by omega)
    show R.Le (R.ofQ (if tbD tb (N + 1 + 1) = 0 then Lw3 q r tb F0 N else Lw3 q r tb F0 N + hd3 q r tb (N + 1)))
      ((dsum (termDP (q + 1) c hc) N).re + (termDP (q + 1) c hc (N + 1)).re)
    by_cases hz : tbD tb (N + 1 + 1) = 0
    · rw [if_pos hz]
      have ht := termBtE (q + 1) c hc (N + 1) 0 einv_le17 (by omega)
      refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (Lw3 q r tb F0 N))
        (e2 := .add (.const (Lw3 q r tb F0 N)) (.const 0)) fun v => by qrc))
        (R.add_le_add ih (R.le_trans (R.le_of_eqv ?_) ht))
      exact RE.eqv [(TT (LbP (q + 1) (N + 1)) (hlamP (q + 1) (N + 1)) 2).re] (e1 := .const 0)
        (e2 := .mul (.const (-(mq 0 * E117))) (.var 0)) fun v => by qrc
    · rw [if_neg hz]
      exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (Lw3 q r tb F0 N + hd3 q r tb (N + 1)))
        (e2 := .add (.const (Lw3 q r tb F0 N)) (.const (hd3 q r tb (N + 1)))) fun _ => Q.eqv_refl _))
        (R.add_le_add ih (termTb q c hc hG hr tb (N + 1) hl))

/-! ## The tail and the certificate -/

/-- `C = Lw3 N − Kt A r^{N+2}`. -/
def Cc3 (a b : Nat) (tb : List (Nat × Int × Nat)) (F0 : Q) (N : Nat) : Q :=
  Lw3 q (rr a b) tb F0 N + -(Ktg a b * Atg q * pwQ (rr a b) (N + 2))

theorem tail_sum3 {a b : Nat} (hG : R.Le (Gkg q 1) (R.ofQ (rr a b))) (tb : List (Nat × Int × Nat)) {F0 : Q}
    (h0 : R.Le (R.ofQ F0) (termDP (q + 1) c hc 0).re) (N0 : Nat)
    (hlow : ∀ n, 2 ≤ n → n ≤ N0 + 1 → tbD tb n ≤ c n) (h6 : CBd c 6)
    (hU : 90033 * (q + 1) ≤ 100000 * (N0 + 2)) :
    ∀ d, R.Le (R.ofQ (Cc3 q a b tb F0 N0) + R.ofQ (Ktg a b * Atg q) * R.ofQ (pwQ (rr a b) (N0 + d + 2)))
      (dsum (termDP (q + 1) c hc) (N0 + d)).re
  | 0 => by
    have h := head_sum3 q c hc hG (rr_nonneg a b) tb h0 N0 hlow N0 (Nat.le_refl _)
    have e : R.Eqv (R.ofQ (Cc3 q a b tb F0 N0) + R.ofQ (Ktg a b * Atg q) * R.ofQ (pwQ (rr a b) (N0 + 0 + 2)))
        (R.ofQ (Lw3 q (rr a b) tb F0 N0)) := by
      unfold Cc3
      generalize Lw3 q (rr a b) tb F0 N0 = x
      generalize Ktg a b * Atg q = k
      show R.Eqv (R.ofQ (x + -(k * pwQ (rr a b) (N0 + 2))) + R.ofQ k * R.ofQ (pwQ (rr a b) (N0 + 2))) (R.ofQ x)
      generalize pwQ (rr a b) (N0 + 2) = y
      exact RE.eqv [] (e1 := .add (.const (x + -(k * y))) (.mul (.const k) (.const y)))
        (e2 := .const x) fun v => by
          simp only [RE.ev]
          unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den]; push_cast; ring
    exact R.le_trans (R.le_of_eqv e) h
  | d + 1 => by
    have ih := tail_sum3 hG tb h0 N0 hlow h6 hU d
    have hT : R.Le (-(R.ofQ (Atg q) * R.ofQ (pwQ (rr a b) (N0 + d + 2)))) (termDP (q + 1) c hc (N0 + d + 1)).re :=
      tail_termg q c hc hG (rr_nonneg a b) h6 (m := N0 + d + 1) (by omega)
    exact R.le_trans (R.le_of_eqv (tail_keyg a b (Cc3 q a b tb F0 N0) (Atg q) (pwQ (rr a b) (N0 + d + 2))))
      (R.add_le_add ih hT)

/-- **`Re I'(1) ≥ T`** from `c 1 = 1` (through `h0`), `c n ≥ tbD tb n` (`2 ≤ n ≤ N0 + 1`), `|c(n)| ≤ 6n`
  and the rational check `T ≤ Cc3 …`. -/
theorem IvCP'_one_ge3 {a b : Nat} (hG : R.Le (Gkg q 1) (R.ofQ (rr a b))) (tb : List (Nat × Int × Nat)) {F0 : Q}
    (h0 : R.Le (R.ofQ F0) (termDP (q + 1) c hc 0).re) (N0 : Nat)
    (hlow : ∀ n, 2 ≤ n → n ≤ N0 + 1 → tbD tb n ≤ c n) (h6 : CBd c 6)
    (hU : 90033 * (q + 1) ≤ 100000 * (N0 + 2)) {T : Q} (hC : Q.Le T (Cc3 q a b tb F0 N0)) :
    R.Le (R.ofQ T) (IvCP' (q + 1) c hc oneB).re := by
  refine R.le_trans ?_ (R.le_of_eqv (R.eqv_symm (IvCP'_tsum (q + 1) c hc).1))
  refine dLim_re_ge _ N0 fun N hN => ?_
  obtain ⟨d, rfl⟩ : ∃ d, N = N0 + d := ⟨N - N0, by omega⟩
  refine R.le_trans (R.ofQ_le hC) (R.le_trans ?_ (tail_sum3 q c hc hG tb h0 N0 hlow h6 hU d))
  exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (Cc3 q a b tb F0 N0))
    (e2 := .add (.const (Cc3 q a b tb F0 N0)) (.const 0)) fun v => by qrc))
    (R.add_le_add (R.le_refl _) (R.mul_nonneg (R.ofQ_le (Q.mul_nonneg (Ktg_nonneg a b) (Atg_nonneg q)))
      (R.ofQ_le (pwQ_nonneg (rr_nonneg a b) _))))

/-- **`Re Λ'(1) ≥ 2T`** for `Λ = LamP p (−1) c` (`Λ'(1) = 2 I'(1)`). -/
theorem LamPD_one_ge3 {a b : Nat} (hG : R.Le (Gkg q 1) (R.ofQ (rr a b))) (tb : List (Nat × Int × Nat)) {F0 : Q}
    (h0 : R.Le (R.ofQ F0) (termDP (q + 1) c hc 0).re) (N0 : Nat)
    (hlow : ∀ n, 2 ≤ n → n ≤ N0 + 1 → tbD tb n ≤ c n) (h6 : CBd c 6)
    (hU : 90033 * (q + 1) ≤ 100000 * (N0 + 2)) {T : Q} (hC : Q.Le T (Cc3 q a b tb F0 N0)) :
    R.Le (R.ofQ (T + T)) (LamPD (q + 1) (-1) c hc oneB).re := by
  have h := IvCP'_one_ge3 q c hc hG tb h0 N0 hlow h6 hU hC
  exact R.le_trans (R.le_trans (R.le_of_eqv (ofQ_addG _ _)) (R.add_le_add h h))
    (R.le_of_eqv (R.eqv_symm (LamPD_one (q + 1) c hc).1))

end Cert

end Gen

/-! ## The signed coefficient table -/

/-- The finite check at the residues `4i + 1, …, 4i + 4`. -/
abbrev sgnL (p : Nat) (d : Nat → Int) (M i : Nat) : Prop :=
  d (4 * i + 1) ≤ chiP p ((4 * i + 1) % p) * CF.tcBox M (CF.tcTerm (4 * i + 1)) ∧
    d (4 * i + 2) ≤ 0 ∧ d (4 * i + 3) ≤ 0 ∧ d (4 * i + 4) ≤ 0

/-- **The signed table**: `d n ≤ cP p n` for `1 ≤ n ≤ 4I`, from the checks `sgnL p d M i`, `i < I`. -/
theorem hlowG (p : Nat) (d : Nat → Int) (M I : Nat)
    (hMI : ((4 * I : Nat) : Int) < ((M : Int) + 1) * ((M : Int) + 1))
    (hs : ∀ i, i < I → sgnL p d M i) :
    ∀ n, 1 ≤ n → n ≤ 4 * I → d n ≤ cP p n := fun n h1 hn => by
  by_cases h4 : n % 4 = 1
  · have hn' : (n : Int) < ((M : Int) + 1) * ((M : Int) + 1) := by
      generalize ((M : Int) + 1) * ((M : Int) + 1) = S at *; omega
    rw [cP_boxG p M (by omega) hn']
    have h := (hs (n / 4) (by omega)).1
    rwa [show 4 * (n / 4) + 1 = n by omega] at h
  · rw [cP_mod4G p (by omega) h4]
    by_cases h2 : n % 4 = 2
    · have h := (hs (n / 4) (by omega)).2.1
      rwa [show 4 * (n / 4) + 2 = n by omega] at h
    by_cases h3 : n % 4 = 3
    · have h := (hs (n / 4) (by omega)).2.2.1
      rwa [show 4 * (n / 4) + 3 = n by omega] at h
    · have h := (hs (n / 4 - 1) (by omega)).2.2.2
      rwa [show 4 * (n / 4 - 1) + 4 = n by omega] at h

end TDLean.Millennium.BSD.MCx

/-- info: 'TDLean.Millennium.BSD.MCx.termLin' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.termLin

/-- info: 'TDLean.Millennium.BSD.MCx.termTb' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.termTb

/-- info: 'TDLean.Millennium.BSD.MCx.LamPD_one_ge3' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.LamPD_one_ge3

/-- info: 'TDLean.Millennium.BSD.MCx.hlowG' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.MCx.hlowG

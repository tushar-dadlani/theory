/-
  TDLean.Constructive.CxGaussFT -- **the Fourier transform of the Gaussian at integers**:
  `∫_ℝ e^{−πxu²} e^{−2πimu} du = e^{−πm²/x} ∫_ℝ e^{−πxu²} du` for rational `x > 0`, `m ≥ 1`.

  With `a = πx`, `b = m/x`: `e^{−a(u+ib)²} = e^{−au²} e^{−2πimu} e^{ab²}` and `ab² = πm²/x`; the
  imaginary shift (`Cx.gauss_shift`) does the rest.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxFejerPrep
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem decay_cmul (c : Cx) {f : R → Cx} {K : Nat} (hD : TDecay f K) :
    TDecay (fun u => c * f u) (cxM c * K) := fun n u hu =>
  R.le_trans (norm_mul_le_of (norm_le_cxM c)) (R.le_trans (R.mul_le_mul_left'
    (R.ofQ_le (ofInt_nonneg _)) (hD n u hu)) (R.le_of_eqv (RE.eqv [r2 n]
      (e1 := .mul (.const (mq (cxM c))) (.mul (.const (mq K)) (.var 0)))
      (e2 := .mul (.const (mq (cxM c * K))) (.var 0)) fun v => by
        simp only [RE.ev]; generalize v 0 = x; unfold Q.Eqv mq ofInt
        simp only [mul_num, mul_den, Int.natCast_mul]; first | iring | (push_cast; iring))))

section
variable (p' q : Nat)

/-- `x = (p'+1)/(q+1)`. -/
abbrev gx : Q := qr (p' + 1) q
/-- `a = πx`. -/
abbrev ga : R := R.pi * R.ofQ (gx p' q)
/-- `b = m/x = m(q+1)/(p'+1)`. -/
abbrev gb (m : Nat) : Q := mq m * qr (q + 1) p'

theorem gx_gb (m : Nat) : Q.Eqv (gx p' q * gb p' q m) (mq m) := by
  unfold gx gb qr Q.Eqv mq ofInt invSucc; simp only [mul_num, mul_den]; first | iring | (push_cast; iring)

theorem ga_ge : R.Le (R.ofQ (invSucc q)) (ga p' q) := by
  have h1 : Q.Le 1 (mq (p' + 1)) := by
    unfold Q.Le mq ofInt; simp only [show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
    push_cast; omega
  have hx : Q.Le (invSucc q) (gx p' q) :=
    Q.le_trans (Q.le_of_eqv (Q.eqv_symm (one_mul' _))) (Q.mul_le_mul (by unfold Q.Le; decide) h1
      (invSucc_nonneg _) (Q.le_refl _))
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc q))
    (e2 := .mul (.const 1) (.const (invSucc q))) fun v => by qr2)) (rmul_le2
      (R.le_trans (R.ofQ_le (by unfold Q.Le invSucc; decide)) R.one_le_pi) (R.ofQ_le hx)
      (R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) R.two_le_pi) (R.ofQ_le (invSucc_nonneg _)))

theorem ga_norm : R.Le (norm (ofR (ga p' q))) (R.ofQ (mq (4 * (p' + 1)))) := by
  have hx0 : Q.Le 0 (gx p' q) := qr_nonneg _ _
  have hx : Q.Le (gx p' q) (mq (p' + 1)) :=
    Q.le_trans (Q.mul_le_mul_left' (ofInt_nonneg _) (invSucc_le_one q)) (Q.le_of_eqv (by
      unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
        show (1 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)))
  have hpi0 : R.Le (R.ofQ 0) R.pi := R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) R.two_le_pi
  refine R.le_of_eqv_of_le (R.eqv_trans (norm_ofR _) (R.abs_of_nonneg (R.mul_nonneg hpi0
    (R.ofQ_le hx0)))) (R.le_trans (rmul_le2 R.pi_le_four (R.ofQ_le hx) (R.ofQ_le (by
      unfold Q.Le; decide)) (R.ofQ_le hx0)) (R.le_of_eqv (RE.eqv []
        (e1 := .mul (.const 4) (.const (mq (p' + 1)))) (e2 := .const (mq (4 * (p' + 1))))
        fun v => by
          simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den,
            show (4 : Q).num = 4 from rfl, show (4 : Q).den = 1 from rfl, Int.natCast_mul]
          first | iring | (push_cast; iring))))

theorem gb_pos {m : Nat} (hm : 1 ≤ m) : Q.Lt 0 (gb p' q m) := by
  unfold gb qr Q.Lt mq ofInt invSucc; simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl]; push_cast
  have : (0 : Int) < (m : Int) * (q + 1 : Int) := by
    have h1 : (0 : Int) < (m : Int) := by omega
    exact Int.mul_pos h1 (by omega)
  simp only [Int.mul_one, Int.zero_mul]; exact this

end

section
variable (p' q : Nat)

theorem gft_exp (m : Nat) (u : R) :
    Eqv (-(ofR (ga p' q) * ((⟨u, R.ofQ 0⟩ : Cx) * ⟨u, R.ofQ 0⟩)) + c2pi * ofR (-(R.ofQ (mq m) * u)))
      (-ofR (ga p' q * (R.ofQ (gb p' q m) * R.ofQ (gb p' q m))) +
        -(ofR (ga p' q) * ((⟨u, R.ofQ (gb p' q m)⟩ : Cx) * ⟨u, R.ofQ (gb p' q m)⟩))) := by
  have hab : R.Eqv (R.ofQ (gx p' q) * R.ofQ (gb p' q m)) (R.ofQ (mq m)) :=
    R.eqv_trans (RE.eqv [] (e1 := .mul (.const (gx p' q)) (.const (gb p' q m)))
      (e2 := .const (gx p' q * gb p' q m)) fun _ => Q.eqv_refl _) (R.ofQ_eqv (gx_gb p' q m))
  constructor
  · exact RE.eqv [R.pi, u]
      (e1 := .add (.neg (.add (.mul (.mul (.var 0) (.const (gx p' q))) (.add (.mul (.var 1) (.var 1))
          (.neg (.mul (.const 0) (.const 0))))) (.neg (.mul (.const 0) (.add (.mul (.var 1) (.const 0))
          (.mul (.const 0) (.var 1)))))))
        (.add (.mul (.const 0) (.neg (.mul (.const (mq m)) (.var 1))))
          (.neg (.mul (.mul (.const 2) (.var 0)) (.const 0)))))
      (e2 := .add (.neg (.mul (.mul (.var 0) (.const (gx p' q))) (.mul (.const (gb p' q m))
          (.const (gb p' q m)))))
        (.neg (.add (.mul (.mul (.var 0) (.const (gx p' q))) (.add (.mul (.var 1) (.var 1))
          (.neg (.mul (.const (gb p' q m)) (.const (gb p' q m))))))
          (.neg (.mul (.const 0) (.add (.mul (.var 1) (.const (gb p' q m)))
            (.mul (.const (gb p' q m)) (.var 1))))))))
      fun v => by qringc
  · change R.Eqv (-((R.pi * R.ofQ (gx p' q)) * (u * R.ofQ 0 + R.ofQ 0 * u) +
        R.ofQ 0 * (u * u + -(R.ofQ 0 * R.ofQ 0))) +
        (R.ofQ 0 * R.ofQ 0 + R.ofQ 2 * R.pi * -(R.ofQ (mq m) * u)))
      (-(R.ofQ 0) + -((R.pi * R.ofQ (gx p' q)) * (u * R.ofQ (gb p' q m) + R.ofQ (gb p' q m) * u) +
        R.ofQ 0 * (u * u + -(R.ofQ (gb p' q m) * R.ofQ (gb p' q m)))))
    refine R.eqv_trans (RE.eqv [R.pi, u, R.ofQ (gx p' q)]
      (e1 := .add (.neg (.add (.mul (.mul (.var 0) (.var 2)) (.add (.mul (.var 1) (.const 0))
          (.mul (.const 0) (.var 1)))) (.mul (.const 0) (.add (.mul (.var 1) (.var 1))
          (.neg (.mul (.const 0) (.const 0)))))))
        (.add (.mul (.const 0) (.const 0)) (.mul (.mul (.const 2) (.var 0))
          (.neg (.mul (.const (mq m)) (.var 1))))))
      (e2 := .neg (.mul (.mul (.const 2) (.var 0)) (.mul (.const (mq m)) (.var 1)))) fun v => by
        qringc) ?_
    refine R.eqv_trans (R.neg_respects (R.mul_respects (R.eqv_refl _) (R.mul_respects
      (R.eqv_symm hab) (R.eqv_refl u)))) ?_
    exact RE.eqv [R.pi, u, R.ofQ (gx p' q), R.ofQ (gb p' q m)]
      (e1 := .neg (.mul (.mul (.const 2) (.var 0)) (.mul (.mul (.var 2) (.var 3)) (.var 1))))
      (e2 := .add (.neg (.const 0)) (.neg (.add (.mul (.mul (.var 0) (.var 2))
        (.add (.mul (.var 1) (.var 3)) (.mul (.var 3) (.var 1))))
        (.mul (.const 0) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.var 3) (.var 3))))))))
      fun v => by
        simp only [RE.ev]; generalize v 0 = a; generalize v 1 = b; generalize v 2 = c
        generalize v 3 = d; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, mul_num,
          mul_den, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl,
          show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; first | iring | (push_cast; iring)

/-- **The pointwise identity**: `e^{−au²} e(−mu) = e^{−ab²} e^{−a(u+ib)²}`. -/
theorem gft_pt (m : Nat) (u : R) :
    Eqv (gHl (ga p' q) 0 u * ee (-(R.ofQ (mq m) * u)))
      (exp (-ofR (ga p' q * (R.ofQ (gb p' q m) * R.ofQ (gb p' q m)))) *
        gHl (ga p' q) (gb p' q m) u) :=
  eqv_trans (eqv_symm (exp_add _ _)) (eqv_trans (exp_respects (gft_exp p' q m u)) (exp_add _ _))

end

section
variable (p' q : Nat)

theorem gb_le (m : Nat) : Q.Le (gb p' q m) (mq (m * (q + 1))) := by
  unfold gb qr; refine Q.le_trans (Q.mul_le_mul_left' (ofInt_nonneg _)
    (Q.mul_le_mul_left' (ofInt_nonneg _) (invSucc_le_one p'))) (Q.le_of_eqv ?_)
  unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl, Int.natCast_mul]; first | iring | (push_cast; iring)

/-- The constant `e^{−ab²} = e^{−πm²/x}`. -/
abbrev gC (m : Nat) : Cx := exp (-ofR (ga p' q * (R.ofQ (gb p' q m) * R.ofQ (gb p' q m))))

theorem gft_locuc (m : Nat) {hm : 1 ≤ m} :
    LocUC (fun u => gHl (ga p' q) 0 u * ee (-(R.ofQ (mq m) * u)))
      (fun A k => gLip (4 * (p' + 1)) (A + m * (q + 1)) * (cxM (gC p' q m) * (k + 1) + 1)) := by
  have h := locuc_congr (fun u => eqv_symm (gft_pt p' q m u)) (locuc_cmul (gC p' q m)
    (gHl_locuc (ga_norm p' q) (b_abs (gb_pos p' q hm) (gb_le p' q m))))
  exact fun A k x y hx hy hxy => h A k x y hx hy hxy

theorem gft_tdecay (m : Nat) {hm : 1 ≤ m} :
    TDecay (fun u => gHl (ga p' q) 0 u * ee (-(R.ofQ (mq m) * u)))
      (cxM (gC p' q m) * gHK (4 * (p' + 1)) (m * (q + 1)) q) :=
  decay_congr (fun u => eqv_symm (gft_pt p' q m u)) (decay_cmul (gC p' q m)
    (gHl_tdecay (ga_ge p' q) (ga_norm p' q) (b_abs (gb_pos p' q hm) (gb_le p' q m))))

/-- **The Fourier transform of the Gaussian at an integer**:
  `∫_ℝ e^{−πxu²} e^{−2πimu} du = e^{−πm²/x} ∫_ℝ e^{−πxu²} du`. -/
theorem gauss_ft (m : Nat) (hm : 1 ≤ m) {ω : Nat → Nat → Nat} {K : Nat}
    (hU : LocUC (fun u => gHl (ga p' q) 0 u * ee (-(R.ofQ (mq m) * u))) ω)
    (hD : TDecay (fun u => gHl (ga p' q) 0 u * ee (-(R.ofQ (mq m) * u))) K) :
    Eqv (LInt _ hU hD) (gC p' q m * LInt (gHl (ga p' q) 0) (gHl_locuc (ga_norm p' q) (zero_abs_le 0))
      (gHl_tdecay (ga_ge p' q) (ga_norm p' q) (zero_abs_le 0))) := by
  have hbB := gb_le p' q m
  have hb := gb_pos p' q hm
  have hUb := gHl_locuc (ga_norm p' q) (b_abs hb hbB)
  have hDb := gHl_tdecay (ga_ge p' q) (ga_norm p' q) (b_abs hb hbB)
  have hUc := locuc_cmul (gC p' q m) hUb
  have hDc := decay_cmul (gC p' q m) hDb
  have e1 := LInt_congr hU hD hUc hDc (gft_pt p' q m)
  have e2 := LInt_cmul (gC p' q m) hUb hDb hUc hDc
  have sh := gauss_shift (ga_ge p' q) (ga_norm p' q) hb hbB
  exact eqv_trans e1 (eqv_trans e2 (mul_respects (eqv_refl _) sh))

end

end Cx

end TDLean.Constructive

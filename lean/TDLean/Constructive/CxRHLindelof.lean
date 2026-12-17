/-
  TDLean.Constructive.CxRHLindelof -- **W426: RH ⇒ Lindelöf**.

  From the rational heights of `Cx.lind_rat` to every point `1/2 + it`:
  * `Cx.Hz_zetaC`: `H = G·1/(s−1)` is `ζ` wherever both are defined;
  * `Cx.lind_upper`: for `Im s ≥ 9`, read `Im s` to precision `1/(k+1)` with `k` past the derivative modulus of `H`
    on one fixed rectangle, so `|ζ(s)| ≤ |ζ(1/2 + iy₀)| + 1 ≤ C(S+1)^{1/(m+1)}`;
  * `Cx.lind_lower`: `Im s ≤ −9` by conjugation; `Cx.lind_small`: `|Im s| ≤ 21/2` from `|η| ≤ etaB`;
  * **`Cx.rh_lindelof`**: the uniform Riemann hypothesis implies the Lindelöf hypothesis.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxLindRat
import TDLean.Constructive.CxRHMertensHalf
import TDLean.Constructive.CxXiPiece
import TDLean.Constructive.CxBorelCoef
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem Hz_zetaC {y0 : Q} {Sy : Nat} (hy : Q.Le (Q.abs y0) (mq Sy)) {s : Cx} (hreg : Reg (invSucc 3) y0 s)
    (hfar : Far 1 0 0 s) {j S : Nat} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S)))
    (a : Apart s (ofR (R.ofQ 1))) : Eqv (Hz hy s) (zetaC j S s hs hS a) := by
  have eG := Gz_eq (σL := invSucc 3) (j := 3) (Q.le_refl _) (invSucc_nonneg 3)
    (Q.le_trans (invSucc_le_one 3) (by decide)) hy hreg hs hS
  have ek := kern_eq_inv (far_dsq (Nat.le_refl 0) hfar) a
  have ez := zeta1_eq hs hS a
  exact eqv_trans (mul_respects (eqv_trans eG (eqv_symm ez)) ek) (eqv_trans (ru_alg _ _ _)
    (eqv_trans (mul_respects (eqv_refl _) (mul_inv _ _)) (mone_alg _)))

theorem Hz_cross {y0 y1 : Q} {Sy : Nat} (hy0 : Q.Le (Q.abs y0) (mq Sy)) (hy1 : Q.Le (Q.abs y1) (mq Sy)) {p : Cx}
    (h0 : Reg (invSucc 3) y0 p) (h1 : Reg (invSucc 3) y1 p) : Eqv (Hz hy0 p) (Hz hy1 p) := by
  have e := reg_edom (σL := invSucc 3) (j := 3) (Q.le_refl _) (invSucc_nonneg 3)
    (Q.le_trans (invSucc_le_one 3) (by decide)) hy0 h0
  have g0 := Gz_eq (σL := invSucc 3) (j := 3) (Q.le_refl _) (invSucc_nonneg 3)
    (Q.le_trans (invSucc_le_one 3) (by decide)) hy0 h0 e.1 e.2
  have g1 := Gz_eq (σL := invSucc 3) (j := 3) (Q.le_refl _) (invSucc_nonneg 3)
    (Q.le_trans (invSucc_le_one 3) (by decide)) hy1 h1 e.1 e.2
  exact mul_respects (eqv_trans g0 (eqv_symm g1)) (eqv_refl _)

theorem q_lo9 {y : Q} {k : Nat} (h : Q.Le 9 (y + invSucc k)) : Q.Le 8 y := by
  unfold Q.Le invSucc at *; simp only [add_num, add_den, show (9 : Q).num = 9 from rfl, show (9 : Q).den = 1 from rfl,
    show (8 : Q).num = 8 from rfl, show (8 : Q).den = 1 from rfl] at *; push_cast at *
  have := y.den_pos
  have h2 := Int.mul_nonneg (Int.natCast_nonneg y.den) (Int.natCast_nonneg k)
  have hk : ((k : Int) + 1) * ((y.den : Int) * 8) ≤ ((k : Int) + 1) * y.num := by
    have eL : ((k : Int) + 1) * ((y.den : Int) * 8) = 8 * ((y.den : Int) * (k : Int)) + 8 * (y.den : Int) := by iring
    have eR : ((k : Int) + 1) * y.num = (k : Int) * y.num + y.num := by iring
    rw [eL, eR]; iring_nf at h; omega
  have h4 := Int.le_of_mul_le_mul_left hk (by omega)
  omega

theorem exp_eps_succ (ε : Q) (h0 : Q.Le 0 ε) (h1 : Q.Le ε 1) (S : Nat) :
    R.Le (R.exp (R.ofQ ε * R.lnat (S + 1))) (R.ofQ 2 * R.exp (R.ofQ ε * R.lnat S)) := by
  have l : R.Le (R.lnat (S + 1)) (R.lnat 1 + R.lnat S) :=
    R.le_trans (R.lnat_le (show S + 1 ≤ (1 + 1) * (S + 1) - 1 by omega)) (R.le_of_eqv (R.eqv_symm (lnat_add 1 S)))
  have l1 := R.lnat_nonneg 1
  refine R.le_trans (R.exp_mono (R.le_trans (R.mul_le_mul_left' (R.ofQ_le h0) l) ?_)) (R.le_trans (R.le_of_eqv
    (R.exp_add _ _)) (R.mul_le_mul_nonneg (R.le_of_eqv (R.eqv_trans (R.exp_lnat 1) (R.ofQ_eqv (by
      unfold Q.Eqv mq ofInt; decide)))) (R.exp_nonneg _)))
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.lnat 1, R.lnat S] (e1 := .mul (.const ε) (.add (.var 0) (.var 1)))
    (e2 := .add (.mul (.const ε) (.var 0)) (.mul (.const ε) (.var 1))) fun v => by qr2))
    (R.add_le_add (R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le h1) l1) (R.le_of_eqv (RE.eqv [R.lnat 1]
      (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qr2))) (R.le_refl _))

theorem q_up {y : Q} {k S : Nat} (h : Q.Le (y + -invSucc k) (mq S)) (h0 : Q.Le 0 y) : Q.Le (Q.abs y) (mq (S + 1)) := by
  refine Q.le_trans (Q.le_of_eqv (Q.abs_of_nonneg h0)) (Q.le_trans (Q.le_of_eqv (show Q.Eqv y ((y + -invSucc k) + invSucc k)
    by unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring))
    (Q.le_trans (Q.add_le_add h (invSucc_le_one k)) (Q.le_of_eqv ?_)))
  unfold Q.Eqv mq ofInt; simp only [add_num, add_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
  push_cast; iring

theorem q_lo_shift {a b e : Q} (h : Q.Le (a + -invSucc 1) (b + e)) (he : Q.Le e (invSucc 1)) : Q.Le (a + -1) b := by
  refine Q.le_trans (Q.le_of_eqv (show Q.Eqv (a + -1) ((a + -invSucc 1) + -invSucc 1) by
    unfold Q.Eqv invSucc; simp only [add_num, add_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; iring))
    (Q.le_trans (Q.add_le_add (Q.le_trans h (Q.add_le_add (Q.le_refl b) he)) (Q.le_refl _)) (Q.le_of_eqv ?_))
  unfold Q.Eqv invSucc; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring

theorem q_hi_shift {a b e : Q} (h : Q.Le (b + -e) (a + invSucc 1)) (he : Q.Le e (invSucc 1)) : Q.Le b (a + 1) := by
  refine Q.le_trans (Q.le_of_eqv (show Q.Eqv b ((b + -e) + e) by
    unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring))
    (Q.le_trans (Q.add_le_add h he) (Q.le_of_eqv ?_))
  unfold Q.Eqv invSucc; simp only [add_num, add_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
  push_cast; iring

theorem sub_add_back (A Z : Cx) : Eqv A ((A + -Z) + Z) :=
  ⟨RE.eqv [A.re, Z.re] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by qr2,
   RE.eqv [A.im, Z.im] (e1 := .var 0) (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 1)) fun v => by qr2⟩

theorem q_y1lo (y : Q) : Q.Le (y + -1) (y + -invSucc 1) :=
  Q.add_le_add (Q.le_refl y) (by decide)

theorem q_y1hi (y : Q) : Q.Le (y + invSucc 1) (y + 1) :=
  Q.add_le_add (Q.le_refl y) (by decide)

/-- **Above height `9`**: `|ζ(1/2 + it)| ≤ C (S+1)^{1/(m+1)}` under a uniformly zero-free half-plane `Re s > 1/2`. -/
theorem lind_upper (hz : ZeroFreeHalfPlaneU (R.ofQ (invSucc 1))) (m : Nat) :
    ∃ C : Nat, ∀ (j S : Nat) (s : Cx) (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S)))
      (a : Apart s (ofR (R.ofQ 1))), R.Eqv s.re (R.ofQ (invSucc 1)) → R.Le (R.ofQ 9) s.im →
      R.Le (norm (zetaC j S s hs hS a)) (R.ofQ (mq C) * R.exp (R.ofQ (invSucc m) * R.lnat S)) := by
  obtain ⟨K, hK⟩ := lind_rat hz m
  refine ⟨2 * K + 1, fun j S s hs hS a hre him => ?_⟩
  have hIm : R.Le s.im (R.ofQ (mq S)) := R.le_trans (R.le_abs_self' _) (R.le_trans (abs_im_le s) hS)
  -- the coarse centre `y₁`
  have ey1 := R.abs_sub_seq s.im 1
  generalize s.im.seq 1 = y1 at ey1
  have hy18 : Q.Le 8 y1 := q_lo9 (R.ofQ_le_reflect (R.le_trans him (hi_of_absQ ey1)))
  have hy1S : Q.Le (Q.abs y1) (mq (S + 1)) :=
    q_up (R.ofQ_le_reflect (R.le_trans (lo_of_absQ ey1) hIm)) (Q.le_trans (by decide) hy18)
  obtain ⟨b0, b1, b2⟩ := q_abs_y hy1S hy18
  have hBd : (lRct y1 (invSucc 3) (invSucc_nonneg 3)).Bd (S + 1 + 1) :=
    ⟨Q.le_trans (by decide : Q.Le (Q.abs (invSucc 3)) 1) (one_le_mq_succ' _),
     Q.le_trans (by decide : Q.Le (Q.abs (invSucc 1 + invSucc 3)) 1) (one_le_mq_succ' _), b1, b2⟩
  obtain ⟨G, ω, B, B', hd, hb, hb'⟩ := holo_Hz hy1S hy18 (invSucc_nonneg 3) (Q.le_refl _) hBd
  -- the fine centre `y₀`
  have ey0 := R.abs_sub_seq s.im (ω 0 + B' + 1)
  generalize s.im.seq (ω 0 + B' + 1) = y0 at ey0
  have hy08 : Q.Le 8 y0 := q_lo9 (R.ofQ_le_reflect (R.le_trans him (hi_of_absQ ey0)))
  have hy0S : Q.Le (Q.abs y0) (mq (S + 1)) :=
    q_up (R.ofQ_le_reflect (R.le_trans (lo_of_absQ ey0) hIm)) (Q.le_trans (by decide) hy08)
  have hK' := hK (S + 1) y0 hy0S hy08
  -- `p = 1/2 + iy₀` and `s` lie in the rectangle at `y₁`
  have q1 : Q.Le (y1 + -invSucc 1) (y0 + invSucc (ω 0 + B' + 1)) :=
    R.ofQ_le_reflect (R.le_trans (lo_of_absQ ey1) (hi_of_absQ ey0))
  have q2 : Q.Le (y0 + -invSucc (ω 0 + B' + 1)) (y1 + invSucc 1) :=
    R.ofQ_le_reflect (R.le_trans (lo_of_absQ ey0) (hi_of_absQ ey1))
  have hk1 : Q.Le (invSucc (ω 0 + B' + 1)) (invSucc 1) := invSucc_anti (by omega)
  have hp : (lRct y1 (invSucc 3) (invSucc_nonneg 3)).In (ctr (invSucc 1) y0) :=
    ⟨⟨R.ofQ_le (show Q.Le (invSucc 3) (invSucc 1) by decide),
      R.ofQ_le (show Q.Le (invSucc 1) (invSucc 1 + invSucc 3) by decide)⟩,
     R.ofQ_le (q_lo_shift q1 hk1), R.ofQ_le (q_hi_shift q2 hk1)⟩
  have hre0 : R.Le (R.abs (s.re + -R.ofQ (invSucc 1))) (R.ofQ 0) :=
    R.le_of_eqv (R.eqv_trans (R.abs_respects (R.eqv_trans (R.add_respects hre (R.eqv_refl _)) (R.sub_self_eqv _)))
      R.abs_zero_eqv)
  have hs1 : (lRct y1 (invSucc 3) (invSucc_nonneg 3)).In s :=
    ⟨⟨R.le_trans (R.ofQ_le (show Q.Le (invSucc 3) (invSucc 1) by decide)) (R.le_of_eqv (R.eqv_symm hre)),
      R.le_trans (R.le_of_eqv hre) (R.ofQ_le (show Q.Le (invSucc 1) (invSucc 1 + invSucc 3) by decide))⟩,
     R.le_trans (R.ofQ_le (q_y1lo y1)) (lo_of_absQ ey1), R.le_trans (hi_of_absQ ey1) (R.ofQ_le (q_y1hi y1))⟩
  have e_sh : Eqv s (ctr (invSucc 1) y0 + (s + -ctr (invSucc 1) y0)) :=
    ⟨RE.eqv [s.re, R.ofQ (invSucc 1)] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) fun v => by qr2,
     RE.eqv [s.im, R.ofQ y0] (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) fun v => by qr2⟩
  have hph := Rct.In_respects e_sh hs1
  have hnh : R.Le (norm (s + -ctr (invSucc 1) y0)) (R.ofQ (invSucc (ω 0 + B' + 1))) :=
    R.le_trans (R.add_le_add hre0 ey0) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 0) (.const (invSucc (ω 0 + B' + 1))))
      (e2 := .const (invSucc (ω 0 + B' + 1))) fun _ => by qr2))
  have d := hd 0 (ctr (invSucc 1) y0) (s + -ctr (invSucc 1) y0) hp hph
    (R.le_trans hnh (R.ofQ_le (invSucc_anti (by omega))))
  have hG := hb' (ctr (invSucc 1) y0) hp
  have hdiff : R.Le (norm (Hz hy1S (ctr (invSucc 1) y0 + (s + -ctr (invSucc 1) y0)) + -Hz hy1S (ctr (invSucc 1) y0)))
      (R.ofQ 1) := by
    refine R.le_trans (R.le_of_eqv (norm_respects (show Eqv _
        ((Hz hy1S (ctr (invSucc 1) y0 + (s + -ctr (invSucc 1) y0)) + -Hz hy1S (ctr (invSucc 1) y0) +
          -(G (ctr (invSucc 1) y0) hp * (s + -ctr (invSucc 1) y0))) + G (ctr (invSucc 1) y0) hp * (s + -ctr (invSucc 1) y0))
      from sub_add_back _ _))) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add d
        (R.le_trans (norm_mul_le _ _) (R.mul_le_mul_nonneg hG (norm_nonneg _)))) ?_))
    have hn0 := norm_nonneg (s + -ctr (invSucc 1) y0)
    refine R.le_trans (R.le_of_eqv (RE.eqv [norm (s + -ctr (invSucc 1) y0)]
      (e1 := .add (.mul (.const (invSucc 0)) (.var 0)) (.mul (.const (mq B')) (.var 0)))
      (e2 := .mul (.const (mq (B' + 1))) (.var 0)) fun v => by qrp)) (R.le_trans (R.mul_le_mul_left'
        (R.ofQ_le (ofInt_nonneg _)) hnh) (R.le_trans (R.le_of_eqv (ofQ_mulE _ _)) (R.ofQ_le ?_)))
    unfold Q.Le mq ofInt invSucc; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl,
      show (1 : Q).den = 1 from rfl]; push_cast; omega
  have hreg1 := lrct_reg (invSucc_nonneg 3) (Q.le_refl _) hs1
  have hfar := far_one (R.le_trans (R.ofQ_le (show Q.Le 7 9 by decide)) him)
  have hreg0 : Reg (invSucc 3) y0 (ctr (invSucc 1) y0) :=
    ⟨R.ofQ_le (by decide), R.ofQ_le (by decide), R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects
      (R.sub_self_eqv _)) R.abs_zero_eqv)) (R.ofQ_le (by decide))⟩
  have hc := Hz_cross hy0S hy1S hreg0 (lrct_reg (invSucc_nonneg 3) (Q.le_refl _) hp)
  have hn : R.Le (norm (zetaC j S s hs hS a)) (norm (Hz hy0S (ctr (invSucc 1) y0)) + R.ofQ 1) := by
    refine R.le_trans (R.le_of_eqv (norm_respects (eqv_trans (eqv_symm (Hz_zetaC hy1S hreg1 hfar hs hS a))
      (Hz_respects hy1S e_sh)))) ?_
    refine R.le_trans (R.le_of_eqv (norm_respects (show Eqv _ (Hz hy1S (ctr (invSucc 1) y0) +
        (Hz hy1S (ctr (invSucc 1) y0 + (s + -ctr (invSucc 1) y0)) + -Hz hy1S (ctr (invSucc 1) y0))) from
      ⟨RE.eqv [(Hz hy1S (ctr (invSucc 1) y0 + (s + -ctr (invSucc 1) y0))).re, (Hz hy1S (ctr (invSucc 1) y0)).re]
        (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) fun v => by qr2,
       RE.eqv [(Hz hy1S (ctr (invSucc 1) y0 + (s + -ctr (invSucc 1) y0))).im, (Hz hy1S (ctr (invSucc 1) y0)).im]
        (e1 := .var 0) (e2 := .add (.var 1) (.add (.var 0) (.neg (.var 1)))) fun v => by qr2⟩)))
      (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_of_eqv (norm_respects (eqv_symm hc))) hdiff))
  have hEs := exp_eps_succ (invSucc m) (invSucc_nonneg m) (invSucc_le_one m) S
  have hE1 := exp_ge_one (R.mul_nonneg (R.ofQ_le (invSucc_nonneg m)) (R.lnat_nonneg S))
  refine R.le_trans hn (R.le_trans (R.add_le_add (R.le_trans hK' (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hEs))
    hE1) (R.le_of_eqv ?_))
  exact RE.eqv [R.exp (R.ofQ (invSucc m) * R.lnat S)]
    (e1 := .add (.mul (.const (mq K)) (.mul (.const 2) (.var 0))) (.var 0))
    (e2 := .mul (.const (mq (2 * K + 1))) (.var 0)) fun v => by qrp

/-- **Below height `−9`**, by conjugation. -/
theorem lind_lower (hz : ZeroFreeHalfPlaneU (R.ofQ (invSucc 1))) (m : Nat) :
    ∃ C : Nat, ∀ (j S : Nat) (s : Cx) (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S)))
      (a : Apart s (ofR (R.ofQ 1))), R.Eqv s.re (R.ofQ (invSucc 1)) → R.Le s.im (R.ofQ (-9)) →
      R.Le (norm (zetaC j S s hs hS a)) (R.ofQ (mq C) * R.exp (R.ofQ (invSucc m) * R.lnat S)) := by
  obtain ⟨C, hC⟩ := lind_upper hz m
  refine ⟨C, fun j S s hs hS a hre him => ?_⟩
  have hs' : ZStrip j (conj s) := hs
  have hS' : R.Le (norm (conj s)) (R.ofQ (mq S)) := R.le_trans (R.le_of_eqv (cj_norm s)) hS
  have en : R.Eqv (norm (s + -ofR (R.ofQ 1))) (norm (conj s + -ofR (R.ofQ 1))) :=
    R.eqv_trans (R.eqv_symm (cj_norm _)) (norm_respects (cj_sub1 s))
  let a' : Apart (conj s) (ofR (R.ofQ 1)) := ⟨a.k, R.le_trans a.bound (R.le_of_eqv en)⟩
  have him' : R.Le (R.ofQ 9) (conj s).im := R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 9)
    (e2 := .neg (.const (-9))) fun _ => by simp only [RE.ev]; decide)) (R.neg_le_neg him)
  have b := hC j S (conj s) hs' hS' a' hre him'
  -- `conj ζ(s) = ζ(s̄)`
  have hinv : Eqv (conj (inv (s + -ofR (R.ofQ 1)) a)) (inv (conj s + -ofR (R.ofQ 1)) a') := by
    refine inv_unique ?_ (mul_inv _ a')
    exact eqv_trans (mul_respects (eqv_symm (cj_sub1 s)) (eqv_refl _)) (eqv_trans (eqv_symm (cj_mul _ _))
      (eqv_trans (cj_respects (mul_inv _ a)) (cj_ofR _)))
  have hz' : Eqv (conj (zetaC j S s hs hS a)) (zetaC j S (conj s) hs' hS' a') :=
    eqv_trans (cj_add _ _) (add_respects hinv (eta_conj hs hS hs' hS'))
  exact R.le_trans (R.le_of_eqv (R.eqv_trans (R.eqv_symm (cj_norm _)) (norm_respects hz'))) b

/-- **Near the real axis**: `|ζ(1/2 + it)| ≤ 4 + etaB(1, 12)` for `|t| ≤ 11`. -/
theorem lind_small {j S : Nat} {s : Cx} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S)))
    (a : Apart s (ofR (R.ofQ 1))) (hre : R.Eqv s.re (R.ofQ (invSucc 1))) (him : R.Le (R.abs s.im) (R.ofQ 11)) :
    R.Le (norm (zetaC j S s hs hS a)) (R.ofQ (mq (4 + etaB 1 12))) := by
  have h1 : ZStrip 1 s := R.le_of_eqv (R.eqv_symm hre)
  have hre' : R.Le (R.abs s.re) (R.ofQ (invSucc 1)) :=
    R.le_of_eqv (R.eqv_trans (R.abs_respects hre) (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg 1))))
  have h12 : R.Le (norm s) (R.ofQ (mq 12)) := R.le_trans (R.add_le_add hre' him) (R.le_of_eqv_of_le
    (RE.eqv [] (e1 := .add (.const (invSucc 1)) (.const 11)) (e2 := .const (invSucc 1 + 11)) fun _ => Q.eqv_refl _)
    (R.ofQ_le (by unfold Q.Le invSucc mq ofInt; decide)))
  -- `|s − 1| ≥ 1/2`
  have hd : R.Le (R.ofQ (invSucc 1)) (norm (s + -ofR (R.ofQ 1))) := by
    refine R.le_trans ?_ (R.le_trans (R.neg_le_abs _) (abs_re_le _))
    show R.Le _ (-(s.re + -R.ofQ 1))
    exact R.le_of_eqv (R.eqv_symm (R.eqv_trans (R.neg_respects (R.add_respects hre (R.eqv_refl _)))
      (RE.eqv [] (e1 := .neg (.add (.const (invSucc 1)) (.neg (.const 1)))) (e2 := .const (invSucc 1)) fun _ => by
        simp only [RE.ev]; unfold Q.Eqv invSucc; decide)))
  have hi : R.Le (norm (inv (s + -ofR (R.ofQ 1)) a)) (R.ofQ 4) := by
    refine R.le_cancel hd (R.le_trans (norm_mul_inv_le2 _ a) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 2)
      (e2 := .mul (.const (invSucc 1)) (.const 4)) fun _ => by simp only [RE.ev]; unfold Q.Eqv invSucc; decide))
      (R.mul_le_mul_nonneg hd (R.ofQ_le (by decide)))))
  have e : Eqv (zetaC j S s hs hS a) (zetaC 1 12 s h1 h12 a) := zetaC_eqv2 (eqv_refl _) hs hS a h1 h12 a
  refine R.le_trans (R.le_of_eqv (norm_respects e)) (R.le_trans (norm_add_le _ _) (R.le_trans
    (R.add_le_add hi (eta_norm_le h1 h12)) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 4) (.const (mq (etaB 1 12))))
      (e2 := .const (mq (4 + etaB 1 12))) fun _ => by
        simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, show (4 : Q).num = 4 from rfl,
          show (4 : Q).den = 1 from rfl]; push_cast; iring))))

/-- **The Riemann hypothesis (uniform form) implies the Lindelöf hypothesis.** -/
theorem rh_lindelof (h : RiemannHypothesisU) : Lindelof := fun m => by
  have hz := rhU_zfhpU h
  obtain ⟨C1, h1⟩ := lind_upper hz m
  obtain ⟨C2, h2⟩ := lind_lower hz m
  refine ⟨C1 + C2 + (4 + etaB 1 12), fun j S s hs hS a hre => ?_⟩
  have hE1 := exp_ge_one (R.mul_nonneg (R.ofQ_le (invSucc_nonneg m)) (R.lnat_nonneg S))
  have hE0 := R.le_trans (R.ofQ_le (by decide : Q.Le 0 1)) hE1
  refine R.le_trans ?_ (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_of_eqv (R.eqv_symm (rpow_eqv _ S))))
  have mono : ∀ {c : Nat}, c ≤ C1 + C2 + (4 + etaB 1 12) →
      R.Le (R.ofQ (mq c) * R.exp (R.ofQ (invSucc m) * R.lnat S))
        (R.ofQ (mq (C1 + C2 + (4 + etaB 1 12))) * R.exp (R.ofQ (invSucc m) * R.lnat S)) :=
    fun hc => mq_mono_mul hc hE0
  have ey := R.abs_sub_seq s.im 1
  generalize s.im.seq 1 = y at ey
  rcases q_le_total 10 y with hy | hy
  · have him : R.Le (R.ofQ 9) s.im := R.le_trans (R.ofQ_le (Q.le_trans (by decide : Q.Le 9 (10 + -invSucc 1))
      (Q.add_le_add hy (Q.le_refl _)))) (lo_of_absQ ey)
    exact R.le_trans (h1 j S s hs hS a hre him) (mono (by omega))
  rcases q_le_total y (-10) with hy' | hy'
  · have him : R.Le s.im (R.ofQ (-9)) := R.le_trans (hi_of_absQ ey) (R.ofQ_le (Q.le_trans
      (Q.add_le_add hy' (Q.le_refl _)) (by decide : Q.Le (-10 + invSucc 1) (-9))))
    exact R.le_trans (h2 j S s hs hS a hre him) (mono (by omega))
  · have him : R.Le (R.abs s.im) (R.ofQ 11) := by
      refine R.abs_le_of_both (R.le_trans (hi_of_absQ ey) (R.ofQ_le (Q.le_trans (Q.add_le_add hy (Q.le_refl _))
        (by decide : Q.Le (10 + invSucc 1) 11)))) ?_
      refine R.le_trans (R.neg_le_neg (R.le_trans (R.ofQ_le (Q.add_le_add hy' (Q.le_refl (-invSucc 1)))) (lo_of_absQ ey)))
        (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (-10 + -invSucc 1))) (e2 := .const (10 + invSucc 1))
          fun _ => by simp only [RE.ev]; unfold Q.Eqv invSucc; decide)) (R.ofQ_le (by decide)))
    refine R.le_trans (lind_small hs hS a hre him) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .const (mq (4 + etaB 1 12))) (e2 := .mul (.const (mq (4 + etaB 1 12))) (.const 1)) fun _ => by qr2))
      (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hE1) (mono (by omega))))

end Cx

end TDLean.Constructive

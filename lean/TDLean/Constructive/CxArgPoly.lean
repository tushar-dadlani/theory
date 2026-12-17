/-
  TDLean.Constructive.CxArgPoly -- **the argument of a polynomial along a horizontal segment**.

  * **A half-plane for each root** (`Cx.root_rot`): if `‖x − z‖ ≥ 1/(K+1)` along the segment
    `[a, b] + iy`, a rotation `u ∈ {±1, ±i}`, decided on rational approximations of `z`, has
    `Re(u(x − z)) ≥ 1/(16K+16)` there -- `z` below or above the line (`u = ∓i`), or beyond an end
    (`u = ±1`); `z` near the segment contradicts the distance;
  * so each root contributes at most `π` (`Cx.root_arg`, by `Cx.arg_half_im`);
  * **`P'/P = Σⱼ 1/(x − zⱼ)` along the segment** (`Cx.poly_path_eq`, from `Cx.pfactor_logder_inv`), and
    **the argument of a monic polynomial of degree `n` changes by at most `n π`** (`Cx.poly_arg`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxArgRatio
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Linear bounds in units of `e` -/

theorem lowA {x : R} {q y e : Q} (j : Nat) (he : Q.Le 0 e) (hx : R.Le x (R.ofQ q + R.ofQ e))
    (h : Q.Le (q + mq (j + 2) * e) y) : R.Le (R.ofQ e) (R.ofQ y + -x) :=
  R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const e) (e2 := .add (.const e) (.const 0)) fun v => by qringc))
    (R.add_le_add (R.le_refl _) (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg j) he))))
    (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const e) (.const (mq j * e)))
      (e2 := .add (.const (q + mq (j + 2) * e)) (.neg (.add (.const q) (.const e)))) fun v => by qringc))
      (R.add_le_add (R.ofQ_le h) (R.neg_le_neg hx)))

theorem lowB {x : R} {q y e : Q} (j : Nat) (he : Q.Le 0 e) (hx : R.Le (R.ofQ q + -R.ofQ e) x)
    (h : Q.Le (y + mq (j + 2) * e) q) : R.Le (R.ofQ e) (x + -R.ofQ y) :=
  R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const e) (e2 := .add (.const e) (.const 0)) fun v => by qringc))
    (R.add_le_add (R.le_refl _) (R.ofQ_le (Q.mul_nonneg (ofInt_nonneg j) he))))
    (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const e) (.const (mq j * e)))
      (e2 := .add (.add (.const (y + mq (j + 2) * e)) (.neg (.const e))) (.neg (.const y))) fun v => by qringc))
      (R.add_le_add (R.le_trans (R.add_le_add (R.ofQ_le h) (R.le_refl _)) hx) (R.le_refl _)))

theorem lt_shift {q b r : Q} (h : Q.Lt q (b + r)) : Q.Le (q + -r) b :=
  R.ofQ_le_reflect (R.le_trans (R.le_of_eqv (ofQ_sub _ _)) (R.le_trans (R.add_le_add (R.ofQ_le (Q.le_of_lt h))
    (R.le_refl _)) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (b + r)) (.neg (.const r))) (e2 := .const b)
      fun v => by qringc))))

theorem eK16 (K : Nat) : Q.Eqv (invSucc K) (mq 16 * invSucc (16 * K + 15)) := by
  unfold Q.Eqv invSucc mq ofInt; simp only [mul_num, mul_den]; first | iring | (push_cast; iring)

theorem not_16_14 (K : Nat) : ¬ Q.Le (invSucc K)
    ((mq 4 * invSucc (16 * K + 15) + invSucc (16 * K + 15)) + (mq 8 * invSucc (16 * K + 15) + invSucc (16 * K + 15))) := by
  intro h
  have h1 : Q.Le (mq 16 * invSucc (16 * K + 15)) (mq 14 * invSucc (16 * K + 15)) :=
    Q.le_of_eqv_of_le (eK16 K) (Q.le_trans h (Q.le_of_eqv_of_le (show Q.Eqv (mq 14 * invSucc (16 * K + 15))
      ((mq 4 * invSucc (16 * K + 15) + invSucc (16 * K + 15)) + (mq 8 * invSucc (16 * K + 15) + invSucc (16 * K + 15))) by
        unfold Q.Eqv invSucc mq ofInt; simp only [mul_num, mul_den, add_num, add_den]; first | iring | (push_cast; iring)) (Q.le_refl _)))
  unfold Q.Le invSucc mq ofInt at h1; simp only [mul_num, mul_den] at h1; push_cast at h1; omega

/-- The rotations `±1, ±i`. -/
theorem norm_cI_neg : R.Le (norm (-cI)) (R.ofQ (mq 1)) :=
  R.le_trans (R.le_of_eqv (norm_neg _)) (R.le_trans norm_cI_le (R.ofQ_le (by unfold Q.Le mq ofInt; decide)))

theorem norm_cI_one : R.Le (norm cI) (R.ofQ (mq 1)) := R.le_trans norm_cI_le (R.ofQ_le (by unfold Q.Le mq ofInt; decide))

theorem norm_one_neg : R.Le (norm (-ofR (R.ofQ 1))) (R.ofQ (mq 1)) := R.le_trans (R.le_of_eqv (norm_neg _)) one_le_mq1

/-- **A half-plane for each root**: a rotation `u ∈ {±1, ±i}` with `Re(u(x − z)) ≥ 1/(16K+16)` along the
  segment, if `‖x − z‖ ≥ 1/(K+1)` there. -/
def root_rot {z : Cx} {y a b : Q} {K : Nat} (hab : Q.Le a b)
    (hd : ∀ t, R.Le (R.ofQ (invSucc K)) (norm (hp y a b t + -z))) :
    {u : Cx // R.Le (norm u) (R.ofQ (mq 1)) ∧
      ∀ t, R.Le (R.ofQ (invSucc (16 * K + 15))) (u * (hp y a b t + -z)).re} :=
  have he := invSucc_nonneg (16 * K + 15)
  have yl := R.lower_seq z.im (16 * K + 15)
  have yu := R.upper_seq z.im (16 * K + 15)
  have xl := R.lower_seq z.re (16 * K + 15)
  have xu := R.upper_seq z.re (16 * K + 15)
  match (inferInstance : Decidable (Q.Le (z.im.seq (16 * K + 15) + mq 8 * invSucc (16 * K + 15)) y)) with
  | isTrue hA => ⟨-cI, norm_cI_neg, fun t => R.le_trans (lowA 6 he yu hA) (R.le_of_eqv (RE.eqv
      [(hp y a b t + -z).re, (hp y a b t + -z).im] (e1 := .var 1)
      (e2 := .add (.mul (.neg (.const 0)) (.var 0)) (.neg (.mul (.neg (.const 1)) (.var 1)))) fun v => by qringc))⟩
  | isFalse nA =>
    match (inferInstance : Decidable (Q.Le (y + mq 8 * invSucc (16 * K + 15)) (z.im.seq (16 * K + 15)))) with
    | isTrue hB => ⟨cI, norm_cI_one, fun t => R.le_trans (lowB 6 he yl hB) (R.le_of_eqv (RE.eqv
        [(hp y a b t + -z).re, z.im] (e1 := .add (.var 1) (.neg (.const y)))
        (e2 := .add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.add (.const y) (.neg (.var 1))))))
        fun v => by qringc))⟩
    | isFalse nB =>
      match (inferInstance : Decidable (Q.Le (z.re.seq (16 * K + 15) + mq 4 * invSucc (16 * K + 15)) a)) with
      | isTrue h1 => ⟨ofR (R.ofQ 1), one_le_mq1, fun t => R.le_trans (lowA 2 he xu h1) (R.le_trans
          (R.add_le_add (R.clampQ_lo _ _ t) (R.le_refl _)) (R.le_of_eqv (RE.eqv [R.clampQ a b t, z.re, (hp y a b t + -z).im]
            (e1 := .add (.var 0) (.neg (.var 1)))
            (e2 := .add (.mul (.const 1) (.add (.var 0) (.neg (.var 1)))) (.neg (.mul (.const 0) (.var 2)))) fun v => by qringc)))⟩
      | isFalse n1 =>
        match (inferInstance : Decidable (Q.Le (b + mq 4 * invSucc (16 * K + 15)) (z.re.seq (16 * K + 15)))) with
        | isTrue h2 => ⟨-ofR (R.ofQ 1), norm_one_neg, fun t => R.le_trans (lowB 2 he xl h2) (R.le_trans
            (R.add_le_add (R.le_refl _) (R.neg_le_neg (R.clampQ_hi hab t))) (R.le_of_eqv (RE.eqv
              [R.clampQ a b t, z.re, (hp y a b t + -z).im] (e1 := .add (.var 1) (.neg (.var 0)))
              (e2 := .add (.mul (.neg (.const 1)) (.add (.var 0) (.neg (.var 1)))) (.neg (.mul (.neg (.const 0)) (.var 2))))
              fun v => by qringc)))⟩
        | isFalse n2 => False.elim (by
            have cin := Q.clampR_in (q := z.re.seq (16 * K + 15)) hab
            have cn := Q.clampR_near (ρ := mq 4 * invSucc (16 * K + 15)) (Q.mul_nonneg (ofInt_nonneg 4) he)
              (Q.le_of_lt (Q.lt_of_not_le n1)) (lt_shift (Q.lt_of_not_le n2))
            have hre := edge_close cn.1 cn.2 xl xu
            have him := edge_close (lt_shift (Q.lt_of_not_le nB)) (Q.le_of_lt (Q.lt_of_not_le nA)) yl yu
            have h := hd (R.ofQ (Q.clampR a b (z.re.seq (16 * K + 15))))
            change R.Le _ (R.abs (R.clampQ a b (R.ofQ (Q.clampR a b (z.re.seq (16 * K + 15)))) + -z.re) +
              R.abs (R.ofQ y + -z.im)) at h
            exact not_16_14 K (R.ofQ_le_reflect (R.le_trans h (R.le_trans (R.add_le_add (R.le_trans (R.le_of_eqv
              (R.abs_respects (R.add_respects (clamp_self cin.1 cin.2) (R.eqv_refl _)))) hre) him)
                (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq 4 * invSucc (16 * K + 15) + invSucc (16 * K + 15)))
                  (.const (mq 8 * invSucc (16 * K + 15) + invSucc (16 * K + 15))))
                  (e2 := .const ((mq 4 * invSucc (16 * K + 15) + invSucc (16 * K + 15)) +
                    (mq 8 * invSucc (16 * K + 15) + invSucc (16 * K + 15)))) fun _ => Q.eqv_refl _))))))

/-! ## One root -/

theorem hp_shift_deriv (y a b : Q) (z : Cx) (ω : Nat → Nat) :
    HasDerivI (fun t => hp y a b t + -z) (fun _ => ofR (R.ofQ 1)) a b ω := by
  intro k t t' hat htt htb _
  refine R.le_trans (R.le_of_eqv (norm_zero_eqv ?_)) (R.mul_nonneg (R.ofQ_le (invSucc_nonneg _)) (R.abs_nonneg _))
  exact eqv_trans (add_respects (add_respects (add_respects (eqv_symm (hp_step y t t' hat htt htb)) (eqv_refl _))
    (eqv_refl _)) (eqv_refl _)) (sideA _ _ _)

theorem hp_shift_lip (y a b : Q) (z : Cx) (t t' : R) :
    R.Le (norm ((hp y a b t + -z) + -(hp y a b t' + -z))) (R.ofQ (mq 1) * R.abs (t + -t')) :=
  R.le_trans (R.le_of_eqv (norm_respects (wsub1 _ _ _))) (R.le_trans (norm_hp_sub y a b t t')
    (R.le_of_eqv (RE.eqv [R.abs (t + -t')] (e1 := .var 0) (e2 := .mul (.const (mq 1)) (.var 0)) fun v => by qringc)))

/-- `t ↦ 1/(x(t) − z)` is Lipschitz along the segment. -/
theorem inv_path_lip {y a b : Q} {z : Cx} {K : Nat} (hd : ∀ t, R.Le (R.ofQ (invSucc K)) (norm (hp y a b t + -z)))
    (t t' : R) :
    R.Le (norm (ofR (R.ofQ 1) * inv (hp y a b t + -z) ⟨K, hd t⟩ + -(ofR (R.ofQ 1) * inv (hp y a b t' + -z) ⟨K, hd t'⟩)))
      (R.ofQ (mq ((2 * (K + 1)) * (2 * (K + 1)))) * R.abs (t + -t')) := by
  have i1 := norm_inv_le (hp y a b t + -z) ⟨K, hd t⟩
  have i2 := norm_inv_le (hp y a b t' + -z) ⟨K, hd t'⟩
  refine R.le_trans (R.le_of_eqv (norm_respects (eqv_trans (add_respects (one_mul_eqv' _) (neg_respects (one_mul_eqv' _)))
    (inv_sub _ _ _ _)))) (R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 (R.le_trans (norm_mul_le _ _)
      (rmul_le2 i1 i2 (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))) (R.le_trans (R.le_of_eqv (norm_sub_comm _ _))
        (hp_shift_lip y a b z t t')) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (ofInt_nonneg _))) (norm_nonneg _))
      (R.le_of_eqv ?_)))
  exact RE.eqv [R.abs (t + -t')] (e1 := .mul (.mul (.const (mq (2 * (K + 1)))) (.const (mq (2 * (K + 1)))))
    (.mul (.const (mq 1)) (.var 0))) (e2 := .mul (.const (mq ((2 * (K + 1)) * (2 * (K + 1))))) (.var 0)) fun v => by qringc

/-- **One root contributes at most `π`**: `|Im ∫ₐᵇ dt/(x(t) − z)| ≤ π` along `[a, b] + iy` when `z` stays at
  distance `≥ 1/(K+1)`. -/
theorem root_arg {y a b : Q} {z : Cx} {K M Bz : Nat} (hab : Q.Lt a b) (ha : Q.Le (Q.abs a) (mq M))
    (hb : Q.Le (Q.abs b) (mq M)) (hM : 1 ≤ M) (hd : ∀ t, R.Le (R.ofQ (invSucc K)) (norm (hp y a b t + -z)))
    (hBz : ∀ t, R.Le (norm (hp y a b t + -z)) (R.ofQ (mq Bz))) :
    R.Le (R.abs (intI (fun t => ofR (R.ofQ 1) * inv (hp y a b t + -z) ⟨K, hd t⟩) (lip_uci (M := M) (inv_path_lip hd))
      ha hb).im) (R.piHalf + R.piHalf) := by
  have u := root_rot (Q.le_of_lt hab) hd
  have hγe : ∀ x x', R.Eqv x x' → Eqv (hp y a b x + -z) (hp y a b x' + -z) := fun _ _ h =>
    add_respects (hp_resp y a b h) (eqv_refl _)
  exact arg_half_im (hp_shift_deriv y a b z fun _ => 0) hγe hd hBz (fun _ => one_le_mq1) (lip_uci (inv_path_lip hd))
    (fun x x' h => mul_respects (eqv_refl _) (inv_resp (hγe x x' h) _ _)) hab ha hb hM u.2.1
    (fun s _ _ => ⟨u.2.2 _, R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 u.2.1 (hBz _) (R.ofQ_le (ofInt_nonneg _))
      (norm_nonneg _)) (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 1)) (.const (mq Bz))) (e2 := .const (mq Bz))
        fun v => by qringc)))⟩) (lip_uci (hp_shift_lip y a b z))

/-! ## The roots together -/

/-- `Σⱼ 1/(x(t) − zⱼ)` along the segment. -/
def isum (y a b : Q) (K : Nat) : (zs : List Cx) → (∀ z, z ∈ zs → ∀ t, R.Le (R.ofQ (invSucc K)) (norm (hp y a b t + -z))) →
    R → Cx
  | [], _, _ => ofR (R.ofQ 0)
  | z :: zs, h, t => ofR (R.ofQ 1) * inv (hp y a b t + -z) ⟨K, h z (List.Mem.head _) t⟩ +
      isum y a b K zs (fun z' hz' => h z' (List.Mem.tail _ hz')) t

/-- Its uniform continuity, the modulus as data. -/
def isum_uci (y a b : Q) (K M : Nat) : (zs : List Cx) → (h : ∀ z, z ∈ zs → ∀ t, R.Le (R.ofQ (invSucc K)) (norm (hp y a b t + -z))) →
    {ω : Nat → Nat // UCI (isum y a b K zs h) M ω}
  | [], _ => ⟨fun k => k, fun k _ _ _ _ _ => R.le_trans (R.le_of_eqv (norm_zero_eqv (sub_self_zero _)))
      (R.ofQ_le (invSucc_nonneg k))⟩
  | z :: zs, h => ⟨_, uci_add (lip_uci (M := M) (inv_path_lip (h z (List.Mem.head _))))
      (isum_uci y a b K M zs (fun z' hz' => h z' (List.Mem.tail _ hz'))).2⟩

theorem isum_resp (y a b : Q) (K : Nat) : ∀ (zs : List Cx) (h : ∀ z, z ∈ zs → ∀ t, R.Le (R.ofQ (invSucc K)) (norm (hp y a b t + -z)))
    (x x' : R), R.Eqv x x' → Eqv (isum y a b K zs h x) (isum y a b K zs h x')
  | [], _, _, _, _ => eqv_refl _
  | _ :: zs, h, x, x', e => add_respects (mul_respects (eqv_refl _) (inv_resp (add_respects (hp_resp y a b e) (eqv_refl _)) _ _))
      (isum_resp y a b K zs _ x x' e)

/-- **`|Im ∫ Σⱼ 1/(x − zⱼ)| ≤ |zs| π`.** -/
theorem isum_arg {y a b : Q} {K M Bz : Nat} (hab : Q.Lt a b) (ha : Q.Le (Q.abs a) (mq M)) (hb : Q.Le (Q.abs b) (mq M))
    (hM : 1 ≤ M) : ∀ (zs : List Cx) (h : ∀ z, z ∈ zs → ∀ t, R.Le (R.ofQ (invSucc K)) (norm (hp y a b t + -z))),
    (∀ z, z ∈ zs → ∀ t, R.Le (norm (hp y a b t + -z)) (R.ofQ (mq Bz))) →
    R.Le (R.abs (intI (isum y a b K zs h) (isum_uci y a b K M zs h).2 ha hb).im) (R.ofQ (mq zs.length) * (R.piHalf + R.piHalf))
  | [], h, _ => R.le_trans (abs_im_le _) (R.le_trans (intI_bound (isum_uci y a b K M [] h).2 ha hb (Q.le_refl 0)
      fun _ _ => R.le_of_eqv (norm_zero_eqv (eqv_refl _))) (R.le_of_eqv (RE.eqv [R.piHalf + R.piHalf]
        (e1 := .const (0 * Q.abs (b - a) + 0 * Q.abs (b - a))) (e2 := .mul (.const (mq 0)) (.var 0)) fun v => by qringc)))
  | z :: zs, h, hB => by
    have e := intI_add (lip_uci (M := M) (inv_path_lip (h z (List.Mem.head _))))
      (isum_uci y a b K M zs (fun z' hz' => h z' (List.Mem.tail _ hz'))).2 (isum_uci y a b K M (z :: zs) h).2 ha hb
    have r1 := root_arg hab ha hb hM (h z (List.Mem.head _)) (hB z (List.Mem.head _))
    have ih := isum_arg hab ha hb hM zs (fun z' hz' => h z' (List.Mem.tail _ hz')) (fun z' hz' => hB z' (List.Mem.tail _ hz'))
    refine R.le_trans (R.le_of_eqv (R.abs_respects e.2)) (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add r1 ih)
      (R.le_of_eqv ?_)))
    show R.Eqv _ (R.ofQ (mq (zs.length + 1)) * (R.piHalf + R.piHalf))
    exact RE.eqv [R.piHalf + R.piHalf] (e1 := .add (.var 0) (.mul (.const (mq zs.length)) (.var 0)))
      (e2 := .mul (.const (mq (zs.length + 1))) (.var 0)) fun v => by qringc

theorem wsum_isum {y a b : Q} {K : Nat} (t : R) : ∀ (zs : List Cx)
    (h : ∀ z, z ∈ zs → ∀ t, R.Le (R.ofQ (invSucc K)) (norm (hp y a b t + -z))),
    Eqv (wsumL zs (2 * (2 * K + 1) + 1 + 1) (hp y a b t)) (isum y a b K zs h t)
  | [], _ => eqv_refl _
  | z :: zs, h => add_respects (eqv_trans (wkn_inv (far_dsq (Nat.le_refl _) (far_of_norm (h z (List.Mem.head _) t)))
      ⟨K, h z (List.Mem.head _) t⟩) (eqv_symm (one_mul_eqv' _))) (wsum_isum t zs _)

/-- **`P'/P = Σⱼ 1/(x − zⱼ)` along the segment.** -/
theorem poly_path_eq {y a b : Q} {K n cP : Nat} {p : List Cx} (hlen : p.length = n + 1)
    (hlead : Eqv (pcoef p n) (ofR (R.ofQ 1)))
    (hd : ∀ z, z ∈ (pfactor n p hlen hlead).1 → ∀ t, R.Le (R.ofQ (invSucc K)) (norm (hp y a b t + -z)))
    (hlowP : ∀ t, R.Le (R.ofQ (invSucc cP)) (norm (peval p (hp y a b t)))) (t : R) :
    Eqv (peval (pder p) (hp y a b t) * inv (peval p (hp y a b t)) ⟨cP, hlowP t⟩)
      (isum y a b K (pfactor n p hlen hlead).1 hd t) :=
  eqv_trans (pfactor_logder_inv hlen hlead (fun z hz => far_dsq (Nat.le_refl _) (far_of_norm (hd z hz t))) ⟨cP, hlowP t⟩)
    (wsum_isum t _ hd)

theorem poly_path_uci {y a b : Q} {K M n cP : Nat} {p : List Cx} (hlen : p.length = n + 1)
    (hlead : Eqv (pcoef p n) (ofR (R.ofQ 1)))
    (hd : ∀ z, z ∈ (pfactor n p hlen hlead).1 → ∀ t, R.Le (R.ofQ (invSucc K)) (norm (hp y a b t + -z)))
    (hlowP : ∀ t, R.Le (R.ofQ (invSucc cP)) (norm (peval p (hp y a b t)))) :
    UCI (fun t => peval (pder p) (hp y a b t) * inv (peval p (hp y a b t)) ⟨cP, hlowP t⟩) M
      (isum_uci y a b K M _ hd).1 :=
  uci_congr (isum_uci y a b K M _ hd).2 fun t => eqv_symm (poly_path_eq hlen hlead hd hlowP t)

/-- **The argument of a monic polynomial along a horizontal segment** with all roots at distance
  `≥ 1/(K+1)` changes by at most `n π`. -/
theorem poly_arg {y a b : Q} {K M Bz n cP : Nat} (hab : Q.Lt a b) (ha : Q.Le (Q.abs a) (mq M))
    (hb : Q.Le (Q.abs b) (mq M)) (hM : 1 ≤ M) {p : List Cx} (hlen : p.length = n + 1)
    (hlead : Eqv (pcoef p n) (ofR (R.ofQ 1)))
    (hd : ∀ z, z ∈ (pfactor n p hlen hlead).1 → ∀ t, R.Le (R.ofQ (invSucc K)) (norm (hp y a b t + -z)))
    (hBz : ∀ z, z ∈ (pfactor n p hlen hlead).1 → ∀ t, R.Le (norm (hp y a b t + -z)) (R.ofQ (mq Bz)))
    (hlowP : ∀ t, R.Le (R.ofQ (invSucc cP)) (norm (peval p (hp y a b t)))) :
    R.Le (R.abs (intI _ (poly_path_uci (M := M) hlen hlead hd hlowP) ha hb).im) (R.ofQ (mq n) * (R.piHalf + R.piHalf)) := by
  have e := intI_congr (poly_path_uci (M := M) hlen hlead hd hlowP) (isum_uci y a b K M _ hd).2 ha hb ha hb
    (poly_path_eq hlen hlead hd hlowP)
  have hn : (pfactor n p hlen hlead).1.length = n := (pfactor n p hlen hlead).2.1
  have hI := isum_arg hab ha hb hM _ hd hBz
  rw [hn] at hI
  exact R.le_trans (R.le_of_eqv (R.abs_respects e.2)) hI

end Cx

end TDLean.Constructive

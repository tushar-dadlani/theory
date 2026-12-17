/-
  TDLean.Constructive.CxEMBits -- **W666a: a sharp polynomial bound for `ζ_E` on `Re s ≥ −p`** (practical Turing
  constants, part 15: before the functional-equation bound).

  `Cx.zetaE_bd` bounds every power `(n+1)^{−u}` by `2(n+1)⁴` (all of `Re s > −3` at once) and the tail by a constant
  that does not decay with `N₀`, so it is `≍ S⁷`. Here, with `N₀ + 1 = 2^a`:
  * **`Cx.npow_bits`**: `‖(n+1)^{−u}‖ ≤ 2·2^c` for `Re u ≥ −p`, `n + 1 ≤ 2^e`, `p e ≤ c` (from `log(n+1) ≤ e log 2`);
  * **`Cx.emtail_bits`**: the Euler–Maclaurin tail beyond `2^a` decays: `‖e_n‖ ≤ K (m+1)^{−1−δ}` with
    `emK ≤ K 2^d`, `d ≤ r a`, when `Re s + 4 ≥ 1 + δ + r` (`(n+1)^{−r} ≤ 2^{−ra}`);
  * **`Cx.zetaE_bits`**: `‖ζ_E(s)‖ ≤ 2^a·2·2^{c_h} + 2·2^{c₁}·2(k+1) + 2·2^{c₂} + 2S + K(j+2) + 2`, with
    `p a ≤ c_h`, `(p+1)(a+1) ≤ c₁`, `p(a+1) ≤ c₂`: the head `≍ N₀^{1+p}` against the tail `≍ S⁷ N₀^{−r}`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEMBd
import TDLean.Constructive.CxPNTPi
import TDLean.Constructive.CxZetaTaylor
import TDLean.Constructive.CxExpSeries
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **`‖(n+1)^{−u}‖ ≤ 2·2^c`** for `Re u ≥ −p`, `n + 1 ≤ 2^e`, `p e ≤ c`. -/
theorem npow_bits {u : Cx} {p : Q} (hp : Q.Le 0 p) (hu : R.Le (-(R.ofQ p)) u.re) {n e c : Nat}
    (hn : n + 1 ≤ 2 ^ e) (hc : Q.Le (p * mq e) (mq c)) :
    R.Le (norm (npow u n)) (R.ofQ (mq 2) * R.ofQ (mq (2 ^ c))) := by
  refine R.le_trans (norm_npow_le u n) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) ?_)
  have hL0 := R.lnat_nonneg n
  have hu' : R.Le (-u.re) (R.ofQ p) :=
    R.le_trans (R.neg_le_neg hu) (R.le_of_eqv (RE.eqv [] (e1 := .neg (.neg (.const p))) (e2 := .const p)
      fun v => by qringc))
  have h1 : R.Le (-(u.re * R.lnat n)) (R.ofQ p * R.lnat n) :=
    R.le_trans (R.le_of_eqv (RE.eqv [u.re, R.lnat n] (e1 := .neg (.mul (.var 0) (.var 1)))
      (e2 := .mul (.neg (.var 0)) (.var 1)) fun v => by qringc)) (R.mul_le_mul_nonneg hu' hL0)
  have h2 : R.Le (R.ofQ p * R.lnat n) (R.ofQ p * (R.ofQ (mq e) * R.lnat 1)) :=
    R.mul_le_mul_left' (R.ofQ_le hp) (lnat_le_bits hn)
  have h3 : R.Le (R.ofQ p * (R.ofQ (mq e) * R.lnat 1)) (R.ofQ (mq c) * R.lnat 1) :=
    R.le_trans (R.le_of_eqv (RE.eqv [R.lnat 1] (e1 := .mul (.const p) (.mul (.const (mq e)) (.var 0)))
      (e2 := .mul (.const (p * mq e)) (.var 0)) fun v => by qringc))
      (R.mul_le_mul_nonneg (R.ofQ_le hc) (R.lnat_nonneg 1))
  exact R.le_trans (R.exp_mono (R.le_trans h1 (R.le_trans h2 h3))) (R.le_of_eqv (R.exp_mul_lnat 1 c))

theorem q0_mul_le (x : Q) : Q.Le (0 * x) (mq 0) := by
  unfold Q.Le mq ofInt; simp only [mul_num, mul_den, show (0 : Q).num = 0 from rfl, Int.zero_mul]; omega

/-- **The tail beyond `2^a` decays**: `‖e_{2^a + m}(s)‖ ≤ K (m+1)^{−1−δ}` once `emK ≤ K·2^d`, `d ≤ r a`,
  `Re s + 4 ≥ 1 + δ + r`. -/
theorem emtail_bits {S k j a d K : Nat} {r : Q} {s : Cx} (hS : R.Le (norm s) (R.ofQ (mq S)))
    (hk : R.Le (R.ofQ (invSucc k)) (norm (s + -ofR (R.ofQ 1)))) (hN : S + 2 ≤ 2 ^ a + 1) (hr : Q.Le 0 r)
    (hσ : R.Le (R.ofQ 1 + R.ofQ (invSucc j) + R.ofQ r) (s.re + R.ofQ (mq 4))) (hd : Q.Le (mq d) (r * mq a))
    (hK : emK S k ≤ K * 2 ^ d) :
    DBound (fun m => emterm s (2 ^ a - 1 + 1 + m)) K j := fun m => by
  show R.Le (norm (emterm s (2 ^ a - 1 + 1 + m))) (R.ofQ (mq K) * R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) m)
  have h2a := Nat.one_le_two_pow (n := a)
  have hn : S + 2 ≤ 2 ^ a - 1 + 1 + m + 1 := by omega
  have he := emterm_le hS hk hn
  have hmn : m ≤ 2 ^ a - 1 + 1 + m := by omega
  have hga : R.Le (R.ofQ (mq a) * R.lnat 1) (R.lnat (2 ^ a - 1 + 1 + m)) := lnat_ge_bits (by omega)
  -- the exponent
  generalize 2 ^ a - 1 + 1 + m = n at hn he hmn hga ⊢
  have hδ0 : R.Le (R.ofQ 0) (R.ofQ 1 + R.ofQ (invSucc j)) :=
    R.add_nn (R.ofQ_le (by decide)) (R.ofQ_le (invSucc_nonneg j))
  have hLn := R.lnat_nonneg n
  have hrd : R.Le (R.ofQ (mq d) * R.lnat 1) (R.ofQ r * R.lnat n) :=
    R.le_trans (R.mul_le_mul_nonneg (R.ofQ_le hd) (R.lnat_nonneg 1)) (R.le_trans (R.le_of_eqv (RE.eqv [R.lnat 1]
      (e1 := .mul (.const (r * mq a)) (.var 0)) (e2 := .mul (.const r) (.mul (.const (mq a)) (.var 0)))
      fun v => by qringc)) (R.mul_le_mul_left' (R.ofQ_le hr) hga))
  have hex : R.Le (-((s.re + R.ofQ (mq 4)) * R.lnat n))
      (-((R.ofQ 1 + R.ofQ (invSucc j)) * R.lnat m) + -(R.ofQ (mq d) * R.lnat 1)) := by
    have a1 : R.Le ((R.ofQ 1 + R.ofQ (invSucc j) + R.ofQ r) * R.lnat n) ((s.re + R.ofQ (mq 4)) * R.lnat n) :=
      R.mul_le_mul_nonneg hσ hLn
    have a2 : R.Le ((R.ofQ 1 + R.ofQ (invSucc j)) * R.lnat m) ((R.ofQ 1 + R.ofQ (invSucc j)) * R.lnat n) :=
      R.mul_le_mul_left' hδ0 (R.lnat_le hmn)
    refine R.le_trans (R.neg_le_neg a1) (R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ 1 + R.ofQ (invSucc j), R.ofQ r, R.lnat n]
      (e1 := .neg (.mul (.add (.var 0) (.var 1)) (.var 2)))
      (e2 := .add (.neg (.mul (.var 0) (.var 2))) (.neg (.mul (.var 1) (.var 2)))) fun v => by qringc))
      (R.add_le_add (R.neg_le_neg a2) (R.neg_le_neg hrd)))
  have hE : R.Le (R.rpowNeg (s.re + R.ofQ (mq 4)) n)
      (R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) m * R.exp (-(R.ofQ (mq d) * R.lnat 1))) :=
    R.le_trans (R.exp_mono hex) (R.le_of_eqv (R.exp_add _ _))
  -- the constant
  have hK' : R.Le (R.ofQ (mq (emK S k)) * R.exp (-(R.ofQ (mq d) * R.lnat 1))) (R.ofQ (mq K)) := by
    have k1 : R.Le (R.ofQ (mq (emK S k))) (R.ofQ (mq K) * R.exp (R.ofQ (mq d) * R.lnat 1)) :=
      R.le_trans (mqle hK) (R.le_of_eqv (R.eqv_trans (R.eqv_symm (lq_mul_eqv _ _))
        (R.mul_respects (R.eqv_refl _) (R.eqv_symm (R.exp_mul_lnat 1 d)))))
    refine R.le_trans (R.mul_le_mul_nonneg k1 (R.exp_nonneg _)) (R.le_of_eqv ?_)
    refine R.eqv_trans (RE.eqv [R.ofQ (mq K), R.exp (R.ofQ (mq d) * R.lnat 1), R.exp (-(R.ofQ (mq d) * R.lnat 1))]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) fun v => by qringc)
      (R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.exp_mul_exp_neg _)) (RE.eqv [R.ofQ (mq K)] (e1 := .mul (.var 0) (.const 1))
        (e2 := .var 0) fun v => by qringc))
  refine R.le_trans he (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hE) ?_)
  refine R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ (mq (emK S k)), R.rpowNeg (R.ofQ 1 + R.ofQ (invSucc j)) m,
      R.exp (-(R.ofQ (mq d) * R.lnat 1))]
    (e1 := .mul (.var 0) (.mul (.var 1) (.var 2))) (e2 := .mul (.mul (.var 0) (.var 2)) (.var 1)) fun v => by qringc))
    (R.mul_le_mul_nonneg hK' (R.rpow_nonneg _ _))

/-- The bound of `Cx.zetaE_bits`. -/
abbrev zSB (a ch c1 c2 k S K j : Nat) : Nat :=
  2 ^ a * (2 * 2 ^ ch) + 2 * 2 ^ c1 * (2 * (k + 1)) + 1 * (2 * 2 ^ c2) + S * (2 * 2 ^ 0) + (K * (j + 2) + 2)

/-- **`ζ_E` on `Re s ≥ −p` (`0 ≤ p ≤ 1`), with `N₀ + 1 = 2^a`**: `‖ζ_E(s)‖ ≤ zSB`, the head `2^a·2·2^{c_h}` against
  the decaying tail `K(j+2) + 2`. -/
theorem zetaE_bits {S k j a d K ch c1 c2 : Nat} {p r : Q} {s : Cx} (hS : R.Le (norm s) (R.ofQ (mq S)))
    (hk : R.Le (R.ofQ (invSucc k)) (norm (s + -ofR (R.ofQ 1)))) (hN : S + 2 ≤ 2 ^ a + 1)
    (hp0 : Q.Le 0 p) (hp1 : Q.Le p 1) (hu : R.Le (-(R.ofQ p)) s.re) (hr : Q.Le 0 r)
    (hσ : R.Le (R.ofQ 1 + R.ofQ (invSucc j) + R.ofQ r) (s.re + R.ofQ (mq 4))) (hd : Q.Le (mq d) (r * mq a))
    (hK : emK S k ≤ K * 2 ^ d)
    (hch : Q.Le (p * mq a) (mq ch)) (hc1 : Q.Le ((p + 1) * mq (a + 1)) (mq c1)) (hc2 : Q.Le (p * mq (a + 1)) (mq c2)) :
    R.Le (norm (zetaE (2 ^ a - 1) s ⟨k, hk⟩ (emtail_bits hS hk hN hr hσ hd hK)))
      (R.ofQ (mq (zSB a ch c1 c2 k S K j))) := by
  have h2a := Nat.one_le_two_pow (n := a)
  have hsm : R.Le (-(R.ofQ (p + 1))) (s + -ofR (R.ofQ 1)).re :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (p + 1))) (e2 := .add (.neg (.const p)) (.neg (.const 1)))
      fun v => by qringc)) (R.add_le_add hu (R.le_refl _))
  have hsp : R.Le (-(R.ofQ 0)) (s + ofR (R.ofQ 1)).re := by
    refine R.le_trans ?_ (R.add_le_add hu (R.le_refl (R.ofQ 1)))
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by
      simp only [RE.ev]; decide))
      (R.le_trans (R.ofQ_le (Q.sub_nonneg' hp1)) (R.le_of_eqv (RE.eqv [] (e1 := .const (1 + -p))
        (e2 := .add (.neg (.const p)) (.const 1)) fun v => by qringc)))
  have hn1 : 2 ^ a - 1 + 1 + 1 ≤ 2 ^ (a + 1) := by rw [Nat.pow_succ]; omega
  have t1 : R.Le (norm (zsum s (2 ^ a - 1))) (R.ofQ (mq (2 ^ a - 1 + 1)) * (R.ofQ (mq 2) * R.ofQ (mq (2 ^ ch)))) :=
    R.le_of_eqv_of_le (norm_respects (eqv_symm (dsum_npow s _))) (dsum_norm_const _ fun n hn =>
      npow_bits hp0 hu (by omega) hch)
  have t2 : R.Le (norm (npow (s + -ofR (R.ofQ 1)) (2 ^ a - 1 + 1) * inv (s + -ofR (R.ofQ 1)) ⟨k, hk⟩))
      ((R.ofQ (mq 2) * R.ofQ (mq (2 ^ c1))) * R.ofQ (mq (2 * (k + 1)))) :=
    R.le_trans (norm_mul_le _ _) (rmul_le2 (npow_bits (Q.add_nonneg hp0 (by decide)) hsm hn1 hc1) (inv_bdK ⟨k, hk⟩ rfl)
      (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (R.ofQ_le (ofInt_nonneg _))) (norm_nonneg _))
  have t3 : R.Le (norm (ofR (R.ofQ (invSucc 1)) * npow s (2 ^ a - 1 + 1)))
      (R.ofQ (mq 1) * (R.ofQ (mq 2) * R.ofQ (mq (2 ^ c2)))) :=
    R.le_trans (norm_mul_le _ _) (rmul_le2 (norm_q_le1 (by unfold Q.Le Q.abs mq ofInt invSucc; decide))
      (npow_bits hp0 hu hn1 hc2) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))
  have t4 : R.Le (norm ((s * ofR (R.ofQ (invSucc 11))) * npow (s + ofR (R.ofQ 1)) (2 ^ a - 1 + 1)))
      ((R.ofQ (mq S) * R.ofQ (mq 1)) * (R.ofQ (mq 2) * R.ofQ (mq (2 ^ 0)))) :=
    R.le_trans (norm_mul_le _ _) (rmul_le2 (R.le_trans (norm_mul_le _ _) (rmul_le2 hS
      (norm_q_le1 (by unfold Q.Le Q.abs mq ofInt invSucc; decide)) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)))
      (npow_bits (p := 0) (by decide) hsp hn1 (q0_mul_le _)) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _))
        (R.ofQ_le (ofInt_nonneg _))) (norm_nonneg _))
  have t5 := dLim_bd (emtail_bits hS hk hN hr hσ hd hK)
  unfold zetaE
  refine R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add
    (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add t1 t2)) t3)) t4)) t5)
    (R.le_of_eqv ?_))
  have e1 : 2 ^ a - 1 + 1 = 2 ^ a := by omega
  rw [e1]
  exact RE.eqv [] (e1 := .add (.add (.add (.add (.mul (.const (mq (2 ^ a))) (.mul (.const (mq 2)) (.const (mq (2 ^ ch)))))
      (.mul (.mul (.const (mq 2)) (.const (mq (2 ^ c1)))) (.const (mq (2 * (k + 1))))))
      (.mul (.const (mq 1)) (.mul (.const (mq 2)) (.const (mq (2 ^ c2))))))
      (.mul (.mul (.const (mq S)) (.const (mq 1))) (.mul (.const (mq 2)) (.const (mq (2 ^ 0))))))
      (.const (mq (K * (j + 2) + 2))))
    (e2 := .const (mq (zSB a ch c1 c2 k S K j))) fun v => by
      simp only [RE.ev]; unfold zSB; generalize 2 ^ a = A; generalize 2 ^ ch = H; generalize 2 ^ c1 = C1
      generalize 2 ^ c2 = C2
      unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt]; push_cast; iring

theorem ems_perm (Z B1 B2 B3 Tl : Cx) : Eqv ((((Z + B1) + B2) + B3) + Tl) ((((Z + B2) + B3) + Tl) + B1) :=
  ⟨RE.eqv [Z.re, B1.re, B2.re, B3.re, Tl.re]
      (e1 := .add (.add (.add (.add (.var 0) (.var 1)) (.var 2)) (.var 3)) (.var 4))
      (e2 := .add (.add (.add (.add (.var 0) (.var 2)) (.var 3)) (.var 4)) (.var 1)) fun v => by qringc,
   RE.eqv [Z.im, B1.im, B2.im, B3.im, Tl.im]
      (e1 := .add (.add (.add (.add (.var 0) (.var 1)) (.var 2)) (.var 3)) (.var 4))
      (e2 := .add (.add (.add (.add (.var 0) (.var 2)) (.var 3)) (.var 4)) (.var 1)) fun v => by qringc⟩

theorem ems_dist (x y z : Cx) : Eqv (x * (y + z)) (x * y + x * z) :=
  ⟨RE.eqv [x.re, x.im, y.re, y.im, z.re, z.im]
      (e1 := (.add (.mul (.var 0) (.add (.var 2) (.var 4))) (.neg (.mul (.var 1) (.add (.var 3) (.var 5))))))
      (e2 := (.add (.add (.mul (.var 0) (.var 2)) (.neg (.mul (.var 1) (.var 3)))) (.add (.mul (.var 0) (.var 4))
        (.neg (.mul (.var 1) (.var 5)))))) fun v => by qringc,
   RE.eqv [x.re, x.im, y.re, y.im, z.re, z.im]
      (e1 := (.add (.mul (.var 0) (.add (.var 3) (.var 5))) (.mul (.var 1) (.add (.var 2) (.var 4)))))
      (e2 := (.add (.add (.mul (.var 0) (.var 3)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 0) (.var 5))
        (.mul (.var 1) (.var 4))))) fun v => by qringc⟩

theorem ems_cancel0 (x P I : Cx) : Eqv (x * (P * I)) (P * (x * I)) :=
  ⟨RE.eqv [x.re, x.im, P.re, P.im, I.re, I.im]
      (e1 := .add (.mul (.var 0) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5)))))
        (.neg (.mul (.var 1) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))))
      (e2 := .add (.mul (.var 2) (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))))
        (.neg (.mul (.var 3) (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4)))))) fun v => by qringc,
   RE.eqv [x.re, x.im, P.re, P.im, I.re, I.im]
      (e1 := .add (.mul (.var 0) (.add (.mul (.var 2) (.var 5)) (.mul (.var 3) (.var 4))))
        (.mul (.var 1) (.add (.mul (.var 2) (.var 4)) (.neg (.mul (.var 3) (.var 5))))))
      (e2 := .add (.mul (.var 2) (.add (.mul (.var 0) (.var 5)) (.mul (.var 1) (.var 4))))
        (.mul (.var 3) (.add (.mul (.var 0) (.var 4)) (.neg (.mul (.var 1) (.var 5)))))) fun v => by qringc⟩

theorem ems_cancel (x P I : Cx) (h : Eqv (x * I) (ofR (R.ofQ 1))) : Eqv (x * (P * I)) P :=
  eqv_trans (ems_cancel0 x P I) (eqv_trans (mul_respects (eqv_refl P) h) (mul_one_eqv P))

/-- The bound of `Cx.zetaE_bitsG`. -/
abbrev zSBG (a ch c1 c2 S K j : Nat) : Nat :=
  (S + 1) * (2 ^ a * (2 * 2 ^ ch) + 1 * (2 * 2 ^ c2) + S * (2 * 2 ^ 0) + (K * (j + 2) + 2)) + 2 * 2 ^ c1

/-- **`(s − 1)ζ_E(s)` on `Re s ≥ −p`**: as `Cx.zetaE_bits`, but the boundary term `(N₀+1)^{1−s}/(s−1)` is multiplied by
  `s − 1` exactly, so it carries no factor `S + 1` and no `1/|s − 1|`. -/
theorem zetaE_bitsG {S k j a d K ch c1 c2 : Nat} {p r : Q} {s : Cx} (hS : R.Le (norm s) (R.ofQ (mq S)))
    (hk : R.Le (R.ofQ (invSucc k)) (norm (s + -ofR (R.ofQ 1)))) (hN : S + 2 ≤ 2 ^ a + 1)
    (hp0 : Q.Le 0 p) (hp1 : Q.Le p 1) (hu : R.Le (-(R.ofQ p)) s.re) (hr : Q.Le 0 r)
    (hσ : R.Le (R.ofQ 1 + R.ofQ (invSucc j) + R.ofQ r) (s.re + R.ofQ (mq 4))) (hd : Q.Le (mq d) (r * mq a))
    (hK : emK S k ≤ K * 2 ^ d)
    (hch : Q.Le (p * mq a) (mq ch)) (hc1 : Q.Le ((p + 1) * mq (a + 1)) (mq c1)) (hc2 : Q.Le (p * mq (a + 1)) (mq c2)) :
    R.Le (norm ((s + -ofR (R.ofQ 1)) * zetaE (2 ^ a - 1) s ⟨k, hk⟩ (emtail_bits hS hk hN hr hσ hd hK)))
      (R.ofQ (mq (zSBG a ch c1 c2 S K j))) := by
  have h2a := Nat.one_le_two_pow (n := a)
  have hsm : R.Le (-(R.ofQ (p + 1))) (s + -ofR (R.ofQ 1)).re :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (p + 1))) (e2 := .add (.neg (.const p)) (.neg (.const 1)))
      fun v => by qringc)) (R.add_le_add hu (R.le_refl _))
  have hsp : R.Le (-(R.ofQ 0)) (s + ofR (R.ofQ 1)).re := by
    refine R.le_trans ?_ (R.add_le_add hu (R.le_refl (R.ofQ 1)))
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by
      simp only [RE.ev]; decide))
      (R.le_trans (R.ofQ_le (Q.sub_nonneg' hp1)) (R.le_of_eqv (RE.eqv [] (e1 := .const (1 + -p))
        (e2 := .add (.neg (.const p)) (.const 1)) fun v => by qringc)))
  have hn1 : 2 ^ a - 1 + 1 + 1 ≤ 2 ^ (a + 1) := by rw [Nat.pow_succ]; omega
  have t1 : R.Le (norm (zsum s (2 ^ a - 1))) (R.ofQ (mq (2 ^ a - 1 + 1)) * (R.ofQ (mq 2) * R.ofQ (mq (2 ^ ch)))) :=
    R.le_of_eqv_of_le (norm_respects (eqv_symm (dsum_npow s _))) (dsum_norm_const _ fun n hn =>
      npow_bits hp0 hu (by omega) hch)
  have t2 : R.Le (norm (npow (s + -ofR (R.ofQ 1)) (2 ^ a - 1 + 1))) (R.ofQ (mq 2) * R.ofQ (mq (2 ^ c1))) :=
    npow_bits (Q.add_nonneg hp0 (by decide)) hsm hn1 hc1
  have t3 : R.Le (norm (ofR (R.ofQ (invSucc 1)) * npow s (2 ^ a - 1 + 1)))
      (R.ofQ (mq 1) * (R.ofQ (mq 2) * R.ofQ (mq (2 ^ c2)))) :=
    R.le_trans (norm_mul_le _ _) (rmul_le2 (norm_q_le1 (by unfold Q.Le Q.abs mq ofInt invSucc; decide))
      (npow_bits hp0 hu hn1 hc2) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))
  have t4 : R.Le (norm ((s * ofR (R.ofQ (invSucc 11))) * npow (s + ofR (R.ofQ 1)) (2 ^ a - 1 + 1)))
      ((R.ofQ (mq S) * R.ofQ (mq 1)) * (R.ofQ (mq 2) * R.ofQ (mq (2 ^ 0)))) :=
    R.le_trans (norm_mul_le _ _) (rmul_le2 (R.le_trans (norm_mul_le _ _) (rmul_le2 hS
      (norm_q_le1 (by unfold Q.Le Q.abs mq ofInt invSucc; decide)) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)))
      (npow_bits (p := 0) (by decide) hsp hn1 (q0_mul_le _)) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _))
        (R.ofQ_le (ofInt_nonneg _))) (norm_nonneg _))
  have t5 := dLim_bd (emtail_bits hS hk hN hr hσ hd hK)
  have hW : R.Le (norm ((((zsum s (2 ^ a - 1) + ofR (R.ofQ (invSucc 1)) * npow s (2 ^ a - 1 + 1)) +
      (s * ofR (R.ofQ (invSucc 11))) * npow (s + ofR (R.ofQ 1)) (2 ^ a - 1 + 1)) +
      dLim (fun m => emterm s (2 ^ a - 1 + 1 + m)) (emtail_bits hS hk hN hr hσ hd hK))))
      (R.ofQ (mq (2 ^ a * (2 * 2 ^ ch) + 1 * (2 * 2 ^ c2) + S * (2 * 2 ^ 0) + (K * (j + 2) + 2)))) := by
    refine R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add
      (R.le_trans (norm_add_le _ _) (R.add_le_add t1 t3)) t4)) t5) (R.le_of_eqv ?_))
    have e1 : 2 ^ a - 1 + 1 = 2 ^ a := by omega
    rw [e1]
    exact RE.eqv [] (e1 := .add (.add (.add (.mul (.const (mq (2 ^ a))) (.mul (.const (mq 2)) (.const (mq (2 ^ ch)))))
        (.mul (.const (mq 1)) (.mul (.const (mq 2)) (.const (mq (2 ^ c2))))))
        (.mul (.mul (.const (mq S)) (.const (mq 1))) (.mul (.const (mq 2)) (.const (mq (2 ^ 0))))))
        (.const (mq (K * (j + 2) + 2))))
      (e2 := .const (mq (2 ^ a * (2 * 2 ^ ch) + 1 * (2 * 2 ^ c2) + S * (2 * 2 ^ 0) + (K * (j + 2) + 2)))) fun v => by
        simp only [RE.ev]; generalize 2 ^ a = A; generalize 2 ^ ch = H; generalize 2 ^ c2 = C2
        unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt]; push_cast; iring
  unfold zetaE
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (mul_respects (eqv_refl _) (ems_perm _ _ _ _ _))
    (ems_dist _ _ _))) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (norm_mul_le _ _)
      (rmul_le2 (norm_sm1_le hS) hW (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)))
      (R.le_of_eqv_of_le (norm_respects (ems_cancel _ _ _ (mul_inv _ _))) t2)) (R.le_of_eqv ?_)))
  unfold zSBG
  generalize 2 ^ a * (2 * 2 ^ ch) + 1 * (2 * 2 ^ c2) + S * (2 * 2 ^ 0) + (K * (j + 2) + 2) = W
  exact RE.eqv [] (e1 := .add (.mul (.const (mq (S + 1))) (.const (mq W))) (.mul (.const (mq 2)) (.const (mq (2 ^ c1)))))
    (e2 := .const (mq ((S + 1) * W + 2 * 2 ^ c1))) fun v => by
      simp only [RE.ev]; generalize 2 ^ c1 = C1
      unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt]; push_cast; iring

/-- The bound of `Cx.zetaE_bitsG3`. -/
abbrev zSBG3 (a ch c1 c2 c3 S K j : Nat) : Nat :=
  (S + 1) * (2 ^ a * (2 * 2 ^ ch) + 1 * (2 * 2 ^ c2) + S * (2 * 2 ^ c3) + (K * (j + 2) + 2)) + 2 * 2 ^ c1

/-- **`(s − 1)ζ_E(s)` on `Re s ≥ −p`, any `p ≥ 0`** (W667): `Cx.zetaE_bitsG` with the term `(s/12)(N₀+1)^{−s−1}` bounded
  through `Re(s + 1) ≥ −p₃`, `p₃(a+1) ≤ c₃` instead of `p ≤ 1`. -/
theorem zetaE_bitsG3 {S k j a d K ch c1 c2 c3 : Nat} {p r p3 : Q} {s : Cx} (hS : R.Le (norm s) (R.ofQ (mq S)))
    (hk : R.Le (R.ofQ (invSucc k)) (norm (s + -ofR (R.ofQ 1)))) (hN : S + 2 ≤ 2 ^ a + 1)
    (hp0 : Q.Le 0 p) (hu : R.Le (-(R.ofQ p)) s.re) (hr : Q.Le 0 r)
    (hσ : R.Le (R.ofQ 1 + R.ofQ (invSucc j) + R.ofQ r) (s.re + R.ofQ (mq 4))) (hd : Q.Le (mq d) (r * mq a))
    (hK : emK S k ≤ K * 2 ^ d)
    (hch : Q.Le (p * mq a) (mq ch)) (hc1 : Q.Le ((p + 1) * mq (a + 1)) (mq c1)) (hc2 : Q.Le (p * mq (a + 1)) (mq c2))
    (hp3 : Q.Le 0 p3) (hsp : R.Le (-(R.ofQ p3)) (s + ofR (R.ofQ 1)).re) (hc3 : Q.Le (p3 * mq (a + 1)) (mq c3)) :
    R.Le (norm ((s + -ofR (R.ofQ 1)) * zetaE (2 ^ a - 1) s ⟨k, hk⟩ (emtail_bits hS hk hN hr hσ hd hK)))
      (R.ofQ (mq (zSBG3 a ch c1 c2 c3 S K j))) := by
  have h2a := Nat.one_le_two_pow (n := a)
  have hsm : R.Le (-(R.ofQ (p + 1))) (s + -ofR (R.ofQ 1)).re :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (p + 1))) (e2 := .add (.neg (.const p)) (.neg (.const 1)))
      fun v => by qringc)) (R.add_le_add hu (R.le_refl _))
  have hn1 : 2 ^ a - 1 + 1 + 1 ≤ 2 ^ (a + 1) := by rw [Nat.pow_succ]; omega
  have t1 : R.Le (norm (zsum s (2 ^ a - 1))) (R.ofQ (mq (2 ^ a - 1 + 1)) * (R.ofQ (mq 2) * R.ofQ (mq (2 ^ ch)))) :=
    R.le_of_eqv_of_le (norm_respects (eqv_symm (dsum_npow s _))) (dsum_norm_const _ fun n hn =>
      npow_bits hp0 hu (by omega) hch)
  have t2 : R.Le (norm (npow (s + -ofR (R.ofQ 1)) (2 ^ a - 1 + 1))) (R.ofQ (mq 2) * R.ofQ (mq (2 ^ c1))) :=
    npow_bits (Q.add_nonneg hp0 (by decide)) hsm hn1 hc1
  have t3 : R.Le (norm (ofR (R.ofQ (invSucc 1)) * npow s (2 ^ a - 1 + 1)))
      (R.ofQ (mq 1) * (R.ofQ (mq 2) * R.ofQ (mq (2 ^ c2)))) :=
    R.le_trans (norm_mul_le _ _) (rmul_le2 (norm_q_le1 (by unfold Q.Le Q.abs mq ofInt invSucc; decide))
      (npow_bits hp0 hu hn1 hc2) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))
  have t4 : R.Le (norm ((s * ofR (R.ofQ (invSucc 11))) * npow (s + ofR (R.ofQ 1)) (2 ^ a - 1 + 1)))
      ((R.ofQ (mq S) * R.ofQ (mq 1)) * (R.ofQ (mq 2) * R.ofQ (mq (2 ^ c3)))) :=
    R.le_trans (norm_mul_le _ _) (rmul_le2 (R.le_trans (norm_mul_le _ _) (rmul_le2 hS
      (norm_q_le1 (by unfold Q.Le Q.abs mq ofInt invSucc; decide)) (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)))
      (npow_bits hp3 hsp hn1 hc3) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _))
        (R.ofQ_le (ofInt_nonneg _))) (norm_nonneg _))
  have t5 := dLim_bd (emtail_bits hS hk hN hr hσ hd hK)
  have hW : R.Le (norm ((((zsum s (2 ^ a - 1) + ofR (R.ofQ (invSucc 1)) * npow s (2 ^ a - 1 + 1)) +
      (s * ofR (R.ofQ (invSucc 11))) * npow (s + ofR (R.ofQ 1)) (2 ^ a - 1 + 1)) +
      dLim (fun m => emterm s (2 ^ a - 1 + 1 + m)) (emtail_bits hS hk hN hr hσ hd hK))))
      (R.ofQ (mq (2 ^ a * (2 * 2 ^ ch) + 1 * (2 * 2 ^ c2) + S * (2 * 2 ^ c3) + (K * (j + 2) + 2)))) := by
    refine R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add
      (R.le_trans (norm_add_le _ _) (R.add_le_add t1 t3)) t4)) t5) (R.le_of_eqv ?_))
    have e1 : 2 ^ a - 1 + 1 = 2 ^ a := by omega
    rw [e1]
    exact RE.eqv [] (e1 := .add (.add (.add (.mul (.const (mq (2 ^ a))) (.mul (.const (mq 2)) (.const (mq (2 ^ ch)))))
        (.mul (.const (mq 1)) (.mul (.const (mq 2)) (.const (mq (2 ^ c2))))))
        (.mul (.mul (.const (mq S)) (.const (mq 1))) (.mul (.const (mq 2)) (.const (mq (2 ^ c3))))))
        (.const (mq (K * (j + 2) + 2))))
      (e2 := .const (mq (2 ^ a * (2 * 2 ^ ch) + 1 * (2 * 2 ^ c2) + S * (2 * 2 ^ c3) + (K * (j + 2) + 2)))) fun v => by
        simp only [RE.ev]; generalize 2 ^ a = A; generalize 2 ^ ch = H; generalize 2 ^ c2 = C2; generalize 2 ^ c3 = C3
        unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt]; push_cast; iring
  unfold zetaE
  refine R.le_of_eqv_of_le (norm_respects (eqv_trans (mul_respects (eqv_refl _) (ems_perm _ _ _ _ _))
    (ems_dist _ _ _))) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_trans (norm_mul_le _ _)
      (rmul_le2 (norm_sm1_le hS) hW (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)))
      (R.le_of_eqv_of_le (norm_respects (ems_cancel _ _ _ (mul_inv _ _))) t2)) (R.le_of_eqv ?_)))
  unfold zSBG3
  generalize 2 ^ a * (2 * 2 ^ ch) + 1 * (2 * 2 ^ c2) + S * (2 * 2 ^ c3) + (K * (j + 2) + 2) = W
  exact RE.eqv [] (e1 := .add (.mul (.const (mq (S + 1))) (.const (mq W))) (.mul (.const (mq 2)) (.const (mq (2 ^ c1)))))
    (e2 := .const (mq ((S + 1) * W + 2 * 2 ^ c1))) fun v => by
      simp only [RE.ev]; generalize 2 ^ c1 = C1
      unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, mq, ofInt]; push_cast; iring

end Cx

end TDLean.Constructive

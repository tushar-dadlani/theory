/-
  TDLean.Constructive.CxWeilGood -- **W871: good heights for the Weil contour from good heights for `ζ`**
  (move 7, stage 3, item 5, the reduction to `ζ`).

  `Cx.ZSide k K`: a height `y ∈ [k+1, k+2)` such that on both horizontal segments `Im s = ±2y`, `1/2 ≤ Re s ≤ 3/2`
  (`s = 2w`), `|ζ(s)| ≥ 1/(c + 1)` and `‖ζ′/ζ(s)‖ ≤ K (k+1)²` (in the continued forms `ζ_C`, `ζ_C′`).

  **`Cx.wside_of_zside`**: every `ZSide k K` gives a `WSide k (KZw K)` (W869), with explicit constants `cZw`, `KZw`;
  **`Cx.windW_lim_z`**: the limit theorem along good heights for `ζ` (heights only known to exist).
  * on the right half `1/4 ≤ Re w ≤ 3/4` of a side: `|ξ| ≥ 1/(cZw+1)` from the factorisation (`Cx.xi_lowN`), and
    `ξ′/ξ = 1/w + 1/(w − 1/2) − log π + ψ(w) + 2ζ′/ζ(2w)` (`Cx.ws_xi_logd`) with `|ψ| ≤ Cpz + (k+1)` (`Cx.psi_all`);
  * on the left half, `ξ(1/2 − w) = ξ(w)`, `ξ′(1/2 − w) = −ξ′(w)` move the bottom side to the top side.

  So the Weil explicit formula of W869/W870 (`Cx.windW_lim`, `Cx.zerosW_pi`) holds at every `ZSide` height.
  Not done here: the existence of `ZSide k K` for every `k` with one `K`. The Landau lines of `Cx.top_line_full` give the lower
  bound and a bound `TopB T` for `G′/G` at heights in every unit interval; what is missing is the growth estimate
  `TopB T ≤ K·T²` (the bound is `O(log² T)` classically, but `TopB` is built from the budget constants of W657 and its
  growth has not been formalised), and the transfer `G′/G → ζ′/ζ` on `[1/2, 3/2]` and to negative heights.

  Nothing here is progress on RH.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWeilZeros
import TDLean.Constructive.CxXiLow
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- `±y`. -/
def ysg (y : Q) : Bool → Q
  | true => y
  | false => -y

theorem qabs_yk {y : Q} {k : Nat} (hlo : Q.Le (mq (k + 1)) y) (hhi : Q.Lt y (mq (k + 2))) :
    Q.Le (Q.abs y) (mq (k + 2)) :=
  Q.abs_le_between (negmq_abs_le (k + 2)) (mq_abs_le (k + 2))
    (Q.le_trans (Q.neg_le_neg' (mq_le_of (Nat.le_succ (k + 1)))) (Q.le_trans (Q.le_of_lt (negmq_lt_mq k)) hlo))
    (Q.le_of_lt hhi)

theorem ysg_abs {y : Q} {k : Nat} (hlo : Q.Le (mq (k + 1)) y) (hhi : Q.Lt y (mq (k + 2))) :
    ∀ sg, Q.Le (Q.abs (ysg y sg)) (mq (k + 2))
  | true => qabs_yk hlo hhi
  | false => Q.le_trans (Q.le_of_eqv (Q.abs_neg _)) (qabs_yk hlo hhi)

theorem ysg_ge {y : Q} {k : Nat} (hlo : Q.Le (mq (k + 1)) y) :
    ∀ sg, R.Le (R.ofQ (mq (k + 1))) (R.abs (R.ofQ (ysg y sg)))
  | true => R.le_trans (R.ofQ_le hlo) (R.le_abs_self' _)
  | false => R.le_trans (R.ofQ_le hlo) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const y)
      (e2 := .neg (.const (-y))) fun v => by simp only [RE.ev]; unfold Q.Eqv; simp only [neg_num, neg_den]; iring))
      (R.le_trans (R.le_abs_self' _) (R.le_of_eqv (R.abs_neg_eqv _))))

/-- **A good height for `ζ`** in `[k+1, k+2)` (on both segments `Im s = ±2y`, `1/2 ≤ Re s ≤ 3/2`). -/
structure ZSide (k K : Nat) where
  y : Q
  c : Nat
  ylo : Q.Le (mq (k + 1)) y
  yhi : Q.Lt y (mq (k + 2))
  zlow : ∀ (sg : Bool) (x : R), R.Le (R.ofQ (invSucc 3)) x → R.Le x (R.ofQ (invSucc 3 + invSucc 1)) →
    ∀ {j S k' : Nat} (h : CDom j S k' ((⟨x, R.ofQ (ysg y sg)⟩ : Cx) + ⟨x, R.ofQ (ysg y sg)⟩)),
      R.Le (R.ofQ (invSucc c)) (norm (zetaC j S _ h.1.1 h.1.2 ⟨k', h.2⟩))
  zld : ∀ (sg : Bool) (x : R), R.Le (R.ofQ (invSucc 3)) x → R.Le x (R.ofQ (invSucc 3 + invSucc 1)) →
    ∀ {j S k' : Nat} (h : CDom j S k' ((⟨x, R.ofQ (ysg y sg)⟩ : Cx) + ⟨x, R.ofQ (ysg y sg)⟩))
      (a : Apart0 (zetaC j S _ h.1.1 h.1.2 ⟨k', h.2⟩)),
      R.Le (norm (zetaCD j S k' _ h * inv _ a)) (R.ofQ (mq (K * (k + 1) * (k + 1))))

/-! ## The domain -/

theorem fdW {x : R} {b q : Q} {k : Nat} (hx1 : R.Le (R.ofQ (invSucc 3)) x) (hx2 : R.Le x (R.ofQ (invSucc 3 + invSucc 1)))
    (hb : Q.Le (Q.abs b) (mq (k + 2))) (hb1 : R.Le (R.ofQ (mq (k + 1))) (R.abs (R.ofQ b)))
    (hq0 : Q.Le 0 q) (hq1 : Q.Le q 1) : FD 3 (k + 4) 0 ((⟨x, R.ofQ b⟩ : Cx) + ofR (R.ofQ q)) := by
  have hxa : R.Le (R.abs x) (R.ofQ (mq 1)) :=
    R.abs_le_of_both (R.le_trans hx2 (R.ofQ_le (by decide)))
      (R.le_trans (R.neg_le_neg hx1) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (invSucc 3)))
        (e2 := .const (-invSucc 3)) fun v => by simp only [RE.ev]; decide)) (R.ofQ_le (by decide))))
  have hn : R.Le (norm (⟨x, R.ofQ b⟩ : Cx)) (R.ofQ (mq (k + 3))) :=
    R.le_trans (R.add_le_add hxa (R.abs_ofQ_le hb)) (R.le_trans (R.le_of_eqv (mq_addR 1 (k + 2)))
      (mq_cast_le (by omega)))
  refine ⟨R.le_trans hx1 (ws_le_add x hq0), bd_add (A := k + 3) (B := 1) hn (norm_ofQ_le1 hq0 hq1), ?_⟩
  refine R.le_trans ?_ (abs_im_le _)
  refine R.le_trans (R.ofQ_le (Q.le_trans (by decide : Q.Le (invSucc 0) (mq 1)) (mq_le_of (Nat.le_add_left 1 k))))
    (R.le_trans hb1 (R.le_of_eqv (R.abs_respects ?_)))
  exact RE.eqv [R.ofQ b] (e1 := .var 0) (e2 := .add (.add (.var 0) (.const 0)) (.neg (.const 0))) fun v => by qrc

theorem fdW0 {x : R} {b : Q} {k : Nat} (hx1 : R.Le (R.ofQ (invSucc 3)) x) (hx2 : R.Le x (R.ofQ (invSucc 3 + invSucc 1)))
    (hb : Q.Le (Q.abs b) (mq (k + 2))) (hb1 : R.Le (R.ofQ (mq (k + 1))) (R.abs (R.ofQ b))) :
    FD 3 (k + 4) 0 (⟨x, R.ofQ b⟩ : Cx) :=
  FD_respects (eqv_symm (cz_eqv _)) (fdW hx1 hx2 hb hb1 (by decide) (by decide))

/-! ## The right half of a side -/

/-- The exponent of `|π^{−w}|`. -/
abbrev mZ (k : Nat) : Nat := 2 * eB ((k + 4) * cxM (ofR R.lpi))

/-- The lower-bound index for `|ξ|`. -/
abbrev cZw {k K : Nat} (Z : ZSide k K) : Nat := cmW 15 (cmW 3 (cmW 0 (cmW (mZ k) (cmW (GLA (k + 4)) (Z.c)))))

theorem zrLow {k K : Nat} (Z : ZSide k K) (sg : Bool) {x : R} (hx1 : R.Le (R.ofQ (invSucc 3)) x)
    (hx2 : R.Le x (R.ofQ (invSucc 3 + invSucc 1))) :
    R.Le (R.ofQ (invSucc (cZw Z))) (norm (Xi ⟨x, R.ofQ (ysg (Z.y) sg)⟩)) := by
  have hw := fdW0 hx1 hx2 (ysg_abs (Z.ylo) (Z.yhi) sg) (ysg_ge (Z.ylo) sg)
  have hζ := Z.zlow sg x hx1 hx2 (FD_cdom hw)
  have hE : R.Le (R.ofQ (invSucc (mZ k))) (norm (exp (-((⟨x, R.ofQ (ysg (Z.y) sg)⟩ : Cx) * ofR R.lpi)))) :=
    exp_neg_low (bd_mul hw.2.1 (norm_le_cxM _))
  exact R.le_trans (R.ofQ_le (wcm_le (Q.le_refl _) (wcm_le (Q.le_refl _) (wcm_le (Q.le_refl _) (wcm_le (Q.le_refl _)
    (wcm_le (Q.le_refl _) (Q.le_refl _))))))) (xi_lowN hw hζ hE)

/-- The constant of the digamma bound. -/
abbrev Cpz : R :=
  R.ofQ (mq (Z0 + 6)) + (R.ofQ (mq (2 * (1 * 2)) * mq (2 * (15 + 1)) * invSucc 0 * mq (NSt 1 + 1)) +
    (R.lnat (2 * 1 + 1) + R.ofQ 2 + (R.ofQ (mq 1) + R.ofQ (mq (2 * (2 * 1 + 1 + 1)))) + R.ofQ (mq 1)) +
    R.ofQ (mq (8 * (Z0 + 1))) + R.ofQ (mq (2 * (3 + 1))))

theorem psiZ_bd {k : Nat} {w : Cx} (hw : FD 3 (k + 4) 0 w) :
    R.Le (norm (GamD 3 (k + 4) w (FD_gd hw).1 (FD_gd hw).2 * inv _ (gaA (FD_gd hw).1 (FD_gd hw).2)))
      (R.ofQ (mq (R.bound Cpz)) + R.ofQ (mq (k + 1))) := by
  have hp := psi_all (j := 3) (S := k + 4) (N := Z0 + 1) (Nat.le_refl _) (FD_gd hw).1 (FD_gd hw).2
    (gaA (FD_gd hw).1 (FD_gd hw).2)
  have hL : R.Le (R.lnat (k + 4 + (Z0 + 1) + 2)) (R.ofQ (mq (Z0 + 6)) + R.ofQ (mq (k + 1))) := by
    have e : k + 4 + (Z0 + 1) + 2 = Z0 + 6 + (k + 1) := by generalize Z0 = z; omega
    rw [e]; exact R.le_trans (R.lnat_le_nat _) (R.le_of_eqv (R.eqv_symm (mq_addR _ _)))
  refine R.le_trans hp (R.le_trans (R.add_le_add (R.add_le_add (R.add_le_add (R.le_refl _) (R.add_le_add
    (R.add_le_add (R.add_le_add (R.add_le_add hL (R.le_refl _)) (R.le_refl _)) (R.le_refl _)) (R.le_refl _)))
    (R.le_refl _)) (R.le_refl _)) (R.le_trans (R.le_of_eqv (cps_alg _ _ _ _ _ _ _ _ _))
      (R.add_le_add (R.le_trans (R.le_abs_self' _) (R.abs_le_bound _)) (R.le_refl _))))

/-- The constant of the `ξ′/ξ` bound. -/
abbrev KZw (K : Nat) : Nat := 2 * (3 + 1) + 2 * (0 + 1) + cxM (-(ofR (R.ofQ 1) * ofR R.lpi)) + R.bound Cpz + 1 + K * 2

theorem kz_nat (A K k : Nat) : A + (k + 1) + K * (k + 1) * (k + 1) * 2 ≤ (A + 1 + K * 2) * (k + 1) * (k + 1) := by
  have hq1 : 1 ≤ (k + 1) * (k + 1) := Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos k)
  have hq : k + 1 ≤ (k + 1) * (k + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
  have hA : A ≤ A * ((k + 1) * (k + 1)) := Nat.le_mul_of_pos_right _ hq1
  have e1 : (A + 1 + K * 2) * (k + 1) * (k + 1) = A * ((k + 1) * (k + 1)) + (k + 1) * (k + 1) +
      K * (k + 1) * (k + 1) * 2 := by
    rw [Nat.mul_assoc, Nat.add_mul, Nat.add_mul, Nat.one_mul, Nat.mul_comm K 2, Nat.mul_assoc 2 K, Nat.mul_assoc K,
      Nat.mul_comm 2 (K * _)]
  rw [e1]
  generalize (k + 1) * (k + 1) = q at hq hA ⊢
  generalize A * q = Aq at hA ⊢
  generalize K * (k + 1) * (k + 1) * 2 = B
  omega

theorem zl_sum (a b c p z : R) {A B C P Zb k : Nat} (ha : R.Le a (R.ofQ (mq A))) (hb : R.Le b (R.ofQ (mq B)))
    (hc : R.Le c (R.ofQ (mq C))) (hp : R.Le p (R.ofQ (mq P) + R.ofQ (mq (k + 1)))) (hz : R.Le z (R.ofQ (mq Zb) * R.ofQ (mq 2))) :
    R.Le (a + b + (c + p + z)) (R.ofQ (mq (A + B + C + P + (k + 1) + Zb * 2))) := by
  refine R.le_trans (R.add_le_add (R.add_le_add ha hb) (R.add_le_add (R.add_le_add hc hp) hz)) (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .add (.add (.const (mq A)) (.const (mq B))) (.add (.add (.const (mq C)) (.add (.const (mq P))
      (.const (mq (k + 1))))) (.mul (.const (mq Zb)) (.const (mq 2)))))
    (e2 := .const (mq (A + B + C + P + (k + 1) + Zb * 2))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring

theorem zrLd {k K : Nat} (Z : ZSide k K) (sg : Bool) {x : R} (hx1 : R.Le (R.ofQ (invSucc 3)) x)
    (hx2 : R.Le x (R.ofQ (invSucc 3 + invSucc 1))) (a : Apart0 (Xi ⟨x, R.ofQ (ysg (Z.y) sg)⟩)) :
    R.Le (norm (Xid ⟨x, R.ofQ (ysg (Z.y) sg)⟩ * inv _ a)) (R.ofQ (mq (KZw K * (k + 1) * (k + 1)))) := by
  have hb := ysg_abs (Z.ylo) (Z.yhi) sg
  have hb1 := ysg_ge (Z.ylo) sg
  have hw := fdW0 hx1 hx2 hb hb1
  have e := ws_xi_logd hw (M0 := 0) (fun M _ => fdW hx1 hx2 hb hb1 (invSucc_nonneg M) (invSucc_le_one M)) a
    ⟨3, FD_apart0 hw⟩ ⟨0, hw.2.2⟩ (apart_exp (bd_neg (bd_mul hw.2.1 (norm_le_cxM _)))) (gaA (FD_gd hw).1 (FD_gd hw).2)
    (ws_aZ hw a)
  have p1 := inv_bdK (K := 3) (⟨3, FD_apart0 hw⟩ : Apart0 (⟨x, R.ofQ (ysg (Z.y) sg)⟩ : Cx)) rfl
  have p2 := inv_bdK (K := 0) (⟨0, hw.2.2⟩ : Apart0 ((⟨x, R.ofQ (ysg (Z.y) sg)⟩ : Cx) + -hf)) rfl
  have p3 := norm_le_cxM (-(ofR (R.ofQ 1) * ofR R.lpi))
  have p4 := psiZ_bd hw
  have p5 := R.le_trans (norm_mul_le _ _) (rmul_le2 (Z.zld sg x hx1 hx2 (FD_cdom hw) (ws_aZ hw a)) norm_two_le
    (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _))
  refine R.le_of_eqv_of_le (norm_respects e) (R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add
    (norm_add_le _ _) (R.le_trans (norm_add_le _ _) (R.add_le_add (norm_add_le _ _) (R.le_refl _))))
    (R.le_trans (zl_sum _ _ _ _ _ p1 p2 p3 p4 p5)
      (mq_cast_le (kz_nat (2 * (3 + 1) + 2 * (0 + 1) + cxM (-(ofR (R.ofQ 1) * ofR R.lpi)) + R.bound Cpz) K k)))))

/-! ## The reduction -/

theorem refl_side (y : Q) (x : R) :
    Eqv (hf + -(⟨R.ofQ (invSucc 1) + -x, R.ofQ y⟩ : Cx)) ⟨x, R.ofQ (-y)⟩ :=
  ⟨RE.eqv [x] (e1 := .add (.const (invSucc 1)) (.neg (.add (.const (invSucc 1)) (.neg (.var 0))))) (e2 := .var 0)
      fun v => by qrc,
   RE.eqv [] (e1 := .add (.const 0) (.neg (.const y))) (e2 := .const (-y)) fun v => by
      simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; push_cast; iring⟩

theorem refl_x1 {x : R} (h : R.Le x (R.ofQ (invSucc 3))) : R.Le (R.ofQ (invSucc 3)) (R.ofQ (invSucc 1) + -x) :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 3)) (e2 := .add (.const (invSucc 1)) (.neg (.const (invSucc 3))))
    fun v => by simp only [RE.ev]; decide)) (R.add_le_add (R.le_refl _) (R.neg_le_neg h))

theorem refl_x2 {x : R} (h : R.Le (R.ofQ (-invSucc 3)) x) :
    R.Le (R.ofQ (invSucc 1) + -x) (R.ofQ (invSucc 3 + invSucc 1)) :=
  R.le_trans (R.add_le_add (R.le_refl _) (R.neg_le_neg h)) (R.le_of_eqv (RE.eqv []
    (e1 := .add (.const (invSucc 1)) (.neg (.const (-invSucc 3)))) (e2 := .const (invSucc 3 + invSucc 1))
    fun v => by simp only [RE.ev]; decide))

theorem nm_alg (A I : Cx) : Eqv (-A * I) (-(A * I)) :=
  CE.eqv [A, I] (e1 := .mul (.neg (.var 0)) (.var 1)) (e2 := .neg (.mul (.var 0) (.var 1)))
    (fun v => by cering) (fun v => by cering)

/-- **Good heights for `ζ` give good heights for the Weil contour.** -/
def wside_of_zside {k K : Nat} (Z : ZSide k K) : WSide k (KZw K) where
  y := Z.y
  c := cZw Z
  ylo := Z.ylo
  yhi := Z.yhi
  low := fun x h1 h2 => R.le_cases (x + -R.ofQ (invSucc 3))
    (fun hl => R.le_of_le_of_eqv (zrLow Z true (refl_x1 (le_of_sub_le0 hl)) (refl_x2 h1))
      (norm_respects (eqv_trans (eqv_symm (Xi_symm _)) (Xi_respects (refl_side (Z.y) x)))))
    (fun hr => zrLow Z false (ge_of_sub_ge0 hr) h2)
  ld := fun x h1 h2 a => R.le_cases (x + -R.ofQ (invSucc 3))
    (fun hl =>
      have eX : Eqv (Xi ⟨x, R.ofQ (-Z.y)⟩) (Xi ⟨R.ofQ (invSucc 1) + -x, R.ofQ (Z.y)⟩) :=
        eqv_trans (Xi_respects (eqv_symm (refl_side (Z.y) x))) (Xi_symm _)
      have eD : Eqv (Xid ⟨x, R.ofQ (-Z.y)⟩) (-Xid ⟨R.ofQ (invSucc 1) + -x, R.ofQ (Z.y)⟩) :=
        eqv_trans (Xid_respects (eqv_symm (refl_side (Z.y) x))) (Xid_symm _)
      R.le_of_eqv_of_le (norm_respects (eqv_trans (mul_respects eD (inv_resp eX a (a.congr eX))) (nm_alg _ _)))
        (R.le_of_eqv_of_le (norm_neg _) (zrLd Z true (refl_x1 (le_of_sub_le0 hl)) (refl_x2 h1) (a.congr eX))))
    (fun hr => zrLd Z false (ge_of_sub_ge0 hr) h2 a)

/-- **The Weil explicit formula along good heights for `ζ`**: if every `[k+1, k+2)` contains a good height for `ζ`
  (as a proposition), the contour integrals at those heights converge to `2i·WArith`. -/
theorem windW_lim_z {K : Nat} (hZ : ∀ k, 1 ≤ k → Nonempty (ZSide k K)) {n k : Nat} (hk : kW n ≤ k) :
    ∃ G : WSide k (KZw K), R.Le (norm (windW G + -(cI * WArith + cI * WArith)))
      (R.ofQ (mq (8 + 16 * edgeF_dec.1 + 4 * (CW * KZw K)) * invSucc n)) :=
  windW_lim_ex (fun k hk1 => match hZ k hk1 with | ⟨Z⟩ => ⟨wside_of_zside Z⟩) hk

end Cx

end TDLean.Constructive

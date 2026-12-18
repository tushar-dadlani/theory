/-
  TDLean.Constructive.CxRHModulus -- **The explicit modulus of the target, generic part.**

  The target `Cx.rh_iff_halts` asks for a level `k` at which `rhTest n k` passes. A level comes from a lower bound on
  `‖(s−1)ζ(s)‖` on box `n` (`Cx.pfx_complete`), and that bound splits by region (W750): `Re s ≥ 6/5` (`Cx.pfx_caseA`),
  near `s = 1` (`Cx.pfx_caseC`, here for any height bound, `Cx.mod_caseC`), and the band, which goes through `ξ`.
  This file makes the band piece generic in the height:

  * `Cx.Loc n`: **RH up to height `n`** in the library's form (ζ apart from `0` off the line, `|Im s| ≤ n`);
    `Cx.rh_iff_loc : RiemannHypothesis ↔ ∀ n, Loc n`.
  * `Cx.mod_xi_low`: on any rectangle with a lower bound `1/(c+1)` for `|ξ|` on its edges, an exact zero count `N`
    (winding number `2πi·N` at that index) and the `N` zeros listed **on the line** and `1/(A+1)` apart,
    `|ξ(w)| ≥ C(A, N, D, c)·δ` for every interior point `w` with `|Re w − ¼| ≥ δ`; `C` is an explicit closed rational
    (`Cx.modC`), with `D` a bound on the diameter. This is the W745 argument (`Cx.xi_A2fin_gen`) with the rectangle,
    the count, the separation and the diameter as parameters.
  * `Cx.mod_box`: a band bound `1/(KB+1)` on box `(m, S)` gives `rhTestMS m S (3(KA + KB + 1) + 2) = true`
    (`Cx.loc_modulus_gen`).

  The zeros on the line are a hypothesis: at the verified heights they come from the RH chains (W584, W739); for all
  heights they are RH itself.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRHPrefix

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## RH up to height `n` -/

/-- **RH up to height `n`**: on `Re s > 0`, `|Im s| ≤ n`, if `Re s` is apart from `1/2` then `(s−1)ζ(s)` is apart
  from `0` (the form of `Cx.RiemannHypothesis`, restricted in height). -/
def Loc (n : Nat) : Prop :=
  ∀ (j S : Nat) (s : Cx) (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S))) (m : Nat),
    R.Le (R.abs s.im) (R.ofQ (mq n)) → R.Le (R.ofQ (invSucc m)) (R.abs (s.re + -R.ofQ (invSucc 1))) →
      ∃ k, R.Le (R.ofQ (invSucc k)) (norm (zeta1 j S s hs hS))

theorem loc_of_rh (h : RiemannHypothesis) (n : Nat) : Loc n := fun j S s hs hS m _ hm => h j S s hs hS m hm

theorem rh_of_loc (h : ∀ n, Loc n) : RiemannHypothesis := fun j S s hs hS m hm =>
  h S j S s hs hS m (R.le_trans (abs_im_le s) hS) hm

/-- **RH is RH at every height.** -/
theorem rh_iff_loc : RiemannHypothesis ↔ ∀ n, Loc n := ⟨fun h n => loc_of_rh h n, rh_of_loc⟩

/-! ## Distances and products on a rectangle -/

/-- Two points of `r` are at distance `≤ D` when the half-perimeter of `r` is `≤ D`. -/
theorem mod_dist {r : Rct} {D : Nat} (hW : Q.Le ((r.x2 + -r.x1) + (r.y2 + -r.y1)) (mq D)) {z w : Cx}
    (hz : r.In z) (hw : r.In w) : R.Le (norm (z + -w)) (R.ofQ (mq D)) := by
  have hx : R.Le (R.abs (z.re + -w.re)) (R.ofQ (r.x2 + -r.x1)) := by
    refine R.abs_le_of_both ?_ ?_
    · exact R.le_of_le_of_eqv (R.add_le_add hz.1.2 (R.neg_le_neg hw.1.1))
        (R.eqv_trans (R.add_respects (R.eqv_refl _) (negq _)) R.ofQ_add)
    · refine R.le_of_eqv_of_le (RE.eqv [z.re, w.re] (e1 := .neg (.add (.var 0) (.neg (.var 1))))
        (e2 := .add (.var 1) (.neg (.var 0))) fun v => by qringc) ?_
      exact R.le_of_le_of_eqv (R.add_le_add hw.1.2 (R.neg_le_neg hz.1.1))
        (R.eqv_trans (R.add_respects (R.eqv_refl _) (negq _)) R.ofQ_add)
  have hy : R.Le (R.abs (z.im + -w.im)) (R.ofQ (r.y2 + -r.y1)) := by
    refine R.abs_le_of_both ?_ ?_
    · exact R.le_of_le_of_eqv (R.add_le_add hz.2.2 (R.neg_le_neg hw.2.1))
        (R.eqv_trans (R.add_respects (R.eqv_refl _) (negq _)) R.ofQ_add)
    · refine R.le_of_eqv_of_le (RE.eqv [z.im, w.im] (e1 := .neg (.add (.var 0) (.neg (.var 1))))
        (e2 := .add (.var 1) (.neg (.var 0))) fun v => by qringc) ?_
      exact R.le_of_le_of_eqv (R.add_le_add hw.2.2 (R.neg_le_neg hz.2.1))
        (R.eqv_trans (R.add_respects (R.eqv_refl _) (negq _)) R.ofQ_add)
  show R.Le (R.abs (z.re + -w.re) + R.abs (z.im + -w.im)) _
  exact R.le_trans (R.add_le_add hx hy) (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le hW))

theorem mod_mq_pow (D n : Nat) : Q.Eqv (mq D * mq (D ^ n)) (mq (D ^ (n + 1))) := by
  unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den]; push_cast; rw [Int.pow_succ]; iring

/-- `|Π(z − w)| ≤ D^|l|` for `z` and all `w ∈ l` in `r`. -/
theorem mod_prod_le {r : Rct} {D : Nat} (hW : Q.Le ((r.x2 + -r.x1) + (r.y2 + -r.y1)) (mq D)) :
    ∀ (l : List Cx) (z : Cx), r.In z → (∀ w, w ∈ l → r.In w) → R.Le (norm (prodZ l z)) (R.ofQ (mq (D ^ l.length)))
  | [], _, _, _ => R.le_of_eqv_of_le norm_ofR_one (R.ofQ_le (Q.le_of_eqv one_mq))
  | w :: l, z, hz, hl => by
    have ih := mod_prod_le hW l z hz (fun w' hw' => hl w' (List.mem_cons_of_mem w hw'))
    have hw := mod_dist hW hz (hl w (List.mem_cons.2 (Or.inl rfl)))
    refine R.le_trans (norm_mul_le (z + -w) (prodZ l z)) ?_
    refine R.le_trans (rmul_le2 hw ih (R.ofQ_le (ofInt_nonneg _)) (norm_nonneg _)) ?_
    exact R.le_of_eqv (R.eqv_trans (ofQ_mulW _ _) (R.ofQ_eqv (mod_mq_pow D l.length)))

/-- The index of the quotient's edge bound: `|H| ≥ 1/(modK c D n + 1)` on `∂r` when `|ξ| ≥ 1/(c+1)` there. -/
def modK (c D n : Nat) : Nat := (c + 1) * D ^ n

theorem mod_low_pt {r : Rct} {D : Nat} (hD1 : 1 ≤ D) (hW : Q.Le ((r.x2 + -r.x1) + (r.y2 + -r.y1)) (mq D))
    {H : Cx → Cx} {l : List Cx} {n : Nat} (hl : ∀ w, w ∈ l → r.In w) (hlen : l.length = n)
    (hfac : ∀ z, r.In z → Eqv (Xi z) (prodZ l z * H z)) {z : Cx} (hz : r.In z)
    {c : Nat} (hX : R.Le (R.ofQ (invSucc c)) (norm (Xi z))) :
    R.Le (R.ofQ (invSucc (modK c D n))) (norm (H z)) := by
  show R.Le (R.ofQ (invSucc ((c + 1) * D ^ n))) _
  refine a2f_cancel (Nat.one_le_pow n D hD1) (R.le_trans hX ?_)
  refine R.le_of_eqv_of_le (norm_respects (hfac z hz)) (R.le_trans (norm_mul_le _ _) ?_)
  have hp := mod_prod_le hW l z hz hl
  rw [hlen] at hp
  exact R.mul_le_mul_nonneg hp (norm_nonneg _)

theorem mod_lowH {r : Rct} {D : Nat} (hD1 : 1 ≤ D) (hW : Q.Le ((r.x2 + -r.x1) + (r.y2 + -r.y1)) (mq D))
    {H : Cx → Cx} {l : List Cx} {n : Nat} (hl : ∀ w, w ∈ l → r.In w) (hlen : l.length = n)
    (hfac : ∀ z, r.In z → Eqv (Xi z) (prodZ l z * H z)) {c : Nat} (hlow : BdLowF r Xi c) :
    BdLowF r H (modK c D n) := fun t =>
  ⟨mod_low_pt hD1 hW hl hlen hfac (hp_in r (Q.le_refl _) (Q.le_of_lt r.hy) t) (hlow t).1,
   mod_low_pt hD1 hW hl hlen hfac (hp_in r (Q.le_of_lt r.hy) (Q.le_refl _) t) (hlow t).2.1,
   mod_low_pt hD1 hW hl hlen hfac (vp_in r (Q.le_refl _) (Q.le_of_lt r.hx) t) (hlow t).2.2.1,
   mod_low_pt hD1 hW hl hlen hfac (vp_in r (Q.le_of_lt r.hx) (Q.le_refl _) t) (hlow t).2.2.2⟩

/-! ## The product off the line, for zeros `1/(A+1)` apart -/

/-- `½ · 1/(4A+4)`. -/
abbrev moda (A : Nat) : Q := invSucc 1 * invSucc (2 * (2 * A + 1) + 1)

theorem mod_qAA (A : Nat) (y : Q) : Q.Eqv (y * moda A) (invSucc 1 * (invSucc (2 * (2 * A + 1) + 1) * y)) := by
  unfold moda Q.Eqv invSucc; simp only [mul_num, mul_den]; push_cast; iring

theorem mod_qBB (A : Nat) (δ y : Q) :
    Q.Eqv (δ * (y * moda A)) (invSucc 1 * (invSucc (2 * (2 * A + 1) + 1) * (δ * y))) := by
  unfold moda Q.Eqv invSucc; simp only [mul_num, mul_den]; push_cast; iring

theorem mod_qa_le (A : Nat) : Q.Le (moda A) (invSucc 1) :=
  Q.le_trans (Q.mul_le_mul_left' (invSucc_nonneg 1) (invSucc_le_one _)) (Q.le_of_eqv (Q.mul_one_eqv _))

theorem mod_qAB (A : Nat) {δ y : Q} (hδ : Q.Le 0 δ) (hy : Q.Le 0 y) :
    Q.Le (δ * (y * moda A)) (invSucc 1 * (δ * y)) := by
  have e1 : Q.Eqv (δ * (y * moda A)) ((δ * y) * moda A) := by
    unfold Q.Eqv; simp only [mul_num, mul_den]; push_cast; iring
  have h : Q.Le ((δ * y) * moda A) ((δ * y) * invSucc 1) := Q.mul_le_mul_left' (Q.mul_nonneg hδ hy) (mod_qa_le A)
  exact Q.le_trans (Q.le_of_eqv e1) (Q.le_trans h (Q.le_of_eqv (a2f_qcomm _ _)))

theorem mod_qa_nn (A : Nat) : Q.Le 0 (moda A) := Q.mul_nonneg (invSucc_nonneg 1) (invSucc_nonneg _)

theorem mod_qpw_nn (A n : Nat) : Q.Le 0 (Constructive.qpw (moda A) n) := qpw_nonneg' (mod_qa_nn A) n

theorem mod_qfar (A : Nat) : Q.Le (invSucc (2 * (2 * A + 1) + 1) + invSucc (2 * A + 1)) (invSucc A) :=
  Q.le_trans (Q.add_le_add (invSucc_anti (by omega)) (Q.le_refl _)) (Q.le_of_eqv (invSucc_double A))

/-- `|z₀ − zⱼ| ≥ 1/(A+1)` and `|w − zⱼ| ≤ 1/(2A+2)` give `|w − z₀| ≥ 1/(4A+4)`. -/
theorem mod_far (A : Nat) {w z0 zj : Cx} (hs : R.Le (R.ofQ (invSucc A)) (norm (z0 + -zj)))
    (hc : R.Le (norm (w + -zj)) (R.ofQ (invSucc (2 * A + 1)))) :
    R.Le (R.ofQ (invSucc (2 * (2 * A + 1) + 1))) (norm (w + -z0)) := by
  have tri : R.Le (norm (z0 + -zj)) (norm (w + -z0) + norm (w + -zj)) := by
    refine R.le_trans (R.le_of_eqv (norm_respects (show Eqv (z0 + -zj) ((z0 + -w) + (w + -zj)) from
      ⟨RE.eqv [z0.re, zj.re, w.re] (e1 := .add (.var 0) (.neg (.var 1)))
        (e2 := .add (.add (.var 0) (.neg (.var 2))) (.add (.var 2) (.neg (.var 1)))) fun v => by qringc,
       RE.eqv [z0.im, zj.im, w.im] (e1 := .add (.var 0) (.neg (.var 1)))
        (e2 := .add (.add (.var 0) (.neg (.var 2))) (.add (.var 2) (.neg (.var 1)))) fun v => by qringc⟩))) ?_
    exact R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_of_eqv (norm_sub_comm _ _)) (R.le_refl _))
  have h2 : R.Le (R.ofQ (invSucc A)) (norm (w + -z0) + R.ofQ (invSucc (2 * A + 1))) :=
    R.le_trans hs (R.le_trans tri (R.add_le_add (R.le_refl _) hc))
  refine R.le_of_add_le_add_r (Y := R.ofQ (invSucc (2 * A + 1))) (R.le_trans ?_ h2)
  exact R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le (mod_qfar A))

/-- **The product off the line**: either `|Π| ≥ aⁿ`, or `|Π| ≥ δaⁿ` and some zero is within `1/(2A+2)`
  (`a = ½·1/(4A+4)`). -/
theorem mod_prod_ge {r : Rct} {M : Nat} (A : Nat) (w : Cx) {δ : Q} (hδ0 : Q.Le 0 δ) :
    ∀ (n : Nat) (zs : Nat → ZPt r M), (∀ i, i < n → R.Le (R.ofQ δ) (norm (w + -(zs i).z))) →
      (∀ i j, i < n → j < n → i ≠ j → R.Le (R.ofQ (invSucc A)) (norm ((zs i).z + -(zs j).z))) →
      R.Le (R.ofQ (Constructive.qpw (moda A) n)) (norm (prodZ (ptsList zs n) w)) ∨
      (R.Le (R.ofQ (δ * Constructive.qpw (moda A) n)) (norm (prodZ (ptsList zs n) w)) ∧
        ∃ i, i < n ∧ R.Le (norm (w + -(zs i).z)) (R.ofQ (invSucc (2 * A + 1))))
  | 0, _, _, _ => Or.inl (R.le_of_le_of_eqv (R.le_refl _) (R.eqv_symm norm_ofR_one))
  | n + 1, zs, hd, hs => by
    have ih := mod_prod_ge A w hδ0 n (fun i => zs (i + 1)) (fun i hi => hd (i + 1) (by omega))
      (fun i j hi hj hij => hs (i + 1) (j + 1) (by omega) (by omega) (fun h => hij (Nat.succ.inj h)))
    have hN := norm_mul_ge (w + -(zs 0).z) (prodZ (ptsList (fun i => zs (i + 1)) n) w)
    have hnn : ∀ n, Q.Le 0 (δ * Constructive.qpw (moda A) n) := fun n => Q.mul_nonneg hδ0 (mod_qpw_nn A n)
    show R.Le _ (norm ((w + -(zs 0).z) * prodZ (ptsList (fun i => zs (i + 1)) n) w)) ∨
      (R.Le _ (norm ((w + -(zs 0).z) * prodZ (ptsList (fun i => zs (i + 1)) n) w)) ∧ _)
    rcases ih with hA | ⟨hB, i, hi, hc⟩
    · rcases (ltQ_margin (2 * A + 1)).cotrans (norm (w + -(zs 0).z)) with h | h
      · exact Or.inl (a2f_step (R.le_of_lt h) hA (invSucc_nonneg _) (mod_qpw_nn A n) hN (Q.le_of_eqv (mod_qAA A _)))
      · exact Or.inr ⟨a2f_step (hd 0 (Nat.succ_pos n)) hA hδ0 (mod_qpw_nn A n) hN (mod_qAB A hδ0 (mod_qpw_nn A n)),
          0, Nat.succ_pos n, R.le_of_lt h⟩
    · have hf := mod_far A (hs 0 (i + 1) (Nat.succ_pos n) (by omega) (by omega)) hc
      exact Or.inr ⟨a2f_step hf hB (invSucc_nonneg _) (hnn n) hN (Q.le_of_eqv (mod_qBB A _ _)),
        i + 1, by omega, hc⟩

theorem mod_prod_ge' {r : Rct} {M : Nat} (A : Nat) (w : Cx) {δ : Q} (hδ0 : Q.Le 0 δ) (hδ1 : Q.Le δ 1) (n : Nat)
    (zs : Nat → ZPt r M) (hd : ∀ i, i < n → R.Le (R.ofQ δ) (norm (w + -(zs i).z)))
    (hs : ∀ i j, i < n → j < n → i ≠ j → R.Le (R.ofQ (invSucc A)) (norm ((zs i).z + -(zs j).z))) :
    R.Le (R.ofQ (δ * Constructive.qpw (moda A) n)) (norm (prodZ (ptsList zs n) w)) := by
  rcases mod_prod_ge A w hδ0 n zs hd hs with hA | ⟨hB, _⟩
  · refine R.le_trans (R.ofQ_le ?_) hA
    exact Q.le_trans (Q.le_of_eqv (a2f_qcomm _ _))
      (Q.le_trans (Q.mul_le_mul_left' (mod_qpw_nn A n) hδ1) (Q.le_of_eqv (Q.mul_one_eqv _)))
  · exact hB

/-! ## The band piece -/

/-- **The constant of the band piece**: `½ · aᴺ · 1/(2(2·modK+1)+2)`, `a = ½·1/(4A+4)`, `modK = (c+1)·Dᴺ`. -/
abbrev modC (A N D c : Nat) : Q :=
  invSucc 1 * (Constructive.qpw (moda A) N * invSucc (2 * (2 * modK c D N + 1) + 1))

/-- **The band piece, generic in the height**: on a rectangle `r` with `|ξ| ≥ 1/(c+1)` on its edges and exactly `N`
  zeros inside (winding number `2πi·N`), listed **on the line** and `1/(A+1)` apart, every point `p` with
  `|Re p − ¼| ≥ δ` has `|ξ(p)| ≥ modC·δ`. -/
theorem mod_xi_low {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {x0 y0 : Q} {K : Nat}
    (hin : ∀ z, r.In z → R.Le (norm (z + -ctr x0 y0)) (R.ofQ (mq (K + 1) * invSucc 3)))
    {B0 : Nat} (hx0 : Q.Le (Q.abs x0) (mq B0)) (hy0 : Q.Le (Q.abs y0) (mq B0))
    {A : Nat} (N : Nat) (zs : Nat → ZPt r M)
    (h0s : ∀ i, i < N → Eqv (Xi (zs i).z) (ofR (R.ofQ 0)))
    (hre : ∀ i, i < N → R.Eqv (zs i).z.re (R.ofQ (invSucc 3)))
    (hap : ∀ i j, i < N → j < N → i ≠ j → R.Le (R.ofQ (invSucc A)) (norm ((zs i).z + -(zs j).z)))
    {c : Nat} (hlow : BdLowF r Xi c) (hcount : Eqv (xiCount hM c) (c2pi * ofR (R.ofQ (mq N))))
    {D : Nat} (hD1 : 1 ≤ D) (hW : Q.Le ((r.x2 + -r.x1) + (r.y2 + -r.y1)) (mq D))
    {δ : Q} (hδ0 : Q.Le 0 δ) (hδ1 : Q.Le δ 1)
    (p : ZPt r M) (hδre : R.Le (R.ofQ δ) (R.abs (p.z.re + -R.ofQ (invSucc 3)))) :
    R.Le (R.ofQ (modC A N D c * δ)) (norm (Xi p.z)) := by
  obtain ⟨H, H', hH, hHB, cH, hlowH, hfac, _, windH⟩ := quot_ge hM hM1 hin (A := A) 1 N (xiHolo hM)
    (xiHolo (bigSq_bd hx0 hy0 _)) zs h0s hap hlow
  have hw0 : Eqv (windI hH (2 * (2 * cH + 1) + 1 + 1) hM) (c2pi * ofR (R.ofQ (mq 0))) :=
    eqv_trans (cancel_add_alg (c2pi * ofR (R.ofQ (mq N))) _) (eqv_trans (add_respects (eqv_trans (eqv_symm windH) hcount)
      (eqv_refl _)) (eqv_trans (sub_self_zero _) (eqv_symm c2pi_mq0)))
  have hl : ∀ v, v ∈ ptsList zs N → r.In v := fun v hv => by
    obtain ⟨i, _, rfl⟩ := mem_ptsList _ _ hv; exact (zs i).hz
  have hlowK : BdLowF r H (modK c D N) := mod_lowH hD1 hW hl (ptsList_length _ _) hfac hlow
  have e1 := windI_mod hH (a2f_idx cH (modK c D N)) (Nat.le_refl _) hM hlowH
  have e2 := windI_mod hH (a2f_idx' cH (modK c D N)) (Nat.le_refl _) hM hlowK
  have hw0K : Eqv (windI hH (2 * (2 * modK c D N + 1) + 1 + 1) hM) (c2pi * ofR (R.ofQ (mq 0))) :=
    eqv_trans (eqv_symm e2) (eqv_trans e1 hw0)
  have hHw := low_inside hM hM1 hin hH hHB hlowK hw0K p
  have hd : ∀ i, i < N → R.Le (R.ofQ δ) (norm (p.z + -(zs i).z)) := fun j hj => by
    refine R.le_trans hδre (R.le_trans ?_ (abs_re_le (p.z + -(zs j).z)))
    show R.Le (R.abs (p.z.re + -R.ofQ (invSucc 3))) (R.abs (p.z.re + -(zs j).z.re))
    exact R.le_of_eqv (R.abs_respects (R.add_respects (R.eqv_refl _) (R.neg_respects (R.eqv_symm (hre j hj)))))
  have hP := mod_prod_ge' A p.z hδ0 hδ1 N zs hd hap
  have hN := norm_mul_ge (prodZ (ptsList zs N) p.z) (H p.z)
  refine R.le_trans (R.ofQ_le (Q.le_of_eqv (Q.eqv_symm (a2f_qfin δ (Constructive.qpw (moda A) N)
    (invSucc (2 * (2 * modK c D N + 1) + 1)))))) ?_
  exact a2f_step hP hHw (Q.mul_nonneg hδ0 (mod_qpw_nn A N)) (invSucc_nonneg _)
    (R.le_trans hN (R.le_of_eqv (norm_respects (eqv_symm (hfac p.z p.hz))))) (Q.le_refl _)

end Cx

end TDLean.Constructive

/-
  TDLean.Constructive.CxXidFull515 -- **all `21` zeros of `ξ′` up to height `51.5` are on the critical line, and they
  are simple** (W785).

  W780 counted the zeros of `ξ′` in the rectangle `r515 = [−1/2, 1] × [−103/4, 103/4]` (`w = s/2`: `−1 ≤ Re s ≤ 2`,
  `|Im s| ≤ 51.5`): there are `21`. The Rolle sample of W767 has `20` points and `19` sign changes of `Ξ′`, so it
  located `19` of them on the line; the deficit was `2`. The two missing zeros are above the last zero of `Ξ` below
  `51.5` and below its mirror image. Here they are located:

  * `Cx.xi515_ge` — `Ξ(51.5) ≥ 1/(10²¹+1)`, from the certified value of `ζ(½ + 51.5i)` and its phase (W581);
  * `Cx.xid515_neg` — `Ξ′(51.5) ≤ −1/(128(10²¹+1)+1)`: on the line `Ξ′(t) = −½·Im(ξ′/ξ)(¼ + it/2)·Ξ(t)`, and
    `Im ξ′/ξ ≥ 1/64` on the top side of the rectangle is the top-side condition `Cx.tq515` of W780;
  * the sign persists at the rational `t₁ = 51.5 − 2/(n+1)` one modulus step below (`Cx.xid_t1_neg`), and
    `Ξ′(−t₁) > 0` because `Ξ′` is odd;
  * `Cx.dsample515x` — the Rolle sample with the two points `−t₁`, `t₁` added: `22` points, `21` sign changes;
  * `Cx.xid_full_515` — **deficit `0`**: `V′ = N′ = 21`.

  With the generic statements of W783 (`Cx.LSample.full_listed`, `full_online`, `full_simple`):

  * `Cx.xid_zeros21` — `21` exact zeros of `ξ′` on the critical line in the rectangle, pairwise apart
    (no count is used);
  * `Cx.xid_zeros_515` — every zero of `ξ′` in the rectangle is `¼ + iγ/2` with `Ξ′(γ) = 0`;
  * `Cx.xid_online_515` — every zero of `ξ′` in the rectangle has `Re w = 1/4`;
  * `Cx.xid_simple_515` — every zero of `ξ′` in the rectangle is simple: `‖ξ″(w)‖ ≥ q` for one positive rational `q`.

  These are statements about one rectangle. They say nothing above height `51.5`. That the zeros of `ξ′` lie on
  the line is a consequence of the Riemann hypothesis in general; here it is checked on one rectangle. The Riemann
  hypothesis is open.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRolle515U
import TDLean.Constructive.CxZetaHalf515
import TDLean.Constructive.CxPhaseHalf515
import TDLean.Constructive.CxCountFull
import TDLean.Constructive.CxSampleExt

namespace TDLean.Constructive

open Q

open TDLean.PureReal (Sg SV.V SV.cnt)

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false
set_option Elab.async false

namespace Cx

/-! ## `Ξ(51.5) > 0` -/

/-- The box of `ζ(½ + 51.5i)` (W581). -/
abbrev zb515 : ZBox := ((⟨249537, 125000, by decide⟩, ⟨500247, 250000, by decide⟩), (⟨499989, 1000000, by decide⟩, ⟨504681, 1000000, by decide⟩))

theorem zline515_box : InZB (zLine (R.ofQ th515)) zb515 :=
  ⟨zeta_half515.1, zeta_half515.2.1, zeta_half515.2.2.1, zeta_half515.2.2.2⟩

theorem ph515_phok : phOK t515p ph515 = true := by
  have h := ph515_ok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1

/-- `e⁴³ ≤ 5·10¹⁸`. -/
abbrev c43 : Nat := 4999999999999999999

set_option maxRecDepth 100000 in
theorem exp43_le : R.Le (R.exp (R.ofQ (mq 43))) (R.ofQ (mq (c43 + 1))) :=
  R.le_trans (R.exp_ofQ_le _ (K := 140) (by decide)) (R.ofQ_le (by decide +kernel))

theorem mXi_ok43 : Q.Le (invSucc mXi) (xiKq c43 * 1) := by decide +kernel

set_option maxRecDepth 100000 in
/-- **`Ξ(51.5) ≥ 1/(10²¹ + 1)`.** -/
theorem xi515_ge : R.Le (R.ofQ (invSucc mXi)) (RXi (R.ofQ t515p)) :=
  xi_ge_of_boxes (m := 0) (k := 4) phase_half515 zline515_box (by decide +kernel) ph515 ph515_phok (n := 43)
    (by decide +kernel) exp43_le (ε := 1) (by decide) (by decide +kernel) mXi_ok43

/-! ## `Ξ′(51.5) < 0` -/

/-- The margin index of the sign of `Ξ′` at `51.5`. -/
abbrev kd515 : Nat := 128 * (mXi + 1)

/-- The midpoint of the top side of the rectangle is the point `¼ + 51.5i/2` of the critical line. -/
theorem z515_line : Eqv (⟨R.ofQ (invSucc 3), R.ofQ r515.y2⟩ : Cx) (wLine (R.ofQ t515p)) :=
  ⟨R.eqv_refl _, R.eqv_symm (R.eqv_trans (ofQ_mulW _ _) (R.ofQ_eqv (by decide)))⟩

/-- **`Ξ′(51.5) ≤ −1/(128(10²¹+1)+1)`**: the product of `Im ξ′/ξ ≥ 1/64` (the top-side condition of W780 at the
point of the line) and `Ξ(51.5) ≥ 1/(10²¹+1)`. -/
theorem xid515_neg : R.Le (RXd (R.ofQ t515p)) (R.ofQ (-invSucc kd515)) := by
  obtain ⟨hf, hq⟩ := tq515 (R.ofQ (invSucc 3)) (R.le_refl _) (R.ofQ_le (by decide))
  have h1 : R.Le (RXd (R.ofQ t515p)) (R.ofQ (-(invSucc 1 * (invSucc 63 * invSucc mXi)))) :=
    RXd_le_of_quot z515_line hf hq xi515_ge
  exact R.le_trans h1 (R.ofQ_le (Q.neg_le_neg' (by decide +kernel)))

/-! ## One modulus step below `51.5` -/

/-- `n + 1` is half the denominator of the step: `n = 2W + 1`, with `W` the modulus of `Ξ′` on `[−52, 52]` at the
precision `1/(2·kd515 + 2)`. It is never evaluated. -/
local notation "n515" => 2 * LineFn.W xidLine 52 (2 * kd515 + 1) + 1

theorem n515_pos : 1 ≤ n515 := Nat.le_add_left 1 _

/-- **The rational point `t₁ = 51.5 − 2/(n+1)`**, one modulus step of `Ξ′` below `51.5`. -/
def t1x : Q := tIn t515p n515

theorem t1x_abs : Q.Le (Q.abs t1x) (mq 52) := tIn_abs n515_pos (by decide) (by decide)

theorem t1x_ge : Q.Le (t515p + -1) t1x := tIn_ge t515p n515_pos

/-- **`Ξ′(t₁) ≤ −1/(2·kd515 + 2)`.** -/
theorem xid_t1_neg : R.Le (RXd (R.ofQ t1x)) (R.ofQ (-invSucc (2 * kd515 + 1))) :=
  lv_neg_tIn xidLine (T := 52) (K := kd515) (by decide) t1x_abs (Nat.le_refl _) xid515_neg

theorem kd515_le : 2 * kd515 + 1 ≤ sample51.dK := by
  rw [rolle51_dK]; decide

/-- The sign of `Ξ′` at `t₁`, with the margin of the Rolle sample. -/
theorem dg_t1 : DgAt sample51.dK t1x .neg := DgAt.mono kd515_le (s := .neg) xid_t1_neg

/-! ## The Rolle sample with the two new points -/

/-- A point with margin `1/2` in the rectangle is at most `101/2`. -/
theorem hi515 {p : Q} (h : Q.Le (p * invSucc 1 + invSucc 1) r515.y2) : Q.Le p (t515p + -1) := by
  unfold Q.Le at h ⊢
  simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, show (invSucc 1).num = 1 from rfl,
    show (invSucc 1).den = 2 from rfl, show r515.y2.num = 103 from rfl, show r515.y2.den = 4 from rfl,
    show t515p.num = 103 from rfl, show t515p.den = 2 from rfl, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl] at h ⊢
  push_cast at h ⊢
  omega

/-- A point with margin `1/2` in the rectangle is at least `−101/2`. -/
theorem lo515 {p : Q} (h : Q.Le (r515.y1 + invSucc 1) (p * invSucc 1)) : Q.Le (-(t515p + -1)) p := by
  unfold Q.Le at h ⊢
  simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den, show (invSucc 1).num = 1 from rfl,
    show (invSucc 1).den = 2 from rfl, show r515.y1.num = -103 from rfl, show r515.y1.den = 4 from rfl,
    show t515p.num = 103 from rfl, show t515p.den = 2 from rfl, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl] at h ⊢
  push_cast at h ⊢
  omega

theorem dpts_m515 : MOk r515 1 sample51.dpts := sample51.dpts_m

/-- **The points of the extended sample**: `−t₁`, the `20` Rolle points, `t₁`. -/
def pts515x : List (Q × Sg) := (-t1x, .pos) :: (sample51.dpts ++ [(t1x, .neg)])

theorem dwf515x : DWf sample51.dK 52 pts515x :=
  dwf_ext (DWf.mono (by rw [rolle51_T]; decide) rolle51) t1x_abs dg_t1
    (fun p hp => Q.le_trans (Q.neg_le_neg' t1x_ge) (lo515 (MOk.all dpts_m515 p hp).1))
    (fun p hp => Q.le_trans (hi515 (MOk.all dpts_m515 p hp).2) t1x_ge)
    (Q.le_trans (Q.neg_le_neg' t1x_ge) (Q.le_trans (by decide) t1x_ge))

theorem mok515x : MOk r515 n515 pts515x :=
  have h := tIn_mok (r := r515) (t := t515p) n515_pos (by decide) (by decide) (by decide) (by decide)
  mok_ext (MOk.mono n515_pos dpts_m515) h.1 h.2

/-- The signs of the extended sample, as a computation on the signs of the sample of `Ξ`. -/
theorem signs515x : pts515x.map Prod.snd = Sg.pos :: (dsgTop sample51.signs ++ [Sg.neg]) := by
  unfold pts515x
  rw [ext_signs]
  show Sg.pos :: (sample51.dsigns ++ [Sg.neg]) = _
  rw [sample51.dsigns_eq]

theorem alt515x : Alt false pts515x :=
  alt_of_altS pts515x false (by rw [signs515x]; decide +kernel)

/-- **The extended sample of `Ξ′` below height `51.5`**: `22` certified strict signs of `Ξ′`, alternating. -/
def dsample515x : LSample RXd r515 :=
  ⟨pts515x, sample51.dK, xdW 52 sample51.dK, 52, n515, alt_wf pts515x false dwf515x mok515x alt515x⟩

/-- **It has `21` sign changes.** -/
theorem dsample515x_V : SV.V dsample515x.signs = 21 := by
  show SV.V (pts515x.map Prod.snd) = 21
  rw [signs515x]
  decide +kernel

/-- **Deficit `0` for `ξ′` at height `51.5`**: the number of sign changes of the extended sample equals the number
of zeros of `ξ′` in the rectangle (W780). -/
theorem xid_full_515 : SV.V dsample515x.signs = cdXid515U.N := dsample515x_V

/-- The start datum of the bisections: the first point `−t₁`. -/
def st515x : LStart RXd := ⟨-t1x, sample51.dK, dg_abs true (dg_mirror dg_t1)⟩

/-! ## The zeros of `ξ′` up to height `51.5` -/

/-- **`21` zeros of `ξ′` on the critical line below height `51.5`**: reals `γ₀, …, γ₂₀` with `Ξ′(γᵢ) = 0` and
`ξ′(¼ + iγᵢ/2) = 0`, inside the rectangle and pairwise apart. No count is used. -/
theorem xid_zeros21 :
    ∃ (γ : Nat → R) (G : Nat), (∀ i, i < 21 → R.Eqv (RXd (γ i)) (R.ofQ 0) ∧
        Eqv (Xid (wLine (γ i))) (ofR (R.ofQ 0)) ∧ r515.In (wLine (γ i))) ∧
      ∀ i j, i < 21 → j < 21 → i ≠ j →
        R.Le (R.ofQ (invSucc G)) (norm (wLine (γ i) + -wLine (γ j))) := by
  obtain ⟨γ, h1, h2⟩ := LList.zeros xidLine st515x hd51.hx1 hd51.hx2 (dsample515x.llist xidLine)
  have e : 21 = SV.V dsample515x.signs := dsample515x_V.symm
  exact ⟨γ, _, fun i hi => h1 i (Nat.lt_of_lt_of_eq hi e),
    fun i j hi hj hij => h2 i j (Nat.lt_of_lt_of_eq hi e) (Nat.lt_of_lt_of_eq hj e) hij⟩

/-- **Every zero of `ξ′` up to height `51.5` is on the critical line**: a zero `w` of `ξ′` in
`[−1/2, 1] × [−103/4, 103/4]` (`s = 2w`: `−1 ≤ Re s ≤ 2`, `|Im s| ≤ 51.5`) is `¼ + iγ/2` for a real `γ` with
`Ξ′(γ) = 0`. -/
theorem xid_zeros_515 {w : Cx} (hw : r515.In w) (h0 : Eqv (Xid w) (ofR (R.ofQ 0))) :
    ∃ γ : R, R.Eqv (RXd γ) (R.ofQ 0) ∧ Eqv w (wLine γ) :=
  LSample.full_listed xidLine st515x cdXid515U dsample515x xid_full_515 hw h0

/-- Every zero of `ξ′` up to height `51.5` has `Re w = 1/4` (`Re s = 1/2`). -/
theorem xid_online_515 {w : Cx} (hw : r515.In w) (h0 : Eqv (Xid w) (ofR (R.ofQ 0))) :
    R.Eqv w.re (R.ofQ (invSucc 3)) :=
  LSample.full_online xidLine st515x cdXid515U dsample515x xid_full_515 hw h0

/-- **Every zero of `ξ′` up to height `51.5` is simple, with one bound**: there is a positive rational `q` with
`‖ξ″(w)‖ ≥ q` at every zero `w` of `ξ′` in the rectangle. -/
theorem xid_simple_515 : ∃ q : Q, Q.Lt 0 q ∧
    ∀ w, r515.In w → Eqv (Xid w) (ofR (R.ofQ 0)) → R.Le (R.ofQ q) (norm (Xidd w)) :=
  LSample.full_simple xidLine st515x cdXid515U dsample515x xid_full_515

end Cx

end TDLean.Constructive

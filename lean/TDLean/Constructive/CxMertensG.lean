/-
  TDLean.Constructive.CxMertensG -- **W381: a Mertens bound gives a zero-free half-plane, down to the real axis**.

  W254 (`Cx.mertens_zeta_low`) spread `ζ_C·V = 1` along horizontal chains at `|Im s| ≥ 1`, avoiding the pole.
  Here the identity is **`G·V = s − 1`** with `G = (s−1)ζ = 1 + (s−1)η` (`Cx.zeta1`), which has no pole, so the
  chain may run at any height:
  * `Cx.mGF`, `Cx.mGF_holo`: `F = G·V − (s−1)` is holomorphic on `MDom` (`Re s ≥ σ₀ + …`, `‖s‖ ≤ S`);
  * `Cx.mGF_zero_right`: `F = 0` on `Re s > 1` (`ζ·V = 1` there);
  * `Cx.mertens_G_one`: **`G·V = s − 1` on all of `Re s ≥ σ₀ + 1/(L+1)`**;
  * **`Cx.mertens_G_low`**: `‖G(s)‖ ≥ 1/((8B+8)(B_V+1))` there: near `s = 1` from `G = 1 + (s−1)η`, elsewhere
    from `‖s − 1‖ ≤ ‖G‖‖V‖`, split by one reading of `‖s − 1‖`;
  * **`Cx.mertens_zfhp`**: a Mertens bound `|M(x)| ≤ C x^{σ₀}`, `σ₀ ≥ 0`, gives `Cx.ZeroFreeHalfPlaneU σ₀`
    (uniform on boxes, hence `Cx.ZeroFreeHalfPlane σ₀`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxMertensZero
import TDLean.Constructive.CxOpen
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ### The domain -/

theorem md_edom {σ0 : R} (h0 : R.Le (R.ofQ 0) σ0) {j S : Nat} {s : Cx} (hs : MDom σ0 j j S s) : EDom j S s := by
  refine ⟨R.le_trans ?_ hs.1, hs.2⟩
  exact R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc j))
    (e2 := .add (.add (.const 0) (.const (invSucc j))) (.const 0)) fun v => by qr2))
    (R.add_le_add (R.add_le_add h0 (R.le_refl _)) (R.ofQ_le (invSucc_nonneg _)))

theorem mD_respects {σ0 : R} {j S : Nat} {a b : Cx} (h : Eqv a b) (ha : MDom σ0 j j S a) : MDom σ0 j j S b :=
  ⟨R.le_trans ha.1 (R.le_of_eqv h.1), R.le_of_eqv_of_le (norm_respects (eqv_symm h)) ha.2⟩

/-! ### `F = G·V − (s − 1)` -/

/-- **`F(s) = G(s) V(s) − (s − 1)`** on `MDom`, `G = (s−1)ζ`. -/
def mGF {σ0 : R} {C : Nat} (hM : MertensBound σ0 C) (h0 : R.Le (R.ofQ 0) σ0) (j S : Nat) (s : Cx)
    (hs : MDom σ0 j j S s) : Cx :=
  zeta1 j S s (md_edom h0 hs).1 (md_edom h0 hs).2 * mSer hM hs.2 (mdom_re hs) + -(s + -ofR (R.ofQ 1))

theorem zeta1_resp {j S j' S' : Nat} {a b : Cx} (ha : ZStrip j a) (hSa : R.Le (norm a) (R.ofQ (mq S)))
    (hb : ZStrip j' b) (hSb : R.Le (norm b) (R.ofQ (mq S'))) (h : Eqv a b) :
    Eqv (zeta1 j S a ha hSa) (zeta1 j' S' b hb hSb) :=
  add_respects (eqv_refl _) (mul_respects (add_respects h (eqv_refl _)) (eta_eqv _ _ _ _ h))

theorem mGF_resp {σ0 : R} {C : Nat} (hM : MertensBound σ0 C) (h0 : R.Le (R.ofQ 0) σ0) (j S : Nat)
    (a b : Cx) (ha : MDom σ0 j j S a) (hb : MDom σ0 j j S b) (h : Eqv a b) :
    Eqv (mGF hM h0 j S a ha) (mGF hM h0 j S b hb) :=
  add_respects (mul_respects (zeta1_resp _ _ _ _ h) (mSer_resp hM _ _ _ _ h))
    (neg_respects (add_respects h (eqv_refl _)))

theorem eta_holoE (j S : Nat) : HoloOn (EDom j S) (fun s hs => eta j S s hs.1 hs.2) :=
  HoloOn.of (eta_hasDeriv j S) (fun _ hz => eta_norm_le hz.1 hz.2) (fun _ hz => etaD_norm_le hz.1 hz.2)

theorem sub1_holoD {σ0 : R} (j S : Nat) : HoloOn (MDom σ0 j j S) (fun s _ => s + -ofR (R.ofQ 1)) :=
  holo_add (holo_id (fun _ hz => hz.2)) (holo_const _ (bd_neg one_le_mq1))

/-- **`G = (s−1)ζ` is holomorphic on `MDom`** (no pole). -/
theorem zeta1_holoD {σ0 : R} (h0 : R.Le (R.ofQ 0) σ0) (j S : Nat) :
    HoloOn (MDom σ0 j j S) (fun s hs => zeta1 j S s (md_edom h0 hs).1 (md_edom h0 hs).2) :=
  holo_add (holo_const _ one_le_mq1) (holo_mul (sub1_holoD j S)
    (holo_mono (D := EDom j S) (D' := MDom σ0 j j S) (F := fun s hs => eta j S s hs.1 hs.2)
      (fun _ hz => md_edom h0 hz) (eta_holoE j S)))

theorem mGF_holo {σ0 : R} {C : Nat} (hM : MertensBound σ0 C) (h0 : R.Le (R.ofQ 0) σ0) (j S : Nat) :
    HoloOn (MDom σ0 j j S) (mGF hM h0 j S) :=
  holo_add (holo_mul (zeta1_holoD h0 j S) (mSer_holo hM j S)) (holo_neg (sub1_holoD j S))

/-- **`F = 0` on `Re s ≥ 1 + 1/(k+1)`**: `G = (s−1)ζ` and `ζ·V = 1` there. -/
theorem mGF_zero_right {σ0 : R} {C : Nat} (hM : MertensBound σ0 C) (h0 : R.Le (R.ofQ 0) σ0)
    {j S k : Nat} {s : Cx} (hs : MDom σ0 j j S s) (hk : ZHalf k s) :
    Eqv (mGF hM h0 j S s hs) (ofR (R.ofQ 0)) := by
  refine sub_zero_of ?_
  have e1 := zeta1_eq (md_edom h0 hs).1 (md_edom h0 hs).2 ⟨k, pdom_of_zhalf hk⟩
  have e2 := zeta_mSer hM hs.2 (mdom_re hs) hk
  refine eqv_trans (mul_respects (eqv_symm e1) (eqv_refl _)) (eqv_trans (assoc3' _ _ _) ?_)
  refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans (mul_respects (eqv_symm (zeta_eqv_zetaC hk _ _ _))
    (eqv_refl _)) e2)) (mone_alg _)

/-! ### Good centres, without the pole condition -/

/-- A centre with `cx ≥ σ₀ + a` and `|cx| + |cy| ≤ S + 2 + e`. -/
abbrev GoodG (σ0 : R) (a : Q) (S : Nat) (e cx cy : Q) : Prop :=
  R.Le (σ0 + R.ofQ a) (R.ofQ cx) ∧ R.Le (R.abs (R.ofQ cx) + R.abs (R.ofQ cy)) (R.ofQ (mq (S + 2) + e))

theorem box_MD {σ0 : R} {a : Q} {S j S2 : Nat} {e cx cy wb tm : Q} (hG : GoodG σ0 a S e cx cy) {s : Cx}
    (hb : Box cx cy wb s) {t : R} (ht0 : R.Le (R.ofQ 0) t) (ht1 : R.Le t (R.ofQ tm))
    (hJ : Q.Le (invSucc j + invSucc (2 * j + 1)) (a + -wb))
    (hS : Q.Le (mq (S + 2) + e + (wb + tm) + wb) (mq S2)) :
    MDom σ0 j j S2 (s + ofR t) := by
  obtain ⟨g1, g2⟩ := hG
  have ht := R.le_of_eqv_of_le (R.abs_of_nonneg ht0) ht1
  have hre : R.Le (R.abs (s.re + t + -R.ofQ cx)) (R.ofQ (wb + tm)) :=
    R.le_trans (R.le_of_eqv (R.abs_respects (RE.eqv [s.re, t, R.ofQ cx]
      (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 2)))
      (e2 := .add (.add (.var 0) (.neg (.var 2))) (.var 1)) fun v => by qring)))
      (R.le_trans (R.abs_add_le _ _) (R.le_trans (R.add_le_add hb.1 ht) (R.le_of_eqv (R.eqv_symm
        (ofQ_add' _ _)))))
  have him : R.Le (R.abs (s.im + R.ofQ 0 + -R.ofQ cy)) (R.ofQ wb) :=
    R.le_of_eqv_of_le (R.abs_respects (RE.eqv [s.im, R.ofQ cy]
      (e1 := .add (.add (.var 0) (.const 0)) (.neg (.var 1)))
      (e2 := .add (.var 0) (.neg (.var 1))) fun v => by qringc)) hb.2
  refine ⟨?_, ?_⟩
  · show R.Le _ (s.re + t)
    have h1 : R.Le (R.ofQ cx + -s.re) (R.ofQ wb) :=
      R.le_trans (R.le_abs_self' _) (R.le_of_eqv_of_le (R.eqv_symm (R.abs_sub_comm' _ _)) hb.1)
    refine R.le_trans (R.le_of_eqv (RE.eqv [σ0] (e1 := .add (.add (.var 0) (.const (invSucc j)))
      (.const (invSucc (2 * j + 1)))) (e2 := .add (.var 0) (.const (invSucc j + invSucc (2 * j + 1))))
        fun v => by qringc)) (R.le_trans (R.add_le_add (R.le_refl σ0) (R.ofQ_le hJ)) ?_)
    refine R.le_trans (R.le_of_eqv (RE.eqv [σ0] (e1 := .add (.var 0) (.const (a + -wb)))
      (e2 := .add (.add (.var 0) (.const a)) (.neg (.const wb))) fun v => by qringc))
      (R.le_trans (R.add_le_add g1 (R.neg_le_neg h1)) ?_)
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ cx, s.re] (e1 := .add (.var 0) (.neg (.add (.var 0)
      (.neg (.var 1))))) (e2 := .add (.var 1) (.const 0)) fun v => by qringc))
      (R.add_le_add (R.le_refl _) ht0)
  · show R.Le (R.abs (s.re + t) + R.abs (s.im + R.ofQ 0)) _
    have a1 : R.Le (R.abs (s.re + t)) (R.abs (R.ofQ cx) + R.ofQ (wb + tm)) :=
      R.le_trans (abs_up _ (R.ofQ cx)) (R.add_le_add (R.le_refl _) hre)
    have a2 : R.Le (R.abs (s.im + R.ofQ 0)) (R.abs (R.ofQ cy) + R.ofQ wb) :=
      R.le_trans (abs_up _ (R.ofQ cy)) (R.add_le_add (R.le_refl _) him)
    refine R.le_trans (R.add_le_add a1 a2) (R.le_trans ?_ (R.ofQ_le hS))
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.abs (R.ofQ cx), R.abs (R.ofQ cy)]
      (e1 := .add (.add (.var 0) (.const (wb + tm))) (.add (.var 1) (.const wb)))
      (e2 := .add (.add (.add (.var 0) (.var 1)) (.const (wb + tm))) (.const wb)) fun v => by qring))
      (R.le_trans (R.add_le_add (R.add_le_add g2 (R.le_refl _)) (R.le_refl _)) (R.le_of_eqv (RE.eqv []
        (e1 := .add (.add (.const (mq (S + 2) + e)) (.const (wb + tm))) (.const wb))
        (e2 := .const (mq (S + 2) + e + (wb + tm) + wb)) fun _ => Q.eqv_refl _)))

theorem path_goodG {σ0 : R} {L S : Nat} {d x y δ e : Q} {s : Cx}
    (hre : R.Le (σ0 + R.ofQ (invSucc L)) s.re) (hS : R.Le (norm s) (R.ofQ (mq S)))
    (ex : R.Le (R.abs (s.re + -R.ofQ x)) (R.ofQ δ)) (ey : R.Le (R.abs (s.im + -R.ofQ y)) (R.ofQ δ))
    (hδe : Q.Le (δ + δ) e) (hδ0 : Q.Le 0 δ) (hd : Q.Le 0 d) (i : Nat) :
    GoodG σ0 (invSucc L + -e) S e (hPth d x y i).1 (hPth d x y i).2 := by
  have hδ : Q.Le δ e := Q.le_trans (le_add_of_nonneg_right hδ0) hδe
  show GoodG σ0 (invSucc L + -e) S e (x + rr d 2 i) y
  have hr0 := rr_nonneg d 2 i
  have hr2 := rr_le hd (show Q.Le 0 2 by unfold Q.Le; decide) i
  generalize rr d 2 i = r at hr0 hr2
  have ecx : R.Eqv (R.ofQ (x + r)) (R.ofQ x + R.ofQ r) := ofQ_add' _ _
  have hx := lo_of_abs ex
  refine ⟨?_, ?_⟩
  · refine R.le_trans (R.le_of_eqv (RE.eqv [σ0] (e1 := .add (.var 0) (.const (invSucc L + -e)))
      (e2 := .add (.add (.var 0) (.const (invSucc L))) (.neg (.const e))) fun v => by qringc))
      (R.le_trans (R.add_le_add hre (R.neg_le_neg (R.ofQ_le hδ))) (R.le_trans hx ?_))
    refine R.le_of_le_of_eqv (R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ x] (e1 := .var 0)
      (e2 := .add (.var 0) (.const 0)) fun v => by qringc)) (R.add_le_add (R.le_refl _) (R.ofQ_le hr0)))
      (R.eqv_symm ecx)
  · have a0 : R.Le (R.abs (R.ofQ (x + r))) (R.abs (R.ofQ x) + R.ofQ 2) :=
      R.le_of_eqv_of_le (R.abs_respects (R.eqv_symm ecx) |> R.eqv_symm) (R.le_trans (R.abs_add_le _ _)
        (R.add_le_add (R.le_refl _) (R.le_of_eqv_of_le (R.abs_of_nonneg (R.ofQ_le hr0)) (R.ofQ_le hr2))))
    have a1 := R.le_trans (abs_up (R.ofQ x) s.re) (R.add_le_add (R.le_refl _)
      (R.le_of_eqv_of_le (R.abs_sub_comm' _ _) ex))
    have a2 := R.le_trans (abs_up (R.ofQ y) s.im) (R.add_le_add (R.le_refl _)
      (R.le_of_eqv_of_le (R.abs_sub_comm' _ _) ey))
    have hxy : R.Le (R.abs (R.ofQ x) + R.abs (R.ofQ y)) (R.ofQ (mq S + e)) := by
      refine R.le_trans (R.add_le_add a1 a2) (R.le_trans (R.le_of_eqv (RE.eqv [R.abs s.re, R.abs s.im]
        (e1 := .add (.add (.var 0) (.const δ)) (.add (.var 1) (.const δ)))
        (e2 := .add (.add (.var 0) (.var 1)) (.const (δ + δ))) fun v => by qring))
        (R.le_trans (R.add_le_add hS (R.ofQ_le hδe)) (R.le_of_eqv (R.eqv_symm (ofQ_add' _ _)))))
    refine R.le_trans (R.add_le_add a0 (R.le_refl _)) (R.le_trans (R.le_of_eqv (RE.eqv [R.abs (R.ofQ x),
      R.abs (R.ofQ y)] (e1 := .add (.add (.var 0) (.const 2)) (.var 1))
      (e2 := .add (.add (.var 0) (.var 1)) (.const 2)) fun v => by qr2)) (R.le_trans
        (R.add_le_add hxy (R.le_refl _)) (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (mq S + e)) (.const 2))
          (e2 := .const (mq (S + 2) + e)) fun v => by
            simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den,
              show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; push_cast; iring))))

/-- **`F = 0` on the start circle** (`Re ≥ 3/2`). -/
theorem start_zeroG {σ0 : R} {C : Nat} (hM : MertensBound σ0 C) (h0 : R.Le (R.ofQ 0) σ0) {j S m : Nat}
    {d x y : Q} (hx : Q.Le (-invSucc (64 * m + 63)) x) (t : R)
    (ht : MDom σ0 j j S (cpath (ctr (hPth d x y 0).1 (hPth d x y 0).2) (R.ofQ (rho (32 * m + 31))) t)) :
    Eqv (mGF hM h0 j S _ ht) (ofR (R.ofQ 0)) := by
  refine mGF_zero_right hM h0 (k := 1) ht ?_
  have hc := R.le_trans (abs_re_le _) (norm_cpath_sub (ctr (hPth d x y 0).1 (hPth d x y 0).2)
    (rho (32 * m + 31)) (invSucc_nonneg _) t)
  have lo := hi_of_abs hc
  exact R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_add' _ _))) (R.le_trans (R.ofQ_le (Q.le_trans (c0M m)
    (Q.add_le_add (Q.add_le_add hx (rr_two0 d)) (Q.le_refl _)))) (R.le_trans (R.le_of_eqv (ofQ_sub _ _)) lo))

/-- The target is in the domain. -/
theorem mD_of {σ0 : R} {L S : Nat} {s : Cx} (hre : R.Le (σ0 + R.ofQ (invSucc L)) s.re)
    (hS : R.Le (norm s) (R.ofQ (mq S))) : MDom σ0 (4 * L + 3) (4 * L + 3) (S + 3) s := by
  have hJ : Q.Le (invSucc (4 * L + 3) + invSucc (2 * (4 * L + 3) + 1)) (invSucc L) :=
    Q.le_trans (cJM (m := 64 * L + 63) rfl) (Q.le_of_le_of_eqv (Q.add_le_add (Q.add_le_add (Q.le_refl _)
      (Q.neg_le_neg' (invSucc_nonneg _))) (Q.neg_le_neg' (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))))
      (by unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den, show (0 : Q).num = 0 from rfl,
        show (0 : Q).den = 1 from rfl]; push_cast; iring))
  refine ⟨R.le_trans ?_ hre, R.le_mq_up hS (by omega)⟩
  refine R.le_trans (R.le_of_eqv (RE.eqv [σ0] (e1 := .add (.add (.var 0) (.const (invSucc (4 * L + 3))))
    (.const (invSucc (2 * (4 * L + 3) + 1))))
    (e2 := .add (.var 0) (.const (invSucc (4 * L + 3) + invSucc (2 * (4 * L + 3) + 1)))) fun v => by qringc))
    (R.add_le_add (R.le_refl _) (R.ofQ_le hJ))

/-- **`F = G V − (s−1) = 0`** for every `s` with `Re s ≥ σ₀ + 1/(L+1)`, `‖s‖ ≤ S`. -/
theorem mertens_G_identity {σ0 : R} {C : Nat} (hM : MertensBound σ0 C) (h0 : R.Le (R.ofQ 0) σ0)
    {L S : Nat} {s : Cx} (hre : R.Le (σ0 + R.ofQ (invSucc L)) s.re) (hS : R.Le (norm s) (R.ofQ (mq S)))
    (hs : MDom σ0 (4 * L + 3) (4 * L + 3) (S + 3) s) :
    Eqv (mGF hM h0 (4 * L + 3) (S + 3) s hs) (ofR (R.ofQ 0)) := by
  obtain ⟨m, hm⟩ : ∃ m, m = 64 * L + 63 := ⟨_, rfl⟩
  have ex := R.abs_sub_seq s.re (64 * m + 63)
  have ey := R.abs_sub_seq s.im (64 * m + 63)
  generalize s.re.seq (64 * m + 63) = x at ex
  generalize s.im.seq (64 * m + 63) = y at ey
  have hd : Q.Le 0 (invSucc (16 * m + 15)) := invSucc_nonneg _
  have hδ0 : Q.Le 0 (invSucc (64 * m + 63)) := invSucc_nonneg _
  have good := path_goodG (d := invSucc (16 * m + 15)) hre hS ex ey (cδ m) hδ0 hd
  have hx : Q.Le (-invSucc (64 * m + 63)) x := by
    have hre0 : R.Le (R.ofQ 0) s.re := R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0)
      (e2 := .add (.const 0) (.const 0)) fun v => by qr2)) (R.add_le_add h0 (R.ofQ_le (invSucc_nonneg L)))) hre
    refine R.ofQ_le_reflect (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-invSucc (64 * m + 63)))
      (e2 := .add (.const 0) (.neg (.const (invSucc (64 * m + 63))))) fun v => by qringc))
      (R.le_trans (R.add_le_add hre0 (R.le_refl _)) (lo_of_abs ex)))
  have hwb : Q.Le 0 (mq 4 * rho m) := Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)
  have hbox : ∀ i z, Box (hPth (invSucc (16 * m + 15)) x y i).1 (hPth (invSucc (16 * m + 15)) x y i).2
      (mq 4 * rho m) z → MDom σ0 (4 * L + 3) (4 * L + 3) (S + 3) z := fun i z hb =>
    mD_respects (eqv_symm (cz_eqv z)) (box_MD (good i) hb (t := R.ofQ 0) (R.le_refl _)
      (R.ofQ_le (invSucc_nonneg m)) (cJM hm) (cS hm S))
  have hsh : ∀ i z, Box (hPth (invSucc (16 * m + 15)) x y i).1 (hPth (invSucc (16 * m + 15)) x y i).2
      (mq 4 * rho m) z → ∀ M, m ≤ M → MDom σ0 (4 * L + 3) (4 * L + 3) (S + 3) (z + ofR (R.ofQ (invSucc M))) :=
    fun i z hb M hM' => box_MD (good i) hb (R.ofQ_le (invSucc_nonneg M)) (R.ofQ_le (invSucc_anti hM'))
      (cJM hm) (cS hm S)
  have ch := chain_spread (E := MDom σ0 (4 * L + 3) (4 * L + 3) (S + 3)) (fun h ha => mD_respects h ha)
    (mGF_resp hM h0 _ _) (mGF_holo hM h0 _ _) (hPth (invSucc (16 * m + 15)) x y) hwb hbox hsh
    (m := m) (M := 32 * m + 31) (Q.le_refl _) (cM m) (add_nonneg hd hd) (fun i => hPth_step hd i)
    (fun t ht => start_zeroG hM h0 hx t ht)
  refine ch (32 * m + 32) s ?_ hs
  show R.Le (R.abs (s.re + -R.ofQ (x + rr (invSucc (16 * m + 15)) 2 (32 * m + 32))) +
    R.abs (s.im + -R.ofQ y)) _
  rw [rr_end2 hd (cId2 m) (Nat.le_refl _)]
  have e1 : R.Eqv (R.ofQ (x + 0)) (R.ofQ x) := R.ofQ_eqv (by
    unfold Q.Eqv; simp only [add_num, add_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl]; push_cast; iring)
  exact R.le_trans (R.add_le_add (R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.eqv_refl _)
    (R.neg_respects e1))) ex) ey) (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_add' _ _))) (R.ofQ_le (cδq m)))

/-- **`G·V = s − 1`** on `Re s ≥ σ₀ + 1/(L+1)`, `‖s‖ ≤ S`. -/
theorem mertens_G_one {σ0 : R} {C : Nat} (hM : MertensBound σ0 C) (h0 : R.Le (R.ofQ 0) σ0)
    {L S : Nat} {s : Cx} (hre : R.Le (σ0 + R.ofQ (invSucc L)) s.re) (hS : R.Le (norm s) (R.ofQ (mq S)))
    (hs : MDom σ0 (4 * L + 3) (4 * L + 3) (S + 3) s) :
    Eqv (zeta1 (4 * L + 3) (S + 3) s (md_edom h0 hs).1 (md_edom h0 hs).2 * mSer hM hs.2 (mdom_re hs))
      (s + -ofR (R.ofQ 1)) :=
  eqv_of_sub_zero (mertens_G_identity hM h0 hre hS hs)

/-! ### The lower bound -/

theorem cx_add_sub (a X : Cx) : Eqv a ((a + X) + -X) :=
  ⟨RE.eqv [a.re, X.re] (e1 := .var 0) (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 1))) fun v => by qr2,
   RE.eqv [a.im, X.im] (e1 := .var 0) (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 1))) fun v => by qr2⟩

theorem qg_a (B : Nat) : Q.Le (invSucc (4 * B + 3) + invSucc (8 * B + 7)) (invSucc (2 * B + 1)) := by
  unfold Q.Le invSucc; simp only [add_num, add_den]; push_cast
  have hb : (0 : Int) ≤ (B : Int) := Int.natCast_nonneg B
  generalize (B : Int) = b at *
  have h2 : 0 ≤ b * b := Int.mul_nonneg hb hb
  iring_nf; iring_nf at h2; omega

theorem qg_b (B : Nat) : Q.Le (invSucc 1) (1 + -(invSucc (2 * B + 1) * mq B)) := by
  unfold Q.Le invSucc mq ofInt; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den,
    show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; push_cast; iring_nf; omega

theorem qg_c (B : Nat) {r : Q} (h : Q.Lt (invSucc (4 * B + 3)) r) :
    Q.Le (invSucc (8 * B + 7)) (r + -invSucc (8 * B + 7)) := by
  have e : Q.Eqv (invSucc (4 * B + 3)) (invSucc (8 * B + 7) + invSucc (8 * B + 7)) := by
    unfold Q.Eqv invSucc; simp only [add_num, add_den]; push_cast; iring
  have e2 : Q.Eqv (invSucc (8 * B + 7)) ((invSucc (8 * B + 7) + invSucc (8 * B + 7)) + -invSucc (8 * B + 7)) := by
    unfold Q.Eqv invSucc; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring
  exact Q.le_trans (Q.le_of_eqv e2) (Q.add_le_add (Q.le_trans (Q.le_of_eqv (Q.eqv_symm e)) (Q.le_of_lt h))
    (Q.le_refl _))

theorem qg_d (B V : Nat) : Q.Le (invSucc ((8 * B + 8) * (V + 1)) * mq (V + 1)) (invSucc (8 * B + 7)) := by
  unfold Q.Le invSucc mq ofInt; simp only [mul_num, mul_den]; push_cast; iring_nf; omega

theorem qg_e (B V : Nat) : Q.Le (invSucc ((8 * B + 8) * (V + 1))) (invSucc 1) :=
  invSucc_anti (by have : 8 ≤ (8 * B + 8) * (V + 1) := Nat.le_trans (by omega) (Nat.le_mul_of_pos_right _ (Nat.succ_pos V)); omega)

/-- **`‖G(s)‖ ≥ 1/((8B+8)(B_V+1))`** on `Re s ≥ σ₀ + 1/(L+1)`, `‖s‖ ≤ S`, where `B = η`'s bound and `B_V` the
  bound of the Mertens series `V`. -/
theorem mertens_G_low {σ0 : R} {C : Nat} (hM : MertensBound σ0 C) (h0 : R.Le (R.ofQ 0) σ0)
    {L S : Nat} {s : Cx} (hre : R.Le (σ0 + R.ofQ (invSucc L)) s.re) (hS : R.Le (norm s) (R.ofQ (mq S)))
    (hs : MDom σ0 (4 * L + 3) (4 * L + 3) (S + 3) s) :
    R.Le (R.ofQ (invSucc ((8 * etaB (4 * L + 3) (S + 3) + 8) * (C * dKm (S + 3) * (4 * L + 3 + 2) + 2 + 1))))
      (norm (zeta1 (4 * L + 3) (S + 3) s (md_edom h0 hs).1 (md_edom h0 hs).2)) := by
  have hV : R.Le (norm (mSer hM hs.2 (mdom_re hs))) (R.ofQ (mq (C * dKm (S + 3) * (4 * L + 3 + 2) + 2))) :=
    dLim_bd _
  have hη := eta_norm_le (md_edom h0 hs).1 (md_edom h0 hs).2
  have hone := mertens_G_one hM h0 hre hS hs
  generalize C * dKm (S + 3) * (4 * L + 3 + 2) + 2 = BV at hV ⊢
  generalize etaB (4 * L + 3) (S + 3) = B at hη ⊢
  have hBV : R.Le (norm (mSer hM hs.2 (mdom_re hs))) (R.ofQ (mq (BV + 1))) := R.le_trans hV (mq_cast_le (Nat.le_succ _))
  cases (inferInstance : Decidable (Q.Le ((norm (s + -ofR (R.ofQ 1))).seq (8 * B + 7)) (invSucc (4 * B + 3)))) with
  | isTrue hr =>
    have hn : R.Le (norm (s + -ofR (R.ofQ 1))) (R.ofQ (invSucc (2 * B + 1))) :=
      R.le_trans (rhiN _ (8 * B + 7)) (R.ofQ_le (Q.le_trans (Q.add_le_add hr (Q.le_refl _)) (qg_a B)))
    have hX : R.Le (norm ((s + -ofR (R.ofQ 1)) * eta (4 * L + 3) (S + 3) s (md_edom h0 hs).1 (md_edom h0 hs).2))
        (R.ofQ (invSucc (2 * B + 1) * mq B)) :=
      R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 hn hη (R.ofQ_le (invSucc_nonneg _)) (norm_nonneg _))
        (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (invSucc (2 * B + 1))) (.const (mq B)))
          (e2 := .const (invSucc (2 * B + 1) * mq B)) fun _ => Q.eqv_refl _)))
    show R.Le _ (norm (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * eta (4 * L + 3) (S + 3) s (md_edom h0 hs).1 (md_edom h0 hs).2))
    have h1 : R.Le (R.ofQ 1) (norm (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * eta (4 * L + 3) (S + 3) s (md_edom h0 hs).1 (md_edom h0 hs).2) +
        R.ofQ (invSucc (2 * B + 1) * mq B)) :=
      R.le_of_eqv_of_le (R.eqv_symm norm_ofR_one) (R.le_of_eqv_of_le (norm_respects ((cx_add_sub (ofR (R.ofQ 1))
        ((s + -ofR (R.ofQ 1)) * eta (4 * L + 3) (S + 3) s (md_edom h0 hs).1 (md_edom h0 hs).2))))
        (R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_refl _) (R.le_of_eqv_of_le (norm_neg _) hX))))
    refine R.le_trans (R.ofQ_le (Q.le_trans (qg_e B BV) (qg_b B))) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (1 + -(invSucc (2 * B + 1) * mq B)))
      (e2 := .add (.const 1) (.neg (.const (invSucc (2 * B + 1) * mq B)))) fun _ => Q.eqv_refl _))
      (R.le_trans (R.add_le_add h1 (R.le_refl _)) (R.le_of_eqv ?_))
    exact RE.eqv [norm (ofR (R.ofQ 1) + (s + -ofR (R.ofQ 1)) * eta (4 * L + 3) (S + 3) s (md_edom h0 hs).1 (md_edom h0 hs).2)]
      (e1 := .add (.add (.var 0) (.const (invSucc (2 * B + 1) * mq B))) (.neg (.const (invSucc (2 * B + 1) * mq B))))
      (e2 := .var 0) fun v => by qr2
  | isFalse hr =>
    have hn : R.Le (R.ofQ (invSucc (8 * B + 7))) (norm (s + -ofR (R.ofQ 1))) :=
      R.le_trans (R.ofQ_le (qg_c B (Q.lt_of_not_le hr))) (rloN _ _)
    have h2 : R.Le (norm (s + -ofR (R.ofQ 1))) (R.ofQ (mq (BV + 1)) *
        norm (zeta1 (4 * L + 3) (S + 3) s (md_edom h0 hs).1 (md_edom h0 hs).2)) :=
      R.le_of_eqv_of_le (norm_respects (eqv_symm hone)) (R.le_trans (norm_mul_le _ _)
        (R.le_trans (R.mul_le_mul_left' (norm_nonneg _) hBV) (R.le_of_eqv (RE.eqv
          [norm (zeta1 (4 * L + 3) (S + 3) s (md_edom h0 hs).1 (md_edom h0 hs).2)]
          (e1 := .mul (.var 0) (.const (mq (BV + 1)))) (e2 := .mul (.const (mq (BV + 1))) (.var 0)) fun v => by qr2))))
    exact div_out1 (R.le_trans hn h2) (qg_d B BV)

/-! ### Mertens bounds and half-planes -/

/-- **A Mertens bound `|M(x)| ≤ C x^{σ₀}` (`σ₀ ≥ 0`) gives the uniform zero-free half-plane `Re s > σ₀`.** -/
theorem mertens_zfhp {σ0 : R} {C : Nat} (hM : MertensBound σ0 C) (h0 : R.Le (R.ofQ 0) σ0) :
    ZeroFreeHalfPlaneU σ0 := fun m S => by
  refine ⟨(8 * etaB (4 * m + 3) (S + 3) + 8) * (C * dKm (S + 3) * (4 * m + 3 + 2) + 2 + 1), ?_⟩
  intro j S' s hs hS' hS hre
  have hD := mD_of (L := m) hre hS
  exact R.le_trans (mertens_G_low hM h0 hre hS hD) (R.le_of_eqv (norm_respects (zeta1_resp _ _ _ _ (eqv_refl s))))

theorem q_half_split (m : Nat) : Q.Eqv (invSucc 1 + invSucc (2 * m + 1) + invSucc (2 * m + 1)) (invSucc 1 + invSucc m) := by
  unfold Q.Eqv invSucc; simp only [add_num, add_den]; push_cast; iring

/-- **`M(x) = O(x^{1/2+ε})` for every `ε` gives the uniform zero-free half-plane `Re s > 1/2`**: the right half of
  RH. -/
theorem mertensHalf_zfhp (h : MertensHalf) : ZeroFreeHalfPlaneU (R.ofQ (invSucc 1)) := fun m S => by
  obtain ⟨C, hC⟩ := h (2 * m + 1)
  have h0 : R.Le (R.ofQ 0) (R.ofQ (invSucc 1 + invSucc (2 * m + 1))) :=
    R.ofQ_le (Q.add_nonneg (invSucc_nonneg _) (invSucc_nonneg _))
  obtain ⟨k, hk⟩ := mertens_zfhp hC h0 (2 * m + 1) S
  refine ⟨k, fun j S' s hs hS' hS hre => hk j S' s hs hS' hS (R.le_trans ?_ hre)⟩
  exact R.le_of_eqv (RE.eqv [] (e1 := .add (.const (invSucc 1 + invSucc (2 * m + 1))) (.const (invSucc (2 * m + 1))))
    (e2 := .add (.const (invSucc 1)) (.const (invSucc m))) fun v => by
      simp only [RE.ev]; unfold Q.Eqv invSucc; simp only [add_num, add_den]; push_cast; iring)

end Cx

end TDLean.Constructive

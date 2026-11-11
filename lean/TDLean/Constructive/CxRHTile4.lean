/-
  TDLean.Constructive.CxRHTile4 -- **Tile covers with shared expansions** (W760).

  The tile covers of W758 (`Cx.bt_chkG`, `Cx.tileSys`) with the leaf check of `Cx.zgLow4` (W760) in place of
  `Cx.zgLow`: a `leafG T q` is now any rectangle inside the disc of the expansion `T`, and many leaves of a tree
  name the same `T`. The term checks of `T` (`Cx.ZTTerms T`) and its coefficient check (`Cx.ZTCoef T`) are proved
  once and used by every leaf; a leaf costs one kernel call.

  * `Cx.bt_chk4 q t σ₁ σ₂ τ₁ τ₂`: the check of a tree; `Cx.bt_cover4`: a checked tree bounds `‖(s − 1) ζ(s)‖`.
  * `Cx.band_of_tiles4`, `Cx.rhTest_of_tiles4`: the band bound and the test of box `n` from a checked tree.
  * `Cx.tileSys4`: the certificate system; `Cx.tileSys4_passes`, `Cx.tileSys4_rh`.

  Nothing here proves the Riemann hypothesis: an instance is a statement about one box of bounded height.
  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRHTile
import TDLean.Constructive.CxZetaTile4

namespace TDLean.Constructive

open Q

namespace Cx

/-- A `G` leaf on a shared expansion: the rectangle check at its own bound `q ≥ q₀`, the term checks and the
coefficient check of the expansion. -/
def bt_LG4 (q0 : Q) (T : ZT) (q σ1 σ2 τ1 τ2 : Q) : Bool :=
  zgLow4 σ1 σ2 τ1 τ2 T q && decide (Q.Le q0 q) && bt_terms T && gsChk T T.K

theorem bt_LG4_sound {q0 : Q} (T : ZT) (q σ1 σ2 τ1 τ2 : Q) (h : bt_LG4 q0 T q σ1 σ2 τ1 τ2 = true) (s : Cx)
    (hin : bt_In σ1 σ2 τ1 τ2 s) : bt_GLow q0 s := fun j S hs hS a => by
  simp only [bt_LG4, Bool.and_eq_true, decide_eq_true_eq] at h
  exact R.le_trans (R.ofQ_le h.1.1.2)
    (ztile_G_low4 T h.1.1.1 (bt_terms_spec h.1.2) h.2 hin.1 hin.2.1 hin.2.2.1 hin.2.2.2 hs hS a)

/-- **The check of a cover with shared expansions**: every leaf bounds `‖(s − 1) ζ(s)‖ ≥ q₀` on its rectangle. -/
def bt_chk4 (q0 : Q) : BT → Q → Q → Q → Q → Bool := bt_chk (bt_LG4 q0) (bt_LZG q0)

/-- **A checked cover bounds `G`** at every point of its rectangle outside the holes. -/
theorem bt_cover4 {q0 σ1 σ2 τ1 τ2 : Q} (t : BT) (hc : bt_chk4 q0 t σ1 σ2 τ1 τ2 = true) {s : Cx}
    (hin : bt_In σ1 σ2 τ1 τ2 s) (hav : bt_Avoid t σ1 σ2 τ1 τ2 s) : bt_GLow q0 s :=
  bt_sound (bt_GLow_stable q0) bt_LG4_sound bt_LZG_sound t σ1 σ2 τ1 τ2 hc s hin hav

/-! ## Assembling an instance: one lemma per node -/

theorem bt_leafG4 {q0 q σ1 σ2 τ1 τ2 : Q} {T : ZT} (h : zgLow4 σ1 σ2 τ1 τ2 T q = true) (hq : Q.Le q0 q)
    (ht : ZTTerms T) (hg : ZTCoef T) : bt_chk4 q0 (.leafG T q) σ1 σ2 τ1 τ2 = true := by
  show (zgLow4 σ1 σ2 τ1 τ2 T q && decide (Q.Le q0 q) && bt_terms T && gsChk T T.K) = true
  rw [h, decide_eq_true hq, bt_terms_of ht, show gsChk T T.K = true from hg]; rfl

theorem bt_leafZG4 {q0 q σ1 σ2 τ1 τ2 : Q} {T : ZT} (h : ztLow σ1 σ2 τ1 τ2 T q = true)
    (hq : Q.Le q0 (invSucc 1 * (q * bt_rho σ1 σ2 τ1))) (h0 : Q.Le 0 (bt_rho σ1 σ2 τ1)) (ht : ZTTerms T) :
    bt_chk4 q0 (.leafZ T q) σ1 σ2 τ1 τ2 = true := by
  show (ztLow σ1 σ2 τ1 τ2 T q && decide (Q.Le q0 (invSucc 1 * (q * bt_rho σ1 σ2 τ1))) &&
    decide (Q.Le 0 (bt_rho σ1 σ2 τ1)) && bt_terms T) = true
  rw [h, decide_eq_true hq, decide_eq_true h0, bt_terms_of ht]; rfl

theorem bt_hole4 (q0 σ1 σ2 τ1 τ2 : Q) : bt_chk4 q0 .hole σ1 σ2 τ1 τ2 = true := rfl

theorem bt_hs4 {q0 c σ1 σ2 τ1 τ2 : Q} {l r : BT} (hl : bt_chk4 q0 l σ1 c τ1 τ2 = true)
    (hr : bt_chk4 q0 r c σ2 τ1 τ2 = true) : bt_chk4 q0 (.hs c l r) σ1 σ2 τ1 τ2 = true := by
  show (bt_chk4 q0 l σ1 c τ1 τ2 && bt_chk4 q0 r c σ2 τ1 τ2) = true
  rw [hl, hr]; rfl

theorem bt_vs4 {q0 c σ1 σ2 τ1 τ2 : Q} {l r : BT} (hl : bt_chk4 q0 l σ1 σ2 τ1 c = true)
    (hr : bt_chk4 q0 r σ1 σ2 c τ2 = true) : bt_chk4 q0 (.vs c l r) σ1 σ2 τ1 τ2 = true := by
  show (bt_chk4 q0 l σ1 σ2 τ1 c && bt_chk4 q0 r σ1 σ2 c τ2) = true
  rw [hl, hr]; rfl

/-! ## The band bound of a box -/

/-- **The band bound from a cover with shared expansions** (the statement of `Cx.band_of_tiles`). -/
theorem band_of_tiles4 {m S KB : Nat} {σ1 σ2 τ2 : Q} (t : BT)
    (hc : bt_chk4 (invSucc KB) t σ1 σ2 0 τ2 = true) (hf : bt_full t = true)
    (h1 : Q.Le σ1 (invSucc 1 + invSucc (2 * m + 1))) (h2 : Q.Le ⟨5, 4, by decide⟩ σ2)
    (h3 : Q.Le (mq (S + 4) + -σ1) τ2) : BandBound m S KB := by
  intro s hs hS hre1 hre2 hap
  have hx1 : R.Le (R.ofQ σ1) s.re := R.le_trans (R.ofQ_le h1) (R.le_of_eqv_of_le (ofQ_add' _ _) hre1)
  have hx2 : R.Le s.re (R.ofQ σ2) := R.le_trans hre2 (R.ofQ_le h2)
  have hS0 : R.Le (R.abs s.re + R.abs s.im) (R.ofQ (mq (S + 4))) := hS
  have him : R.Le (R.abs s.im) (R.ofQ τ2) := R.le_trans
    (R.le_of_eqv_of_le (RE.eqv [R.abs s.re, R.abs s.im] (e1 := .var 1)
      (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) fun v => by zq)
      (zx_sub_hi hS0 (R.le_trans hx1 (R.le_abs_self' _)))) (R.ofQ_le h3)
  have up : ∀ z : Cx, R.Le (R.ofQ σ1) z.re → R.Le z.re (R.ofQ σ2) → R.Le (R.ofQ 0) z.im →
      R.Le z.im (R.ofQ τ2) → bt_GLow (invSucc KB) z := fun z a b c d =>
    bt_cover4 t hc ⟨a, b, c, d⟩ (bt_full_avoid z t σ1 σ2 0 τ2 hf)
  refine bt_le_stable fun hn => hn ?_
  have hneg : R.Le s.im (R.ofQ 0) := bt_le_total fun hpos =>
    hn (up s hx1 hx2 hpos (R.le_trans (R.le_abs_self' _) him) 2 (S + 4) hs hS ⟨_, hap⟩)
  have hc0 : R.Le (R.ofQ 0) (-s.im) := R.le_trans (R.le_trans (R.ofQ_le (by decide))
    (R.le_of_eqv (R.eqv_symm (ofQ_negc 0)))) (R.neg_le_neg hneg)
  exact bt_GLow_conj (s := s) (up (conj s) hx1 hx2 hc0 (R.le_trans (bt_neg_le_abs _) him)) 2 (S + 4) hs hS ⟨_, hap⟩

/-- **The test of box `n` from a cover with shared expansions**, at every level `K ≥ 3·modKbox KB + 2`. -/
theorem rhTest_of_tiles4 {n KB : Nat} {σ1 σ2 τ2 : Q} (t : BT)
    (hc : bt_chk4 (invSucc KB) t σ1 σ2 0 τ2 = true) (hf : bt_full t = true)
    (h1 : Q.Le σ1 (invSucc 1 + invSucc (2 * n + 1))) (h2 : Q.Le ⟨5, 4, by decide⟩ σ2)
    (h3 : Q.Le (mq (n + 4) + -σ1) τ2) {K : Nat} (hK : 3 * modKbox KB + 2 ≤ K) : rhTest n K = true :=
  rhTest_of_band_ge (band_of_tiles4 t hc hf h1 h2 h3) hK

/-! ## Covers with shared expansions as certificates -/

/-- **The check of instance `n` against a cover with shared expansions**: a Boolean function of the certificate. -/
def tileChk4 (n : Nat) (c : TileCert) : Bool :=
  bt_chk4 (invSucc c.KB) c.t c.σ1 c.σ2 0 c.τ2 && bt_full c.t &&
    decide (Q.Le c.σ1 (invSucc 1 + invSucc (2 * n + 1))) && decide (Q.Le ⟨5, 4, by decide⟩ c.σ2) &&
    decide (Q.Le (mq (n + 4) + -c.σ1) c.τ2)

theorem tile_sound4 (n : Nat) (c : TileCert) (h : tileChk4 n c = true) : rhTest n (tileLvl n c) = true := by
  simp only [tileChk4, Bool.and_eq_true, decide_eq_true_eq] at h
  exact rhTest_of_tiles4 c.t h.1.1.1.1 h.1.1.1.2 h.1.1.2 h.1.2 h.2 (Nat.le_refl _)

/-- **Covers with shared expansions as a certificate system.** -/
def tileSys4 : CertSys := CertSys.mk TileCert tileChk4 tileLvl tile_sound4

theorem tileChk4_of {n KB : Nat} {σ1 σ2 τ2 : Q} (t : BT)
    (hc : bt_chk4 (invSucc KB) t σ1 σ2 0 τ2 = true) (hf : bt_full t = true)
    (h1 : Q.Le σ1 (invSucc 1 + invSucc (2 * n + 1))) (h2 : Q.Le ⟨5, 4, by decide⟩ σ2)
    (h3 : Q.Le (mq (n + 4) + -σ1) τ2) : tileChk4 n (TileCert.mk KB σ1 σ2 τ2 t) = true := by
  show (bt_chk4 (invSucc KB) t σ1 σ2 0 τ2 && bt_full t &&
    decide (Q.Le σ1 (invSucc 1 + invSucc (2 * n + 1))) && decide (Q.Le ⟨5, 4, by decide⟩ σ2) &&
    decide (Q.Le (mq (n + 4) + -σ1) τ2)) = true
  rw [hc, hf, decide_eq_true h1, decide_eq_true h2, decide_eq_true h3]; rfl

/-- A checked cover is a passing certificate of instance `n`. -/
theorem tileSys4_passes {n KB : Nat} {σ1 σ2 τ2 : Q} (t : BT)
    (hc : bt_chk4 (invSucc KB) t σ1 σ2 0 τ2 = true) (hf : bt_full t = true)
    (h1 : Q.Le σ1 (invSucc 1 + invSucc (2 * n + 1))) (h2 : Q.Le ⟨5, 4, by decide⟩ σ2)
    (h3 : Q.Le (mq (n + 4) + -σ1) τ2) : tileSys4.Passes n :=
  Exists.intro (p := fun c => tileSys4.chk n c = true) (TileCert.mk KB σ1 σ2 τ2 t)
    ((CertSys.mk_chk TileCert tileChk4 tileLvl tile_sound4 n _).trans (tileChk4_of t hc hf h1 h2 h3))

/-- **Covers of every box give RH** (soundness of the system; no such family is constructed here). -/
theorem tileSys4_rh (h : ∀ n, tileSys4.Passes n) : RiemannHypothesis := tileSys4.rh h

end Cx

end TDLean.Constructive

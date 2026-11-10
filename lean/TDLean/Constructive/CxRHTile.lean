/-
  TDLean.Constructive.CxRHTile -- **Tile covers: the band bound of a box of the target from finitely many tiles**
  (W758).

  `Cx.ztile_G_low` (W757) bounds `G(s) = (s − 1) ζ(s)` from below on one rectangle `σ₁ ≤ Re s ≤ σ₂`,
  `τ₁ ≤ Im s ≤ τ₂` by kernel calls, and `Cx.ztile_low` does the same for `ζ(s)` on a rectangle that avoids `s = 1`.
  Here finitely many such tiles are glued.

  * `Cx.BT`: **a binary space partition of a rectangle** (a quadtree is two levels of it): a node splits the
    rectangle at a rational abscissa (`hs`) or ordinate (`vs`); a leaf carries the data of a tile and its own lower
    bound, for `G` (`leafG`) or for `ζ` (`leafZ`), or is a `hole`. The children of a node share an edge. The order
    of the reals is not decidable, but `R.Le` is stable under double negation (`Cx.bt_le_stable`), and so is every
    lower bound; hence a point of the rectangle may be assumed to lie in one of the two closed halves
    (`Cx.bt_sound`). No overlap of the tiles and no Boolean cover test are needed: the tree is the cover.
  * `Cx.bt_chkG q t σ₁ σ₂ τ₁ τ₂`: the Boolean check "every leaf of `t` bounds `‖G‖` below by `q` on its rectangle".
    A `leafG` is checked by `Cx.zgLow` and the term checks; a `leafZ` by `Cx.ztLow` and the product
    `‖G‖ ≥ ½ ‖s − 1‖ ‖ζ‖`, with the distance of the rectangle to `1` read off its corners (`Cx.bt_rho`).
    `Cx.bt_chkZ q` is the same for `‖ζ‖` (only `leafZ` leaves pass).
  * `Cx.bt_coverG`, `Cx.bt_coverZ`: a checked tree bounds `‖G‖`, resp. `‖ζ‖`, at every point of its rectangle that
    is in no hole. `Cx.bt_out_of_norm`: a point with `‖s − 1‖ ≥ ρ` is outside a hole `[a, b] × [0, d]` around `1`
    of half-width `r` when `ρ > r + d`. `Cx.zcover_norm`: the bound for `ζ` on a rectangle punctured at `1`.
  * **`Cx.band_of_tiles`**: a checked tree without holes on `[σ₁, σ₂] × [0, τ₂]`, with `σ₁ ≤ 1/2 + 1/(2m+2)`,
    `σ₂ ≥ 5/4`, `τ₂ ≥ S + 4 − σ₁` and all bounds `≥ 1/(KB+1)`, gives `Cx.BandBound m S KB`; the lower half-plane
    is the conjugate (`Cx.bt_GLow_conj`). **`Cx.rhTest_of_tiles`**: then `rhTest n K = true` for every
    `K ≥ 3·modKbox KB + 2`.
  * `Cx.tileSys`: **tile covers as a certificate system** (`Cx.CertSys`, W756): a certificate is `KB`, the rectangle
    and the tree; the check is a genuine Boolean function of the certificate (`Cx.tileChk`: the tree check, no holes,
    three comparisons of rationals). An instance is a proof of `tileChk n c = true`, assembled from one small kernel
    call per term of each tile and one per tile (`Cx.bt_leafG`, `Cx.bt_leafZG`, `Cx.bt_hsG`, `Cx.bt_vsG`); the check
    is never evaluated as a whole.

  Nothing here proves the Riemann hypothesis: an instance is a statement about one box of bounded height.
  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaTile
import TDLean.Constructive.CxRHMono
import TDLean.Constructive.CxRHCert

namespace TDLean.Constructive

open Q

namespace Cx

/-! ## The order of the reals is stable -/

/-- `x ≤ y` is stable under double negation. -/
theorem bt_le_stable {x y : R} (h : ¬¬ R.Le x y) : R.Le x y :=
  R.le_of_not_lt fun hlt => h fun hle => R.not_lt_of_le hle hlt

/-- If `x ≤ y` fails then `y ≤ x`. -/
theorem bt_le_total {x y : R} (h : ¬ R.Le x y) : R.Le y x :=
  R.le_of_not_lt fun hlt => h (R.le_of_lt hlt)

theorem bt_neg_le_abs (u : R) : R.Le (-u) (R.abs u) :=
  R.le_trans (R.le_abs_self' (-u)) (R.le_of_eqv (R.abs_neg_eqv u))

/-- The closed rectangle `σ₁ ≤ Re s ≤ σ₂`, `τ₁ ≤ Im s ≤ τ₂`. -/
def bt_In (σ1 σ2 τ1 τ2 : Q) (s : Cx) : Prop :=
  R.Le (R.ofQ σ1) s.re ∧ R.Le s.re (R.ofQ σ2) ∧ R.Le (R.ofQ τ1) s.im ∧ R.Le s.im (R.ofQ τ2)

/-! ## Trees of tiles -/

/-- **A binary space partition with tiles at the leaves.** `leafG T q`: the tile `T` bounds `‖(s−1)ζ(s)‖ ≥ q` on
the rectangle of the leaf; `leafZ T q`: it bounds `‖ζ(s)‖ ≥ q`; `hole`: nothing is claimed; `hs c l r`: the
rectangle is cut at the abscissa `c` (`l` on the left); `vs c l r`: at the ordinate `c` (`l` below). -/
inductive BT where
  | leafG (T : ZT) (q : Q)
  | leafZ (T : ZT) (q : Q)
  | hole
  | hs (c : Q) (l r : BT)
  | vs (c : Q) (l r : BT)

/-- The check of a tree on a rectangle, for given checks of the two kinds of leaves. -/
def bt_chk (LG LZ : ZT → Q → Q → Q → Q → Q → Bool) : BT → Q → Q → Q → Q → Bool
  | .leafG T q, σ1, σ2, τ1, τ2 => LG T q σ1 σ2 τ1 τ2
  | .leafZ T q, σ1, σ2, τ1, τ2 => LZ T q σ1 σ2 τ1 τ2
  | .hole, _, _, _, _ => true
  | .hs c l r, σ1, σ2, τ1, τ2 => bt_chk LG LZ l σ1 c τ1 τ2 && bt_chk LG LZ r c σ2 τ1 τ2
  | .vs c l r, σ1, σ2, τ1, τ2 => bt_chk LG LZ l σ1 σ2 τ1 c && bt_chk LG LZ r σ1 σ2 c τ2

/-- `s` lies in no hole of the tree. -/
def bt_Avoid : BT → Q → Q → Q → Q → Cx → Prop
  | .leafG _ _, _, _, _, _, _ => True
  | .leafZ _ _, _, _, _, _, _ => True
  | .hole, σ1, σ2, τ1, τ2, s => ¬ bt_In σ1 σ2 τ1 τ2 s
  | .hs c l r, σ1, σ2, τ1, τ2, s => bt_Avoid l σ1 c τ1 τ2 s ∧ bt_Avoid r c σ2 τ1 τ2 s
  | .vs c l r, σ1, σ2, τ1, τ2, s => bt_Avoid l σ1 σ2 τ1 c s ∧ bt_Avoid r σ1 σ2 c τ2 s

/-- **Gluing**: a stable property that holds on the rectangle of every checked leaf holds at every point of the
rectangle of the tree outside the holes. -/
theorem bt_sound {Φ : Cx → Prop} (hst : ∀ s, ¬¬ Φ s → Φ s) {LG LZ : ZT → Q → Q → Q → Q → Q → Bool}
    (hG : ∀ T q σ1 σ2 τ1 τ2, LG T q σ1 σ2 τ1 τ2 = true → ∀ s, bt_In σ1 σ2 τ1 τ2 s → Φ s)
    (hZ : ∀ T q σ1 σ2 τ1 τ2, LZ T q σ1 σ2 τ1 τ2 = true → ∀ s, bt_In σ1 σ2 τ1 τ2 s → Φ s) :
    ∀ (t : BT) (σ1 σ2 τ1 τ2 : Q), bt_chk LG LZ t σ1 σ2 τ1 τ2 = true → ∀ s, bt_In σ1 σ2 τ1 τ2 s →
      bt_Avoid t σ1 σ2 τ1 τ2 s → Φ s
  | .leafG T q, σ1, σ2, τ1, τ2, h, s, hin, _ => hG T q σ1 σ2 τ1 τ2 h s hin
  | .leafZ T q, σ1, σ2, τ1, τ2, h, s, hin, _ => hZ T q σ1 σ2 τ1 τ2 h s hin
  | .hole, _, _, _, _, _, _, hin, hav => absurd hin hav
  | .hs c l r, σ1, σ2, τ1, τ2, h, s, hin, hav =>
    have h' : bt_chk LG LZ l σ1 c τ1 τ2 = true ∧ bt_chk LG LZ r c σ2 τ1 τ2 = true := (Bool.and_eq_true _ _).mp h
    hst s fun hn => hn (bt_sound hst hG hZ r c σ2 τ1 τ2 h'.2 s
      ⟨bt_le_total fun hle => hn (bt_sound hst hG hZ l σ1 c τ1 τ2 h'.1 s ⟨hin.1, hle, hin.2.2⟩ hav.1),
        hin.2.1, hin.2.2⟩ hav.2)
  | .vs c l r, σ1, σ2, τ1, τ2, h, s, hin, hav =>
    have h' : bt_chk LG LZ l σ1 σ2 τ1 c = true ∧ bt_chk LG LZ r σ1 σ2 c τ2 = true := (Bool.and_eq_true _ _).mp h
    hst s fun hn => hn (bt_sound hst hG hZ r σ1 σ2 c τ2 h'.2 s
      ⟨hin.1, hin.2.1, bt_le_total fun hle => hn (bt_sound hst hG hZ l σ1 σ2 τ1 c h'.1 s
        ⟨hin.1, hin.2.1, hin.2.2.1, hle⟩ hav.1), hin.2.2.2⟩ hav.2)

/-- The tree has no hole. -/
def bt_full : BT → Bool
  | .leafG _ _ => true
  | .leafZ _ _ => true
  | .hole => false
  | .hs _ l r => bt_full l && bt_full r
  | .vs _ l r => bt_full l && bt_full r

theorem bt_full_avoid (s : Cx) : ∀ (t : BT) (σ1 σ2 τ1 τ2 : Q), bt_full t = true → bt_Avoid t σ1 σ2 τ1 τ2 s
  | .leafG _ _, _, _, _, _, _ => trivial
  | .leafZ _ _, _, _, _, _, _ => trivial
  | .hole, _, _, _, _, h => Bool.noConfusion h
  | .hs c l r, σ1, σ2, τ1, τ2, h =>
    have h' : bt_full l = true ∧ bt_full r = true := (Bool.and_eq_true _ _).mp h
    ⟨bt_full_avoid s l σ1 c τ1 τ2 h'.1, bt_full_avoid s r c σ2 τ1 τ2 h'.2⟩
  | .vs c l r, σ1, σ2, τ1, τ2, h =>
    have h' : bt_full l = true ∧ bt_full r = true := (Bool.and_eq_true _ _).mp h
    ⟨bt_full_avoid s l σ1 σ2 τ1 c h'.1, bt_full_avoid s r σ1 σ2 c τ2 h'.2⟩

/-- Every hole of the tree lies in the rectangle `[a, b] × [c, d]`. -/
def bt_holes (a b c d : Q) : BT → Q → Q → Q → Q → Bool
  | .leafG _ _, _, _, _, _ => true
  | .leafZ _ _, _, _, _, _ => true
  | .hole, σ1, σ2, τ1, τ2 =>
    decide (Q.Le a σ1) && decide (Q.Le σ2 b) && decide (Q.Le c τ1) && decide (Q.Le τ2 d)
  | .hs x l r, σ1, σ2, τ1, τ2 => bt_holes a b c d l σ1 x τ1 τ2 && bt_holes a b c d r x σ2 τ1 τ2
  | .vs x l r, σ1, σ2, τ1, τ2 => bt_holes a b c d l σ1 σ2 τ1 x && bt_holes a b c d r σ1 σ2 x τ2

theorem bt_holes_avoid {a b c d : Q} {s : Cx} (hout : ¬ bt_In a b c d s) :
    ∀ (t : BT) (σ1 σ2 τ1 τ2 : Q), bt_holes a b c d t σ1 σ2 τ1 τ2 = true → bt_Avoid t σ1 σ2 τ1 τ2 s
  | .leafG _ _, _, _, _, _, _ => trivial
  | .leafZ _ _, _, _, _, _, _ => trivial
  | .hole, σ1, σ2, τ1, τ2, h => fun hin => by
    have h' : ((decide (Q.Le a σ1) && decide (Q.Le σ2 b) && decide (Q.Le c τ1)) && decide (Q.Le τ2 d)) = true := h
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h'
    exact hout ⟨R.le_trans (R.ofQ_le h'.1.1.1) hin.1, R.le_trans hin.2.1 (R.ofQ_le h'.1.1.2),
      R.le_trans (R.ofQ_le h'.1.2) hin.2.2.1, R.le_trans hin.2.2.2 (R.ofQ_le h'.2)⟩
  | .hs x l r, σ1, σ2, τ1, τ2, h =>
    have h' : bt_holes a b c d l σ1 x τ1 τ2 = true ∧ bt_holes a b c d r x σ2 τ1 τ2 = true :=
      (Bool.and_eq_true _ _).mp h
    ⟨bt_holes_avoid hout l σ1 x τ1 τ2 h'.1, bt_holes_avoid hout r x σ2 τ1 τ2 h'.2⟩
  | .vs x l r, σ1, σ2, τ1, τ2, h =>
    have h' : bt_holes a b c d l σ1 σ2 τ1 x = true ∧ bt_holes a b c d r σ1 σ2 x τ2 = true :=
      (Bool.and_eq_true _ _).mp h
    ⟨bt_holes_avoid hout l σ1 σ2 τ1 x h'.1, bt_holes_avoid hout r σ1 σ2 x τ2 h'.2⟩

/-! ## The term checks of a tile as one Boolean -/

/-- `f n` for all `n < N`. -/
def bt_all (f : Nat → Bool) : Nat → Bool
  | 0 => true
  | n + 1 => bt_all f n && f n

theorem bt_all_spec (f : Nat → Bool) : ∀ N, bt_all f N = true → ∀ n, n < N → f n = true
  | 0, _, n, hn => absurd hn (Nat.not_lt_zero n)
  | N + 1, h, n, hn => by
    have h' : bt_all f N = true ∧ f N = true := (Bool.and_eq_true _ _).mp h
    cases Nat.lt_or_ge n N with
    | inl hlt => exact bt_all_spec f N h'.1 n hlt
    | inr hge =>
      have : n = N := Nat.le_antisymm (Nat.le_of_lt_succ hn) hge
      subst this; exact h'.2

theorem bt_all_of (f : Nat → Bool) : ∀ N, (∀ n, n < N → f n = true) → bt_all f N = true
  | 0, _ => rfl
  | N + 1, h => by
    show (bt_all f N && f N) = true
    rw [bt_all_of f N (fun n hn => h n (Nat.lt_succ_of_lt hn)), h N (Nat.lt_succ_self N)]; rfl

/-- All the term checks of a tile, as one Boolean. It is never evaluated: see `bt_terms_of`. -/
def bt_terms (T : ZT) : Bool := bt_all (tchk3 T) (T.D.N0 + 2)

theorem bt_terms_spec {T : ZT} (h : bt_terms T = true) : ZTTerms T :=
  fun n hn => bt_all_spec _ _ h n (Nat.lt_succ_of_le hn)

theorem bt_terms_of {T : ZT} (h : ZTTerms T) : bt_terms T = true :=
  bt_all_of _ _ fun n hn => h n (Nat.le_of_lt_succ hn)

/-! ## The two lower bounds -/

/-- `q ≤ ‖(s − 1) ζ(s)‖`, for any strip data. -/
def bt_GLow (q : Q) (s : Cx) : Prop :=
  ∀ (j S : Nat) (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S))), Apart s (ofR (R.ofQ 1)) →
    R.Le (R.ofQ q) (norm (zeta1 j S s hs hS))

/-- `q ≤ ‖ζ(s)‖`, for any strip data. -/
def bt_ZLow (q : Q) (s : Cx) : Prop :=
  ∀ (j S : Nat) (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S))) (a : Apart s (ofR (R.ofQ 1))),
    R.Le (R.ofQ q) (norm (zetaC j S s hs hS a))

theorem bt_GLow_stable (q : Q) (s : Cx) (h : ¬¬ bt_GLow q s) : bt_GLow q s :=
  fun j S hs hS a => bt_le_stable fun hn => h fun hall => hn (hall j S hs hS a)

theorem bt_ZLow_stable (q : Q) (s : Cx) (h : ¬¬ bt_ZLow q s) : bt_ZLow q s :=
  fun j S hs hS a => bt_le_stable fun hn => h fun hall => hn (hall j S hs hS a)

/-- The bound for `G` passes to the conjugate point. -/
theorem bt_GLow_conj {q : Q} {s : Cx} (h : bt_GLow q (conj s)) : bt_GLow q s := fun j S hs hS a =>
  have hS' : R.Le (norm (conj s)) (R.ofQ (mq S)) := R.le_of_eqv_of_le (norm_conj s) hS
  R.le_of_le_of_eqv (h j S hs hS' (apConj1 a))
    (R.eqv_trans (norm_respects (zeta1_conj_eqv hs hS hs hS')) (norm_conj _))

/-- The bound for `ζ` passes to the conjugate point. -/
theorem bt_ZLow_conj {q : Q} {s : Cx} (h : bt_ZLow q (conj s)) : bt_ZLow q s := fun j S hs hS a =>
  have hS' : R.Le (norm (conj s)) (R.ofQ (mq S)) := R.le_of_eqv_of_le (norm_conj s) hS
  R.le_of_le_of_eqv (h j S hs hS' (apConj1 a))
    (R.eqv_trans (R.eqv_symm (norm_respects (zetaC_conj hs hS a hs hS' (apConj1 a)))) (norm_conj _))

/-! ## The distance of a rectangle to `1` -/

/-- A lower bound for `|Re s − 1|` on `σ₁ ≤ Re s ≤ σ₂`. -/
def bt_rhox (σ1 σ2 : Q) : Q :=
  if Q.Le 1 σ1 then σ1 + -1 else if Q.Le σ2 1 then 1 + -σ2 else 0

/-- A lower bound for `‖s − 1‖` on the rectangle (for `τ₁ ≥ 0` it is the distance in the norm `|x| + |y|`). -/
def bt_rho (σ1 σ2 τ1 : Q) : Q := bt_rhox σ1 σ2 + τ1

theorem bt_rhox_le {σ1 σ2 : Q} {x : R} (h1 : R.Le (R.ofQ σ1) x) (h2 : R.Le x (R.ofQ σ2)) :
    R.Le (R.ofQ (bt_rhox σ1 σ2)) (R.abs (x + -R.ofQ 1)) := by
  unfold bt_rhox
  by_cases ha : Q.Le 1 σ1
  · rw [if_pos ha]
    exact R.le_trans (zx_sub_lo h1 (R.le_refl _)) (R.le_abs_self' _)
  · rw [if_neg ha]
    by_cases hb : Q.Le σ2 1
    · rw [if_pos hb]
      exact R.le_trans (zx_sub_lo (R.le_refl _) h2) (R.le_of_eqv_of_le
        (RE.eqv [x] (e1 := .add (.const 1) (.neg (.var 0))) (e2 := .neg (.add (.var 0) (.neg (.const 1))))
          fun v => by zq) (bt_neg_le_abs _))
    · rw [if_neg hb]
      exact R.abs_nonneg _

theorem bt_rho_le {σ1 σ2 τ1 τ2 : Q} {s : Cx} (hin : bt_In σ1 σ2 τ1 τ2 s) :
    R.Le (R.ofQ (bt_rho σ1 σ2 τ1)) (norm (s + -ofR (R.ofQ 1))) :=
  R.le_of_eqv_of_le (ofQ_add' _ _) (R.add_le_add (bt_rhox_le hin.1 hin.2.1)
    (R.le_trans (R.le_of_le_of_eqv hin.2.2.1
      (RE.eqv [s.im] (e1 := .var 0) (e2 := .add (.var 0) (.neg (.const 0))) fun v => by zq)) (R.le_abs_self' _)))

/-- **`‖G(s)‖ ≥ ½ ρ q`** from `‖ζ(s)‖ ≥ q` and `‖s − 1‖ ≥ ρ ≥ 0`. -/
theorem bt_G_of_Z {q ρ q0 : Q} {s : Cx} (hz : bt_ZLow q s) (hρ : R.Le (R.ofQ ρ) (norm (s + -ofR (R.ofQ 1))))
    (h0 : Q.Le 0 ρ) (hq : Q.Le q0 (invSucc 1 * (q * ρ))) : bt_GLow q0 s := fun j S hs hS a =>
  R.le_trans (R.ofQ_le hq) (R.le_of_eqv_of_le
    (R.eqv_symm (R.eqv_trans (R.mul_respects (R.eqv_refl _) (ofQ_mulE q ρ)) (ofQ_mulE _ _)))
    (R.le_trans (R.mul_le_mul_ofQ (invSucc_nonneg 1)
      (rmul_le2 (hz j S hs hS a) hρ (norm_nonneg _) (R.ofQ_le h0)))
      (R.le_of_le_of_eqv (norm_mul_ge _ _)
        (norm_respects (eqv_trans (mul_comm' _ _) (zeta1_eq hs hS a))))))

/-! ## The leaf checks -/

/-- A `G` leaf in a `G` cover: the tile check at its own bound `q ≥ q₀`, and the term checks. -/
def bt_LG (q0 : Q) (T : ZT) (q σ1 σ2 τ1 τ2 : Q) : Bool :=
  zgLow σ1 σ2 τ1 τ2 T q && decide (Q.Le q0 q) && bt_terms T

/-- A `ζ` leaf in a `G` cover: the tile check for `ζ` at its bound `q`, and `q₀ ≤ ½ q ρ` with `ρ` the distance
of the rectangle to `1`. -/
def bt_LZG (q0 : Q) (T : ZT) (q σ1 σ2 τ1 τ2 : Q) : Bool :=
  ztLow σ1 σ2 τ1 τ2 T q && decide (Q.Le q0 (invSucc 1 * (q * bt_rho σ1 σ2 τ1))) &&
    decide (Q.Le 0 (bt_rho σ1 σ2 τ1)) && bt_terms T

/-- A `ζ` leaf in a `ζ` cover. -/
def bt_LZ (q0 : Q) (T : ZT) (q σ1 σ2 τ1 τ2 : Q) : Bool :=
  ztLow σ1 σ2 τ1 τ2 T q && decide (Q.Le q0 q) && bt_terms T

/-- A `G` leaf does not bound `ζ`. -/
def bt_LN (_ : ZT) (_ _ _ _ _ : Q) : Bool := false

theorem bt_LG_sound {q0 : Q} (T : ZT) (q σ1 σ2 τ1 τ2 : Q) (h : bt_LG q0 T q σ1 σ2 τ1 τ2 = true) (s : Cx)
    (hin : bt_In σ1 σ2 τ1 τ2 s) : bt_GLow q0 s := fun j S hs hS a => by
  simp only [bt_LG, Bool.and_eq_true, decide_eq_true_eq] at h
  exact R.le_trans (R.ofQ_le h.1.2)
    (ztile_G_low T h.1.1 (bt_terms_spec h.2) hin.1 hin.2.1 hin.2.2.1 hin.2.2.2 hs hS a)

theorem bt_LZ_sound {q0 : Q} (T : ZT) (q σ1 σ2 τ1 τ2 : Q) (h : bt_LZ q0 T q σ1 σ2 τ1 τ2 = true) (s : Cx)
    (hin : bt_In σ1 σ2 τ1 τ2 s) : bt_ZLow q0 s := fun j S hs hS a => by
  simp only [bt_LZ, Bool.and_eq_true, decide_eq_true_eq] at h
  exact R.le_trans (R.ofQ_le h.1.2)
    (ztile_low T h.1.1 (bt_terms_spec h.2) hin.1 hin.2.1 hin.2.2.1 hin.2.2.2 hs hS a)

theorem bt_LZG_sound {q0 : Q} (T : ZT) (q σ1 σ2 τ1 τ2 : Q) (h : bt_LZG q0 T q σ1 σ2 τ1 τ2 = true) (s : Cx)
    (hin : bt_In σ1 σ2 τ1 τ2 s) : bt_GLow q0 s := by
  simp only [bt_LZG, Bool.and_eq_true, decide_eq_true_eq] at h
  exact bt_G_of_Z (fun j S hs hS a =>
    ztile_low T h.1.1.1 (bt_terms_spec h.2) hin.1 hin.2.1 hin.2.2.1 hin.2.2.2 hs hS a) (bt_rho_le hin) h.1.2 h.1.1.2

theorem bt_LN_sound {Φ : Cx → Prop} (T : ZT) (q σ1 σ2 τ1 τ2 : Q) (h : bt_LN T q σ1 σ2 τ1 τ2 = true) (s : Cx)
    (_ : bt_In σ1 σ2 τ1 τ2 s) : Φ s := Bool.noConfusion h

/-- **The check of a `G` cover**: every leaf bounds `‖(s − 1) ζ(s)‖ ≥ q₀` on its rectangle. -/
def bt_chkG (q0 : Q) : BT → Q → Q → Q → Q → Bool := bt_chk (bt_LG q0) (bt_LZG q0)

/-- **The check of a `ζ` cover**: every leaf is a `ζ` leaf and bounds `‖ζ(s)‖ ≥ q₀` on its rectangle. -/
def bt_chkZ (q0 : Q) : BT → Q → Q → Q → Q → Bool := bt_chk bt_LN (bt_LZ q0)

/-- **A checked `G` cover bounds `G`** at every point of its rectangle outside the holes. -/
theorem bt_coverG {q0 σ1 σ2 τ1 τ2 : Q} (t : BT) (hc : bt_chkG q0 t σ1 σ2 τ1 τ2 = true) {s : Cx}
    (hin : bt_In σ1 σ2 τ1 τ2 s) (hav : bt_Avoid t σ1 σ2 τ1 τ2 s) : bt_GLow q0 s :=
  bt_sound (bt_GLow_stable q0) bt_LG_sound bt_LZG_sound t σ1 σ2 τ1 τ2 hc s hin hav

/-- **A checked `ζ` cover bounds `ζ`** at every point of its rectangle outside the holes. -/
theorem bt_coverZ {q0 σ1 σ2 τ1 τ2 : Q} (t : BT) (hc : bt_chkZ q0 t σ1 σ2 τ1 τ2 = true) {s : Cx}
    (hin : bt_In σ1 σ2 τ1 τ2 s) (hav : bt_Avoid t σ1 σ2 τ1 τ2 s) : bt_ZLow q0 s :=
  bt_sound (bt_ZLow_stable q0) bt_LN_sound bt_LZ_sound t σ1 σ2 τ1 τ2 hc s hin hav

/-! ## Assembling an instance: one lemma per node -/

theorem bt_leafG {q0 q σ1 σ2 τ1 τ2 : Q} {T : ZT} (h : zgLow σ1 σ2 τ1 τ2 T q = true) (hq : Q.Le q0 q)
    (ht : ZTTerms T) : bt_chkG q0 (.leafG T q) σ1 σ2 τ1 τ2 = true := by
  show (zgLow σ1 σ2 τ1 τ2 T q && decide (Q.Le q0 q) && bt_terms T) = true
  rw [h, decide_eq_true hq, bt_terms_of ht]; rfl

theorem bt_leafZG {q0 q σ1 σ2 τ1 τ2 : Q} {T : ZT} (h : ztLow σ1 σ2 τ1 τ2 T q = true)
    (hq : Q.Le q0 (invSucc 1 * (q * bt_rho σ1 σ2 τ1))) (h0 : Q.Le 0 (bt_rho σ1 σ2 τ1)) (ht : ZTTerms T) :
    bt_chkG q0 (.leafZ T q) σ1 σ2 τ1 τ2 = true := by
  show (ztLow σ1 σ2 τ1 τ2 T q && decide (Q.Le q0 (invSucc 1 * (q * bt_rho σ1 σ2 τ1))) &&
    decide (Q.Le 0 (bt_rho σ1 σ2 τ1)) && bt_terms T) = true
  rw [h, decide_eq_true hq, decide_eq_true h0, bt_terms_of ht]; rfl

theorem bt_leafZ {q0 q σ1 σ2 τ1 τ2 : Q} {T : ZT} (h : ztLow σ1 σ2 τ1 τ2 T q = true) (hq : Q.Le q0 q)
    (ht : ZTTerms T) : bt_chkZ q0 (.leafZ T q) σ1 σ2 τ1 τ2 = true := by
  show (ztLow σ1 σ2 τ1 τ2 T q && decide (Q.Le q0 q) && bt_terms T) = true
  rw [h, decide_eq_true hq, bt_terms_of ht]; rfl

theorem bt_holeG (q0 σ1 σ2 τ1 τ2 : Q) : bt_chkG q0 .hole σ1 σ2 τ1 τ2 = true := rfl

theorem bt_holeZ (q0 σ1 σ2 τ1 τ2 : Q) : bt_chkZ q0 .hole σ1 σ2 τ1 τ2 = true := rfl

theorem bt_hsG {q0 c σ1 σ2 τ1 τ2 : Q} {l r : BT} (hl : bt_chkG q0 l σ1 c τ1 τ2 = true)
    (hr : bt_chkG q0 r c σ2 τ1 τ2 = true) : bt_chkG q0 (.hs c l r) σ1 σ2 τ1 τ2 = true := by
  show (bt_chkG q0 l σ1 c τ1 τ2 && bt_chkG q0 r c σ2 τ1 τ2) = true
  rw [hl, hr]; rfl

theorem bt_vsG {q0 c σ1 σ2 τ1 τ2 : Q} {l r : BT} (hl : bt_chkG q0 l σ1 σ2 τ1 c = true)
    (hr : bt_chkG q0 r σ1 σ2 c τ2 = true) : bt_chkG q0 (.vs c l r) σ1 σ2 τ1 τ2 = true := by
  show (bt_chkG q0 l σ1 σ2 τ1 c && bt_chkG q0 r σ1 σ2 c τ2) = true
  rw [hl, hr]; rfl

theorem bt_hsZ {q0 c σ1 σ2 τ1 τ2 : Q} {l r : BT} (hl : bt_chkZ q0 l σ1 c τ1 τ2 = true)
    (hr : bt_chkZ q0 r c σ2 τ1 τ2 = true) : bt_chkZ q0 (.hs c l r) σ1 σ2 τ1 τ2 = true := by
  show (bt_chkZ q0 l σ1 c τ1 τ2 && bt_chkZ q0 r c σ2 τ1 τ2) = true
  rw [hl, hr]; rfl

theorem bt_vsZ {q0 c σ1 σ2 τ1 τ2 : Q} {l r : BT} (hl : bt_chkZ q0 l σ1 σ2 τ1 c = true)
    (hr : bt_chkZ q0 r σ1 σ2 c τ2 = true) : bt_chkZ q0 (.vs c l r) σ1 σ2 τ1 τ2 = true := by
  show (bt_chkZ q0 l σ1 σ2 τ1 c && bt_chkZ q0 r σ1 σ2 c τ2) = true
  rw [hl, hr]; rfl

/-! ## The neighbourhood of the pole -/

/-- A point with `‖s − 1‖ ≥ ρ` is outside the rectangle `[a, b] × [0, d]` when `1 − a ≤ r`, `b − 1 ≤ r` and
`ρ > r + d`. -/
theorem bt_out_of_norm {a b d r ρ : Q} (ha : Q.Le (1 + -a) r) (hb : Q.Le (b + -1) r) (hρ : ¬ Q.Le ρ (r + d))
    {s : Cx} (h : R.Le (R.ofQ ρ) (norm (s + -ofR (R.ofQ 1)))) : ¬ bt_In a b 0 d s := fun hin => by
  have hre : R.Le (R.abs (s.re + -R.ofQ 1)) (R.ofQ r) := R.abs_le_of_both
    (R.le_trans (zx_sub_hi hin.2.1 (R.le_refl _)) (R.ofQ_le hb))
    (R.le_of_eqv_of_le (RE.eqv [s.re] (e1 := .neg (.add (.var 0) (.neg (.const 1))))
      (e2 := .add (.const 1) (.neg (.var 0))) fun v => by zq)
      (R.le_trans (zx_sub_hi (R.le_refl _) hin.1) (R.ofQ_le ha)))
  have h0d : R.Le (R.ofQ 0) (R.ofQ d) := R.le_trans hin.2.2.1 hin.2.2.2
  have him : R.Le (R.abs (s.im + -R.ofQ 0)) (R.ofQ d) := R.abs_le_of_both
    (R.le_of_eqv_of_le (RE.eqv [s.im] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) fun v => by zq)
      hin.2.2.2)
    (R.le_of_eqv_of_le (RE.eqv [s.im] (e1 := .neg (.add (.var 0) (.neg (.const 0))))
      (e2 := .add (.const 0) (.neg (.var 0))) fun v => by zq)
      (R.le_trans (zx_sub_hi (R.le_refl _) hin.2.2.1) (R.le_trans (R.ofQ_le (by decide)) h0d)))
  exact hρ (R.ofQ_le_reflect (R.le_trans h (R.le_of_le_of_eqv (R.add_le_add hre him)
    (R.eqv_symm (ofQ_add' _ _)))))

/-- **A `ζ` cover of a rectangle punctured at `1`**: if all the holes of the tree lie in `[a, b] × [0, d]`, a
rectangle around `1` of half-width `≤ r`, then `‖ζ(s)‖ ≥ q₀` at every point of the rectangle of the tree with
`‖s − 1‖ ≥ ρ`, `ρ > r + d`. -/
theorem zcover_norm {q0 σ1 σ2 τ1 τ2 a b d r ρ : Q} (t : BT) (hc : bt_chkZ q0 t σ1 σ2 τ1 τ2 = true)
    (hh : bt_holes a b 0 d t σ1 σ2 τ1 τ2 = true) (ha : Q.Le (1 + -a) r) (hb : Q.Le (b + -1) r)
    (hρ : ¬ Q.Le ρ (r + d)) {s : Cx} (hin : bt_In σ1 σ2 τ1 τ2 s) {j S : Nat} (hs : ZStrip j s)
    (hS : R.Le (norm s) (R.ofQ (mq S))) (ap : Apart s (ofR (R.ofQ 1)))
    (h : R.Le (R.ofQ ρ) (norm (s + -ofR (R.ofQ 1)))) : R.Le (R.ofQ q0) (norm (zetaC j S s hs hS ap)) :=
  bt_coverZ t hc hin (bt_holes_avoid (bt_out_of_norm ha hb hρ h) t σ1 σ2 τ1 τ2 hh) j S hs hS ap

/-- The same for `G`. -/
theorem gcover_norm {q0 σ1 σ2 τ1 τ2 a b d r ρ : Q} (t : BT) (hc : bt_chkG q0 t σ1 σ2 τ1 τ2 = true)
    (hh : bt_holes a b 0 d t σ1 σ2 τ1 τ2 = true) (ha : Q.Le (1 + -a) r) (hb : Q.Le (b + -1) r)
    (hρ : ¬ Q.Le ρ (r + d)) {s : Cx} (hin : bt_In σ1 σ2 τ1 τ2 s) {j S : Nat} (hs : ZStrip j s)
    (hS : R.Le (norm s) (R.ofQ (mq S))) (ap : Apart s (ofR (R.ofQ 1)))
    (h : R.Le (R.ofQ ρ) (norm (s + -ofR (R.ofQ 1)))) : R.Le (R.ofQ q0) (norm (zeta1 j S s hs hS)) :=
  bt_coverG t hc hin (bt_holes_avoid (bt_out_of_norm ha hb hρ h) t σ1 σ2 τ1 τ2 hh) j S hs hS ap

/-! ## The band bound of a box -/

/-- **The band bound from a tile cover**: a checked tree without holes on `[σ₁, σ₂] × [0, τ₂]` with
`σ₁ ≤ 1/2 + 1/(2m+2)`, `σ₂ ≥ 5/4`, `τ₂ ≥ S + 4 − σ₁` and all bounds `≥ 1/(KB+1)` gives `BandBound m S KB`. -/
theorem band_of_tiles {m S KB : Nat} {σ1 σ2 τ2 : Q} (t : BT)
    (hc : bt_chkG (invSucc KB) t σ1 σ2 0 τ2 = true) (hf : bt_full t = true)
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
    bt_coverG t hc ⟨a, b, c, d⟩ (bt_full_avoid z t σ1 σ2 0 τ2 hf)
  refine bt_le_stable fun hn => hn ?_
  have hneg : R.Le s.im (R.ofQ 0) := bt_le_total fun hpos =>
    hn (up s hx1 hx2 hpos (R.le_trans (R.le_abs_self' _) him) 2 (S + 4) hs hS ⟨_, hap⟩)
  have hc0 : R.Le (R.ofQ 0) (-s.im) := R.le_trans (R.le_trans (R.ofQ_le (by decide))
    (R.le_of_eqv (R.eqv_symm (ofQ_negc 0)))) (R.neg_le_neg hneg)
  exact bt_GLow_conj (s := s) (up (conj s) hx1 hx2 hc0 (R.le_trans (bt_neg_le_abs _) him)) 2 (S + 4) hs hS ⟨_, hap⟩

/-- **The test of box `n` from a tile cover**, at every level `K ≥ 3·modKbox KB + 2`. -/
theorem rhTest_of_tiles {n KB : Nat} {σ1 σ2 τ2 : Q} (t : BT)
    (hc : bt_chkG (invSucc KB) t σ1 σ2 0 τ2 = true) (hf : bt_full t = true)
    (h1 : Q.Le σ1 (invSucc 1 + invSucc (2 * n + 1))) (h2 : Q.Le ⟨5, 4, by decide⟩ σ2)
    (h3 : Q.Le (mq (n + 4) + -σ1) τ2) {K : Nat} (hK : 3 * modKbox KB + 2 ≤ K) : rhTest n K = true :=
  rhTest_of_band_ge (band_of_tiles t hc hf h1 h2 h3) hK

/-! ## Tile covers as certificates -/

/-- A certificate: the index `KB` of the bound, the rectangle `[σ₁, σ₂] × [0, τ₂]` and the tree. -/
structure TileCert where
  KB : Nat
  σ1 : Q
  σ2 : Q
  τ2 : Q
  t : BT

/-- **The check of instance `n` against a tile cover**: a Boolean function of the certificate. -/
def tileChk (n : Nat) (c : TileCert) : Bool :=
  bt_chkG (invSucc c.KB) c.t c.σ1 c.σ2 0 c.τ2 && bt_full c.t &&
    decide (Q.Le c.σ1 (invSucc 1 + invSucc (2 * n + 1))) && decide (Q.Le ⟨5, 4, by decide⟩ c.σ2) &&
    decide (Q.Le (mq (n + 4) + -c.σ1) c.τ2)

/-- The level a tile cover certifies. -/
def tileLvl (_ : Nat) (c : TileCert) : Nat := 3 * modKbox c.KB + 2

theorem tile_sound (n : Nat) (c : TileCert) (h : tileChk n c = true) : rhTest n (tileLvl n c) = true := by
  simp only [tileChk, Bool.and_eq_true, decide_eq_true_eq] at h
  exact rhTest_of_tiles c.t h.1.1.1.1 h.1.1.1.2 h.1.1.2 h.1.2 h.2 (Nat.le_refl _)

/-- **Tile covers as a certificate system.** -/
def tileSys : CertSys := CertSys.mk TileCert tileChk tileLvl tile_sound

theorem tileChk_of {n KB : Nat} {σ1 σ2 τ2 : Q} (t : BT)
    (hc : bt_chkG (invSucc KB) t σ1 σ2 0 τ2 = true) (hf : bt_full t = true)
    (h1 : Q.Le σ1 (invSucc 1 + invSucc (2 * n + 1))) (h2 : Q.Le ⟨5, 4, by decide⟩ σ2)
    (h3 : Q.Le (mq (n + 4) + -σ1) τ2) : tileChk n (TileCert.mk KB σ1 σ2 τ2 t) = true := by
  show (bt_chkG (invSucc KB) t σ1 σ2 0 τ2 && bt_full t &&
    decide (Q.Le σ1 (invSucc 1 + invSucc (2 * n + 1))) && decide (Q.Le ⟨5, 4, by decide⟩ σ2) &&
    decide (Q.Le (mq (n + 4) + -σ1) τ2)) = true
  rw [hc, hf, decide_eq_true h1, decide_eq_true h2, decide_eq_true h3]; rfl

/-- A checked tile cover is a passing certificate of instance `n`. -/
theorem tileSys_passes {n KB : Nat} {σ1 σ2 τ2 : Q} (t : BT)
    (hc : bt_chkG (invSucc KB) t σ1 σ2 0 τ2 = true) (hf : bt_full t = true)
    (h1 : Q.Le σ1 (invSucc 1 + invSucc (2 * n + 1))) (h2 : Q.Le ⟨5, 4, by decide⟩ σ2)
    (h3 : Q.Le (mq (n + 4) + -σ1) τ2) : tileSys.Passes n :=
  Exists.intro (p := fun c => tileSys.chk n c = true) (TileCert.mk KB σ1 σ2 τ2 t)
    ((CertSys.mk_chk TileCert tileChk tileLvl tile_sound n _).trans (tileChk_of t hc hf h1 h2 h3))

/-- **Tile covers of every box give RH** (soundness of the system; no such family is constructed here). -/
theorem tileSys_rh (h : ∀ n, tileSys.Passes n) : RiemannHypothesis := tileSys.rh h

end Cx

end TDLean.Constructive

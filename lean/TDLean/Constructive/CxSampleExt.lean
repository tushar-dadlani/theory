/-
  TDLean.Constructive.CxSampleExt -- **tools for adding certified points to a sign sample of `Ξ′`** (W785).

  The Rolle sample of `Ξ′` (W767, W770) has one point between each two consecutive sign changes of `Ξ`. A zero of
  `ξ′` above the last sign change of `Ξ` in the rectangle is not seen by it. Here are the generic pieces for adding
  one certified point at each end of such a list:

  * `Cx.RXd_odd`: `Ξ′(−t) = −Ξ′(t)`;
  * `Cx.RXd_le_of_quot`: on the critical line `Ξ′(t) = −½·Im(ξ′/ξ)(¼ + it/2)·Ξ(t)`, so a lower bound `1/(a+1)` for
    `Im ξ′/ξ` and a lower bound `1/(m+1)` for `Ξ(t)` give `Ξ′(t) ≤ −1/(2(a+1)(m+1))`;
  * `Cx.lv_neg_near`: a certified negative sign with margin `1/(K+1)` persists, with margin `1/(2K+2)`, at every
    rational below it within the modulus of uniform continuity at precision `1/(2K+2)`;
  * `Cx.DgAt.mono`, `Cx.DOk.mono`, `Cx.DWf.mono`, `Cx.MOk.mono`, `Cx.MOk.all`, `Cx.MOk.snoc`, `Cx.DOk.snoc`,
    `Cx.DWf.ok_of_lb`, `Cx.dwf_ext`, `Cx.mok_ext`: the list predicates of W767/W770 are monotone in their bounds,
    and a list stays certified when the mirror pair `−c`, `c` is added at its two ends;
  * `Cx.altS`, `Cx.alt_of_altS`: strict alternation of the signs as a computation on the list of signs;
  * `Cx.tIn`, `Cx.tIn_mok`, `Cx.lv_neg_tIn`: the point `t − 2/(n+1)`, its margins, and the sign at it.

  These are tools; no sample is built here.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRolleCount
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q
open TDLean.PureReal (Sg SV.V SV.cnt)

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace Cx

/-! ## `Ξ′` is odd -/

/-- **`Ξ′` is odd**: `Ξ′(−t) = −Ξ′(t)`. -/
theorem RXd_odd (t : R) : R.Eqv (RXd (-t)) (-(RXd t)) := by
  have e : Eqv (wLine (-t)) (conj (wLine t)) :=
    ⟨R.eqv_refl _, RE.eqv [t] (e1 := .mul (.const (invSucc 1)) (.neg (.var 0)))
      (e2 := .neg (.mul (.const (invSucc 1)) (.var 0))) fun v => by qrh2⟩
  have h2 : R.Eqv (Xid (wLine (-t))).im (-(Xid (wLine t)).im) :=
    R.eqv_trans (Xid_respects e).2 (R.eqv_symm (cj_Xid (wLine t)).2)
  show R.Eqv (-(R.ofQ (invSucc 1) * (Xid (wLine (-t))).im)) (-(-(R.ofQ (invSucc 1) * (Xid (wLine t)).im)))
  exact R.neg_respects (R.eqv_trans (R.mul_respects (R.eqv_refl _) h2) (RE.eqv [(Xid (wLine t)).im]
    (e1 := .mul (.const (invSucc 1)) (.neg (.var 0))) (e2 := .neg (.mul (.const (invSucc 1)) (.var 0)))
    fun v => by qrh2))

/-- A certified sign of `Ξ′` at `c`, mirrored: `Ξ′(c) ≤ −1/(K+1)` gives `Ξ′(−c) ≥ 1/(K+1)`. -/
theorem dg_mirror {K : Nat} {c : Q} (h : DgAt K c .neg) : DgAt K (-c) .pos := by
  have h1 : R.Le (R.ofQ (invSucc K)) (-(RXd (R.ofQ c))) := neg_flip1 h
  have e : R.Eqv (RXd (R.ofQ (-c))) (-(RXd (R.ofQ c))) :=
    R.eqv_trans (RXd_respects (R.eqv_symm (ofQ_neg_eqv c))) (RXd_odd (R.ofQ c))
  exact R.le_of_le_of_eqv h1 (R.eqv_symm e)

/-! ## The sign of `Ξ′` on the line from `Im ξ′/ξ` and `Ξ` -/

theorem im_mul_ofR (q : Cx) (ρ : R) : R.Eqv (q * ofR ρ).im (q.im * ρ) :=
  RE.eqv [q.re, q.im, ρ] (e1 := .add (.mul (.var 0) (.const 0)) (.mul (.var 1) (.var 2)))
    (e2 := .mul (.var 1) (.var 2)) fun v => by qrh2

theorem RXd_quot_core {q : Cx} {t : R} {a m : Nat} (h3 : Eqv (Xid (wLine t)) (q * ofR (RXi t)))
    (hq : R.Le (R.ofQ (invSucc a)) q.im) (hρ : R.Le (R.ofQ (invSucc m)) (RXi t)) :
    R.Le (RXd t) (R.ofQ (-(invSucc 1 * (invSucc a * invSucc m)))) := by
  have h0 : R.Le (R.ofQ 0) (RXi t) := R.le_trans (R.ofQ_le (invSucc_nonneg m)) hρ
  have h4 : R.Eqv (Xid (wLine t)).im (q.im * RXi t) := R.eqv_trans h3.2 (im_mul_ofR q (RXi t))
  have h5 : R.Le (R.ofQ (invSucc a * invSucc m)) (q.im * RXi t) :=
    R.le_of_eqv_of_le (R.eqv_symm (ofQ_mulW _ _))
      (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg a)) hρ) (R.mul_le_mul_nonneg hq h0))
  have h6 : R.Le (R.ofQ (invSucc 1) * R.ofQ (invSucc a * invSucc m))
      (R.ofQ (invSucc 1) * (Xid (wLine t)).im) :=
    R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) (R.le_of_le_of_eqv h5 (R.eqv_symm h4))
  exact R.le_of_le_of_eqv (R.neg_le_neg h6) (RE.eqv []
    (e1 := .neg (.mul (.const (invSucc 1)) (.const (invSucc a * invSucc m))))
    (e2 := .const (-(invSucc 1 * (invSucc a * invSucc m)))) fun v => Q.eqv_refl _)

/-- **On the critical line `Ξ′(t) = −½·Im(ξ′/ξ)·Ξ(t)`**: a lower bound `1/(a+1)` for `Im ξ′(z)/ξ(z)` at
`z = ¼ + it/2` and a lower bound `1/(m+1)` for `Ξ(t)` give `Ξ′(t) ≤ −1/(2(a+1)(m+1))`. -/
theorem RXd_le_of_quot {z : Cx} {t : R} (e : Eqv z (wLine t)) {c0 a m : Nat}
    (hf : R.Le (R.ofQ (invSucc c0)) (norm (Xi z)))
    (hq : R.Le (R.ofQ (invSucc a)) (Xid z * inv (Xi z) ⟨c0, hf⟩).im)
    (hρ : R.Le (R.ofQ (invSucc m)) (RXi t)) :
    R.Le (RXd t) (R.ofQ (-(invSucc 1 * (invSucc a * invSucc m)))) := by
  have h1 : Eqv (Xid z) (Xid z * inv (Xi z) ⟨c0, hf⟩ * Xi z) := mul_inv_mul (Xid z) (Xi z) ⟨c0, hf⟩
  have h2 : Eqv (Xi z) (ofR (RXi t)) := eqv_trans (Xi_respects e) (Xi_line t)
  have h3 : Eqv (Xid (wLine t)) (Xid z * inv (Xi z) ⟨c0, hf⟩ * ofR (RXi t)) :=
    eqv_trans (Xid_respects (eqv_symm e)) (eqv_trans h1 (mul_respects (eqv_refl _) h2))
  exact RXd_quot_core h3 hq hρ

/-! ## A strict sign persists inside the modulus -/

theorem neg_inv_half (K : Nat) : Q.Eqv (-invSucc K + invSucc (2 * K + 1)) (-invSucc (2 * K + 1)) := by
  unfold Q.Eqv invSucc; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring

/-- **A certified negative sign persists**: `f(a) ≤ −1/(K+1)` and `0 ≤ a − t ≤ 1/(W+1)`, with `W` the modulus of `f`
on `[−T, T]` at precision `1/(2K+2)`, give `f(t) ≤ −1/(2K+2)`. -/
theorem lv_neg_near {F F' : Cx → Cx} {f : R → R} (L : LineFn F F' f) {T K : Nat} {a t : Q}
    (ha : Q.Le (Q.abs a) (mq T)) (ht : Q.Le (Q.abs t) (mq T)) (hta : Q.Le t a)
    (hd : Q.Le (a + -t) (invSucc (L.W T (2 * K + 1))))
    (h : R.Le (f (R.ofQ a)) (R.ofQ (-invSucc K))) : R.Le (f (R.ofQ t)) (R.ofQ (-invSucc (2 * K + 1))) := by
  have huc : R.Le (R.abs (f (R.ofQ a) + -f (R.ofQ t))) (R.ofQ (invSucc (2 * K + 1))) :=
    L.uc T (2 * K + 1) _ _ (R.abs_ofQ_le ha) (R.abs_ofQ_le ht) (lv_close hta hd (invSucc_nonneg _))
  have h1 : R.Le (-(f (R.ofQ a) + -f (R.ofQ t))) (R.ofQ (invSucc (2 * K + 1))) :=
    R.le_trans (R.neg_le_abs _) huc
  have h2 : R.Le (f (R.ofQ t)) (f (R.ofQ a) + R.ofQ (invSucc (2 * K + 1))) :=
    R.le_of_eqv_of_le (RE.eqv [f (R.ofQ a), f (R.ofQ t)] (e1 := .var 1)
      (e2 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1))))) fun v => by qring)
      (R.add_le_add (R.le_refl _) h1)
  exact R.le_trans h2 (R.le_trans (R.add_le_add h (R.le_refl _))
    (R.le_of_eqv (R.eqv_trans R.ofQ_add (R.ofQ_eqv (neg_inv_half K)))))

/-! ## The list predicates are monotone -/

theorem DgAt.mono {K K' : Nat} (h : K ≤ K') {c : Q} : ∀ {s : Sg}, DgAt K c s → DgAt K' c s
  | .neg, hs => R.le_trans hs (R.ofQ_le (Q.neg_le_neg' (invSucc_anti h)))
  | .zero, _ => True.intro
  | .pos, hs => R.le_trans (R.ofQ_le (invSucc_anti h)) hs

theorem se_mq_le {a b : Nat} (h : a ≤ b) : Q.Le (mq a) (mq b) := by
  unfold Q.Le mq ofInt; simp only [show ((1 : Nat) : Int) = 1 from rfl]; omega

theorem DOk.mono {K T T' : Nat} (hT : T ≤ T') : ∀ {l : List (Q × Sg)} {u : Q}, DOk K T u l → DOk K T' u l
  | [], _, _ => True.intro
  | _ :: _, _, h => ⟨h.1, Q.le_trans h.2.1 (se_mq_le hT), h.2.2.1, DOk.mono hT h.2.2.2⟩

theorem DWf.mono {K T T' : Nat} (hT : T ≤ T') : ∀ {l : List (Q × Sg)}, DWf K T l → DWf K T' l
  | [], _ => True.intro
  | _ :: _, h => DOk.mono hT h

theorem MOk.mono {r : Rct} {μ μ' : Nat} (h : μ ≤ μ') : ∀ {l : List (Q × Sg)}, MOk r μ l → MOk r μ' l
  | [], _ => True.intro
  | _ :: _, hm => ⟨⟨Q.le_trans (Q.add_le_add (Q.le_refl _) (invSucc_anti h)) hm.1.1,
      Q.le_trans (Q.add_le_add (Q.le_refl _) (invSucc_anti h)) hm.1.2⟩, MOk.mono h hm.2⟩

/-- Every point of the list keeps the margins. -/
theorem MOk.all {r : Rct} {μ : Nat} : ∀ {l : List (Q × Sg)}, MOk r μ l → ∀ p, p ∈ l →
    Q.Le (r.y1 + invSucc μ) (p.1 * invSucc 1) ∧ Q.Le (p.1 * invSucc 1 + invSucc μ) r.y2
  | [], _, _, hp => nomatch hp
  | _ :: _, h, p, hp => by
    cases hp with
    | head => exact h.1
    | tail _ hp' => exact MOk.all h.2 p hp'

theorem MOk.snoc {r : Rct} {μ : Nat} {c : Q} {s : Sg} (hc : Q.Le (r.y1 + invSucc μ) (c * invSucc 1) ∧
    Q.Le (c * invSucc 1 + invSucc μ) r.y2) : ∀ {l : List (Q × Sg)}, MOk r μ l → MOk r μ (l ++ [(c, s)])
  | [], _ => ⟨hc, True.intro⟩
  | _ :: _, h => ⟨h.1, MOk.snoc hc h.2⟩

/-! ## One more point at each end -/

/-- A certified list to the right of `u` stays certified when a point `c` to the right of all its points is added
at the end. -/
theorem DOk.snoc {K T : Nat} {c : Q} {s : Sg} (hc : Q.Le (Q.abs c) (mq T)) (hs : DgAt K c s) :
    ∀ (l : List (Q × Sg)) (u : Q), DOk K T u l → Q.Le u c → (∀ p, p ∈ l → Q.Le p.1 c) →
      DOk K T u (l ++ [(c, s)])
  | [], _, _, hu, _ => ⟨hu, hc, hs, True.intro⟩
  | p :: l, _, h, _, hall => ⟨h.1, h.2.1, h.2.2.1,
      DOk.snoc hc hs l p.1 h.2.2.2 (hall p (List.Mem.head _)) (fun q hq => hall q (List.Mem.tail _ hq))⟩

/-- A certified list is certified to the right of every lower bound of its points. -/
theorem DWf.ok_of_lb {K T : Nat} {u : Q} : ∀ {l : List (Q × Sg)}, DWf K T l → (∀ p, p ∈ l → Q.Le u p.1) →
    DOk K T u l
  | [], _, _ => True.intro
  | p :: _, h, hall => ⟨hall p (List.Mem.head _), h.2⟩

/-- **A certified list of signs of `Ξ′` with the mirror pair `−c`, `c` added at its two ends**: `Ξ′(c) ≤ −1/(K+1)`
(so `Ξ′(−c) ≥ 1/(K+1)`), and every point of the list lies in `[−c, c]`. -/
theorem dwf_ext {K T : Nat} {l : List (Q × Sg)} {c : Q} (hl : DWf K T l) (hc : Q.Le (Q.abs c) (mq T))
    (hneg : DgAt K c .neg) (hlo : ∀ p, p ∈ l → Q.Le (-c) p.1) (hhi : ∀ p, p ∈ l → Q.Le p.1 c)
    (h0 : Q.Le (-c) c) : DWf K T ((-c, .pos) :: (l ++ [(c, .neg)])) :=
  ⟨Q.le_refl _, Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_neg c)) hc, dg_mirror hneg,
    DOk.snoc hc hneg l (-c) (DWf.ok_of_lb hl hlo) h0 hhi⟩

/-- The margins of the extended list. -/
theorem mok_ext {r : Rct} {μ : Nat} {l : List (Q × Sg)} {c : Q} (hl : MOk r μ l)
    (hc : Q.Le (r.y1 + invSucc μ) (c * invSucc 1) ∧ Q.Le (c * invSucc 1 + invSucc μ) r.y2)
    (hc' : Q.Le (r.y1 + invSucc μ) (-c * invSucc 1) ∧ Q.Le (-c * invSucc 1 + invSucc μ) r.y2) :
    MOk r μ ((-c, .pos) :: (l ++ [(c, .neg)])) :=
  ⟨hc', MOk.snoc hc hl⟩

/-! ## Alternation as a computation -/

/-- **Strict alternation of a list of signs**, starting with the sign opposite to `b`. -/
def altS : Bool → List Sg → Bool
  | _, [] => true
  | true, .neg :: l => altS false l
  | false, .pos :: l => altS true l
  | _, _ => false

theorem alt_of_altS : ∀ (l : List (Q × Sg)) (b : Bool), altS b (l.map Prod.snd) = true → Alt b l
  | [], _, _ => True.intro
  | (_, .neg) :: l, true, h => ⟨rfl, alt_of_altS l false h⟩
  | (_, .pos) :: l, false, h => ⟨rfl, alt_of_altS l true h⟩
  | (_, .zero) :: _, true, h => nomatch h
  | (_, .zero) :: _, false, h => nomatch h
  | (_, .pos) :: _, true, h => nomatch h
  | (_, .neg) :: _, false, h => nomatch h

/-- The signs of the extended list. -/
theorem ext_signs (l : List (Q × Sg)) (c : Q) :
    ((-c, Sg.pos) :: (l ++ [(c, Sg.neg)])).map Prod.snd = Sg.pos :: (l.map Prod.snd ++ [Sg.neg]) := by
  simp only [List.map_cons, List.map_append, List.map_nil]

/-! ## The point `t − 2/(n+1)` -/

/-- The point `t − 2/(n+1)`. -/
def tIn (t : Q) (n : Nat) : Q := t + -(invSucc n + invSucc n)

theorem tIn_le (t : Q) (n : Nat) : Q.Le (tIn t n) t :=
  Q.le_trans (Q.add_le_add (Q.le_refl t) (Q.le_trans (Q.neg_le_neg'
    (Q.le_trans (invSucc_nonneg n) (sv_le_add (invSucc n) n))) (show Q.Le (-(0 : Q)) 0 by decide)))
    (Q.le_of_eqv (by unfold Q.Eqv; simp only [add_num, add_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl]; push_cast; iring))

theorem tIn_ge (t : Q) {n : Nat} (h : 1 ≤ n) : Q.Le (t + -1) (tIn t n) :=
  Q.add_le_add (Q.le_refl t) (Q.neg_le_neg' (Q.le_trans (sc_rho (m := 0) (by omega)) (by decide)))

/-- `t − (t − 2/(n+1)) = 2/(n+1)`. -/
theorem tIn_sub (t : Q) (n : Nat) : Q.Eqv (t + -tIn t n) (invSucc n + invSucc n) := by
  unfold tIn Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring

/-- **The point `t − 2/(n+1)` keeps the distance `1/(n+1)` from the height `t/2`**: `(t − 2/(n+1))/2 + 1/(n+1) = t/2`. -/
theorem tIn_top (t : Q) (n : Nat) : Q.Eqv (tIn t n * invSucc 1 + invSucc n) (t * invSucc 1) := by
  unfold tIn Q.Eqv invSucc; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; push_cast; iring

/-- The mirror image: `−t/2 + 1/(n+1) = −(t − 2/(n+1))/2`. -/
theorem tIn_bot (t : Q) (n : Nat) : Q.Eqv (-(t * invSucc 1) + invSucc n) (-tIn t n * invSucc 1) := by
  unfold tIn Q.Eqv invSucc; simp only [add_num, add_den, neg_num, neg_den, mul_num, mul_den]; push_cast; iring

theorem tIn_abs {t : Q} {n T : Nat} (hn : 1 ≤ n) (hlo : Q.Le (-(mq T)) (t + -1)) (hhi : Q.Le t (mq T)) :
    Q.Le (Q.abs (tIn t n)) (mq T) :=
  Q.abs_le_of_bounds (Q.le_trans (tIn_le t n) hhi) (Q.le_trans hlo (tIn_ge t hn))

/-- **The margins of the pair `±(t − 2/(n+1))`** in a rectangle of heights `[−t/2, t/2]`: both points keep the
distance `1/(n+1)` from the two horizontal sides. -/
theorem tIn_mok {r : Rct} {t : Q} {n : Nat} (hn : 1 ≤ n) (h2 : Q.Le (t * invSucc 1) r.y2)
    (h1 : Q.Le r.y1 (-(t * invSucc 1))) (hm : Q.Le (r.y1 + 1) ((t + -1) * invSucc 1))
    (hm' : Q.Le (-(t + -1) * invSucc 1 + 1) r.y2) :
    (Q.Le (r.y1 + invSucc n) (tIn t n * invSucc 1) ∧ Q.Le (tIn t n * invSucc 1 + invSucc n) r.y2) ∧
      (Q.Le (r.y1 + invSucc n) (-tIn t n * invSucc 1) ∧ Q.Le (-tIn t n * invSucc 1 + invSucc n) r.y2) :=
  ⟨⟨Q.le_trans (Q.add_le_add (Q.le_refl _) (invSucc_le_one n)) (Q.le_trans hm (sv_half (tIn_ge t hn))),
      Q.le_trans (Q.le_of_eqv (tIn_top t n)) h2⟩,
    ⟨Q.le_trans (Q.add_le_add h1 (Q.le_refl _)) (Q.le_of_eqv (tIn_bot t n)),
      Q.le_trans (Q.add_le_add (sv_half (Q.neg_le_neg' (tIn_ge t hn))) (invSucc_le_one n)) hm'⟩⟩

/-- **The certified negative sign at `t − 2/(n+1)`**: `f(t) ≤ −1/(K+1)` gives `f(t − 2/(n+1)) ≤ −1/(2K+2)` as soon
as `n ≥ 2W + 1`, with `W` the modulus of `f` on `[−T, T]` at precision `1/(2K+2)`. -/
theorem lv_neg_tIn {F F' : Cx → Cx} {f : R → R} (L : LineFn F F' f) {T K n : Nat} {t : Q}
    (ha : Q.Le (Q.abs t) (mq T)) (ht : Q.Le (Q.abs (tIn t n)) (mq T))
    (hn : 2 * L.W T (2 * K + 1) + 1 ≤ n) (h : R.Le (f (R.ofQ t)) (R.ofQ (-invSucc K))) :
    R.Le (f (R.ofQ (tIn t n))) (R.ofQ (-invSucc (2 * K + 1))) :=
  lv_neg_near L ha ht (tIn_le t n) (Q.le_of_eqv_of_le (Q.eqv_symm (tIn_sub t n)) (sc_rho hn)) h

end Cx

end TDLean.Constructive

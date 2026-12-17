/-
  TDLean.Constructive.CxDHPair -- **W1191: the Davenport–Heilbronn Weil functional and pairing, defined
  arithmetically (no contour, no zeros), with an evaluator for certificates (the DH control, step 4)**.

  CONTROL, NOT PROGRESS ON RH. The Davenport–Heilbronn function `f` is a function KNOWN TO VIOLATE ITS OWN Riemann
  hypothesis; it has a functional equation of ζ's kind but no Euler product. The control (W1188–W1192) shows that
  the Weil-positivity criterion of moves 16–18 (`rh_iff_wflow_pos`) is a real constraint which the functional
  equation alone does not imply. Nothing here says anything about ζ; RH stays open.

  The recipe is the tower's arithmetic side (`gWArith`, Lean units `π·q`) with the DH data: no pole term, `log π`
  replaced by `log(5/π)`, `ψ(¼ + ·)` by `ψ(¾ + ·)`, and `Λ(n)` by the coefficients `c(n)` of `−f′/f`:
  * **`Cx.pTDH L m`** `= c(n)·n^{−½}·½·(c₀·slJr(log n) + Σ_j c_j(slJr(log n + λ_j) + slJr(log n − λ_j)))`, `n = m+1`
    (the tower's `pT1r` with `Λ(n)` replaced by `c(n)`; `= π·c(n)·n^{−½}·G(log n)`), `Cx.dhPS L N = Σ_{m<N}`;
  * **`Cx.dhW L hp hB N`** `= dhLog L + dhArch L (dhGt hp hB) − 2·dhPS L N`;
  * **`Cx.cosL h m`**: the weight `cos((m/h) z)·ĝ(z)` (`ĝ = |f̂|²`, the hat weight of moves 16–18) as a frequency list;
    **`Cx.dhqN h m`** `= dhW (cosL h m) … (3^{⌈m/h⌉+2})` — the DH analogue of `qSh (m/h)` (`q_DH(u)` in Lean units);
    the cutoff `3^{⌈m/h⌉+2} ≥ e^{λ_max}` (all later terms vanish, `Cx.pTDH_zero`);
  * vectors `Cx.DHV := List (Int × R)` (shifts `n/h` on the mesh `1/h`, real coefficients), **`Cx.dhP h F G`**
    `= Σ_j Σ_k c_j b_k q_DH((n_j − n'_k)/h)` (the matrix-coefficient form of `W_DH(F ∗ G̃)`, cf. `Cx.wflowP_val`);
    `Cx.dhP_symm`, **`Cx.dhP_transl`** (translation invariance), `Cx.dhP_unit` (`⟨δ_u, δ_0⟩ = q_DH(u)`);
  * the evaluator: `Cx.dhPSI` and **`Cx.dhPS_in`**, and in segments (one kernel check each, the kernel is slow on
    long accumulations) `Cx.dhPSseg`, **`Cx.dhSeg_cert`**, **`Cx.dhChunks_in`** (prime sum from shared brackets of `log n` and of
    `c(n) n^{−½}`), `Cx.dhPS_stop` (terms with `log n ≥ λ_max` vanish), **`Cx.dhW_in`**, and the double sum
    `Cx.dhPI`, **`Cx.dhP_in`** (pairing from enclosures of the `q_DH(m/h)`).

  Shifts are rational (mesh `1/h`) where `wflowP` allows real shifts: the B-spline weight is then evaluated at
  rational frequencies, which is all the certificate needs.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxDHArch
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

local macro "dqp" : tactic =>
  `(tactic| ((try simp only [RE.ev]); unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl,
    show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl]; (try push_cast); (try iring)))

/-! ## The prime side -/

/-- **The DH prime term** (`n = m + 1`): the tower's `pT1r` with `Λ(n)` replaced by `c(n)`. -/
abbrev pTDH (L : List (Q × Q)) (m : Nat) : R :=
  (cDH (m + 1) * R.exp (-(R.lnat m * R.ofQ (invSucc 1)))) * (R.ofQ (invSucc 1) *
    (R.ofQ (-(spM0q L * mq 2)) * slJr (R.lnat m) + slGsR L (R.lnat m)))

/-- `Σ_{m < N} pTDH L m`. -/
def dhPS (L : List (Q × Q)) : Nat → R
  | 0 => R.ofQ 0
  | N + 1 => dhPS L N + pTDH L N

/-- **The DH Weil functional** of a weight `L`, prime sum cut at `N`. -/
def dhW (L : List (Q × Q)) (hp : SpecPos L) {B : Nat} (hB : Q.Le (spAbsq L) (mq B)) (N : Nat) : R :=
  dhLog L + dhArch L (dhGt hp hB) + -(R.ofQ 2 * dhPS L N)

/-! ## The translate weights `cos((m/h) z)·ĝ(z)` -/

/-- `|a − b|` on `Nat`. -/
def dhD (a b : Nat) : Nat := if b ≤ a then a - b else b - a

/-- **The frequencies of `cos((m/h) z)·ĝ(z)`**: `m/h` (coefficient 3), `|m/h ± 1|` (−2), `|m/h ± 2|` (½). -/
def cosL (h : Nat) (hh : 0 < h) (m : Nat) : List (Q × Q) :=
  [(⟨(m : Int), h, hh⟩, mq 3), (⟨((m + h : Nat) : Int), h, hh⟩, -mq 2), (⟨(dhD m h : Int), h, hh⟩, -mq 2),
   (⟨((m + 2 * h : Nat) : Int), h, hh⟩, invSucc 1), (⟨(dhD m (2 * h) : Int), h, hh⟩, invSucc 1)]

theorem dh_qnn (n h : Nat) (hh : 0 < h) : Q.Le 0 ⟨(n : Int), h, hh⟩ := by
  unfold Q.Le; show (0 : Int) * (h : Int) ≤ (n : Int) * ((1 : Nat) : Int)
  rw [Int.zero_mul, Int.natCast_one, Int.mul_one]; exact Int.natCast_nonneg n

theorem cosL_pos (h : Nat) (hh : 0 < h) (m : Nat) : SpecPos (cosL h hh m) :=
  ⟨dh_qnn _ _ _, dh_qnn _ _ _, dh_qnn _ _ _, dh_qnn _ _ _, dh_qnn _ _ _, trivial⟩

theorem cosL_abs (h : Nat) (hh : 0 < h) (m : Nat) : Q.Le (spAbsq (cosL h hh m)) (mq 8) := by
  simp only [cosL, spAbsq]; decide

/-- The canonical cutoff `3^{⌈m/h⌉ + 2}` (`≥ e^{λ_max}`). -/
def dhCutN (h m : Nat) : Nat := 3 ^ ((m + h - 1) / h + 2)

/-- **`q_DH(m/h)`** (Lean units): the DH Weil functional at the translate weight. -/
def dhqN (h : Nat) (hh : 0 < h) (m : Nat) : R :=
  dhW (cosL h hh m) (cosL_pos h hh m) (cosL_abs h hh m) (dhCutN h m)

/-! ## Vectors and the pairing -/

/-- A vector `Σ_j c_j δ_{n_j/h}` on the mesh `1/h`: pairs (shift index `n_j`, coefficient `c_j`). -/
abbrev DHV : Type := List (Int × R)

/-- `Σ_k b_k q_DH((n − n'_k)/h)`. -/
def dhRow (h : Nat) (hh : 0 < h) (n : Int) : DHV → R
  | [] => R.ofQ 0
  | (n', b) :: G => b * dhqN h hh (Int.natAbs (n - n')) + dhRow h hh n G

/-- **The DH pairing** `⟨F, G⟩_DH = Σ_j Σ_k c_j b_k q_DH((n_j − n'_k)/h)` (`= W_DH(F ∗ G̃)` by bilinearity). -/
def dhP (h : Nat) (hh : 0 < h) : DHV → DHV → R
  | [], _ => R.ofQ 0
  | (n, c) :: F, G => c * dhRow h hh n G + dhP h hh F G

/-- Translation of a vector by `t/h`. -/
def dhT (t : Int) (F : DHV) : DHV := F.map (fun p => (p.1 + t, p.2))

theorem dhRow_transl (h : Nat) (hh : 0 < h) (n t : Int) :
    ∀ G : DHV, R.Eqv (dhRow h hh (n + t) (dhT t G)) (dhRow h hh n G)
  | [] => R.eqv_refl _
  | (n', b) :: G => by
    have e : n + t - (n' + t) = n - n' := Int.add_sub_add_right n t n'
    show R.Eqv (b * dhqN h hh (Int.natAbs (n + t - (n' + t))) + dhRow h hh (n + t) (dhT t G)) _
    rw [e]; exact R.add_respects (R.eqv_refl _) (dhRow_transl h hh n t G)

/-- **Translation invariance**: `⟨T(t)F, T(t)G⟩_DH = ⟨F, G⟩_DH`. -/
theorem dhP_transl (h : Nat) (hh : 0 < h) (t : Int) (G : DHV) :
    ∀ F : DHV, R.Eqv (dhP h hh (dhT t F) (dhT t G)) (dhP h hh F G)
  | [] => R.eqv_refl _
  | (n, c) :: F => R.add_respects (R.mul_respects (R.eqv_refl c) (dhRow_transl h hh n t G)) (dhP_transl h hh t G F)

theorem dhP_nil_r (h : Nat) (hh : 0 < h) : ∀ F : DHV, R.Eqv (dhP h hh F []) (R.ofQ 0)
  | [] => R.eqv_refl _
  | (_, c) :: F => R.eqv_trans (R.add_respects (R.eqv_refl _) (dhP_nil_r h hh F))
      (RE.eqv [c] (e1 := .add (.mul (.var 0) (.const 0)) (.const 0)) (e2 := .const 0) fun _ => by dqp)

theorem dh_cons_alg (c b Q Q' R1 W T S : R) (hQ : R.Eqv Q Q') (hW : R.Eqv W (b * T + S)) :
    R.Eqv (c * (b * Q + R1) + W) (b * (c * Q' + T) + (c * R1 + S)) :=
  R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) (R.add_respects (R.mul_respects (R.eqv_refl _) hQ)
    (R.eqv_refl _))) hW)
    (RE.eqv [c, b, Q', R1, T, S] (e1 := .add (.mul (.var 0) (.add (.mul (.var 1) (.var 2)) (.var 3)))
        (.add (.mul (.var 1) (.var 4)) (.var 5)))
      (e2 := .add (.mul (.var 1) (.add (.mul (.var 0) (.var 2)) (.var 4))) (.add (.mul (.var 0) (.var 3)) (.var 5)))
      fun _ => by dqp)

theorem dhP_cons_r (h : Nat) (hh : 0 < h) (n' : Int) (b : R) (G : DHV) :
    ∀ F : DHV, R.Eqv (dhP h hh F ((n', b) :: G)) (b * dhRow h hh n' F + dhP h hh F G)
  | [] => RE.eqv [b] (e1 := .const 0) (e2 := .add (.mul (.var 0) (.const 0)) (.const 0)) fun _ => by dqp
  | (n, c) :: F => by
    have e : Int.natAbs (n - n') = Int.natAbs (n' - n) := by
      rw [← Int.natAbs_neg, Int.neg_sub]
    show R.Eqv (c * (b * dhqN h hh (Int.natAbs (n - n')) + dhRow h hh n G) + dhP h hh F ((n', b) :: G))
      (b * (c * dhqN h hh (Int.natAbs (n' - n)) + dhRow h hh n' F) + (c * dhRow h hh n G + dhP h hh F G))
    rw [e]; exact dh_cons_alg c b _ _ _ _ _ _ (R.eqv_refl _) (dhP_cons_r h hh n' b G F)

/-- **Symmetry**: `⟨F, G⟩_DH = ⟨G, F⟩_DH`. -/
theorem dhP_symm (h : Nat) (hh : 0 < h) (F : DHV) : ∀ G : DHV, R.Eqv (dhP h hh F G) (dhP h hh G F)
  | [] => dhP_nil_r h hh F
  | (n', b) :: G => R.eqv_trans (dhP_cons_r h hh n' b G F) (R.add_respects (R.eqv_refl _) (dhP_symm h hh F G))

/-- **`⟨δ_{n/h}, δ_0⟩_DH = q_DH(|n|/h)`.** -/
theorem dhP_unit (h : Nat) (hh : 0 < h) (n : Int) :
    R.Eqv (dhP h hh [(n, R.ofQ 1)] [(0, R.ofQ 1)]) (dhqN h hh (Int.natAbs n)) := by
  show R.Eqv (R.ofQ 1 * (R.ofQ 1 * dhqN h hh (Int.natAbs (n - 0)) + R.ofQ 0) + R.ofQ 0) _
  rw [Int.sub_zero]
  exact RE.eqv [dhqN h hh (Int.natAbs n)] (e1 := .add (.mul (.const 1) (.add (.mul (.const 1) (.var 0)) (.const 0)))
    (.const 0)) (e2 := .var 0) fun _ => by dqp

/-! ## The evaluator: prime sum -/

/-- The interval of a prime term from brackets `P ∋ c(n) n^{−½}` and `U ∋ log n`. -/
abbrev pTDI (L : List (Q × Q)) (P U : Q × Q) : Q × Q :=
  geRnd (ivMulR P (ivMulR (invSucc 1, invSucc 1)
    (iva (ivMulR (-(spM0q L * mq 2), -(spM0q L * mq 2)) (slJrI U)) (slGsI L U))))

theorem pTDH_in (L : List (Q × Q)) (m : Nat) {P U : Q × Q}
    (hP : InIv (cDH (m + 1) * R.exp (-(R.lnat m * R.ofQ (invSucc 1)))) P) (hU : InIv (R.lnat m) U)
    (hs : (mnegOK U && slGsOK L U) = true) : InIv (pTDH L m) (pTDI L P U) := by
  simp only [Bool.and_eq_true] at hs
  exact geRnd_in (ivMulR_spec hP (ivMulR_spec (const_in _) (iva_spec (ivMulR_spec (const_in _)
    (slJr_in hU hs.1)) (slGs_in hU L hs.2))))

/-- The prime-sum interval over `m < N` (written with `Nat.rec`, which the kernel evaluates step by step). -/
noncomputable def dhPSI (L : List (Q × Q)) (PI UI : Nat → Q × Q) (N : Nat) : Q × Q :=
  Nat.rec (motive := fun _ => Q × Q) (0, 0) (fun n acc => geRnd (iva acc (pTDI L (PI n) (UI n)))) N

/-- The sign checks for `m < N`. -/
noncomputable def dhPSOK (L : List (Q × Q)) (UI : Nat → Q × Q) (N : Nat) : Bool :=
  Nat.rec (motive := fun _ => Bool) true (fun n acc => acc && (mnegOK (UI n) && slGsOK L (UI n))) N

/-- **The prime sum in a certified interval.** -/
theorem dhPS_in (L : List (Q × Q)) (PI UI : Nat → Q × Q) :
    ∀ N, (∀ m, m < N → InIv (cDH (m + 1) * R.exp (-(R.lnat m * R.ofQ (invSucc 1)))) (PI m) ∧
      InIv (R.lnat m) (UI m)) → dhPSOK L UI N = true → InIv (dhPS L N) (dhPSI L PI UI N)
  | 0, _, _ => const_in 0
  | N + 1, h, hc => by
    change (dhPSOK L UI N && (mnegOK (UI N) && slGsOK L (UI N))) = true at hc
    simp only [Bool.and_eq_true] at hc
    have hm := h N (Nat.lt_succ_self N)
    show InIv (dhPS L N + pTDH L N) (geRnd (iva (dhPSI L PI UI N) (pTDI L (PI N) (UI N))))
    exact geRnd_in (iva_spec (dhPS_in L PI UI N (fun m hm' => h m (Nat.lt_succ_of_lt hm')) hc.1)
      (pTDH_in L N hm.1 hm.2 (by simp only [Bool.and_eq_true]; exact hc.2)))


/-! ## The evaluator: the prime sum in segments (one kernel check per segment) -/

/-- `Σ_{a ≤ m < a + b} pTDH L m`. -/
def dhPSseg (L : List (Q × Q)) (a : Nat) : Nat → R
  | 0 => R.ofQ 0
  | b + 1 => dhPSseg L a b + pTDH L (a + b)

theorem dhPS_seg (L : List (Q × Q)) (a : Nat) : ∀ b, R.Eqv (dhPS L (a + b)) (dhPS L a + dhPSseg L a b)
  | 0 => RE.eqv [dhPS L a] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun _ => by dqp
  | b + 1 => by
    show R.Eqv (dhPS L (a + b) + pTDH L (a + b)) (dhPS L a + (dhPSseg L a b + pTDH L (a + b)))
    refine R.eqv_trans (R.add_respects (dhPS_seg L a b) (R.eqv_refl _)) ?_
    exact RE.eqv [dhPS L a, dhPSseg L a b, pTDH L (a + b)] (e1 := .add (.add (.var 0) (.var 1)) (.var 2))
      (e2 := .add (.var 0) (.add (.var 1) (.var 2))) fun _ => by dqp

/-- The segment interval. -/
def dhSegI (L : List (Q × Q)) (PI UI : Nat → Q × Q) (a : Nat) : Nat → Q × Q
  | 0 => (0, 0)
  | b + 1 => geRnd (iva (dhSegI L PI UI a b) (pTDI L (PI (a + b)) (UI (a + b))))

/-- The segment sign checks. -/
def dhSegOK (L : List (Q × Q)) (UI : Nat → Q × Q) (a : Nat) : Nat → Bool
  | 0 => true
  | b + 1 => dhSegOK L UI a b && (mnegOK (UI (a + b)) && slGsOK L (UI (a + b)))

theorem dhSeg_in (L : List (Q × Q)) (PI UI : Nat → Q × Q) (a : Nat) :
    ∀ b, (∀ m, a ≤ m → m < a + b → InIv (cDH (m + 1) * R.exp (-(R.lnat m * R.ofQ (invSucc 1)))) (PI m) ∧
      InIv (R.lnat m) (UI m)) → dhSegOK L UI a b = true → InIv (dhPSseg L a b) (dhSegI L PI UI a b)
  | 0, _, _ => const_in 0
  | b + 1, h, hc => by
    simp only [dhSegOK, Bool.and_eq_true] at hc
    have hm := h (a + b) (Nat.le_add_right a b) (Nat.lt_succ_self _)
    exact geRnd_in (iva_spec (dhSeg_in L PI UI a b (fun m h1 h2 => h m h1 (Nat.lt_trans h2 (Nat.lt_succ_self _))) hc.1)
      (pTDH_in L (a + b) hm.1 hm.2 (by simp only [Bool.and_eq_true]; exact hc.2)))

/-- **One segment certified**: `Σ_{a ≤ m < a+b} pTDH L m ∈ C` from one Boolean check. -/
theorem dhSeg_cert (L : List (Q × Q)) (PI UI : Nat → Q × Q) (a b : Nat)
    (h : ∀ m, a ≤ m → m < a + b → InIv (cDH (m + 1) * R.exp (-(R.lnat m * R.ofQ (invSucc 1)))) (PI m) ∧
      InIv (R.lnat m) (UI m)) {C : Q × Q}
    (hc : (dhSegOK L UI a b && dhSubB (dhSegI L PI UI a b) C) = true) : InIv (dhPSseg L a b) C := by
  simp only [Bool.and_eq_true] at hc
  exact dh_subB (dhSeg_in L PI UI a b h hc.1) hc.2

/-- A chain of certified segments starting at `a`. -/
def dhChunksOK (L : List (Q × Q)) : Nat → List (Nat × (Q × Q)) → Prop
  | _, [] => True
  | a, (b, C) :: cs => InIv (dhPSseg L a b) C ∧ dhChunksOK L (a + b) cs

def dhCN : List (Nat × (Q × Q)) → Nat
  | [] => 0
  | (b, _) :: cs => b + dhCN cs

def dhCI (I : Q × Q) : List (Nat × (Q × Q)) → Q × Q
  | [] => I
  | (_, C) :: cs => dhCI (geRnd (iva I C)) cs

/-- **The prime sum from a chain of segments.** -/
theorem dhChunks_in (L : List (Q × Q)) : ∀ (cs : List (Nat × (Q × Q))) (a : Nat) (I : Q × Q),
    InIv (dhPS L a) I → dhChunksOK L a cs → InIv (dhPS L (a + dhCN cs)) (dhCI I cs)
  | [], a, I, hI, _ => hI
  | (b, C) :: cs, a, I, hI, ⟨hC, hcs⟩ => by
    have h1 : InIv (dhPS L (a + b)) (geRnd (iva I C)) :=
      inIv_respects (R.eqv_symm (dhPS_seg L a b)) (geRnd_in (iva_spec hI hC))
    have h2 := dhChunks_in L cs (a + b) _ h1 hcs
    show InIv (dhPS L (a + (b + dhCN cs))) (dhCI (geRnd (iva I C)) cs)
    rw [← Nat.add_assoc]; exact h2

/-! ## Terms beyond the last frequency vanish -/

theorem slJr_zero {x : R} (h : R.Le (R.ofQ 0) x) : R.Eqv (slJr x) (R.ofQ 0) :=
  R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.neg_respects (R.mul_respects
    (R.mul_respects (mneg_pos h) (mneg_pos h)) (mneg_pos h))) (R.eqv_refl _)))
    (RE.eqv [R.pi] (e1 := .mul (.mul (.const (mq 2)) (.var 0)) (.mul (.neg (.mul (.mul (.const 0) (.const 0)) (.const 0)))
      (.const (invSucc 5)))) (e2 := .const 0) fun _ => by dqp)

/-- All frequencies in `[0, c]`, as a Boolean. -/
def dhKnotB (L : List (Q × Q)) (c : Q) : Bool := L.all (fun p => decide (Q.Le 0 p.1) && decide (Q.Le p.1 c))

/-- Every frequency is at most `u`. -/
def DHKnot (u : R) : List (Q × Q) → Prop
  | [] => True
  | p :: L => Q.Le 0 p.1 ∧ R.Le (R.ofQ p.1) u ∧ DHKnot u L

theorem dhKnot_of {u : R} {c : Q} (hc : R.Le (R.ofQ c) u) : ∀ L : List (Q × Q), dhKnotB L c = true → DHKnot u L
  | [], _ => trivial
  | p :: L, h => by
    simp only [dhKnotB, List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    exact ⟨h.1.1, R.le_trans (R.ofQ_le h.1.2) hc, dhKnot_of hc L h.2⟩

theorem slGsR_zero {u : R} (hu : R.Le (R.ofQ 0) u) : ∀ L : List (Q × Q), DHKnot u L → R.Eqv (slGsR L u) (R.ofQ 0)
  | [], _ => R.eqv_refl _
  | p :: L, ⟨h0, h1, hL⟩ => by
    have a : R.Le (R.ofQ 0) (u + R.ofQ p.1) :=
      R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun _ => by dqp))
        (R.add_le_add hu (R.ofQ_le h0))
    have b : R.Le (R.ofQ 0) (u + R.ofQ (-p.1)) :=
      R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0) (e2 := .add (.const p.1) (.const (-p.1))) fun _ => by
        simp only [RE.ev]; generalize p.1 = x; dqp)) (R.add_le_add h1 (R.le_refl _))
    refine R.eqv_trans (R.add_respects (R.mul_respects (R.eqv_refl _) (R.add_respects (slJr_zero a) (slJr_zero b)))
      (slGsR_zero hu L hL)) ?_
    exact RE.eqv [] (e1 := .add (.mul (.const p.2) (.add (.const 0) (.const 0))) (.const 0)) (e2 := .const 0)
      fun _ => by simp only [RE.ev]; generalize p.2 = x; dqp

/-- **A prime term with `log n ≥ λ_max` vanishes.** -/
theorem pTDH_zero (L : List (Q × Q)) (m : Nat) (hk : DHKnot (R.lnat m) L) : R.Eqv (pTDH L m) (R.ofQ 0) := by
  have h0 := R.lnat_nonneg m
  refine R.eqv_trans (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _) (R.add_respects
    (R.mul_respects (R.eqv_refl _) (slJr_zero h0)) (slGsR_zero h0 L hk)))) ?_
  exact RE.eqv [cDH (m + 1) * R.exp (-(R.lnat m * R.ofQ (invSucc 1)))]
    (e1 := .mul (.var 0) (.mul (.const (invSucc 1)) (.add (.mul (.const (-(spM0q L * mq 2))) (.const 0)) (.const 0))))
    (e2 := .const 0) fun _ => by simp only [RE.ev]; generalize -(spM0q L * mq 2) = x; dqp

/-- **The prime sum stops**: if every frequency is `≤ c ≤ log(N₀+1)`, then `dhPS L (N₀ + d) = dhPS L N₀`. -/
theorem dhPS_stop (L : List (Q × Q)) {c : Q} (hk : dhKnotB L c = true) (N0 : Nat) (hc : R.Le (R.ofQ c) (R.lnat N0)) :
    ∀ d, R.Eqv (dhPS L (N0 + d)) (dhPS L N0)
  | 0 => R.eqv_refl _
  | d + 1 => by
    have hz := pTDH_zero L (N0 + d) (dhKnot_of (R.le_trans hc (R.lnat_le (Nat.le_add_right N0 d))) L hk)
    show R.Eqv (dhPS L (N0 + d) + pTDH L (N0 + d)) _
    refine R.eqv_trans (R.add_respects (dhPS_stop L hk N0 hc d) hz) ?_
    exact RE.eqv [dhPS L N0] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun _ => by dqp

/-! ## The evaluator: the functional -/

abbrev dhWI (L : List (Q × Q)) (GI SI : Q × Q) : Q × Q :=
  iva (iva (dhLogI L) (dhArchI L GI)) (ivNegR (ivMulR (2, 2) SI))

/-- **`dhW` in a certified interval** from enclosures of `G′` and of the prime sum. -/
theorem dhW_in (L : List (Q × Q)) (hp : SpecPos L) {B : Nat} (hB : Q.Le (spAbsq L) (mq B)) (N : Nat)
    {GI SI : Q × Q} (hG : InIv (dhGt hp hB) GI) (hS : InIv (dhPS L N) SI) : InIv (dhW L hp hB N) (dhWI L GI SI) :=
  iva_spec (iva_spec (dhLog_in L) (dhArch_in L hG)) (iv_in_negR (ivMulR_spec (const_in _) hS))

/-! ## The evaluator: the double sum -/

/-- `Σ_k b_k·T(|n − n'_k|)`, rounded. -/
def dhRowI (T : Nat → Q × Q) (n : Int) : List (Int × Q) → Q × Q
  | [] => (0, 0)
  | (n', b) :: G => geRnd (iva (ivMulR (b, b) (T (Int.natAbs (n - n')))) (dhRowI T n G))

/-- `Σ_j c_j Σ_k b_k T(|n_j − n'_k|)`, rounded. -/
def dhPI (T : Nat → Q × Q) : List (Int × Q) → List (Int × Q) → Q × Q
  | [], _ => (0, 0)
  | (n, c) :: F, G => geRnd (iva (ivMulR (c, c) (dhRowI T n G)) (dhPI T F G))

/-- Rational vectors as `DHV`. -/
def dhVQ (F : List (Int × Q)) : DHV := F.map (fun p => (p.1, R.ofQ p.2))

theorem dhRow_in (h : Nat) (hh : 0 < h) (T : Nat → Q × Q) {M : Nat}
    (hT : ∀ m, m ≤ M → InIv (dhqN h hh m) (T m)) (n : Int) :
    ∀ G : List (Int × Q), G.all (fun q => decide (Int.natAbs (n - q.1) ≤ M)) = true →
      InIv (dhRow h hh n (dhVQ G)) (dhRowI T n G)
  | [], _ => const_in 0
  | (n', b) :: G, hb => by
    simp only [List.all_cons, Bool.and_eq_true, decide_eq_true_eq] at hb
    exact geRnd_in (iva_spec (ivMulR_spec (const_in b) (hT _ hb.1)) (dhRow_in h hh T hT n G hb.2))

/-- All shift differences are at most `M`. -/
def dhSpanOK (M : Nat) (F G : List (Int × Q)) : Bool :=
  F.all (fun p => G.all (fun q => decide (Int.natAbs (p.1 - q.1) ≤ M)))

/-- **The pairing in a certified interval** from enclosures `T m ∋ q_DH(m/h)`, `m ≤ M`. -/
theorem dhP_in (h : Nat) (hh : 0 < h) (T : Nat → Q × Q) {M : Nat} (hT : ∀ m, m ≤ M → InIv (dhqN h hh m) (T m))
    (G : List (Int × Q)) : ∀ F : List (Int × Q), dhSpanOK M F G = true →
      InIv (dhP h hh (dhVQ F) (dhVQ G)) (dhPI T F G)
  | [], _ => const_in 0
  | (n, c) :: F, hs => by
    simp only [dhSpanOK, List.all_cons, Bool.and_eq_true] at hs
    exact geRnd_in (iva_spec (ivMulR_spec (const_in c) (dhRow_in h hh T hT n G hs.1))
      (dhP_in h hh T hT G F hs.2))

end Cx

end TDLean.Constructive

/-
  TDLean.PureReal.CWindPoly308 -- **H172: the winding number of a polynomial, with no axioms at all** (the parts of
  `TDLean.Constructive.CxWindPoly` the height-308 chain uses): for a monic polynomial with its roots
  `z₁, …, zₙ` (`C.pfactor`) away from `∂r`, the formal derivative `pder` (of `CPoly`) with `p' = q + (x − z) q'` for the
  synthetic quotient (`C.pder_quo`); **the logarithmic derivative** `p'(x) = Π(x − zⱼ) · Σ 1/(x − zⱼ)`
  (`C.pfactor_logder`) and `p'/p = Σ 1/(x − zⱼ)` (`C.pfactor_logder_inv`); **the count**: the roots split into
  those inside and those outside `r`, and `∮_{∂r} Σ dz/(z − zⱼ) = 2πi · #inside` (`C.wcount`, `C.poly_wind`).
  Length bookkeeping by `Nat.succ_add` and `congrArg` instead of `omega`; list membership by matching on
  `List.Mem` instead of `List.mem_cons`.

  Guards: `TDLean/Audit/PureRealWave212.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CWindVal308

set_option Elab.async false

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

namespace C

def fd1L : CE := .add (.ofQ 0) (.mul (.var 0) (.ofQ 0))
def fd1R : CE := .add (.ofQ 0) (.mul (.add (.var 0) (.neg (.var 1))) (.ofQ 0))
theorem fd1 (x z : C) : Eqv (ofR (R.ofQ 0) + x * ofR (R.ofQ 0)) (ofR (R.ofQ 0) + (x + -z) * ofR (R.ofQ 0)) := by
  have e : Eqv (fd1L.toC [x, z]) (fd1R.toC [x, z]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def fd2L : CE := .add (.add (.var 0) (.mul (.add (.var 3) (.neg (.var 4))) (.var 1)))
  (.mul (.var 3) (.add (.var 1) (.mul (.add (.var 3) (.neg (.var 4))) (.var 2))))
def fd2R : CE := .add (.add (.var 0) (.mul (.var 3) (.var 1))) (.mul (.add (.var 3) (.neg (.var 4))) (.add (.var 1) (.mul (.var 3) (.var 2))))
theorem fd2 (V Q D x z : C) : Eqv ((V + (x + -z) * Q) + x * (Q + (x + -z) * D)) ((V + x * Q) + (x + -z) * (Q + x * D)) := by
  have e : Eqv (fd2L.toC [V, Q, D, x, z]) (fd2R.toC [V, Q, D, x, z]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def fd3L : CE := .add (.ofQ 0) (.mul (.var 0) (.ofQ 0))
def fd3R : CE := .mul (.ofQ 1) (.ofQ 0)
theorem fd3 (x : C) : Eqv (ofR (R.ofQ 0) + x * ofR (R.ofQ 0)) (ofR (R.ofQ 1) * ofR (R.ofQ 0)) := by
  have e : Eqv (fd3L.toC [x]) (fd3R.toC [x]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def wl1aL : CE := .mul (.mul (.var 0) (.var 1)) (.add (.var 2) (.var 3))
def wl1aR : CE := .add (.mul (.var 1) (.mul (.var 0) (.var 2))) (.mul (.var 0) (.mul (.var 1) (.var 3)))
theorem wl1a (X P K S : C) : Eqv ((X * P) * (K + S)) (P * (X * K) + X * (P * S)) := by
  have e : Eqv (wl1aL.toC [X, P, K, S]) (wl1aR.toC [X, P, K, S]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def fd4L : CE := .mul (.mul (.var 0) (.var 1)) (.var 2)
def fd4R : CE := .mul (.var 1) (.mul (.var 0) (.var 2))
theorem fd4 (P W I : C) : Eqv ((P * W) * I) (W * (P * I)) := by
  have e : Eqv (fd4L.toC [P, W, I]) (fd4R.toC [P, W, I]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def caddL : CE := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))
def caddR : CE := .mul (.var 0) (.add (.var 1) (.var 2))
theorem cadd (c a b : C) : Eqv (c * a + c * b) (c * (a + b)) := by
  have e : Eqv (caddL.toC [c, a, b]) (caddR.toC [c, a, b]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

/-! ## The formal derivative -/

-- `pder` and `peval_pder_cons` are those of `TDLean.PureReal.CPoly`.

/-- **`p' = q + (x − z) q'`** for `q` the quotient by `x − z`. -/
theorem pder_quo (z x : C) : ∀ p : List C,
    Eqv (peval (pder p) x) (peval (pquo p z) x + (x + -z) * peval (pder (pquo p z)) x)
  | [] => fc0 x z
  | [_] => fd1 x z
  | a :: b :: P => by
    have ih := pder_quo z x (b :: P)
    have e1 := peval_pder_cons a (b :: P) x
    have e2 := peval_pder_cons (peval (b :: P) z) (pquo (b :: P) z) x
    have e3 := pquo_eval z x (b :: P)
    show Eqv (peval (pder (a :: b :: P)) x)
      ((peval (b :: P) z + x * peval (pquo (b :: P) z) x) + (x + -z) * peval (pder (peval (b :: P) z :: pquo (b :: P) z)) x)
    exact eqv_trans e1 (eqv_trans (add_respects e3 (mul_respects (eqv_refl _) ih))
      (eqv_trans (fd2 _ _ _ _ _) (add_respects (eqv_refl _) (mul_respects (eqv_refl _) (eqv_symm e2)))))

/-! ## The logarithmic derivative -/

/-- `Σⱼ wkn zⱼ`: `Σ 1/(x − zⱼ)` away from the roots. -/
def wsumL : List C → Nat → C → C
  | [], _, _ => ofR (R.ofQ 0)
  | z :: zs, m, x => wkn z m x + wsumL zs m x

theorem wkn_mul {w x : C} {m : Nat} (h : R.Le (R.ofQ (invSucc 0)) (R.ofQ (qn (m * m)) * dsq 0 0 (x + -w))) :
    Eqv ((x + -w) * wkn w m x) (ofR (R.ofQ 1)) :=
  eqv_trans (mul_respects (eqv_symm (wsub0 _)) (eqv_refl _)) (kern_mul h)

theorem wl1 {X P K S : C} (h : Eqv (X * K) (ofR (R.ofQ 1))) : Eqv (P + X * (P * S)) ((X * P) * (K + S)) :=
  eqv_symm (eqv_trans (wl1a _ _ _ _) (add_respects (eqv_trans (mul_respects (eqv_refl _) h) (mul_one_eqv _)) (eqv_refl _)))

/-- **The logarithmic derivative**: `p'(x) = Π(x − zⱼ) · Σ 1/(x − zⱼ)` where `m|x − zⱼ| ≥ 1`. -/
theorem pfactor_logder (m : Nat) (x : C) : ∀ (n : Nat) (p : List C) (hlen : p.length = n + 1)
    (hlead : Eqv (pcoef p n) (ofR (R.ofQ 1))),
    (∀ z, z ∈ (pfactor n p hlen hlead).1 → R.Le (R.ofQ (invSucc 0)) (R.ofQ (qn (m * m)) * dsq 0 0 (x + -z))) →
    Eqv (peval (pder p) x) (prodLin (pfactor n p hlen hlead).1 x * wsumL (pfactor n p hlen hlead).1 m x)
  | 0, [_], _, _, _ => fd3 x
  | 0, [], h, _, _ => Nat.noConfusion h
  | 0, _ :: _ :: _, h, _, _ => Nat.noConfusion (Nat.succ.inj h)
  | n + 1, p, hlen, hlead, hd => by
    have hq : (pquo p (fta (p := p) (n := n + 1) (Nat.succ_pos n) hlen hlead).1).length = n + 1 := by
      rw [pquo_length, hlen]; rfl
    have hql : Eqv (pcoef (pquo p (fta (p := p) (n := n + 1) (Nat.succ_pos n) hlen hlead).1) n) (ofR (R.ofQ 1)) :=
      eqv_trans (pquo_lead _ p n hlen) hlead
    have hs : (pfactor (n + 1) p hlen hlead).1 = (fta (p := p) (n := n + 1) (Nat.succ_pos n) hlen hlead).1 ::
        (pfactor n (pquo p (fta (p := p) (n := n + 1) (Nat.succ_pos n) hlen hlead).1) hq hql).1 := rfl
    rw [hs] at hd ⊢
    have ih := pfactor_logder m x n _ hq hql (fun w hw => hd w (List.Mem.tail _ hw))
    have hqv := (pfactor n _ hq hql).2.2 x
    exact eqv_trans (pder_quo _ x p) (eqv_trans (add_respects hqv (mul_respects (eqv_refl _) ih))
      (wl1 (wkn_mul (hd _ (List.Mem.head _)))))

/-- **`p'/p = Σ 1/(x − zⱼ)`.** -/
theorem pfactor_logder_inv {m n : Nat} {p : List C} (hlen : p.length = n + 1) (hlead : Eqv (pcoef p n) (ofR (R.ofQ 1)))
    {x : C} (hd : ∀ z, z ∈ (pfactor n p hlen hlead).1 → R.Le (R.ofQ (invSucc 0)) (R.ofQ (qn (m * m)) * dsq 0 0 (x + -z)))
    (ap : Apart0 (peval p x)) :
    Eqv (peval (pder p) x * inv (peval p x) (normSqPB ap)) (wsumL (pfactor n p hlen hlead).1 m x) :=
  eqv_trans (mul_respects (pfactor_logder m x n p hlen hlead hd) (eqv_refl _)) (eqv_trans (fd4 _ _ _)
    (eqv_trans (mul_respects (eqv_refl _) (eqv_trans (mul_respects (eqv_symm ((pfactor n p hlen hlead).2.2 x))
      (eqv_refl _)) (mul_inv _ (normSqPB ap)))) (mul_one_eqv _)))

/-! ## The count -/

/-- Uniform continuity of `Σⱼ wkn zⱼ` on `r`, the modulus as data. -/
def wsum_ucs {r : Rct} (m : Nat) {B : Nat} : (zs : List C) → (∀ w, w ∈ zs → ∀ z, r.In z → PBox 0 0 B (z + -w)) →
    {ω : Nat → Nat // UCS r.In (wsumL zs m) ω}
  | [], _ => ⟨fun k => k, ucs_const r.In (ofR (R.ofQ 0))⟩
  | w :: zs, h => ⟨_, ucs_add (wkn_ucs w m (h w (List.Mem.head _)))
      (wsum_ucs m zs (fun w' hw' => h w' (List.Mem.tail _ hw'))).2⟩

theorem cancel_double {X : C} (h : Eqv X (X + X)) : Eqv X (ofR (R.ofQ 0)) :=
  eqv_trans (eqv_symm (fadd_sub_cancel_left X X)) (eqv_trans (add_respects (eqv_symm h) (eqv_refl _)) (sub_self_zero X))

/-- `∮ 0 = 0`. -/
theorem rint_zero {r : Rct} {ω : Nat → Nat} (h0 : UCS r.In (fun _ => ofR (R.ofQ 0)) ω) {M : Nat} (hM : r.Bd M) :
    Eqv (rint (fun _ => ofR (R.ofQ 0)) r h0 hM) (ofR (R.ofQ 0)) := by
  have hS := ucs_add h0 h0
  have e := rint_add h0 h0 hS hM
  exact cancel_double (eqv_trans (rint_congr h0 hS hM hM fun z _ => eqv_symm (pi1 _)) e)

theorem wp_re1 (a b : Nat) : Q.Eqv (qn a + qn b) (qn (b + a)) := by pring

theorem ofR_mq_add (a b : Nat) : Eqv (ofR (R.ofQ (qn a)) + ofR (R.ofQ (qn b))) (ofR (R.ofQ (qn (b + a)))) :=
  ⟨RE.eqv [] (e1 := .add (.const (qn a)) (.const (qn b))) (e2 := .const (qn (b + a))) fun _ => wp_re1 a b,
   RE.eqvQ [] (e1 := .add (.const 0) (.const 0)) (e2 := .const 0) (by decide +kernel)⟩

theorem mem_cons_all {P : C → Prop} {w : C} {L : List C} (hw : P w) (hL : ∀ w', w' ∈ L → P w') :
    ∀ w', w' ∈ w :: L → P w'
  | _, .head _ => hw
  | w', .tail _ h => hL w' h

/-- **Counting the roots inside**: the roots split into `ins` (inside `r`) and `outs` (outside), and
  `∮_{∂r} Σⱼ dz/(z − zⱼ) = 2πi · |ins|`. -/
def wcount {r : Rct} {E B M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) : (zs : List C) →
    (hb : ∀ w, w ∈ zs → ∀ z, r.In z → PBox 0 0 B (z + -w)) → (hf : ∀ w, w ∈ zs → BdFar r E w) →
    {io : List C × List C // Eqv (rint (wsumL zs (wE E + 1)) r
        (wsum_ucs (wE E + 1) zs (fun w hw z hz => pbox_succ (hb w hw z hz))).2 hM) (c2pi * ofR (R.ofQ (qn io.1.length))) ∧
      (∀ w, w ∈ io.1 → w ∈ zs ∧ r.In w) ∧ (∀ w, w ∈ io.2 → w ∈ zs ∧ ¬ r.In w) ∧
      io.1.length + io.2.length = zs.length}
  | [], _, _ => ⟨([], []), eqv_trans (rint_zero _ hM) c2pi_zero, (fun _ h => nomatch h), (fun _ h => nomatch h), rfl⟩
  | w :: zs, hb, hf =>
    have k := wpt (hb w (List.Mem.head _)) hM hM1 (hf w (List.Mem.head _))
    have rest := wcount hM hM1 zs (fun w' hw' => hb w' (List.Mem.tail _ hw')) (fun w' hw' => hf w' (List.Mem.tail _ hw'))
    have hsplit := rint_add (wkn_ucs w (wE E + 1) (wbw (hb w (List.Mem.head _))))
      (wsum_ucs (wE E + 1) zs (fun w' hw' z hz => pbox_succ (hb w' (List.Mem.tail _ hw') z hz))).2
      (wsum_ucs (wE E + 1) (w :: zs) (fun w' hw' z hz => pbox_succ (hb w' hw' z hz))).2 hM
    have hsum := eqv_trans hsplit (eqv_trans (add_respects k.2.1 rest.2.1) (cadd _ _ _))
    match Nat.decEq k.1 1 with
    | isTrue h1 =>
      ⟨(w :: rest.1.1, rest.1.2),
        eqv_trans hsum (mul_respects (eqv_refl _) (by rw [h1]; exact ofR_mq_add 1 rest.1.1.length)),
        mem_cons_all (P := fun w' => w' ∈ w :: zs ∧ r.In w') ⟨List.Mem.head _, k.2.2.2.1 h1⟩
          (fun w' h => ⟨List.Mem.tail _ (rest.2.2.1 w' h).1, (rest.2.2.1 w' h).2⟩),
        fun w' h => ⟨List.Mem.tail _ (rest.2.2.2.1 w' h).1, (rest.2.2.2.1 w' h).2⟩,
        (Nat.succ_add _ _).trans (congrArg Nat.succ rest.2.2.2.2)⟩
    | isFalse h1 =>
      have h0 : k.1 = 0 := by rcases k.2.2.1 with h | h; exact h; exact absurd h h1
      ⟨(rest.1.1, w :: rest.1.2),
        eqv_trans hsum (mul_respects (eqv_refl _) (by rw [h0]; exact ofR_mq_add 0 rest.1.1.length)),
        fun w' h => ⟨List.Mem.tail _ (rest.2.2.1 w' h).1, (rest.2.2.1 w' h).2⟩,
        mem_cons_all (P := fun w' => w' ∈ w :: zs ∧ ¬ r.In w') ⟨List.Mem.head _, k.2.2.2.2 h0⟩
          (fun w' h => ⟨List.Mem.tail _ (rest.2.2.2.1 w' h).1, (rest.2.2.2.1 w' h).2⟩),
        congrArg Nat.succ rest.2.2.2.2⟩

/-- **The winding number of a polynomial.** For a monic `p` of degree `n` whose computed roots
  `z₁, …, zₙ` are away from `∂r`, the roots split into `ins` (inside `r`) and `outs` (outside),
  `∮_{∂r} Σⱼ dz/(z − zⱼ) = 2πi · |ins|`, and wherever every root is far (on `∂r` in particular)
  `p'/p = Σⱼ 1/(z − zⱼ)`. -/
def poly_wind {r : Rct} {E B M n : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {p : List C} (hlen : p.length = n + 1)
    (hlead : Eqv (pcoef p n) (ofR (R.ofQ 1)))
    (hb : ∀ w, w ∈ (pfactor n p hlen hlead).1 → ∀ z, r.In z → PBox 0 0 B (z + -w))
    (hf : ∀ w, w ∈ (pfactor n p hlen hlead).1 → BdFar r E w) :
    {io : List C × List C //
      Eqv (rint (wsumL (pfactor n p hlen hlead).1 (wE E + 1)) r
        (wsum_ucs (wE E + 1) _ (fun w hw z hz => pbox_succ (hb w hw z hz))).2 hM) (c2pi * ofR (R.ofQ (qn io.1.length))) ∧
      (∀ w, w ∈ io.1 → r.In w ∧ Eqv (peval p w) (ofR (R.ofQ 0))) ∧
      (∀ w, w ∈ io.2 → ¬ r.In w ∧ Eqv (peval p w) (ofR (R.ofQ 0))) ∧ io.1.length + io.2.length = n ∧
      ∀ x, (∀ z, z ∈ (pfactor n p hlen hlead).1 → Far 0 0 E (x + -z)) → ∀ ap : Apart0 (peval p x),
        Eqv (peval (pder p) x * inv (peval p x) (normSqPB ap)) (wsumL (pfactor n p hlen hlead).1 (wE E + 1) x)} :=
  have c := wcount hM hM1 _ hb hf
  ⟨c.1, c.2.1,
    fun w hw => ⟨(c.2.2.1 w hw).2, pfactor_root hlen hlead (c.2.2.1 w hw).1⟩,
    fun w hw => ⟨(c.2.2.2.1 w hw).2, pfactor_root hlen hlead (c.2.2.2.1 w hw).1⟩,
    c.2.2.2.2.trans (pfactor n p hlen hlead).2.1,
    fun x hx ap => pfactor_logder_inv hlen hlead (fun z hz => far_dsq (wE_ge E) (hx z hz)) ap⟩

end C

end TDLean.PureReal

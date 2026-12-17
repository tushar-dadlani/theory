/-
  TDLean.Constructive.CxJgHyp -- **W1072: Jensen polynomials of Ξ, hyperbolicity, factorisation** (move 15, P2).

  * **`Cx.jpoly d n z = Σ_{j ≤ d} C(d,j)·γ(n+j)·zʲ`**, the degree-`d` Jensen polynomial `J^{d,n}` of `Θ^{(n)}`
    (`Θ(x) = 8ξ(1/2 + √x) = Σ γ(n) xⁿ/n!`, GORZ normalisation, `γ = Cx.jgam`);
  * **`Cx.JHyp d n`**: *every complex zero of `J^{d,n}` is real* — `∀ z, J^{d,n}(z) = 0 → Im z = 0`. This is the
    classical meaning of "hyperbolic" (real-rooted). It is a negative (Π) statement: it asks nothing to be computed,
    and it is what a finite certificate (sign changes) or the classical theory would prove. The factorisation needed
    later is *derived* from it (`Cx.jg_factor`) with the computed roots of `Cx.pfactor`, so the hypothesis is not a
    disguised factorisation;
  * `Cx.jg_re_ge`: for real coefficients `c_j ≥ 0` and real `x ≥ 0`, `Re Σ c_j xʲ ≥ c₀`;
  * **`Cx.jg_factor`**: if `JHyp d 0`, every `γ(j) ≥ 0`, `γ(0) ≥ 1/(c+1)` and `γ(d)` is bounded below (as data), then
    `J^{d,0}(x) = γ(d)·Π_k (x + s_k)` for some reals `s_k ≥ 0` (the roots `−s_k` are real and `≤ 0`).

  RH is open; nothing here bears on it. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxJgAlg
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **The Jensen polynomial** `J^{d,n}(z) = Σ_{j ≤ d} C(d,j)·γ(n+j)·zʲ`. -/
def jpoly (d n : Nat) (z : Cx) : Cx := dsum (fun j => ofR (R.ofQ (mq (bin d j)) * jgam (n + j)) * pow z j) d

/-- **Hyperbolicity** of `J^{d,n}`: every complex zero is real. -/
def JHyp (d n : Nat) : Prop := ∀ z : Cx, Eqv (jpoly d n z) (ofR (R.ofQ 0)) → R.Eqv z.im (R.ofQ 0)

theorem jg_inv_nonpos (t : Nat) (h : R.Le (R.ofQ (invSucc t)) (R.ofQ 0)) : False := by
  have h2 := R.ofQ_le_reflect h
  unfold Q.Le invSucc at h2
  exact absurd h2 (by show ¬ (1 : Int) * ((1 : Nat) : Int) ≤ (0 : Int) * _; simp)

theorem jg_le_of_lt {x y : R} (h : R.Lt x y) : R.Le x y := by
  have w := Q.le_of_lt h.witness
  refine R.le_trans (R.upper_seq x h.n) (R.le_trans ?_ (R.lower_seq y h.n))
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .add (.const (x.seq h.n)) (.const (invSucc h.n)))
    (e2 := .add (.const (x.seq h.n + (invSucc h.n + invSucc h.n))) (.neg (.const (invSucc h.n)))) fun v => by
      simp only [RE.ev]; generalize x.seq h.n = a; generalize invSucc h.n = i
      unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den]; push_cast; iring)) ?_
  exact R.add_le_add (R.ofQ_le w) (R.le_refl _)

theorem jpoly_resp (d n : Nat) {z z' : Cx} (e : Eqv z z') : Eqv (jpoly d n z) (jpoly d n z') :=
  dsum_respects (fun j => mul_respects (eqv_refl _) (pow_respects e j)) d

/-- `Re Σ c_j xʲ ≥ c₀` for real `c_j ≥ 0` and real `x ≥ 0`. -/
theorem jg_re_ge (c : Nat → R) (hc : ∀ j, R.Le (R.ofQ 0) (c j)) {x : R} (hx : R.Le (R.ofQ 0) x) :
    ∀ N, R.Le (c 0) (dsum (fun j => ofR (c j) * pow (ofR x) j) N).re
  | 0 => R.le_of_eqv (RE.eqv [c 0] (e1 := .var 0)
      (e2 := .add (.mul (.var 0) (.const 1)) (.neg (.mul (.const 0) (.const 0)))) fun v => by qrc)
  | N + 1 => by
    have ih := jg_re_ge c hc hx N
    have e := mul_respects (eqv_refl (ofR (c (N + 1)))) (ls_pow_ofR x (N + 1))
    have ht : R.Le (R.ofQ 0) (ofR (c (N + 1)) * pow (ofR x) (N + 1)).re :=
      R.le_of_le_of_eqv (R.le_of_le_of_eqv (R.mul_nonneg (hc _) (R.pw_nonneg hx _))
        (RE.eqv [c (N + 1), R.pw x (N + 1)] (e1 := .mul (.var 0) (.var 1))
          (e2 := .add (.mul (.var 0) (.var 1)) (.neg (.mul (.const 0) (.const 0)))) fun v => by qrc)) (R.eqv_symm e.1)
    show R.Le (c 0) ((dsum (fun j => ofR (c j) * pow (ofR x) j) N).re + (ofR (c (N + 1)) * pow (ofR x) (N + 1)).re)
    exact R.le_trans (R.le_of_eqv (RE.eqv [c 0] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by qrc))
      (R.add_le_add ih ht)

/-- `x − z = 1·x + (−Re z)` for a real `z`. -/
theorem jg_lin_real (x z : Cx) (hz : R.Eqv z.im (R.ofQ 0)) : Eqv (x + -z) (ofR (R.ofQ 1) * x + ofR (-z.re)) :=
  ⟨RE.eqv [x.re, x.im, z.re] (e1 := .add (.var 0) (.neg (.var 2)))
      (e2 := .add (.add (.mul (.const 1) (.var 0)) (.neg (.mul (.const 0) (.var 1)))) (.neg (.var 2))) fun v => by qrc,
   R.eqv_trans (R.add_respects (R.eqv_refl _) (R.neg_respects hz)) (RE.eqv [x.re, x.im]
      (e1 := .add (.var 1) (.neg (.const 0))) (e2 := .add (.add (.mul (.const 1) (.var 1)) (.mul (.const 0) (.var 0))) (.const 0))
      fun v => by qrc)⟩

theorem jg_prodLin_PL (x : Cx) : ∀ zs : List Cx, (∀ z, z ∈ zs → R.Eqv z.im (R.ofQ 0)) →
    Eqv (prodLin zs x) (jgPL (R.ofQ 1) (zs.map (fun z => -z.re)) x)
  | [], _ => eqv_refl _
  | z :: zs, h => mul_respects (jg_lin_real x z (h z (List.Mem.head _)))
      (jg_prodLin_PL x zs (fun w hw => h w (List.Mem.tail _ hw)))

theorem jg_map_nonneg : ∀ zs : List Cx, (∀ z, z ∈ zs → R.Le z.re (R.ofQ 0)) →
    ∀ s, s ∈ zs.map (fun z => -z.re) → R.Le (R.ofQ 0) s
  | [], _, _, hs => nomatch hs
  | z :: zs, h, s, hs => by
    cases hs with
    | head _ => exact R.le_of_eqv_of_le (RE.eqv [] (e1 := .const 0) (e2 := .neg (.const 0)) fun v => by
        simp only [RE.ev]; decide) (R.neg_le_neg (h z (List.Mem.head _)))
    | tail _ hs' => exact jg_map_nonneg zs (fun w hw => h w (List.Mem.tail _ hw)) s hs'

theorem jg_one_mul (g i : R) : R.Eqv (R.ofQ (mq 1) * g * i) (g * i) :=
  RE.eqv [g, i] (e1 := .mul (.mul (.const (mq 1)) (.var 0)) (.var 1)) (e2 := .mul (.var 0) (.var 1)) fun v => by qrc

theorem jg_term_alg (B g i : R) (P : Cx) : Eqv (ofR (B * g * i) * P) (ofR i * (ofR (B * g) * P)) :=
  ⟨RE.eqv [B, g, i, P.re, P.im] (e1 := .add (.mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 3)) (.neg (.mul (.const 0) (.var 4))))
      (e2 := .add (.mul (.var 2) (.add (.mul (.mul (.var 0) (.var 1)) (.var 3)) (.neg (.mul (.const 0) (.var 4)))))
        (.neg (.mul (.const 0) (.add (.mul (.mul (.var 0) (.var 1)) (.var 4)) (.mul (.const 0) (.var 3)))))) fun v => by qrc,
   RE.eqv [B, g, i, P.re, P.im] (e1 := .add (.mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 4)) (.mul (.const 0) (.var 3)))
      (e2 := .add (.mul (.var 2) (.add (.mul (.mul (.var 0) (.var 1)) (.var 4)) (.mul (.const 0) (.var 3))))
        (.mul (.const 0) (.add (.mul (.mul (.var 0) (.var 1)) (.var 3)) (.neg (.mul (.const 0) (.var 4)))))) fun v => by qrc⟩

theorem jg_cancel (g i : R) (hgi : R.Eqv (g * i) (R.ofQ 1)) (J P : Cx) (h : Eqv P (ofR i * J)) :
    Eqv J (ofR g * P) := by
  have e : Eqv (ofR g * (ofR i * J)) J := by
    refine eqv_trans (CE.eqv [ofR g, ofR i, J] (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
      (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (fun v => by cering) (fun v => by cering)) ?_
    refine eqv_trans (mul_respects (eqv_trans (eqv_symm (ofR_mul' g i)) (ofR_respects' hgi)) (eqv_refl J)) ?_
    exact CE.eqv [J] (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) (fun v => by cering) (fun v => by cering)
  exact eqv_symm (eqv_trans (mul_respects (eqv_refl _) h) e)

theorem jg_eval0 (f : Nat → Cx) (x : Cx) (k : Nat) : Eqv (peval (jgL f 0 k) x) (dsum (fun j => f j * pow x j) k) :=
  eqv_trans (jgL_eval f x k 0) (dsum_respects (fun j => by rw [Nat.zero_add]; exact eqv_refl _) k)

theorem jg_lead0 (f : Nat → Cx) (k : Nat) : pcoef (jgL f 0 k) k = f k := by rw [jgL_lead, Nat.zero_add]

/-- The normalised coefficients `C(d,j)·γ(j)/γ(d)`. -/
def jgF (d : Nat) (ig : R) (j : Nat) : Cx := ofR (R.ofQ (mq (bin d j)) * jgam j * ig)

theorem jgF_lead (d : Nat) (ig : R) (hgi : R.Eqv (jgam d * ig) (R.ofQ 1)) :
    Eqv (pcoef (jgL (jgF d ig) 0 d) d) (ofR (R.ofQ 1)) := by
  rw [jg_lead0]
  show Eqv (ofR (R.ofQ (mq (bin d d)) * jgam d * ig)) _
  rw [bin_self]
  exact ofR_respects' (R.eqv_trans (jg_one_mul (jgam d) ig) hgi)

/-- `J^{d,0}` without the shift `0 + j`. -/
theorem jpoly0 (d : Nat) (z : Cx) :
    Eqv (jpoly d 0 z) (dsum (fun j => ofR (R.ofQ (mq (bin d j)) * jgam j) * pow z j) d) :=
  dsum_respects (fun j => by rw [Nat.zero_add]; exact eqv_refl _) d

theorem jgF_eval (d : Nat) (ig : R) (x : Cx) : Eqv (peval (jgL (jgF d ig) 0 d) x) (ofR ig * jpoly d 0 x) :=
  eqv_trans (jg_eval0 (jgF d ig) x d) (eqv_trans (dsum_respects (fun j =>
    jg_term_alg (R.ofQ (mq (bin d j))) (jgam j) ig (pow x j)) d)
    (eqv_trans (dsum_cmul (ofR ig) (fun j => ofR (R.ofQ (mq (bin d j)) * jgam j) * pow x j) d)
      (mul_respects (eqv_refl _) (eqv_symm (jpoly0 d x)))))

/-- A real root of `J^{d,0}` is `≤ 0`, given `γ(j) ≥ 0` and `γ(0) ≥ 1/(c+1)`. -/
theorem jg_root_nonpos {d : Nat} (hg : ∀ j, R.Le (R.ofQ 0) (jgam j)) {c : Nat}
    (hg0 : R.Le (R.ofQ (invSucc c)) (jgam 0)) {z : Cx} (him : R.Eqv z.im (R.ofQ 0))
    (hz : Eqv (jpoly d 0 z) (ofR (R.ofQ 0))) : R.Le z.re (R.ofQ 0) := R.le_of_not_lt fun hlt => by
  have h0 : R.Le (R.ofQ 0) z.re := jg_le_of_lt hlt
  have ez : Eqv z (ofR z.re) := ⟨R.eqv_refl _, him⟩
  have e0 := eqv_trans (eqv_symm (jpoly0 d (ofR z.re))) (eqv_trans (jpoly_resp d 0 (eqv_symm ez)) hz)
  have hge := jg_re_ge (fun j => R.ofQ (mq (bin d j)) * jgam j)
    (fun j => R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) (hg j)) h0 d
  have hb : R.Le (jgam 0) (R.ofQ (mq (bin d 0)) * jgam 0) := by
    rw [bin_zero_right]
    exact R.le_of_eqv (RE.eqv [jgam 0] (e1 := .var 0) (e2 := .mul (.const (mq 1)) (.var 0)) fun v => by qrc)
  exact jg_inv_nonpos c (R.le_trans hg0 (R.le_trans hb (R.le_trans hge (R.le_of_eqv e0.1))))

/-- **Factorisation from hyperbolicity**: `J^{d,0}(x) = γ(d)·Π_k (x + s_k)` with real `s_k ≥ 0`. -/
theorem jg_factor {d : Nat} (hJ : JHyp d 0) (hg : ∀ j, R.Le (R.ofQ 0) (jgam j)) {c : Nat}
    (hg0 : R.Le (R.ofQ (invSucc c)) (jgam 0)) (hP : R.PosBound (jgam d)) :
    ∃ ss : List R, (∀ s, s ∈ ss → R.Le (R.ofQ 0) s) ∧
      ∀ x, Eqv (jpoly d 0 x) (ofR (jgam d) * jgPL (R.ofQ 1) ss x) := by
  have hgi := R.mul_inv (jgam d) hP
  generalize R.inv (jgam d) hP = ig at hgi
  generalize pfactor d (jgL (jgF d ig) 0 d) (jgL_length (jgF d ig) 0 d) (jgF_lead d ig hgi) = F
  have hzs := F.2.2
  generalize F.1 = zs at hzs
  have hJx : ∀ x, Eqv (jpoly d 0 x) (ofR (jgam d) * prodLin zs x) := fun x =>
    jg_cancel (jgam d) ig hgi (jpoly d 0 x) (prodLin zs x) (eqv_trans (eqv_symm (hzs x)) (jgF_eval d ig x))
  have hroot : ∀ z, z ∈ zs → Eqv (jpoly d 0 z) (ofR (R.ofQ 0)) := fun z hz =>
    eqv_trans (hJx z) (eqv_trans (mul_respects (eqv_refl _) (prodLin_mem zs z hz)) (fc6 _))
  have him : ∀ z, z ∈ zs → R.Eqv z.im (R.ofQ 0) := fun z hz => hJ z (hroot z hz)
  have hre : ∀ z, z ∈ zs → R.Le z.re (R.ofQ 0) := fun z hz => jg_root_nonpos hg hg0 (him z hz) (hroot z hz)
  refine ⟨zs.map (fun z => -z.re), jg_map_nonneg zs hre, ?_⟩
  intro x
  have e2 := jg_prodLin_PL x zs him
  exact eqv_trans (hJx x) (mul_respects (eqv_refl (ofR (jgam d))) e2)

end Cx

end TDLean.Constructive

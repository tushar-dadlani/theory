/-
  TDLean.PureReal.PSynth -- **H488: synthetic division, the factor theorem, products of distinct linear factors,
  exact division by them, and Bezout algebra for polynomials over a discrete field, with no axioms at all**
  (move 12).

  * `CR.cpoly` (constants as a ring map: `cp_add`, `cp_mul`, `cp_neg`), `CR.cons_eq` (`a :: h = a + X·h`);
  * `CR.quo c h` (Horner/synthetic division) and **`CR.factor`**: `h ≈ (X − c)·quo c h + h(c)`; over a discrete
    field, `DF.quo_TE` (dividing a monic polynomial of degree `n + 1` gives one of degree `n`);
  * `CR.prodLin L = Π_{c ∈ L} (X − c)`, monic of degree `|L|` (`prodLin_TE`), vanishing on `L` (`prodLin_V`);
  * **`DF.divL`**: a polynomial vanishing on a list `L` of pairwise distinct points is `prodLin L · quoL L h`;
  * Bezout: `CR.bez_lin` (`h(c) ≉ 0` ⇒ `h` and `X − c` are coprime), `bez_mul`, `bez_prodLin`, `bez_symm`.

  Guards: `TDLean/Audit/PureRealWave588.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.PDeg

set_option autoImplicit false

namespace TDLean.PureReal

namespace CR

variable {α : Type} (S : CR α)

local notation "PP" => CR.polyCR S

theorem sub_zero_of {a b : α} (h : S.eqv a b) : S.eqv (S.sub a b) S.zero :=
  S.trans (S.resp_l _ h) (S.add_neg b)

/-! ## Constants -/

theorem cp_add (a b : α) : S.PE (CR.pC (S.add a b)) (S.padd (CR.pC a) (CR.pC b)) := S.pe_refl _
theorem cp_neg (a : α) : S.PE (CR.pC (S.neg a)) (S.pneg (CR.pC a)) := S.pe_refl _
theorem cp_mul (a b : α) : S.PE (CR.pC (S.mul a b)) (S.pmul (CR.pC a) (CR.pC b)) :=
  S.pe_symm (S.pe_trans (S.padd_resp (S.pe_refl _) S.xsh_nil) (S.padd_nil_r _))
theorem cp_one : S.PE (CR.pC S.one) [S.one] := S.pe_refl _
theorem cp_resp {a b : α} (h : S.eqv a b) : S.PE (CR.pC a) (CR.pC b) := S.pe_cons h (S.pe_refl _)

/-- `a :: h = a + X·h`. -/
theorem cons_eq (a : α) (h : List α) :
    S.PE (a :: h) ((S.polyCR).add (CR.pC a) ((S.polyCR).mul S.pX h)) := by
  have e : S.PE (S.pmul S.pX h) (S.xsh h) :=
    S.pe_trans (S.padd_resp (S.smul_zero_c h) (S.xsh_resp (S.pmul_one h))) (S.pe_refl _)
  exact S.pe_symm (S.pe_trans (S.padd_resp (S.pe_refl _) e) (S.cons_padd_xsh a [] h))

/-- `X + b` as a ring expression. -/
theorem lin_eq (b : α) : S.PE (S.lin b) ((S.polyCR).add S.pX (CR.pC b)) := by
  refine S.pe_trans (S.cons_eq b [S.one]) ?_
  have e : S.PE (S.pmul S.pX [S.one]) S.pX := S.pe_trans (S.pmul_comm _ _) (S.pmul_one _)
  exact S.pe_trans (S.padd_resp (S.pe_refl _) e) (S.padd_comm _ _)

/-! ## Synthetic division -/

/-- The quotient of `h` by `X − c`. -/
def quo (c : α) : List α → List α
  | [] => []
  | _ :: h => S.peval c h :: quo c h

/-- **The factor theorem**: `h ≈ (X − c)·quo c h + h(c)`. -/
theorem factor (c : α) : ∀ h : List α,
    S.PE h ((S.polyCR).add ((S.polyCR).mul (S.lin (S.neg c)) (S.quo c h)) (CR.pC (S.peval c h)))
  | [] => fun n => S.trans (S.symm (S.add_zero _)) (S.symm (S.trans (S.coeff_padd _ _ n)
      (S.add_resp (S.pmul_nil_r _ n) (match n with
        | 0 => S.refl _
        | _ + 1 => S.refl _))))
  | a :: h => by
    have ih := factor c h
    have e1 : S.PE (S.quo c (a :: h)) ((PP).add (CR.pC (S.peval c h)) ((PP).mul S.pX (S.quo c h))) :=
      S.cons_eq _ _
    have e2 : S.PE (CR.pC (S.peval c (a :: h)))
        ((PP).add (CR.pC a) ((PP).mul (CR.pC c) (CR.pC (S.peval c h)))) :=
      S.pe_trans (S.cp_add _ _) (S.padd_resp (S.pe_refl _) (S.cp_mul _ _))
    have e3 : (PP).eqv ((PP).sub (S.lin (S.neg c)) ((PP).sub S.pX (CR.pC c))) (PP).zero :=
      (PP).sub_zero_of (S.lin_eq _)
    refine S.pe_trans (S.cons_eq a h) ?_
    refine (PP).trans ((PP).add_resp ((PP).refl _) ((PP).mul_resp ((PP).refl _) ih)) ?_
    refine (PP).symm ((PP).trans ((PP).add_resp ((PP).mul_resp ((PP).refl _) e1) e2) ?_)
    revert e3
    generalize CR.pC (S.peval c h) = y
    generalize S.quo c h = q
    generalize CR.pC a = A
    generalize CR.pC c = C
    generalize S.pX = X
    generalize S.lin (S.neg c) = L
    intro e3
    refine (PP).eqv_lin1 (k := y) ?_ e3
    cring

theorem peval_lin (x b : α) : S.eqv (S.peval x (S.lin b)) (S.add x b) := by
  show S.eqv (S.add b (S.mul x (S.add S.one (S.mul x S.zero)))) (S.add x b)
  cring

/-- A root gives a linear factor. -/
theorem factor0 {c : α} {h : List α} (hc : S.eqv (S.peval c h) S.zero) :
    S.PE h (S.pmul (S.lin (S.neg c)) (S.quo c h)) :=
  S.pe_trans (S.factor c h) (S.pe_trans (S.padd_resp (S.pe_refl _) (S.cp_resp hc))
    (S.pe_trans (S.padd_resp (S.pe_refl _) (S.pe_nil_cons (S.refl _) (S.pe_refl _))) (S.padd_nil_r _)))

/-! ## Products of linear factors -/

/-- `Π_{c ∈ L} (X − c)`. -/
def prodLin : List α → List α
  | [] => [S.one]
  | c :: L => S.pmul (S.lin (S.neg c)) (prodLin L)

theorem lin_TE (b : α) : S.TE (S.lin b) 1 S.one := ⟨S.DL_cons b (S.DL_C S.one), S.refl _⟩

theorem prodLin_TE : ∀ L : List α, S.TE (S.prodLin L) L.length S.one
  | [] => S.TE_C S.one
  | _ :: L => S.TE_resp (S.pe_refl _) (S.one_mul _) (S.TE_mul (S.lin_TE _) (prodLin_TE L))

/-- `h` vanishes at every point of `L`. -/
def AllV (h : List α) : List α → Prop
  | [] => True
  | c :: L => S.eqv (S.peval c h) S.zero ∧ AllV h L

/-- `c` differs from every point of `L`. -/
def AllNe (c : α) : List α → Prop
  | [] => True
  | c' :: L => ¬ S.eqv (S.add c' (S.neg c)) S.zero ∧ AllNe c L

/-- The points of `L` are pairwise distinct. -/
def Dist : List α → Prop
  | [] => True
  | c :: L => S.AllNe c L ∧ Dist L

theorem allV_resp {h h' : List α} (e : S.PE h h') : ∀ L : List α, S.AllV h L → S.AllV h' L
  | [], _ => trivial
  | _ :: L, ⟨h1, h2⟩ => ⟨S.trans (S.symm (S.peval_resp _ e)) h1, allV_resp e L h2⟩

theorem allV_mul_l (g : List α) {h : List α} : ∀ L : List α, S.AllV h L → S.AllV (S.pmul g h) L
  | [], _ => trivial
  | _ :: L, ⟨h1, h2⟩ => ⟨S.trans (S.peval_pmul _ _ _) (S.trans (S.mresp_r _ h1) (S.mul_zero _)),
      allV_mul_l g L h2⟩

theorem allV_mul_r (g : List α) {h : List α} : ∀ L : List α, S.AllV h L → S.AllV (S.pmul h g) L
  | [], _ => trivial
  | _ :: L, ⟨h1, h2⟩ => ⟨S.trans (S.peval_pmul _ _ _) (S.trans (S.mresp_l _ h1) (S.zero_mul _)),
      allV_mul_r g L h2⟩

theorem prodLin_V : ∀ L : List α, S.AllV (S.prodLin L) L
  | [] => trivial
  | c :: L => ⟨S.trans (S.peval_pmul _ _ _) (S.trans (S.mresp_l _ (S.trans (S.peval_lin _ _) (S.add_neg c)))
      (S.zero_mul _)), S.allV_mul_l _ L (prodLin_V L)⟩

/-! ## Bezout -/

theorem bez_symm {u v : List α} : S.Bez u v → S.Bez v u
  | ⟨a, b, e⟩ => ⟨b, a, S.pe_trans (S.padd_comm _ _) e⟩

theorem bez_one (u : List α) : S.Bez u [S.one] :=
  ⟨[], [S.one], S.pe_trans (S.padd_resp (S.pe_refl _) (S.pmul_one _)) (S.pe_refl _)⟩

theorem bez_resp_r {u v v' : List α} (e : S.PE v v') : S.Bez u v → S.Bez u v'
  | ⟨a, b, h⟩ => ⟨a, b, S.pe_trans (S.padd_resp (S.pe_refl _) (S.pmul_resp_r (S.pe_symm e) b)) h⟩

theorem bez_resp_l {u u' v : List α} (e : S.PE u u') (h : S.Bez u v) : S.Bez u' v :=
  S.bez_symm (S.bez_resp_r e (S.bez_symm h))

theorem bez_mul {u g h : List α} : S.Bez u g → S.Bez u h → S.Bez u (S.pmul g h)
  | ⟨a, b, e1⟩, ⟨a', b', e2⟩ => by
    refine ⟨(PP).add ((PP).mul a ((PP).add ((PP).mul a' u) ((PP).mul b' h))) ((PP).mul ((PP).mul b g) a'),
      (PP).mul b b', ?_⟩
    have e3 : (PP).eqv ((PP).mul ((PP).add ((PP).mul a u) ((PP).mul b g))
        ((PP).add ((PP).mul a' u) ((PP).mul b' h))) (PP).one :=
      (PP).trans ((PP).mul_resp e1 e2) ((PP).one_mul _)
    refine (PP).trans ?_ e3
    show (PP).eqv ((PP).add ((PP).mul ((PP).add ((PP).mul a ((PP).add ((PP).mul a' u) ((PP).mul b' h)))
      ((PP).mul ((PP).mul b g) a')) u) ((PP).mul ((PP).mul b b') ((PP).mul g h))) _
    cring

/-- **`h(c) ≉ 0` ⇒ `h` and `X − c` are coprime** (over a discrete field). -/
theorem bez_lin_aux {c y : α} {h : List α} (inv : α) (hi : S.eqv (S.mul y inv) S.one)
    (hy : S.eqv (S.peval c h) y) : S.Bez h (S.lin (S.neg c)) := by
  refine ⟨CR.pC inv, (PP).neg ((PP).mul (CR.pC inv) (S.quo c h)), ?_⟩
  have e := S.factor c h
  have e2 : (PP).eqv (CR.pC (S.peval c h)) (CR.pC y) := S.cp_resp hy
  have e3 : (PP).eqv ((PP).mul (CR.pC y) (CR.pC inv)) (PP).one :=
    S.pe_trans (S.pe_symm (S.cp_mul _ _)) (S.cp_resp hi)
  show (PP).eqv ((PP).add ((PP).mul (CR.pC inv) h)
    ((PP).mul ((PP).neg ((PP).mul (CR.pC inv) (S.quo c h))) (S.lin (S.neg c)))) (PP).one
  refine (PP).trans ((PP).add_resp ((PP).mul_resp ((PP).refl _) ((PP).trans e
    ((PP).add_resp ((PP).refl _) e2))) ((PP).refl _)) ?_
  refine (PP).trans ?_ e3
  cring

/-- `h` is nonzero at every point of `L`. -/
def AllNz (h : List α) : List α → Prop
  | [] => True
  | c :: L => ¬ S.eqv (S.peval c h) S.zero ∧ AllNz h L

end CR

namespace DF

variable {α : Type} (F : DF α)

theorem bez_lin {c : α} {h : List α} (hc : ¬ F.R.eqv (F.R.peval c h) F.R.zero) : F.R.Bez h (F.R.lin (F.R.neg c)) :=
  F.R.bez_lin_aux (F.inv _) (F.mul_inv _ hc) (F.R.refl _)

/-- Coprime to every linear factor of `L` ⇒ coprime to their product. -/
theorem bez_prodLin {u : List α} : ∀ L : List α, F.R.AllNz u L → F.R.Bez u (F.R.prodLin L)
  | [], _ => F.R.bez_one u
  | _ :: L, ⟨h1, h2⟩ => F.R.bez_mul (F.bez_lin h1) (bez_prodLin L h2)

theorem quo_TE {c : α} {h : List α} {n : Nat} (hc : F.R.eqv (F.R.peval c h) F.R.zero)
    (hh : F.R.TE h (n + 1) F.R.one) : F.R.TE (F.R.quo c h) n F.R.one :=
  F.monic_quot (F.R.lin_TE _) (F.R.TE_resp (F.R.factor0 hc) (F.R.refl _) hh)

/-- Iterated synthetic division. -/
def quoL : List α → List α → List α
  | [], h => h
  | c :: L, h => quoL L (F.R.quo c h)

theorem allV_quo {c : α} {h : List α} (hc : F.R.eqv (F.R.peval c h) F.R.zero) :
    ∀ L : List α, F.R.AllNe c L → F.R.AllV h L → F.R.AllV (F.R.quo c h) L
  | [], _, _ => trivial
  | c' :: L, ⟨n1, n2⟩, ⟨v1, v2⟩ => by
    refine ⟨?_, allV_quo hc L n2 v2⟩
    have e := F.R.peval_resp c' (F.R.factor0 hc)
    have e2 : F.R.eqv (F.R.mul (F.R.add c' (F.R.neg c)) (F.R.peval c' (F.R.quo c h))) F.R.zero :=
      F.R.trans (F.R.mresp_l _ (F.R.symm (F.R.peval_lin _ _)))
        (F.R.trans (F.R.symm (F.R.peval_pmul _ _ _)) (F.R.trans (F.R.symm e) v1))
    cases hz : F.isZ (F.R.peval c' (F.R.quo c h)) with
    | true => exact F.isZ_t _ hz
    | false => exact absurd e2 (F.mul_ne n1 (F.isZ_f _ hz))

/-- **Exact division by a product of distinct linear factors.** -/
theorem divL : ∀ (L : List α) (h : List α), F.R.Dist L → F.R.AllV h L →
    F.R.PE h (F.R.pmul (F.R.prodLin L) (F.quoL L h))
  | [], h, _, _ => F.R.pe_symm (F.R.pmul_one h)
  | c :: L, h, ⟨d1, d2⟩, ⟨v1, v2⟩ => by
    have ih := divL L (F.R.quo c h) d2 (F.allV_quo v1 L d1 v2)
    exact F.R.pe_trans (F.R.factor0 v1) (F.R.pe_trans (F.R.pmul_resp_r ih _)
      (F.R.pe_symm (F.R.pmul_assoc _ _ _)))

end DF

end TDLean.PureReal

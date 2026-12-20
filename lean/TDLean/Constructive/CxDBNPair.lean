/-
  TDLean.Constructive.CxDBNPair -- **W1210: de Bruijn's pairing inequality for real polynomials** (de Bruijn plan,
  Part A, first module).

  For a root `a = p + ib` and a point `u = x + iy`, the conjugate pair `(u − a)(u − ā)` (`Cx.dbPair`) satisfies

      **`|(u+iλ−a)(u+iλ−ā)|² = |(u−iλ−a)(u−iλ−ā)|² + 8yλ·((x−p)² − b² + y² + λ²)`**   (`Cx.dbn_pair_id`),

  so it is strictly larger at `u + iλ` than at `u − iλ` when `yλ > 0` and `y² + λ² > b²` (`Cx.dbn_pair_gap`). For a
  real polynomial `P = Π(x − a_k)` (roots computed by `Cx.pfactor`, any order, no pairing of the list needed) one has
  `P(u)² = Π(u − a_k)(u − ā_k)` (`Cx.dbn_sq`, from `P(u) = conj P(ū)`), hence, when every root has `b² ≤ E`:

  * `Cx.dbn_pp_gap`: `|Π_k(…)(u−iλ)|² + ε^d ≤ |Π_k(…)(u+iλ)|²` with `ε = 8yλη`, `E + η ≤ y² + λ²`;
  * **`Cx.dbn_nz`**: `P(u + iλ) + P(u − iλ) ≠ 0` (an exact zero is refuted) when `yλ ≥ 0`, `E + η ≤ y² + λ²` and
    `ε^d` has a positive rational lower bound; **`Cx.dbn_nzQ`**: the same with rational lower bounds `y ≥ 1/(a+1)`,
    `λ ≥ 1/(b+1)` and `η = 1/(c+1)`.

  This is the cosine step of de Bruijn (1950): the zeros of `cos(λD)P = (P(z+iλ) + P(z−iλ))/2` lie in
  `(Im z)² ≤ E − λ²`. It is a statement about polynomials. Nothing here concerns `ζ`; RH is open.
  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxJgHyp
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

/-- A ring identity on rational readings (also for constant-only identities). -/
macro "dbq" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl]; (try push_cast); (try iring)))

namespace Cx

/-! ## The pair identity -/

/-- `iλ` as a complex number. -/
def dbI (l : R) : Cx := ⟨R.ofQ 0, l⟩

/-- The conjugate-pair factor `(u − a)(u − ā)`. -/
def dbPair (a u : Cx) : Cx := (u + -a) * (u + -conj a)

/-- **The pair identity**: `|(u+iλ−a)(u+iλ−ā)|² = |(u−iλ−a)(u−iλ−ā)|² + 8yλ((x−p)² − b² + y² + λ²)`. -/
theorem dbn_pair_id (z a : Cx) (l : R) :
    R.Eqv (normSq (dbPair a (z + dbI l)))
      (normSq (dbPair a (z + dbI (-l))) + R.ofQ (mq 8) * (z.im * l) *
        ((z.re + -a.re) * (z.re + -a.re) + -(a.im * a.im) + z.im * z.im + l * l)) :=
  RE.eqv [z.re, z.im, a.re, a.im, l]
    (e1 := (.add (.mul (.add (.mul (.add (.add (.var 0) (.const 0)) (.neg (.var 2))) (.add (.add (.var 0) (.const 0)) (.neg (.var 2)))) (.neg (.mul (.add (.add (.var 1) (.var 4)) (.neg (.var 3))) (.add (.add (.var 1) (.var 4)) (.neg (.neg (.var 3))))))) (.add (.mul (.add (.add (.var 0) (.const 0)) (.neg (.var 2))) (.add (.add (.var 0) (.const 0)) (.neg (.var 2)))) (.neg (.mul (.add (.add (.var 1) (.var 4)) (.neg (.var 3))) (.add (.add (.var 1) (.var 4)) (.neg (.neg (.var 3)))))))) (.mul (.add (.mul (.add (.add (.var 0) (.const 0)) (.neg (.var 2))) (.add (.add (.var 1) (.var 4)) (.neg (.neg (.var 3))))) (.mul (.add (.add (.var 1) (.var 4)) (.neg (.var 3))) (.add (.add (.var 0) (.const 0)) (.neg (.var 2))))) (.add (.mul (.add (.add (.var 0) (.const 0)) (.neg (.var 2))) (.add (.add (.var 1) (.var 4)) (.neg (.neg (.var 3))))) (.mul (.add (.add (.var 1) (.var 4)) (.neg (.var 3))) (.add (.add (.var 0) (.const 0)) (.neg (.var 2))))))))
    (e2 := (.add (.add (.mul (.add (.mul (.add (.add (.var 0) (.const 0)) (.neg (.var 2))) (.add (.add (.var 0) (.const 0)) (.neg (.var 2)))) (.neg (.mul (.add (.add (.var 1) (.neg (.var 4))) (.neg (.var 3))) (.add (.add (.var 1) (.neg (.var 4))) (.neg (.neg (.var 3))))))) (.add (.mul (.add (.add (.var 0) (.const 0)) (.neg (.var 2))) (.add (.add (.var 0) (.const 0)) (.neg (.var 2)))) (.neg (.mul (.add (.add (.var 1) (.neg (.var 4))) (.neg (.var 3))) (.add (.add (.var 1) (.neg (.var 4))) (.neg (.neg (.var 3)))))))) (.mul (.add (.mul (.add (.add (.var 0) (.const 0)) (.neg (.var 2))) (.add (.add (.var 1) (.neg (.var 4))) (.neg (.neg (.var 3))))) (.mul (.add (.add (.var 1) (.neg (.var 4))) (.neg (.var 3))) (.add (.add (.var 0) (.const 0)) (.neg (.var 2))))) (.add (.mul (.add (.add (.var 0) (.const 0)) (.neg (.var 2))) (.add (.add (.var 1) (.neg (.var 4))) (.neg (.neg (.var 3))))) (.mul (.add (.add (.var 1) (.neg (.var 4))) (.neg (.var 3))) (.add (.add (.var 0) (.const 0)) (.neg (.var 2))))))) (.mul (.mul (.const (mq 8)) (.mul (.var 1) (.var 4))) (.add (.add (.add (.mul (.add (.var 0) (.neg (.var 2))) (.add (.var 0) (.neg (.var 2)))) (.neg (.mul (.var 3) (.var 3)))) (.mul (.var 1) (.var 1))) (.mul (.var 4) (.var 4))))))
    fun v => by dbq

theorem dbn_K_ge {s b2 y2 l2 η : R} (hs : R.Le (R.ofQ 0) s) (hb : R.Le (b2 + η) (y2 + l2)) :
    R.Le η (s + -b2 + y2 + l2) := by
  have h1 : R.Le ((b2 + η) + -b2) ((y2 + l2) + -b2) := R.add_le_add hb (R.le_refl _)
  have h2 : R.Le (R.ofQ 0 + ((b2 + η) + -b2)) (s + ((y2 + l2) + -b2)) := R.add_le_add hs h1
  refine R.le_of_eqv_of_le ?_ (R.le_of_le_of_eqv h2 ?_)
  · exact RE.eqv [s, b2, y2, l2, η] (e1 := .var 4)
      (e2 := .add (.const 0) (.add (.add (.var 1) (.var 4)) (.neg (.var 1)))) fun v => by dbq
  · exact RE.eqv [s, b2, y2, l2, η] (e1 := .add (.var 0) (.add (.add (.var 2) (.var 3)) (.neg (.var 1))))
      (e2 := .add (.add (.add (.var 0) (.neg (.var 1))) (.var 2)) (.var 3)) fun v => by dbq

/-- **The gap of one pair**: if `yλ ≥ 0` and `b² + η ≤ y² + λ²`, the pair grows by at least `8yλη` from
  `u − iλ` to `u + iλ`. -/
theorem dbn_pair_gap {z a : Cx} {l η : R} (hyl : R.Le (R.ofQ 0) (z.im * l))
    (hb : R.Le (a.im * a.im + η) (z.im * z.im + l * l)) :
    R.Le (normSq (dbPair a (z + dbI (-l))) + R.ofQ (mq 8) * (z.im * l) * η) (normSq (dbPair a (z + dbI l))) := by
  have hK := dbn_K_ge (R.mul_self_nonneg (z.re + -a.re)) hb
  have h8 : R.Le (R.ofQ 0) (R.ofQ (mq 8) * (z.im * l)) := R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hyl
  exact R.le_of_le_of_eqv (R.add_le_add (R.le_refl _) (R.mul_le_mul_left' h8 hK))
    (R.eqv_symm (dbn_pair_id z a l))

/-! ## Products over a root list -/

/-- `Π_{a ∈ zs} (u − a)(u − ā)`. -/
def dbPP : List Cx → Cx → Cx
  | [], _ => ofR (R.ofQ 1)
  | a :: zs, u => dbPair a u * dbPP zs u

theorem dbn_le_add_left {B e : R} (hB : R.Le (R.ofQ 0) B) : R.Le e (B + e) :=
  R.le_of_eqv_of_le (RE.eqv [e] (e1 := .var 0) (e2 := .add (.const 0) (.var 0)) fun v => by dbq)
    (R.add_le_add hB (R.le_refl e))

theorem dbn_one_nsq : R.Eqv (R.ofQ 1) (normSq (ofR (R.ofQ 1))) :=
  RE.eqv [] (e1 := .const 1) (e2 := .add (.mul (.const 1) (.const 1)) (.mul (.const 0) (.const 0)))
    fun v => by dbq

/-- Products of the pairs: `ΠB ≤ ΠA` and `ε^d ≤ ΠA`, given `B_k + ε ≤ A_k` for every root. -/
theorem dbn_pp_aux {z : Cx} {l ε E : R} (hε0 : R.Le (R.ofQ 0) ε)
    (hpair : ∀ a : Cx, R.Le (a.im * a.im) E →
      R.Le (normSq (dbPair a (z + dbI (-l))) + ε) (normSq (dbPair a (z + dbI l)))) :
    ∀ zs : List Cx, (∀ a, a ∈ zs → R.Le (a.im * a.im) E) →
      R.Le (normSq (dbPP zs (z + dbI (-l)))) (normSq (dbPP zs (z + dbI l))) ∧
      R.Le (R.pw ε zs.length) (normSq (dbPP zs (z + dbI l)))
  | [], _ => ⟨R.le_refl _, R.le_of_eqv dbn_one_nsq⟩
  | a :: zs, hE => by
    obtain ⟨ih1, ih2⟩ := dbn_pp_aux hε0 hpair zs (fun b hb => hE b (List.Mem.tail _ hb))
    have hp := hpair a (hE a (List.Mem.head _))
    have hB := normSq_nonneg (dbPair a (z + dbI (-l)))
    have hBr := normSq_nonneg (dbPP zs (z + dbI (-l)))
    have hA : R.Le (normSq (dbPair a (z + dbI (-l)))) (normSq (dbPair a (z + dbI l))) :=
      R.le_trans (R.le_of_eqv_of_le (RE.eqv [normSq (dbPair a (z + dbI (-l)))] (e1 := .var 0)
        (e2 := .add (.var 0) (.const 0)) fun v => by dbq) (R.add_le_add (R.le_refl _) hε0)) hp
    have hA0 : R.Le (R.ofQ 0) (normSq (dbPair a (z + dbI l))) := R.le_trans hB hA
    have hεA : R.Le ε (normSq (dbPair a (z + dbI l))) := R.le_trans (dbn_le_add_left hB) hp
    have hAr0 : R.Le (R.ofQ 0) (normSq (dbPP zs (z + dbI l))) := R.le_trans hBr ih1
    constructor
    · exact R.le_of_eqv_of_le (normSq_mul _ _) (R.le_of_le_of_eqv (rmul_le2 hA ih1 hA0 hBr)
        (R.eqv_symm (normSq_mul _ _)))
    · refine R.le_of_le_of_eqv (rmul_le2 ih2 hεA hAr0 hε0) ?_
      exact R.eqv_trans (R.mul_comm _ _) (R.eqv_symm (normSq_mul _ _))

/-- **The gap of the product** (nonempty root list): `|ΠB|² + ε^d ≤ |ΠA|²`. -/
theorem dbn_pp_gap {z : Cx} {l ε E : R} (hε0 : R.Le (R.ofQ 0) ε)
    (hpair : ∀ a : Cx, R.Le (a.im * a.im) E →
      R.Le (normSq (dbPair a (z + dbI (-l))) + ε) (normSq (dbPair a (z + dbI l))))
    (a : Cx) (zs : List Cx) (hE : ∀ b, b ∈ a :: zs → R.Le (b.im * b.im) E) :
    R.Le (normSq (dbPP (a :: zs) (z + dbI (-l))) + R.pw ε (zs.length + 1))
      (normSq (dbPP (a :: zs) (z + dbI l))) := by
  obtain ⟨ih1, ih2⟩ := dbn_pp_aux hε0 hpair zs (fun b hb => hE b (List.Mem.tail _ hb))
  have hp := hpair a (hE a (List.Mem.head _))
  have hB := normSq_nonneg (dbPair a (z + dbI (-l)))
  have hBr := normSq_nonneg (dbPP zs (z + dbI (-l)))
  have hAr0 : R.Le (R.ofQ 0) (normSq (dbPP zs (z + dbI l))) := R.le_trans hBr ih1
  have hA0 : R.Le (R.ofQ 0) (normSq (dbPair a (z + dbI l))) :=
    R.le_trans (R.add_nonneg' hB hε0) hp
  have s1 : R.Le (normSq (dbPair a (z + dbI (-l))) * normSq (dbPP zs (z + dbI (-l))) +
      ε * R.pw ε zs.length)
      (normSq (dbPair a (z + dbI (-l))) * normSq (dbPP zs (z + dbI l)) +
        ε * normSq (dbPP zs (z + dbI l))) :=
    R.add_le_add (R.mul_le_mul_left' hB ih1) (R.mul_le_mul_left' hε0 ih2)
  have s2 : R.Le ((normSq (dbPair a (z + dbI (-l))) + ε) * normSq (dbPP zs (z + dbI l)))
      (normSq (dbPair a (z + dbI l)) * normSq (dbPP zs (z + dbI l))) :=
    rmul_le2 hp (R.le_refl _) hA0 hAr0
  refine R.le_of_eqv_of_le ?_ (R.le_trans s1 (R.le_of_eqv_of_le ?_ (R.le_of_le_of_eqv s2
    (R.eqv_symm (normSq_mul _ _)))))
  · refine R.eqv_trans (R.add_respects (normSq_mul _ _) (R.eqv_refl _)) ?_
    exact RE.eqv [normSq (dbPair a (z + dbI (-l))), normSq (dbPP zs (z + dbI (-l))), ε, R.pw ε zs.length]
      (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.var 3) (.var 2)))
      (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3))) fun v => by dbq
  · exact RE.eqv [normSq (dbPair a (z + dbI (-l))), normSq (dbPP zs (z + dbI l)), ε]
      (e1 := .add (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 1)))
      (e2 := .mul (.add (.var 0) (.var 2)) (.var 1)) fun v => by dbq

/-! ## Real polynomials: `P(u)² = Π(u − a_k)(u − ā_k)` -/

theorem dbn_conj_resp {a b : Cx} (h : Eqv a b) : Eqv (conj a) (conj b) := ⟨h.1, R.neg_respects h.2⟩

theorem dbn_cc (z : Cx) : Eqv (conj (conj z)) z := ⟨R.eqv_refl _, R.neg_neg_eqv _⟩

theorem dbn_cj (u a P : Cx) : Eqv (conj ((conj u + -a) * P)) ((u + -conj a) * conj P) :=
  ⟨RE.eqv [u.re, u.im, a.re, a.im, P.re, P.im] (e1 := (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 4)) (.neg (.mul (.add (.neg (.var 1)) (.neg (.var 3))) (.var 5))))) (e2 := (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 4)) (.neg (.mul (.add (.var 1) (.neg (.neg (.var 3)))) (.neg (.var 5)))))) fun v => by dbq,
   RE.eqv [u.re, u.im, a.re, a.im, P.re, P.im] (e1 := (.neg (.add (.mul (.add (.var 0) (.neg (.var 2))) (.var 5)) (.mul (.add (.neg (.var 1)) (.neg (.var 3))) (.var 4))))) (e2 := (.add (.mul (.add (.var 0) (.neg (.var 2))) (.neg (.var 5))) (.mul (.add (.var 1) (.neg (.neg (.var 3)))) (.var 4)))) fun v => by dbq⟩

/-- `conj (Π(ū − a_k)) = Π(u − ā_k)`. -/
theorem prodLin_conj : ∀ (zs : List Cx) (u : Cx), Eqv (conj (prodLin zs (conj u))) (prodLin (zs.map conj) u)
  | [], _ => ⟨R.eqv_refl _, RE.eqv [] (e1 := .neg (.const 0)) (e2 := .const 0) fun v => by dbq⟩
  | a :: zs, u => show Eqv (conj ((conj u + -a) * prodLin zs (conj u))) ((u + -conj a) * prodLin (zs.map conj) u) from
    eqv_trans (dbn_cj u a _) (mul_respects (eqv_refl _) (prodLin_conj zs u))

/-- `Π(u − a_k) · Π(u − ā_k) = Π(u − a_k)(u − ā_k)`. -/
theorem dbPP_prodLin : ∀ (zs : List Cx) (u : Cx), Eqv (prodLin zs u * prodLin (zs.map conj) u) (dbPP zs u)
  | [], _ => ⟨RE.eqv [] (e1 := .add (.mul (.const 1) (.const 1)) (.neg (.mul (.const 0) (.const 0))))
        (e2 := .const 1) fun v => by dbq,
      RE.eqv [] (e1 := .add (.mul (.const 1) (.const 0)) (.mul (.const 0) (.const 1)))
        (e2 := .const 0) fun v => by dbq⟩
  | a :: zs, u => by
    show Eqv (((u + -a) * prodLin zs u) * ((u + -conj a) * prodLin (zs.map conj) u))
      (((u + -a) * (u + -conj a)) * dbPP zs u)
    refine eqv_trans (CE.eqv [u + -a, u + -conj a, prodLin zs u, prodLin (zs.map conj) u]
      (e1 := .mul (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 3)))
      (e2 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3))) (fun v => by cering) (fun v => by cering))
      (mul_respects (eqv_refl _) (dbPP_prodLin zs u))

/-- **`|P(u)|⁴ = |Π(u − a_k)(u − ā_k)|²`** for a real polynomial `P = Π(x − a_k)`
  (`P(conj x) = conj P(x)`). -/
theorem dbn_sq {p zs : List Cx} (hf : ∀ x, Eqv (peval p x) (prodLin zs x))
    (hr : ∀ x, Eqv (peval p (conj x)) (conj (peval p x))) (u : Cx) :
    R.Eqv (normSq (peval p u) * normSq (peval p u)) (normSq (dbPP zs u)) := by
  have c1 : Eqv (conj (peval p (conj u))) (peval p u) := eqv_trans (dbn_conj_resp (hr u)) (dbn_cc _)
  have c2 : Eqv (conj (peval p (conj u))) (prodLin (zs.map conj) u) :=
    eqv_trans (dbn_conj_resp (hf (conj u))) (prodLin_conj zs u)
  have e : Eqv (peval p u * peval p u) (dbPP zs u) :=
    eqv_trans (mul_respects (hf u) (eqv_trans (eqv_symm c1) c2)) (dbPP_prodLin zs u)
  exact R.eqv_trans (R.eqv_symm (normSq_mul _ _)) (normSq_respects e)

/-! ## The cosine step does not vanish above the shrunk strip -/

theorem dbn_inv_nn (k : Nat) : R.Le (R.ofQ 0) (R.ofQ (invSucc k)) := R.ofQ_le (invSucc_nonneg k)

theorem dbn_nsq_neg (w : Cx) : R.Eqv (normSq (-w)) (normSq w) :=
  RE.eqv [w.re, w.im] (e1 := (.add (.mul (.neg (.var 0)) (.neg (.var 0))) (.mul (.neg (.var 1)) (.neg (.var 1))))) (e2 := (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1)))) fun v => by dbq

theorem dbn_absurd {N : R} {K : Nat} (h : R.Le (N + R.ofQ (invSucc K)) N) : False := by
  have h2 : R.Le ((N + R.ofQ (invSucc K)) + -N) (N + -N) := R.add_le_add h (R.le_refl _)
  refine jg_inv_nonpos K (R.le_of_eqv_of_le ?_ (R.le_of_le_of_eqv h2 ?_))
  · exact RE.eqv [N] (e1 := .const (invSucc K)) (e2 := .add (.add (.var 0) (.const (invSucc K))) (.neg (.var 0)))
      fun v => by dbq
  · exact RE.eqv [N] (e1 := .add (.var 0) (.neg (.var 0))) (e2 := .const 0) fun v => by dbq

/-- A zero of `P(z+iλ) + P(z−iλ)` gives `|P(z+iλ)| = |P(z−iλ)|`. -/
theorem dbn_zero_nsq {A B : Cx} (h0 : Eqv (A + B) (ofR (R.ofQ 0))) : R.Eqv (normSq A) (normSq B) := by
  have e : Eqv A (-B) := eqv_trans (CE.eqv [A, B] (e1 := .var 0) (e2 := .add (.add (.var 0) (.var 1)) (.neg (.var 1)))
    (fun v => by cering) (fun v => by cering)) (eqv_trans (add_respects h0 (eqv_refl _))
      (CE.eqv [B] (e1 := .add (.const 0) (.neg (.var 0))) (e2 := .neg (.var 0)) (fun v => by cering) (fun v => by cering)))
  exact R.eqv_trans (normSq_respects e) (dbn_nsq_neg B)

/-- **The cosine step has no zero above the shrunk strip.** For a monic real polynomial `P = Π(x − a_k)` whose roots
  satisfy `(Im a_k)² ≤ E`, a point `z` with `(Im z)·λ ≥ 0` and `E + η ≤ (Im z)² + λ²`, where `(8(Im z)λη)^d` is at
  least `1/(K+1)`, is not a zero of `P(z + iλ) + P(z − iλ)`. -/
theorem dbn_nz {p zs : List Cx} (hf : ∀ x, Eqv (peval p x) (prodLin zs x))
    (hr : ∀ x, Eqv (peval p (conj x)) (conj (peval p x))) {E l η : R} {z : Cx}
    (hE : ∀ a, a ∈ zs → R.Le (a.im * a.im) E)
    (hyl : R.Le (R.ofQ 0) (z.im * l)) (hη : R.Le (R.ofQ 0) η) (hg : R.Le (E + η) (z.im * z.im + l * l))
    {K : Nat} (hK : R.Le (R.ofQ (invSucc K)) (R.pw (R.ofQ (mq 8) * (z.im * l) * η) zs.length))
    (h0 : Eqv (peval p (z + dbI l) + peval p (z + dbI (-l))) (ofR (R.ofQ 0))) : False := by
  match zs, hf, hE, hK with
  | [], hf, _, _ =>
    have e := (eqv_trans (eqv_symm (add_respects (hf (z + dbI l)) (hf (z + dbI (-l))))) h0).1
    have i1 : R.Eqv (R.ofQ (invSucc 0)) (R.ofQ 1) := RE.eqv [] (e1 := .const (invSucc 0)) (e2 := .const 1)
      fun v => by dbq
    have h1 : R.Le (R.ofQ 0) (R.ofQ 1) := R.le_trans (dbn_inv_nn 0) (R.le_of_eqv i1)
    exact jg_inv_nonpos 0 (R.le_trans (R.le_of_eqv i1) (R.le_of_le_of_eqv (dbn_le_add_left h1) e))
  | a :: zs, hf, hE, hK =>
    have hε0 : R.Le (R.ofQ 0) (R.ofQ (mq 8) * (z.im * l) * η) :=
      R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg _)) hyl) hη
    have hpair : ∀ b : Cx, R.Le (b.im * b.im) E →
        R.Le (normSq (dbPair b (z + dbI (-l))) + R.ofQ (mq 8) * (z.im * l) * η) (normSq (dbPair b (z + dbI l))) :=
      fun b hb => dbn_pair_gap hyl (R.le_trans (R.add_le_add hb (R.le_refl η)) hg)
    have G := dbn_pp_gap hε0 hpair a zs hE
    have hN : R.Eqv (normSq (dbPP (a :: zs) (z + dbI l))) (normSq (dbPP (a :: zs) (z + dbI (-l)))) := by
      have e := dbn_zero_nsq h0
      exact R.eqv_trans (R.eqv_symm (dbn_sq hf hr _)) (R.eqv_trans (R.mul_respects e e) (dbn_sq hf hr _))
    exact dbn_absurd (R.le_trans (R.add_le_add (R.le_refl _) hK) (R.le_of_le_of_eqv G hN))

/-! ## Rational lower bounds -/

theorem dbn_ims (a b : Nat) : Q.Le (invSucc ((a + 1) * (b + 1))) (invSucc a * invSucc b) := by
  unfold Q.Le invSucc; simp only [mul_num, mul_den]
  generalize (a + 1) * (b + 1) = P
  push_cast; omega

theorem dbn_ofQ_mul (p q : Q) : R.Eqv (R.ofQ p * R.ofQ q) (R.ofQ (p * q)) :=
  RE.eqv [] (e1 := .mul (.const p) (.const q)) (e2 := .const (p * q)) fun v => by simp only [RE.ev]; exact Q.eqv_refl _

/-- `R.ofQ (1/(A+1)) · R.ofQ (1/(B+1)) ≥ R.ofQ (1/((A+1)(B+1)))`, monotone in the factors. -/
theorem dbn_prod_ge {x y : R} {A B : Nat} (hx : R.Le (R.ofQ (invSucc A)) x) (hy : R.Le (R.ofQ (invSucc B)) y) :
    R.Le (R.ofQ (invSucc ((A + 1) * (B + 1)))) (x * y) :=
  R.le_trans (R.ofQ_le (dbn_ims A B)) (R.le_of_eqv_of_le (R.eqv_symm (dbn_ofQ_mul _ _))
    (rmul_le2 hx hy (R.le_trans (dbn_inv_nn A) hx) (dbn_inv_nn B)))

/-- The exponent bookkeeping: `(1/(e+1))^d ≥ 1/(dbK e d + 1)`. -/
def dbK (e : Nat) : Nat → Nat
  | 0 => 0
  | d + 1 => (dbK e d + 1) * (e + 1)

theorem dbn_pw_ge {x : R} {e : Nat} (hx : R.Le (R.ofQ (invSucc e)) x) :
    ∀ d, R.Le (R.ofQ (invSucc (dbK e d))) (R.pw x d)
  | 0 => R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc 0)) (e2 := .const 1) fun v => by dbq)
  | d + 1 => dbn_prod_ge (dbn_pw_ge hx d) hx

/-- `X ≤ 8X` for `X ≥ 0`. -/
theorem dbn_le8 {X : R} (hX : R.Le (R.ofQ 0) X) : R.Le X (R.ofQ (mq 8) * X) :=
  R.le_of_eqv_of_le (RE.eqv [X] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by dbq)
    (R.le_of_le_of_eqv (R.add_le_add (R.le_refl X) (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 7)) hX))
      (RE.eqv [X] (e1 := .add (.var 0) (.mul (.const (mq 7)) (.var 0))) (e2 := .mul (.const (mq 8)) (.var 0))
        fun v => by dbq))

/-- **The cosine step, rational form**: with `Im z ≥ 1/(a+1)`, `λ ≥ 1/(b+1)` and `E + 1/(c+1) ≤ (Im z)² + λ²`,
  `z` is not a zero of `P(z + iλ) + P(z − iλ)`. -/
theorem dbn_nzQ {p zs : List Cx} (hf : ∀ x, Eqv (peval p x) (prodLin zs x))
    (hr : ∀ x, Eqv (peval p (conj x)) (conj (peval p x))) {E l : R} {z : Cx} {a b c : Nat}
    (hE : ∀ w, w ∈ zs → R.Le (w.im * w.im) E)
    (hy : R.Le (R.ofQ (invSucc a)) z.im) (hl : R.Le (R.ofQ (invSucc b)) l)
    (hg : R.Le (E + R.ofQ (invSucc c)) (z.im * z.im + l * l))
    (h0 : Eqv (peval p (z + dbI l) + peval p (z + dbI (-l))) (ofR (R.ofQ 0))) : False := by
  have hyl := dbn_prod_ge hy hl
  have hyl0 : R.Le (R.ofQ 0) (z.im * l) := R.le_trans (dbn_inv_nn _) hyl
  have he : R.Le (R.ofQ (invSucc (((a + 1) * (b + 1) + 1) * (c + 1))))
      (R.ofQ (mq 8) * (z.im * l) * R.ofQ (invSucc c)) := by
    have h1 := dbn_prod_ge hyl (R.le_refl (R.ofQ (invSucc c)))
    refine R.le_trans h1 (R.le_of_le_of_eqv (dbn_le8 (R.mul_nonneg hyl0 (dbn_inv_nn c))) ?_)
    exact RE.eqv [z.im * l, R.ofQ (invSucc c)] (e1 := .mul (.const (mq 8)) (.mul (.var 0) (.var 1)))
      (e2 := .mul (.mul (.const (mq 8)) (.var 0)) (.var 1)) fun v => by dbq
  exact dbn_nz hf hr hE hyl0 (dbn_inv_nn c) hg (dbn_pw_ge he zs.length) h0

end Cx

end TDLean.Constructive

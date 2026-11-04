/-
  TDLean.Constructive.CxPJInt -- **W726: the polynomial Poisson–Jensen bound along a side** (sharp Turing sides, part 9).

  The assembly of W718–W725: for a model `p = Π_{inner} Π_{outer} Π_{far}` and any uniformly continuous `f` that
  dominates `½ log |p|²` on the symmetric segment `[−β, β]` (in the form `e^{2Z} ≤ |p(t)|² ⇒ Z ≤ f(t)`),
  `∫_{−β}^{β} f` is bounded below by
  * the samples: `Σ_j (Re H_j − D)(U_j − Λ + η_S)` (`Cx.bl_poisson`; only upper bounds `|p(R₁ω^j)| ≤ e^{U_j}`);
  * the inner roots: `|inner| ((ℓ + 2ρ') log t₀ − 2t₀ − ℓL_λ)` (`Cx.int_sumIn_ge`);
  * the outer roots: `−(2β/3) G Σ_{outer}(1 − |a|²/R₁²)` (`Cx.outer_int`, `Cx.int_sumP_ge`);
  * the constant `ℓ (P − |inner| q − η_i − η)`, `e^{2P} ≤ |Π_{outer ++ far}(−b)|²`.
  Helpers: `Cx.ucOn_congr`; `Cx.sumP_ucOn` (the outer integrand is a polynomial); `Cx.sumRho`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxPJPoint

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem ucOn_congr {f g : R → R} {M : Nat} {ω : Nat → Nat} (h : ∀ x, R.Eqv (f x) (g x)) (hg : R.UCOn g M ω) :
    R.UCOn f M ω := fun k x y hx hy hxy =>
  R.le_of_eqv_of_le (R.abs_respects (R.add_respects (h x) (R.neg_respects (h y)))) (hg k x y hx hy hxy)

/-- `Re[S_K(xw) − S_K(xw')]` is the real polynomial with coefficients `Re(c_k(w) − c_k(w'))`, at every real `x`. -/
theorem lS_diff_poly (K : Nat) (w w' : Cx) (x : R) :
    R.Eqv (lS K (ofR x * w) + -lS K (ofR x * w')).re (rpP (fun k => (lc w k + -lc w' k).re) (K + 1) x) :=
  R.eqv_trans (eqv_trans (add_respects (lS_poly _ w _) (neg_respects (lS_poly _ w' _)))
    (eqv_trans (esum_subE _ _ _) (esum_respects' fun k _ => cx_subdist _ _ _))).1
    (re_poly_real (fun k => lc w k + -lc w' k) _ (K + 1))

theorem sumP_ucOn (k K M : Nat) (iR : Q) : ∀ (L : List Cx) (h : ∀ a, a ∈ L → R.Le (R.ofQ (invSucc k)) (normSq a)),
    ∃ ω, R.UCOn (sumP k K iR L h) M ω
  | [], _ => ⟨_, R.ucOn_constR (R.ofQ 0) M⟩
  | a :: L, h => by
    obtain ⟨ω, hω⟩ := sumP_ucOn k K M iR L fun b hb => h b (List.mem_cons_of_mem a hb)
    obtain ⟨ω1, h1⟩ := rpP_ucOn' (fun j => (lc (inv a (apart_of_normSq (h a List.mem_cons_self))) j +
      -lc (conj a * ofR (R.ofQ iR)) j).re) M (K + 1)
    exact ⟨_, R.ucOn_add (ucOn_congr (fun x => lS_diff_poly K _ _ x) h1) hω⟩

/-- `Σ_{a ∈ L} (1 − |a|² iR)`. -/
def sumRho (iR : Q) : List Cx → R
  | [] => R.ofQ 0
  | a :: L => (R.ofQ 1 + -(normSq a * R.ofQ iR)) + sumRho iR L

theorem normSq_inv_le {a : Cx} (ap : Apart0 a) {s : Q} (h : R.Le (R.ofQ 1) (R.ofQ (s * s) * normSq a)) :
    R.Le (normSq (inv a ap)) (R.ofQ s * R.ofQ s) := by
  have e : R.Eqv (normSq a * normSq (inv a ap)) (R.ofQ 1) :=
    R.eqv_trans (R.eqv_symm (normSq_mul a (inv a ap))) (R.eqv_trans (normSq_respects (mul_inv a ap)) normSq_one)
  have h0 := normSq_nn (inv a ap)
  refine R.le_trans (R.le_of_eqv (RE.eqv [normSq (inv a ap)] (e1 := .var 0) (e2 := .mul (.var 0) (.const 1))
    fun v => by qringc)) (R.le_trans (R.mul_le_mul_left' h0 h) (R.le_of_eqv ?_))
  refine R.eqv_trans (RE.eqv [normSq (inv a ap), normSq a] (e1 := .mul (.var 0) (.mul (.const (s * s)) (.var 1)))
    (e2 := .mul (.const (s * s)) (.mul (.var 1) (.var 0))) fun v => by qringc) ?_
  exact R.eqv_trans (R.mul_respects (R.eqv_refl _) e) (RE.eqv [] (e1 := .mul (.const (s * s)) (.const 1))
    (e2 := .mul (.const s) (.const s)) fun v => by qringc)

set_option maxHeartbeats 1000000 in
/-- **The outer roots**: `∫_{−β}^{β} sumP ≥ −(2β/3) G Σ_{outer}(1 − |a|² iR)` when every outer root has
  `|a|² ≥ 1/s²` and `|a|² iR ≤ 1`, `y = s²β² ≤ G(1 − y)`, `K = 2J`. -/
theorem int_sumP_ge {k J M : Nat} {iR β s y G : Q} (hs : 0 < s.num) (hβ : Q.Le 0 β) (hy : Q.Eqv (s * s * (β * β)) y)
    (hy0 : Q.Le 0 y) (hG0 : Q.Le 0 G) (hyG : Q.Le y (G * (1 + -y))) (hiR0 : Q.Le 0 iR)
    (ha : Q.Le (Q.abs (-β)) (mq M)) (hb : Q.Le (Q.abs β) (mq M)) :
    ∀ (L : List Cx) (h : ∀ a, a ∈ L → R.Le (R.ofQ (invSucc k)) (normSq a)),
      (∀ a, a ∈ L → R.Le (R.ofQ 1) (R.ofQ (s * s) * normSq a)) → (∀ a, a ∈ L → R.Le (normSq a * R.ofQ iR) (R.ofQ 1)) →
      ∀ {ω : Nat → Nat} (hU : R.UCOn (sumP k (2 * J) iR L h) M ω),
      R.Le (-(R.ofQ ((β + β) * invSucc 2 * G) * sumRho iR L)) (R.integral hU ha hb)
  | [], _, _, _, ω, hU => by
    have hab : Q.Le (-β) β := Q.le_trans (Q.le_trans (Q.neg_le_neg' hβ) (by decide)) hβ
    have e := R.integral_unique (R.integral_spec hU ha hb) (R.integral_spec (R.ucOn_constR (R.ofQ 0) M) ha hb)
    refine R.le_of_le_of_eqv ?_ (R.eqv_symm (R.eqv_trans e (R.integral_constR (R.ofQ 0) hab ha hb)))
    exact R.le_of_eqv (RE.eqv [] (e1 := .neg (.mul (.const ((β + β) * invSucc 2 * G)) (.const 0)))
      (e2 := .mul (.const 0) (.add (.const β) (.neg (.const (-β))))) fun v => by qringc)
  | a :: L, h, hs2, hρ, ω, hU => by
    have ap := apart_of_normSq (h a List.mem_cons_self)
    have hL := fun b hb => h b (List.mem_cons_of_mem a hb)
    obtain ⟨ω', hω'⟩ := sumP_ucOn k (2 * J) M iR L hL
    obtain ⟨ω1, h1⟩ := rpP_ucOn' (fun j => (lc (inv a (apart_of_normSq (h a List.mem_cons_self))) j +
      -lc (conj a * ofR (R.ofQ iR)) j).re) M (2 * J + 1)
    have hT := ucOn_congr (fun x => lS_diff_poly (2 * J) (inv a (apart_of_normSq (h a List.mem_cons_self)))
      (conj a * ofR (R.ofQ iR)) x) h1
    have e := R.integral_add_fn hT hω' hU ha hb
    refine R.le_of_le_of_eqv ?_ (R.eqv_symm e)
    have hw := normSq_inv_le (apart_of_normSq (h a List.mem_cons_self)) (hs2 a List.mem_cons_self)
    have hρ0 : R.Le (R.ofQ 0) (normSq a * R.ofQ iR) := R.mul_nonneg (normSq_nn _) (R.ofQ_le hiR0)
    have hO := outer_int (J := J) hs hw hρ0 (hρ a List.mem_cons_self) hβ hy hy0 hG0 hyG hT ha hb fun t _ _ =>
      R.add_respects (R.eqv_refl _) (R.neg_respects (lS_respects _ (mul_respects (eqv_refl _)
        (blI_eq a (apart_of_normSq (h a List.mem_cons_self)) iR))).1)
    have ih := int_sumP_ge hs hβ hy hy0 hG0 hyG hiR0 ha hb L hL (fun b hb => hs2 b (List.mem_cons_of_mem a hb))
      (fun b hb => hρ b (List.mem_cons_of_mem a hb)) hω'
    refine R.le_trans (R.le_of_eqv ?_) (R.add_le_add hO ih)
    show R.Eqv (-(R.ofQ ((β + β) * invSucc 2 * G) * ((R.ofQ 1 + -(normSq a * R.ofQ iR)) + sumRho iR L))) _
    exact RE.eqv [normSq a * R.ofQ iR, sumRho iR L]
      (e1 := .neg (.mul (.const ((β + β) * invSucc 2 * G)) (.add (.add (.const 1) (.neg (.var 0))) (.var 1))))
      (e2 := .add (.neg (.mul (.add (.const 1) (.neg (.var 0))) (.mul (.const ((β + β) * invSucc 2)) (.const G))))
        (.neg (.mul (.const ((β + β) * invSucc 2 * G)) (.var 1)))) fun v => by qringc

set_option maxHeartbeats 4000000 in
/-- **The polynomial Poisson–Jensen bound along a side.** -/
theorem pj_int {p Li Lo Lf : List Cx} (hp : ∀ x, Eqv (peval p x) (prodLin Li x * prodLin (Lo ++ Lf) x))
    {k : Nat} (hX : ∀ a, a ∈ Lo ++ Lf → R.Le (R.ofQ (invSucc k)) (normSq a))
    {R1 iR qi : Q} (hR1 : 0 < R1.num) (hiR : Q.Eqv (R1 * R1 * iR) 1) (hqi : Q.Eqv (R1 * qi) 1) (hiR0 : Q.Le 0 iR)
    {J m : Nat} (hK : 2 * (2 * J) < 2 ^ m)
    -- the samples
    {eS : Q} (heS : Q.Le eS 1)
    (hΦS : ∀ j, j < 2 ^ m → R.Le (norm (phiL (2 * J) (blI iR (Li ++ Lo) ++
      invL k Lf (fun a ha => hX a (List.mem_append_right _ ha))) (ofR (R.ofQ R1) * pow (ωm m) j) + -ofR (R.ofQ 1))) (R.ofQ eS))
    {ηS Λ : R} (hηS : R.Le (R.ofQ 1) (R.ofQ ((1 + -eS) * (1 + -eS)) * R.exp (ηS + ηS)))
    (hΛ : R.Le (R.exp (Λ + Λ)) (R.pw (R.ofQ (R1 * R1)) (Li ++ Lo).length * normSq (prodLin Lf (ofR (R.ofQ 0)))))
    {U : Nat → R} (hU : ∀ j, j < 2 ^ m → R.Le (normSq (peval p (ofR (R.ofQ R1) * pow (ωm m) j))) (R.exp (U j + U j)))
    {D : R} {β : Q} (hD : ∀ j, j < 2 ^ m → R.Le (swKc (2 * J) m j (segc qi (-β) β)).re D)
    -- the segment
    (hβ : Q.Le 0 β) {M : Nat} (ha : Q.Le (Q.abs (-β)) (mq M)) (hb : Q.Le (Q.abs β) (mq M))
    {e ei q : Q} (he : Q.Le e 1) (hei : Q.Le ei 1) (hq : 0 < q.num)
    (hΦ : ∀ t : Q, Q.Le (-β) t → Q.Le t β →
      R.Le (norm (phiL (2 * J) (invL k (Lo ++ Lf) hX) (ofR (R.ofQ t)) + -ofR (R.ofQ 1))) (R.ofQ e))
    (hΦi : ∀ t : Q, Q.Le (-β) t → Q.Le t β →
      R.Le (norm (phiL (2 * J) (blI iR Li) (ofR (R.ofQ t)) + -ofR (R.ofQ 1))) (R.ofQ ei))
    (hqb : ∀ t : Q, Q.Le (-β) t → Q.Le t β → ∀ b, b ∈ blI iR Li →
      R.Le (normSq (ofR (R.ofQ t) * b)) (R.ofQ q * R.ofQ q))
    {P η ηi : R} (hP : R.Le (R.exp (P + P)) (normSq (prodLin (Lo ++ Lf) (ofR (R.ofQ 0)))))
    (hη : R.Le (R.ofQ 1) (R.ofQ ((1 + -e) * (1 + -e)) * R.exp (η + η)))
    (hηi : R.Le (R.ofQ 1) (R.ofQ ((1 + -ei) * (1 + -ei)) * R.exp (ηi + ηi)))
    -- the inner roots
    {c N Kn : Nat} {ρ ρ' lam t0 : Q} {Ll : R} (hc : Q.Le (invSucc c) ρ') (hρ'1 : Q.Le ρ' 1) (hρ0 : Q.Le 0 ρ)
    (hl0 : Q.Le 0 lam) (hl : Q.Le (invSucc N + ρ') (lam * ρ)) (hLl : R.Le (R.ofQ ((1 + lam) * (1 + lam))) (R.exp (Ll + Ll)))
    (hsep : ∀ t : Q, Q.Le (-β) t → Q.Le t β → ∀ a, a ∈ Li → R.Le (R.ofQ ρ * R.ofQ ρ) (normSq (ofR (R.ofQ t) + -a)))
    (hqM : ∀ a, a ∈ Li → Q.Le (Q.abs (a.re.seq N)) (mq M)) (ht0 : Q.Le (invSucc c) t0) (hKn : 1 ≤ Kn)
    (hLn : Q.Le (β + -(-β) + 1) (mq Kn))
    -- the outer roots
    {s y G : Q} (hs : 0 < s.num) (hso : ∀ a, a ∈ Lo → R.Le (R.ofQ 1) (R.ofQ (s * s) * normSq a))
    (hρo : ∀ a, a ∈ Lo → R.Le (normSq a * R.ofQ iR) (R.ofQ 1)) (hy : Q.Eqv (s * s * (β * β)) y) (hy0 : Q.Le 0 y)
    (hG0 : Q.Le 0 G) (hyG : Q.Le y (G * (1 + -y)))
    -- the integrand
    {f : R → R} {ωf : Nat → Nat} (hf : R.UCOn f M ωf)
    (hdom : ∀ t : Q, Q.Le (-β) t → Q.Le t β → ∀ Z : R,
      R.Le (R.exp (Z + Z)) (normSq (peval p (ofR (R.ofQ t)))) → R.Le Z (f (R.ofQ t))) :
    R.Le (R.ofQ (mq Li.length) * (R.ofQ (β + -(-β) + (ρ' + ρ')) * R.logC c (R.ofQ t0) + -R.ofQ (t0 + t0) +
        -(Ll * (R.ofQ β + -R.ofQ (-β)))) +
      (esum (fun j => ofR (((swKc (2 * J) m j (segc qi (-β) β)).re + -D) * (U j + -Λ + ηS))) (2 ^ m)).re +
      -(R.ofQ ((β + β) * invSucc 2 * G) * sumRho iR Lo) +
      (P + -(R.ofQ (mq Li.length) * R.ofQ q + ηi) + -η) * (R.ofQ β + -R.ofQ (-β)))
      (R.integral hf ha hb) := by
  have hab : Q.Le (-β) β := Q.le_trans (Q.le_trans (Q.neg_le_neg' hβ) (by decide)) hβ
  have hρ'0 : Q.Le 0 ρ' := Q.le_trans (invSucc_nonneg c) hc
  have hXo : ∀ a, a ∈ Lo → R.Le (R.ofQ (invSucc k)) (normSq a) := fun a ha => hX a (List.mem_append_left _ ha)
  have hXf : ∀ a, a ∈ Lf → R.Le (R.ofQ (invSucc k)) (normSq a) := fun a ha => hX a (List.mem_append_right _ ha)
  -- the pieces and their uniform continuity
  obtain ⟨ωS, hSu⟩ := sumIn_ucOn c N M Ll hρ'0 hρ'1 Li hqM
  obtain ⟨ωg, hgu⟩ := rpP_ucOn' (fun j => (aB (blI iR (Li ++ Lo) ++ invL k Lf hXf) j).re) M (2 * J + 1)
  obtain ⟨ωP, hPu⟩ := sumP_ucOn k (2 * J) M iR Lo hXo
  have h12 := R.ucOn_add hSu hgu
  have h123 := R.ucOn_add h12 hPu
  have hCu := R.ucOn_constR (P + -(R.ofQ (mq Li.length) * R.ofQ q + ηi) + -η) M
  have hF := R.ucOn_add h123 hCu
  -- `∫ F ≤ ∫ f`
  have hmono := R.integral_mono' hF hf ha hb hab fun t h1 h2 => by
    have hpt := pj_pt (hp (ofR (R.ofQ t))) hX he hei hq (hΦ t h1 h2) (hΦi t h1 h2) (hqb t h1 h2)
      (sumIn_exp hc hρ0 hl0 hl hLl Li (hsep t h1 h2)) hP hη hηi
    refine R.le_trans (R.le_of_eqv ?_) (hdom t h1 h2 _ hpt)
    have eg : R.Eqv (rpP (fun j => (aB (blI iR (Li ++ Lo) ++ invL k Lf hXf) j).re) (2 * J + 1) (R.ofQ t))
        (gLs (2 * J) (blI iR (Li ++ Lo) ++ invL k Lf hXf) (ofR (R.ofQ t))).re :=
      R.eqv_symm (R.eqv_trans (gLs_poly _ _ _).1 (re_poly_real _ _ _))
    generalize sumIn c N ρ' Ll Li (R.ofQ t) = S at hpt ⊢
    generalize sumP k (2 * J) iR Lo hXo (R.ofQ t) = SP at hpt ⊢
    generalize (gLs (2 * J) (blI iR (Li ++ Lo) ++ invL k Lf hXf) (ofR (R.ofQ t))).re = g at eg hpt ⊢
    generalize rpP (fun j => (aB (blI iR (Li ++ Lo) ++ invL k Lf hXf) j).re) (2 * J + 1) (R.ofQ t) = hg at eg ⊢
    generalize R.ofQ (mq Li.length) * R.ofQ q + ηi = cc
    refine R.eqv_trans (R.add_respects (R.add_respects (R.add_respects (R.eqv_refl _) eg) (R.eqv_refl _)) (R.eqv_refl _)) ?_
    exact RE.eqv [S, g, SP, P, cc, η] (e1 := .add (.add (.add (.var 0) (.var 1)) (.var 2))
        (.add (.add (.var 3) (.neg (.var 4))) (.neg (.var 5))))
      (e2 := .add (.add (.add (.add (.add (.var 0) (.var 3)) (.var 1)) (.var 2)) (.neg (.var 4))) (.neg (.var 5)))
      fun v => by qringc
  refine R.le_trans ?_ hmono
  -- `∫ F` split into its four pieces
  have eF := R.eqv_trans (R.integral_add_fn h123 hCu hF ha hb) (R.add_respects (R.eqv_trans
    (R.integral_add_fn h12 hPu h123 ha hb) (R.add_respects (R.integral_add_fn hSu hgu h12 ha hb) (R.eqv_refl _)))
    (R.integral_constR _ hab ha hb))
  refine R.le_of_le_of_eqv ?_ (R.eqv_symm eF)
  have hS := int_sumIn_ge hKn hab ha hb hc hρ'1 ht0 hLn Li hqM hSu
  have hpl : ∀ x, Eqv (peval p x) (prodLin (Li ++ Lo) x * prodLin Lf x) := fun x =>
    eqv_trans (hp x) (eqv_trans (mul_respects (eqv_refl _) (prodLin_append Lo Lf x)) (eqv_trans (eqv_symm (mul_assoc _ _ _))
      (mul_respects (eqv_symm (prodLin_append Li Lo x)) (eqv_refl _))))
  have hG := bl_poisson hpl hR1 hiR hqi hXf hK heS hΦS hηS hΛ hU hab hgu ha hb
    (fun t _ _ => R.eqv_symm (R.eqv_trans (gLs_poly _ _ _).1 (re_poly_real _ _ _))) hD
  have hO := int_sumP_ge (J := J) hs hβ hy hy0 hG0 hyG hiR0 ha hb Lo hXo hso hρo hPu
  exact R.add_le_add (R.add_le_add (R.add_le_add hS hG) hO) (R.le_refl _)

end Cx

end TDLean.Constructive

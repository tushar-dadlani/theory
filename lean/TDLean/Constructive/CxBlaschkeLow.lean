/-
  TDLean.Constructive.CxBlaschkeLow -- **the far factor with Blaschke factors for the near roots** (W688,
  practical Turing constants, part 37).

  `Cx.poly_low4` bounds the far factor `f = Π_far (u − b)` of a monic `p = Π_near (u − a) · f` from the circle
  `|u| = R₁`, where `|Π_near (u − a)| ≥ (R₁ − ρ)^{|L|}`: the `λ` inequality pays `(ρ/(R₁ − ρ))^{2|L|}` (the
  `(49/16)^B` of the Jensen route, `13B/8` bits). Multiplying instead by the Blaschke numerators
  `Π_near (R₁² − āu)` (`Cx.blP`, `Cx.blList`), the polynomial `h = Π_near (R₁² − āu) · f` has `|h| = R₁^{|L|} |p|` on
  the circle (`Cx.blP_circle`) and `|h(0)| = R₁^{2|L|} |f(0)|`, so the max/centre ratio of `h` is at most
  `(ρ/R₁)^{2|L|} ≤ 1` times that of `p`: **the `λ` inequality is `8 M_b ≤ m₀ e^{2λ₀}`** (`Cx.poly_low4B`). The
  normalised `h(u)/h(0) = Π_near (1 − u ā/R₁²) · Π_far (1 − u/b)` goes into `Cx.borel_low` with the extra factors
  `ā/R₁²` (small: `|u ā/R₁²| ≤ n_u n_a /R₁²`), and at the evaluation point each near root costs only
  `|1 − x ā/R₁²|² ≤ (1 + δ)² = D`: the conclusion carries `(ρ² D)^{|L|}` where `Cx.poly_low4` had `(ρ²)^{|L|}`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxMaxPrinc4
import TDLean.Constructive.CxXiPoly
import TDLean.Constructive.CxDirMVT
import TDLean.Constructive.CxCE
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- The Blaschke inverses `ā/R₁²` (`iR = 1/R₁²`). -/
def blI (iR : Q) : List Cx → List Cx
  | [] => []
  | a :: L => conj a * ofR (R.ofQ iR) :: blI iR L

theorem blI_length (iR : Q) : ∀ L, (blI iR L).length = L.length
  | [] => rfl
  | _ :: L => by show (blI iR L).length + 1 = L.length + 1; rw [blI_length iR L]

theorem blI_forall {iR : Q} {P : Cx → Prop} : ∀ L : List Cx, (∀ a, a ∈ L → P (conj a * ofR (R.ofQ iR))) →
    ∀ b, b ∈ blI iR L → P b
  | [], _, _, hb => absurd hb List.not_mem_nil
  | a :: L, h, b, hb => by
    rcases List.mem_cons.mp hb with e | e
    · subst e; exact h a List.mem_cons_self
    · exact blI_forall L (fun c hc => h c (List.mem_cons_of_mem _ hc)) b e

/-- `R² − āu = R² (1 − u ā/R²)` when `R² · iR = 1`. -/
theorem bl_factor {r2 iR : Q} (h : Q.Eqv (r2 * iR) 1) (a u : Cx) :
    Eqv (ofR (R.ofQ r2) + -(conj a * u)) (ofR (R.ofQ r2) * (ofR (R.ofQ 1) + -(u * (conj a * ofR (R.ofQ iR))))) := by
  have e1 : Eqv (ofR (R.ofQ r2) * (ofR (R.ofQ 1) + -(u * (conj a * ofR (R.ofQ iR)))))
      (ofR (R.ofQ r2) + -((ofR (R.ofQ r2) * ofR (R.ofQ iR)) * (conj a * u))) :=
    CE.eqv [ofR (R.ofQ r2), ofR (R.ofQ iR), conj a, u]
      (e1 := .mul (.var 0) (.add (.const 1) (.neg (.mul (.var 3) (.mul (.var 2) (.var 1))))))
      (e2 := .add (.var 0) (.neg (.mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))))
      (fun v => by cering) (fun v => by cering)
  have e2 : Eqv (ofR (R.ofQ r2) * ofR (R.ofQ iR)) (ofR (R.ofQ 1)) :=
    ⟨R.eqv_trans (RE.eqv [] (e1 := .add (.mul (.const r2) (.const iR)) (.neg (.mul (.const 0) (.const 0))))
        (e2 := .const (r2 * iR)) fun _ => by simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num,
          neg_den, mul_num, mul_den, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring)
        (R.ofQ_eqv h),
     RE.eqv [] (e1 := .add (.mul (.const r2) (.const 0)) (.mul (.const 0) (.const iR))) (e2 := .const 0) fun _ => by
       simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den,
         show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl]; iring⟩
  refine eqv_symm (eqv_trans e1 (add_respects (eqv_refl _) (neg_respects (eqv_trans (mul_respects e2 (eqv_refl _))
    (one_mul_eqv' _)))))

/-- **`|Π_L (R² − āu)|² = (R⁴)^{|L|} |Π (1 − u ā/R²)|²`.** -/
theorem blP_prodL {r2 iR : Q} (h : Q.Eqv (r2 * iR) 1) (u : Cx) : ∀ L : List Cx,
    R.Eqv (normSq (blP (R.ofQ r2) L u)) (R.pw (R.ofQ r2 * R.ofQ r2) L.length * normSq (prodL (blI iR L) u))
  | [] => R.eqv_trans (RE.eqv [normSq (ofR (R.ofQ 1))] (e1 := .var 0) (e2 := .mul (.const 1) (.var 0))
      fun v => by qringc) (R.eqv_refl _)
  | a :: L => by
    have ih := blP_prodL h u L
    show R.Eqv (normSq ((ofR (R.ofQ r2) + -(conj a * u)) * blP (R.ofQ r2) L u))
      (R.pw (R.ofQ r2 * R.ofQ r2) L.length * (R.ofQ r2 * R.ofQ r2) *
        normSq ((ofR (R.ofQ 1) + -(u * (conj a * ofR (R.ofQ iR)))) * prodL (blI iR L) u))
    refine R.eqv_trans (normSq_mul _ _) (R.eqv_trans (R.mul_respects (R.eqv_trans (normSq_respects (bl_factor h a u))
      (R.eqv_trans (normSq_mul _ _) (R.mul_respects (jc_nsofR _) (R.eqv_refl _)))) ih) ?_)
    refine R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (R.eqv_symm (normSq_mul _ _)))
    exact RE.eqv [R.ofQ r2, normSq (ofR (R.ofQ 1) + -(u * (conj a * ofR (R.ofQ iR)))),
      R.pw (R.ofQ r2 * R.ofQ r2) L.length, normSq (prodL (blI iR L) u)]
      (e1 := .mul (.mul (.mul (.var 0) (.var 0)) (.var 1)) (.mul (.var 2) (.var 3)))
      (e2 := .mul (.mul (.var 2) (.mul (.var 0) (.var 0))) (.mul (.var 1) (.var 3))) fun v => by qringc

theorem prodL_append (u : Cx) : ∀ A B : List Cx, Eqv (prodL (A ++ B) u) (prodL A u * prodL B u)
  | [], B => eqv_symm (one_mul_eqv' _)
  | a :: A, B => by
    show Eqv ((ofR (R.ofQ 1) + -(u * a)) * prodL (A ++ B) u) ((ofR (R.ofQ 1) + -(u * a)) * prodL A u * prodL B u)
    exact eqv_trans (mul_respects (eqv_refl _) (prodL_append u A B)) (bc_assoc _ _ _)

theorem norm_oneB : R.Eqv (norm (ofR (R.ofQ 1))) (R.ofQ 1) :=
  RE.eqv [] (e1 := .add (.abs (.const 1)) (.abs (.const 0))) (e2 := .const 1) fun _ => by
    simp only [RE.ev]; unfold Q.Eqv; decide

/-- `|z|₁ ≤ n` from `2|z|² ≤ n²`, `n ≥ 1`. -/
theorem norm_le_of_ns {z : Cx} {n : Q} (h1 : Q.Le 1 n) (h : R.Le (R.ofQ (mq 2) * normSq z) (R.ofQ (n * n))) :
    R.Le (norm z) (R.ofQ n) :=
  R.le_of_sq_le_ge1 (norm_nonneg _) (R.ofQ_le h1) (R.le_trans (norm_sq_le_two z)
    (R.le_trans h (R.le_of_eqv (Cx.ofQ_mul2 _ _))))

/-- **`|Π (1 − x b)|² ≤ D^{|B|}`** when `|x b|₁ ≤ δ` and `(1 + δ)² ≤ D`. -/
theorem prodL_ns_le {x : Cx} {δ D : Q} (hδ0 : Q.Le 0 δ) (hD : Q.Le ((1 + δ) * (1 + δ)) D) : ∀ B : List Cx,
    (∀ b, b ∈ B → R.Le (norm (x * b)) (R.ofQ δ)) → R.Le (normSq (prodL B x)) (R.pw (R.ofQ D) B.length)
  | [], _ => R.le_of_eqv (R.eqv_trans (jc_nsofR _) (RE.eqv [] (e1 := .mul (.const 1) (.const 1)) (e2 := .const 1)
      fun v => by first | qr2 | qrh2 | qringc))
  | b :: B, h => by
    have ih := prodL_ns_le hδ0 hD B (fun c hc => h c (List.mem_cons_of_mem _ hc))
    have hb := h b List.mem_cons_self
    have hn : R.Le (norm (ofR (R.ofQ 1) + -(x * b))) (R.ofQ (1 + δ)) :=
      R.le_trans (norm_add_le _ _) (R.le_trans (R.add_le_add (R.le_of_eqv norm_oneB) (R.le_of_eqv_of_le
        (norm_neg _) hb)) (R.le_of_eqv R.ofQ_add))
    have h1d : Q.Le 0 (1 + δ) := add_nonneg (by unfold Q.Le; decide) hδ0
    have hs : R.Le (normSq (ofR (R.ofQ 1) + -(x * b))) (R.ofQ D) :=
      R.le_trans (normSq_le_norm_sq _) (R.le_trans (rmul_le2 hn hn (R.ofQ_le h1d) (norm_nonneg _))
        (R.le_trans (R.le_of_eqv (R.eqv_symm (Cx.ofQ_mul2 _ _))) (R.ofQ_le hD)))
    show R.Le (normSq ((ofR (R.ofQ 1) + -(x * b)) * prodL B x)) (R.pw (R.ofQ D) B.length * R.ofQ D)
    exact R.le_trans (R.le_of_eqv (normSq_mul _ _)) (R.le_trans (rmul_le2 hs ih
      (R.le_trans (normSq_nn _) hs) (normSq_nn _)) (R.le_of_eqv (R.mul_comm _ _)))

theorem norm_ofRq {q : Q} (h : Q.Le 0 q) : R.Eqv (norm (ofR (R.ofQ q))) (R.ofQ q) := by
  change R.Eqv (R.abs (R.ofQ q) + R.abs (R.ofQ 0)) (R.ofQ q)
  refine R.eqv_trans (R.add_respects (R.abs_of_nonneg (R.ofQ_le h)) (R.abs_ofQ_eqv 0)) ?_
  exact RE.eqv [] (e1 := .add (.const q) (.const (Q.abs 0))) (e2 := .const q) fun _ => by
    simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, show (Q.abs 0).num = 0 from rfl,
      show (Q.abs 0).den = 1 from rfl]; push_cast; iring

/-- `|u ā/R²|₁ ≤ n_u n_a iR` from `2|u|² ≤ n_u²` and `2|a|² ≤ n_a²`. -/
theorem norm_blI_le {u a : Cx} {iR nu na : Q} (hiR : Q.Le 0 iR) (hna1 : Q.Le 1 na)
    (hu : R.Le (norm u) (R.ofQ nu)) (ha : R.Le (R.ofQ (mq 2) * normSq a) (R.ofQ (na * na))) :
    R.Le (norm (u * (conj a * ofR (R.ofQ iR)))) (R.ofQ (nu * (na * iR))) := by
  have hna : R.Le (norm (conj a)) (R.ofQ na) := R.le_of_eqv_of_le (norm_conj a) (norm_le_of_ns hna1 ha)
  have hb : R.Le (norm (conj a * ofR (R.ofQ iR))) (R.ofQ (na * iR)) :=
    R.le_trans (norm_mul_le2 hna (R.le_of_eqv (norm_ofRq hiR))) (R.le_of_eqv (R.eqv_symm (Cx.ofQ_mul2 _ _)))
  exact R.le_trans (norm_mul_le2 hu hb) (R.le_of_eqv (R.eqv_symm (Cx.ofQ_mul2 _ _)))


theorem ofQ_sqR' (a b : Q) : R.Eqv (R.ofQ a * R.ofQ b) (R.ofQ (a * b)) := R.eqv_symm (Cx.ofQ_mul2 _ _)

theorem ofQ_sqR (a : Q) : R.Eqv (R.ofQ a * R.ofQ a) (R.ofQ (a * a)) := R.eqv_symm (Cx.ofQ_mul2 _ _)

theorem two_ns_le {z : Cx} {r n : Q} (hz : R.Le (normSq z) (R.ofQ r * R.ofQ r)) (h : Q.Le (mq 2 * (r * r)) n) :
    R.Le (R.ofQ (mq 2) * normSq z) (R.ofQ n) :=
  R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) hz) (R.le_trans (R.le_of_eqv (RE.eqv []
    (e1 := .mul (.const (mq 2)) (.mul (.const r) (.const r))) (e2 := .const (mq 2 * (r * r))) fun _ => Q.eqv_refl _))
    (R.ofQ_le h))

/-- **`Cx.poly_low4` with Blaschke factors for the near roots**: the `λ` inequality is `8 M_b ≤ m₀ e^{2λ₀}` (no
  `(ρ/(R₁ − ρ))^{2|L|}`), and the conclusion carries `(ρ² D)^{|L|}`, `D = (1 + δ)²` for `|x ā/R₁²|₁ ≤ δ`. -/
theorem poly_low4B {p : List Cx} {m K nθ mq_ k : Nat} {L L' : List Cx}
    (hL' : L.length + L'.length + 1 ≤ 2 ^ m) (hp : ∀ x, Eqv (peval p x) (prodLin L x * prodLin L' x))
    {R1 ρn Rs q θ c m0 iR na nu δ D : Q} (hR1 : 0 < R1.num) (hρR : R.Le (R.ofQ ρn) (R.ofQ R1)) (hρ0 : Q.Le 0 ρn)
    (hiR : Q.Eqv (R1 * R1 * iR) 1) (hiR0 : Q.Le 0 iR)
    (hRs0 : Q.Le 0 Rs) (hRsR : R.Le (R.ofQ (mq 2) * R.ofQ (mq 2) * (R.ofQ Rs * R.ofQ Rs)) (R.ofQ R1 * R.ofQ R1))
    (hc : 0 < c.num) (hq : 0 < q.num) (hck : R.Le (R.ofQ (invSucc k)) (R.ofQ c)) (hm0p : 0 < m0.num)
    (hnear : ∀ a, a ∈ L → R.Le (normSq a) (R.ofQ ρn * R.ofQ ρn)) (hfar : ∀ a, a ∈ L' → R.Le (R.ofQ c) (normSq a))
    {Mb : R} (hMb0 : R.Le (R.ofQ 0) Mb)
    (hMb : ∀ j, j < 2 ^ m → R.Le (normSq (peval p (ofR (R.ofQ R1) * pow (ωm m) j))) Mb)
    (hm0 : R.Le (R.ofQ m0) (normSq (peval p (ofR (R.ofQ 0)))))
    (hq0 : Q.Le 0 q) (hqm : R.Le (R.ofQ q + R.ofQ (invSucc mq_)) (R.ofQ 1))
    (hε : R.Le (R.pw (R.ofQ 1 + R.ofQ (lεQ mq_ q K)) (L.length + L'.length) + -R.ofQ 1) (R.ofQ (invSucc 1)))
    (hK : 2 * K < 2 ^ m) (hθ0 : Q.Le 0 θ) (hθ : R.Le (R.ofQ θ + R.ofQ (invSucc nθ)) (R.ofQ 1))
    (hus : R.Le (R.ofQ (mq 2) * (R.ofQ Rs * R.ofQ Rs)) (R.ofQ q * R.ofQ q * R.ofQ c))
    (hna1 : Q.Le 1 na) (hna : Q.Le (mq 2 * (ρn * ρn)) (na * na)) (hnu1 : Q.Le 1 nu)
    (hnu : Q.Le (mq 2 * (Rs * Rs)) (nu * nu)) (hqb : Q.Le (nu * (na * iR)) q)
    (hδ : Q.Le (θ * Rs * (na * iR)) δ) (hδq : Q.Le δ q) (hD : Q.Le ((1 + δ) * (1 + δ)) D)
    {lam0 : R} (hl0 : R.Le (R.ofQ 0) lam0)
    (hlam : R.Le (R.ofQ (mq 2) * (R.ofQ (mq 2) * R.ofQ (mq 2) * Mb)) (R.ofQ m0 * (R.exp lam0 * R.exp lam0)))
    {x : Cx} (hx : R.Le (norm x) (R.ofQ θ * R.ofQ Rs))
    (hxs : R.Le (R.ofQ (mq 2) * normSq x) (R.ofQ q * R.ofQ q * R.ofQ c))
    {Plow : R} (hLx : R.Le Plow (normSq (prodLin L x))) :
    R.Le (Plow * (R.ofQ m0 * (R.ofQ (invSucc 1) *
        ((R.ofQ (invSucc 3) * R.exp (-((R.ofQ (mq 4) * (lam0 + R.ofQ 2)) * R.ofQ (mq (nθ + 1))))) *
         (R.ofQ (invSucc 3) * R.exp (-((R.ofQ (mq 4) * (lam0 + R.ofQ 2)) * R.ofQ (mq (nθ + 1)))))))))
      (R.pw (R.ofQ ρn * R.ofQ ρn * R.ofQ D) L.length * normSq (peval p x)) := by
  have hk' : ∀ a, a ∈ L' → R.Le (R.ofQ (invSucc k)) (normSq a) := fun a ha => R.le_trans hck (hfar a ha)
  have hρ2 : R.Le (R.ofQ 0) (R.ofQ ρn * R.ofQ ρn) := R.mul_self_nonneg _
  have hR2 : R.Le (R.ofQ 0) (R.ofQ (R1 * R1)) := R.le_trans (R.mul_self_nonneg (R.ofQ R1)) (R.le_of_eqv (ofQ_sqR _))
  have hR1q : Q.Le 0 R1 := qle_of_pos hR1
  -- the polynomial `h = Π_near (R₁² − āu) · f`
  have hqe : ∀ u, Eqv (peval (blList (R.ofQ (R1 * R1)) L (plin L')) u)
      (blP (R.ofQ (R1 * R1)) L u * prodLin L' u) := fun u =>
    eqv_trans (peval_blList _ _ u L) (mul_respects (eqv_refl _) (peval_plin L' u))
  have hqlen : (blList (R.ofQ (R1 * R1)) L (plin L')).length ≤ 2 ^ m := by
    rw [blList_length, plin_length]; omega
  -- on the circle, `|h|² = (R₁²)^{|L|} |p|²`
  have hY : ∀ i, i < 2 ^ m → R.Le (normSq (peval (blList (R.ofQ (R1 * R1)) L (plin L')) (ofR (R.ofQ R1) * pow (ωm m) i)))
      (R.pw (R.ofQ (R1 * R1)) L.length * Mb) := fun i hi => by
    have hw : R.Eqv (normSq (ofR (R.ofQ R1) * pow (ωm m) i)) (R.ofQ (R1 * R1)) := R.eqv_trans (ns_ωpt m _ i) (ofQ_sqR _)
    have hcirc := blP_circle hw L
    refine R.le_of_eqv_of_le (R.eqv_trans (normSq_respects (hqe _)) (R.eqv_trans (normSq_mul _ _)
      (R.mul_respects hcirc (R.eqv_refl _)))) ?_
    refine R.le_trans (R.le_of_eqv (RE.eqv [R.pw (R.ofQ (R1 * R1)) L.length, normSq (prodLin L (ofR (R.ofQ R1) * pow (ωm m) i)),
      normSq (prodLin L' (ofR (R.ofQ R1) * pow (ωm m) i))] (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2))
      (e2 := .mul (.var 0) (.mul (.var 1) (.var 2))) fun v => by qringc)) (R.mul_le_mul_left' (R.pw_nonneg hR2 _) ?_)
    exact R.le_of_eqv_of_le (R.eqv_symm (R.eqv_trans (normSq_respects (hp _)) (normSq_mul _ _))) (hMb i hi)
  have hY0 := R.mul_nonneg (R.pw_nonneg hR2 L.length) hMb0
  -- `m₀ ≤ (ρ²)^{|L|} |f(0)|²`
  have h0 : R.Le (R.ofQ m0) (R.pw (R.ofQ ρn * R.ofQ ρn) L.length * normSq (prodLin L' (ofR (R.ofQ 0)))) :=
    R.le_trans hm0 (R.le_of_eqv_of_le (R.eqv_trans (normSq_respects (hp _)) (normSq_mul _ _))
      (R.mul_le_mul_nonneg (prodLin_zero_le hρ2 L hnear) (normSq_nn _)))
  have hexp1 : R.Le (R.ofQ 1) (R.exp lam0) := R.le_trans (R.le_of_eqv (RE.eqv [lam0] (e1 := .const 1)
    (e2 := .add (.const 1) (.const 0)) fun v => by first | qr2 | qrh2 | qringc)) (R.le_trans (R.add_le_add (R.le_refl _) hl0)
      (R.one_add_le_exp hl0))
  -- the normalised factor `Π_near (1 − u ā/R₁²) Π_far (1 − u/b)`
  have hsplit : ∀ u, R.Eqv (normSq (peval (blList (R.ofQ (R1 * R1)) L (plin L')) u))
      (R.pw (R.ofQ (R1 * R1) * R.ofQ (R1 * R1)) L.length *
        (normSq (prodLin L' (ofR (R.ofQ 0))) * normSq (prodL (blI iR L ++ invL k L' hk') u))) := fun u => by
    refine R.eqv_trans (normSq_respects (hqe u)) (R.eqv_trans (normSq_mul _ _) (R.eqv_trans (R.mul_respects
      (blP_prodL hiR u L) (ns_far_split hk' u)) ?_))
    refine R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (R.mul_respects (R.eqv_refl _)
      (R.eqv_symm (R.eqv_trans (normSq_respects (prodL_append u _ _)) (normSq_mul _ _)))))
    exact RE.eqv [R.pw (R.ofQ (R1 * R1) * R.ofQ (R1 * R1)) L.length, normSq (prodL (blI iR L) u),
      normSq (prodLin L' (ofR (R.ofQ 0))), normSq (prodL (invL k L' hk') u)]
      (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
      (e2 := .mul (.var 0) (.mul (.var 2) (.mul (.var 1) (.var 3)))) fun v => by qringc
  have hP4 : R.Eqv (R.pw (R.ofQ (R1 * R1) * R.ofQ (R1 * R1)) L.length) (R.ofQ (TDLean.Constructive.qpw (R1 * R1 * (R1 * R1)) L.length)) :=
    R.eqv_trans (R.pw_respects (ofQ_sqR _) _) (pw_ofQc _ _)
  have hP4p : 0 < (TDLean.Constructive.qpw (R1 * R1 * (R1 * R1)) L.length).num :=
    qpw_posN (qmul_pos (qmul_pos hR1 hR1) (qmul_pos hR1 hR1)) _
  -- `(ρ²)^{|L|} (R₁²)^{|L|} ≤ (R₁⁴)^{|L|}`
  have hρRR : R.Le (R.pw (R.ofQ ρn * R.ofQ ρn) L.length * R.pw (R.ofQ (R1 * R1)) L.length)
      (R.pw (R.ofQ (R1 * R1) * R.ofQ (R1 * R1)) L.length) := by
    have hρ2R : R.Le (R.ofQ ρn * R.ofQ ρn) (R.ofQ (R1 * R1)) :=
      R.le_trans (rmul_le2 hρR hρR (R.ofQ_le hR1q) (R.ofQ_le hρ0)) (R.le_of_eqv (ofQ_sqR _))
    exact R.le_trans (R.le_of_eqv (R.eqv_symm (R.pw_mul _ _ _))) (R.pw_mono (R.mul_nonneg hρ2 hR2)
      (R.mul_le_mul_nonneg hρ2R hR2) _)
  have hs : ∀ j, j < 2 ^ m →
      R.Le (norm (prodL (blI iR L ++ invL k L' hk') (ofR (R.ofQ Rs) * pow (ωm m) j))) (R.exp lam0) := by
    intro j hj
    have hu4 : R.Le (R.ofQ (mq 2) * R.ofQ (mq 2) * normSq (ofR (R.ofQ Rs) * pow (ωm m) j)) (R.ofQ R1 * R.ofQ R1) :=
      R.le_of_eqv_of_le (R.mul_respects (R.eqv_refl _) (ns_ωpt m _ j)) hRsR
    have hmax := max_princ4 _ hqlen (R.ofQ R1) hY0 hY hu4
    have hsp := hsplit (ofR (R.ofQ Rs) * pow (ωm m) j)
    generalize normSq (peval (blList (R.ofQ (R1 * R1)) L (plin L')) (ofR (R.ofQ Rs) * pow (ωm m) j)) = H at hmax hsp
    have hZ0 := normSq_nn (prodL (blI iR L ++ invL k L' hk') (ofR (R.ofQ Rs) * pow (ωm m) j))
    have hn2 := norm_sq_le_two (prodL (blI iR L ++ invL k L' hk') (ofR (R.ofQ Rs) * pow (ωm m) j))
    generalize normSq (prodL (blI iR L ++ invL k L' hk') (ofR (R.ofQ Rs) * pow (ωm m) j)) = Z at hsp hZ0 hn2
    have hP0 : R.Le (R.ofQ 0) (R.ofQ (TDLean.Constructive.qpw (R1 * R1 * (R1 * R1)) L.length)) := R.ofQ_le (qle_of_pos hP4p)
    have key : R.Le (R.ofQ (TDLean.Constructive.qpw (R1 * R1 * (R1 * R1)) L.length) * (R.ofQ m0 * Z))
        (R.ofQ (TDLean.Constructive.qpw (R1 * R1 * (R1 * R1)) L.length) * (R.ofQ (mq 2) * R.ofQ (mq 2) * Mb)) := by
      have s1 := R.mul_le_mul_left' hP0 (R.mul_le_mul_nonneg h0 hZ0)
      have s2 : R.Le (R.pw (R.ofQ ρn * R.ofQ ρn) L.length * H)
          (R.pw (R.ofQ ρn * R.ofQ ρn) L.length * (R.ofQ (mq 2) * R.ofQ (mq 2) * (R.pw (R.ofQ (R1 * R1)) L.length * Mb))) :=
        R.mul_le_mul_left' (R.pw_nonneg hρ2 _) hmax
      have s3 := R.mul_le_mul_nonneg hρRR (R.mul_nonneg (R.mul_nonneg (R.ofQ_le (ofInt_nonneg 2)) (R.ofQ_le (ofInt_nonneg 2))) hMb0)
      refine R.le_trans s1 (R.le_trans (R.le_of_eqv ?_) (R.le_trans s2 (R.le_trans (R.le_of_eqv ?_)
        (R.le_trans s3 (R.le_of_eqv ?_)))))
      · refine R.eqv_trans (R.mul_respects (R.eqv_symm hP4) (R.eqv_refl _)) (R.eqv_trans ?_
          (R.mul_respects (R.eqv_refl _) (R.eqv_symm hsp)))
        exact RE.eqv [R.pw (R.ofQ (R1 * R1) * R.ofQ (R1 * R1)) L.length, R.pw (R.ofQ ρn * R.ofQ ρn) L.length,
          normSq (prodLin L' (ofR (R.ofQ 0))), Z] (e1 := .mul (.var 0) (.mul (.mul (.var 1) (.var 2)) (.var 3)))
          (e2 := .mul (.var 1) (.mul (.var 0) (.mul (.var 2) (.var 3)))) fun v => by qringc
      · exact RE.eqv [R.pw (R.ofQ ρn * R.ofQ ρn) L.length, R.pw (R.ofQ (R1 * R1)) L.length, Mb]
          (e1 := .mul (.var 0) (.mul (.mul (.const (mq 2)) (.const (mq 2))) (.mul (.var 1) (.var 2))))
          (e2 := .mul (.mul (.var 0) (.var 1)) (.mul (.mul (.const (mq 2)) (.const (mq 2))) (.var 2))) fun v => by qringc
      · exact R.mul_respects hP4 (R.eqv_refl _)
    have hmz := cancel_qmul hP4p key
    have h2 : R.Le (R.ofQ m0 * (R.ofQ (mq 2) * Z)) (R.ofQ m0 * (R.exp lam0 * R.exp lam0)) := by
      refine R.le_trans (R.le_of_eqv (RE.eqv [R.ofQ m0, Z] (e1 := .mul (.var 0) (.mul (.const (mq 2)) (.var 1)))
        (e2 := .mul (.const (mq 2)) (.mul (.var 0) (.var 1))) fun v => by qringc)) (R.le_trans
        (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) hmz) hlam)
    have h3 := cancel_qmul hm0p h2
    exact R.le_of_sq_le_ge1 (norm_nonneg _) hexp1 (R.le_trans hn2 h3)
  -- `|u b| ≤ q` for the samples and `|x b| ≤ δ ≤ q`
  have hnaR : ∀ a, a ∈ L → R.Le (R.ofQ (mq 2) * normSq a) (R.ofQ (na * na)) := fun a ha => two_ns_le (hnear a ha) hna
  have hub : ∀ j, j < 2 ^ m → ∀ b, b ∈ blI iR L ++ invL k L' hk' →
      R.Le (norm ((ofR (R.ofQ Rs) * pow (ωm m) j) * b)) (R.ofQ q) := by
    intro j _ b hb
    have hnu' : R.Le (norm (ofR (R.ofQ Rs) * pow (ωm m) j)) (R.ofQ nu) :=
      norm_le_of_ns hnu1 (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) (R.le_of_eqv (ns_ωpt m _ j)))
        (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const (mq 2)) (.mul (.const Rs) (.const Rs)))
          (e2 := .const (mq 2 * (Rs * Rs))) fun _ => Q.eqv_refl _)) (R.ofQ_le hnu)))
    rcases List.mem_append.mp hb with h | h
    · exact blI_forall (P := fun b => R.Le (norm ((ofR (R.ofQ Rs) * pow (ωm m) j) * b)) (R.ofQ q)) L
        (fun a ha => R.le_trans (norm_blI_le hiR0 hna1 hnu' (hnaR a ha)) (R.ofQ_le hqb)) b h
    · exact invL_forall (P := fun b => R.Le (norm ((ofR (R.ofQ Rs) * pow (ωm m) j) * b)) (R.ofQ q)) L' hk'
        (fun a ha ap => norm_div_le ap hc hq (hfar a ha) (R.le_of_eqv_of_le (R.mul_respects (R.eqv_refl _) (ns_ωpt m _ j)) hus)) b h
  have hxθ : R.Le (norm x) (R.ofQ (θ * Rs)) := R.le_trans hx (R.le_of_eqv (ofQ_sqR' θ Rs))
  have hxδ : ∀ b, b ∈ blI iR L → R.Le (norm (x * b)) (R.ofQ δ) := fun b hb =>
    blI_forall (P := fun b => R.Le (norm (x * b)) (R.ofQ δ)) L
      (fun a ha => R.le_trans (norm_blI_le hiR0 hna1 hxθ (hnaR a ha)) (R.ofQ_le hδ)) b hb
  have hxb : ∀ b, b ∈ blI iR L ++ invL k L' hk' → R.Le (norm (x * b)) (R.ofQ q) := fun b hb => by
    rcases List.mem_append.mp hb with h | h
    · exact R.le_trans (hxδ b h) (R.ofQ_le hδq)
    · exact invL_forall (P := fun b => R.Le (norm (x * b)) (R.ofQ q)) L' hk'
        (fun a ha ap => norm_div_le ap hc hq (hfar a ha) hxs) b h
  have hε' : R.Le (R.pw (R.ofQ 1 + R.ofQ (lεQ mq_ q K)) (blI iR L ++ invL k L' hk').length + -R.ofQ 1)
      (R.ofQ (invSucc 1)) := by
    rw [List.length_append, blI_length, invL_length]; exact hε
  have bl := borel_low hq0 hqm hε' hK hRs0 hθ0 hθ hub hxb hl0 hs hx
  have hb0 : R.Le (R.ofQ 0) (R.ofQ (invSucc 3) * R.exp (-((R.ofQ (mq 4) * (lam0 + R.ofQ 2)) * R.ofQ (mq (nθ + 1))))) :=
    R.mul_nonneg (R.ofQ_le (invSucc_nonneg 3)) (R.exp_nonneg _)
  -- `½ b² ≤ |Π_B x|² = |Π_near(1 − x ā/R²)|² |Π_far(1 − x/b)|² ≤ D^{|L|} |Π_far(1 − x/b)|²`
  have hbx := R.le_trans (R.mul_le_mul_left' (R.ofQ_le (invSucc_nonneg 1)) (rmul_le2 bl bl (norm_nonneg _) hb0))
    (normSq_ge_half _)
  have hδ0 : Q.Le 0 δ := Q.le_trans (Q.mul_nonneg (Q.mul_nonneg hθ0 hRs0)
    (Q.mul_nonneg (Q.le_trans (by unfold Q.Le; decide) hna1) hiR0)) hδ
  have hDx : R.Le (normSq (prodL (blI iR L ++ invL k L' hk') x))
      (R.pw (R.ofQ D) L.length * normSq (prodL (invL k L' hk') x)) := by
    refine R.le_of_eqv_of_le (R.eqv_trans (normSq_respects (prodL_append x _ _)) (normSq_mul _ _)) ?_
    have hp1 := prodL_ns_le hδ0 hD (blI iR L) hxδ
    rw [blI_length] at hp1
    exact R.mul_le_mul_nonneg hp1 (normSq_nn _)
  have hfx := ns_far_split hk' x
  have hpx : R.Eqv (normSq (peval p x)) (normSq (prodLin L x) *
      (normSq (prodLin L' (ofR (R.ofQ 0))) * normSq (prodL (invL k L' hk') x))) :=
    R.eqv_trans (normSq_respects (hp x)) (R.eqv_trans (normSq_mul _ _) (R.mul_respects (R.eqv_refl _) hfx))
  have hm0n : R.Le (R.ofQ 0) (R.ofQ m0) := R.ofQ_le (qle_of_pos hm0p)
  have hrhs : R.Le (R.ofQ m0 * (R.ofQ (invSucc 1) *
      ((R.ofQ (invSucc 3) * R.exp (-((R.ofQ (mq 4) * (lam0 + R.ofQ 2)) * R.ofQ (mq (nθ + 1))))) *
       (R.ofQ (invSucc 3) * R.exp (-((R.ofQ (mq 4) * (lam0 + R.ofQ 2)) * R.ofQ (mq (nθ + 1))))))))
      ((R.pw (R.ofQ ρn * R.ofQ ρn) L.length * normSq (prodLin L' (ofR (R.ofQ 0)))) *
        (R.pw (R.ofQ D) L.length * normSq (prodL (invL k L' hk') x))) :=
    rmul_le2 h0 (R.le_trans hbx hDx) (R.le_trans hm0n h0)
      (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1)) (R.mul_nonneg hb0 hb0))
  refine R.le_trans (rmul_le2 hLx hrhs (normSq_nn _) (R.mul_nonneg hm0n
    (R.mul_nonneg (R.ofQ_le (invSucc_nonneg 1)) (R.mul_nonneg hb0 hb0)))) (R.le_of_eqv ?_)
  refine R.eqv_trans ?_ (R.mul_respects (R.eqv_symm (R.pw_mul _ _ _)) (R.eqv_symm hpx))
  exact RE.eqv [normSq (prodLin L x), R.pw (R.ofQ ρn * R.ofQ ρn) L.length, normSq (prodLin L' (ofR (R.ofQ 0))),
    R.pw (R.ofQ D) L.length, normSq (prodL (invL k L' hk') x)]
    (e1 := .mul (.var 0) (.mul (.mul (.var 1) (.var 2)) (.mul (.var 3) (.var 4))))
    (e2 := .mul (.mul (.var 1) (.var 3)) (.mul (.var 0) (.mul (.var 2) (.var 4)))) fun v => by qringc

theorem filter_len_add {α : Type} (f : α → Bool) : ∀ l : List α,
    (l.filter f).length + (l.filter (fun a => !f a)).length = l.length
  | [] => rfl
  | a :: l => by
    have ih := filter_len_add f l
    unfold List.filter
    cases h : f a
    · show (l.filter f).length + ((l.filter (fun a => !f a)).length + 1) = l.length + 1; omega
    · show (l.filter f).length + 1 + (l.filter (fun a => !f a)).length = l.length + 1; omega

/-- **`Cx.poly_pt_exact4` with Blaschke factors** (`Cx.poly_low4B`): the `λ` inequality is `8 M_b ≤ m₀ e^{2λ₀}`, the
  conclusion carries `(ρ² D)^B`. -/
theorem poly_pt_exact4B {p : List Cx} {n m K nθ mq_ k N B : Nat} (hlen : p.length = n + 1)
    (hlead : Eqv (pcoef p n) (ofR (R.ofQ 1))) (hM : n + 1 ≤ 2 ^ m)
    {τ R1 ρn Rs q θ c m0 iR na nu δ D : Q} (hR1 : 0 < R1.num) (hρn : 0 < ρn.num) (hρR : R.Le (R.ofQ ρn) (R.ofQ R1))
    (hρ1 : R.Le (R.ofQ 1) (R.ofQ ρn * R.ofQ ρn))
    (hτ : R.Le (R.ofQ τ + R.ofQ (invSucc N)) (R.ofQ ρn * R.ofQ ρn)) (hτc : R.Le (R.ofQ c) (R.ofQ τ + -R.ofQ (invSucc N)))
    (hiR : Q.Eqv (R1 * R1 * iR) 1) (hiR0 : Q.Le 0 iR)
    (hRs0 : Q.Le 0 Rs) (hRsR : R.Le (R.ofQ (mq 2) * R.ofQ (mq 2) * (R.ofQ Rs * R.ofQ Rs)) (R.ofQ R1 * R.ofQ R1))
    (hc : 0 < c.num) (hq : 0 < q.num) (hck : R.Le (R.ofQ (invSucc k)) (R.ofQ c)) (hm0p : 0 < m0.num)
    {Mb : R} (hMb0 : R.Le (R.ofQ 0) Mb) (hMb : ∀ j, j < 2 ^ m → R.Le (normSq (peval p (ofR (R.ofQ R1) * pow (ωm m) j))) Mb)
    (hm0 : R.Le (R.ofQ m0) (normSq (peval p (ofR (R.ofQ 0)))))
    (hB : R.Lt (R.pw (R.ofQ ρn * R.ofQ ρn) (B + 1) * (R.pw (R.ofQ R1 * R.ofQ R1) (B + 1) * Mb))
      (R.pw (R.ofQ R1 * R.ofQ R1 * (R.ofQ R1 * R.ofQ R1)) (B + 1) * R.ofQ m0))
    (hq0 : Q.Le 0 q) (hqm : R.Le (R.ofQ q + R.ofQ (invSucc mq_)) (R.ofQ 1))
    (hε : R.Le (R.pw (R.ofQ 1 + R.ofQ (lεQ mq_ q K)) n + -R.ofQ 1) (R.ofQ (invSucc 1)))
    (hK : 2 * K < 2 ^ m) (hθ0 : Q.Le 0 θ) (hθ : R.Le (R.ofQ θ + R.ofQ (invSucc nθ)) (R.ofQ 1))
    (hus : R.Le (R.ofQ (mq 2) * (R.ofQ Rs * R.ofQ Rs)) (R.ofQ q * R.ofQ q * R.ofQ c))
    (hna1 : Q.Le 1 na) (hna : Q.Le (mq 2 * (ρn * ρn)) (na * na)) (hnu1 : Q.Le 1 nu)
    (hnu : Q.Le (mq 2 * (Rs * Rs)) (nu * nu)) (hqb : Q.Le (nu * (na * iR)) q)
    (hδ : Q.Le (θ * Rs * (na * iR)) δ) (hδq : Q.Le δ q) (hD : Q.Le ((1 + δ) * (1 + δ)) D) (hD1 : Q.Le 1 D)
    {lam0 : R} (hl0 : R.Le (R.ofQ 0) lam0)
    (hlam : R.Le (R.ofQ (mq 2) * (R.ofQ (mq 2) * R.ofQ (mq 2) * Mb)) (R.ofQ m0 * (R.exp lam0 * R.exp lam0))) :
    ((pfactor n p hlen hlead).1.filter (nearB N τ)).length ≤ B ∧
    ∀ x : Cx, R.Le (norm x) (R.ofQ θ * R.ofQ Rs) → R.Le (R.ofQ (mq 2) * normSq x) (R.ofQ q * R.ofQ q * R.ofQ c) →
      R.Le (normSq (prodLin ((pfactor n p hlen hlead).1.filter (nearB N τ)) x) *
          (R.ofQ m0 * (R.ofQ (invSucc 1) *
          ((R.ofQ (invSucc 3) * R.exp (-((R.ofQ (mq 4) * (lam0 + R.ofQ 2)) * R.ofQ (mq (nθ + 1))))) *
           (R.ofQ (invSucc 3) * R.exp (-((R.ofQ (mq 4) * (lam0 + R.ofQ 2)) * R.ofQ (mq (nθ + 1)))))))))
        (R.pw (R.ofQ ρn * R.ofQ ρn * R.ofQ D) B * normSq (peval p x)) := by
  have hz := (pfactor n p hlen hlead).2.1
  have hp : ∀ x, Eqv (peval p x) (prodLin ((pfactor n p hlen hlead).1.filter (nearB N τ)) x *
      prodLin ((pfactor n p hlen hlead).1.filter (fun a => !nearB N τ a)) x) := fun x =>
    eqv_trans ((pfactor n p hlen hlead).2.2 x) (prodLin_filter _ x _)
  have hnear : ∀ a, a ∈ (pfactor n p hlen hlead).1.filter (nearB N τ) → R.Le (normSq a) (R.ofQ ρn * R.ofQ ρn) :=
    fun a ha => near_bd hτ (mem_of_mem_filter ha).2
  have hfar : ∀ a, a ∈ (pfactor n p hlen hlead).1.filter (fun a => !nearB N τ a) → R.Le (R.ofQ c) (normSq a) :=
    fun a ha => far_bd hτc (mem_of_mem_filter ha).2
  have hcount := jensen_circ_count hlen hlead hM hMb0 hMb (R.mul_self_nonneg _) hm0 hB List.filter_sublist hnear
  have hsum := filter_len_add (nearB N τ) (pfactor n p hlen hlead).1
  refine ⟨hcount, fun x hx hxs => ?_⟩
  generalize hLd : (pfactor n p hlen hlead).1.filter (nearB N τ) = L at *
  generalize hL'd : (pfactor n p hlen hlead).1.filter (fun a => !nearB N τ a) = L' at *
  obtain ⟨d, hd⟩ : ∃ d, B = L.length + d := ⟨B - L.length, by omega⟩
  have hn : L.length + L'.length = n := by omega
  have hε' : R.Le (R.pw (R.ofQ 1 + R.ofQ (lεQ mq_ q K)) (L.length + L'.length) + -R.ofQ 1) (R.ofQ (invSucc 1)) := by
    rw [hn]; exact hε
  have pl := poly_low4B (m := m) (K := K) (nθ := nθ) (mq_ := mq_) (k := k) (by omega) hp hR1 hρR
    (qle_of_pos hρn) hiR hiR0 hRs0 hRsR hc hq hck hm0p hnear hfar hMb0 hMb hm0 hq0 hqm hε' hK hθ0 hθ hus hna1 hna hnu1
    hnu hqb hδ hδq hD hl0 hlam hx hxs (R.le_refl (normSq (prodLin L x)))
  have h1 : R.Le (R.ofQ 1) (R.ofQ ρn * R.ofQ ρn * R.ofQ D) :=
    R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .mul (.const 1) (.const 1)) fun v => by
      first | qr2 | qrh2 | qringc)) (rmul_le2 hρ1 (R.ofQ_le hD1) (R.le_trans (R.ofQ_le (by unfold Q.Le; decide)) hρ1)
        (R.ofQ_le (by unfold Q.Le; decide)))
  rw [hd]
  exact R.le_trans pl (R.mul_le_mul_nonneg (R.pw_mono_exp h1 L.length d) (normSq_nn _))

end Cx

end TDLean.Constructive

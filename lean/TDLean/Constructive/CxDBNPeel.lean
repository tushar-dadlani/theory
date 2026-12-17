/-
  TDLean.Constructive.CxDBNPeel -- **W1222: peeling roots — the inner factor of a real polynomial is real**
  (de Bruijn plan, Part D, step 4).

  A real monic polynomial `m = Π_{L}(x − a)` is split by any Boolean test `f` into `Π_{Li} · Π_{Lo}`. If every
  conjugated inner root is apart from every outer root, then `Π_{Li}` is real. The proof peels the roots of
  `conj Li` one at a time (no decision about which roots are real, no matching of a root with its conjugate):
  * `Cx.dbpM` (product of coefficient lists), `Cx.dbpM_eval`;
  * `Cx.dbp_zero_of_mul`: `A·C = 0` with `|C|² ≥ 1/(k+1)` gives `A = 0`;
  * **`Cx.dbp_cancel`**: `h(y)·(y − b) = 0` for all `y` gives `h = 0` everywhere (a point apart from `b` near any
    `x`, by the parallelogram law and cotransitivity; `peval_lip`);
  * **`Cx.dbp_peel`**: `p` monic of degree `|B|`, `p·c = Π_B · d`, `c(b)` apart from `0` on `B` ⇒ `p = Π_B`;
  * **`Cx.dbp_real`**: the inner factor `plin (L.filter f)` of a real monic polynomial is real.

  Algebra of polynomials only. Nothing here concerns `ζ`; RH is open. Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxDBNRoots
import TDLean.Constructive.CxPigeon
import TDLean.Constructive.CxPolyBd
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## Products of coefficient lists -/

/-- The product of two coefficient lists. -/
def dbpM : List Cx → List Cx → List Cx
  | [], _ => []
  | a :: p, q => padd (pscale a q) (ofR (R.ofQ 0) :: dbpM p q)

theorem dbpM_eval (q : List Cx) (x : Cx) : ∀ p, Eqv (peval (dbpM p q) x) (peval p x * peval q x)
  | [] => CE.eqv [peval q x] (e1 := .const 0) (e2 := .mul (.const 0) (.var 0)) (fun v => by dbc) (fun v => by dbc)
  | a :: p => by
    have ih := dbpM_eval q x p
    refine eqv_trans (peval_padd _ _ x) (eqv_trans (add_respects (peval_pscale a q x)
      (show Eqv (ofR (R.ofQ 0) + x * peval (dbpM p q) x) _ from add_respects (eqv_refl _)
        (mul_respects (eqv_refl x) ih))) ?_)
    exact CE.eqv [a, peval q x, x, peval p x]
      (e1 := .add (.mul (.var 0) (.var 1)) (.add (.const 0) (.mul (.var 2) (.mul (.var 3) (.var 1)))))
      (e2 := .mul (.add (.var 0) (.mul (.var 2) (.var 3))) (.var 1)) (fun v => by dbc) (fun v => by dbc)

/-! ## Cancelling a factor -/

theorem dbp_nsq0 : R.Eqv (normSq (ofR (R.ofQ 0))) (R.ofQ 0) :=
  RE.eqv [] (e1 := .add (.mul (.const 0) (.const 0)) (.mul (.const 0) (.const 0))) (e2 := .const 0) fun v => by dbq

/-- `A·C = 0` and `|C|² ≥ 1/(k+1)` give `A = 0`. -/
theorem dbp_zero_of_mul {A C : Cx} {k : Nat} (hC : R.Le (R.ofQ (invSucc k)) (normSq C))
    (h : Eqv (A * C) (ofR (R.ofQ 0))) : Eqv A (ofR (R.ofQ 0)) := by
  have e1 : R.Eqv (normSq A * normSq C) (R.ofQ 0) :=
    R.eqv_trans (R.eqv_symm (normSq_mul A C)) (R.eqv_trans (normSq_respectsL h) dbp_nsq0)
  have h2 : R.Le (normSq A * R.ofQ (invSucc k)) (R.ofQ 0) :=
    R.le_of_le_of_eqv (R.mul_le_mul_left' (normSq_nn A) hC) e1
  have h3 : R.Le (normSq A) (R.ofQ 0) := by
    have h4 := R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg (k + 1 : Nat))) h2
    refine R.le_trans (R.le_of_eqv ?_) (R.le_trans h4 (R.le_of_eqv ?_))
    · exact RE.eqv [normSq A] (e1 := .var 0) (e2 := .mul (.const (mq (k + 1))) (.mul (.var 0) (.const (invSucc k))))
        fun v => by dbq
    · exact RE.eqv [] (e1 := .mul (.const (mq (k + 1))) (.const 0)) (e2 := .const 0) fun v => by dbq
  exact eqv_zero_of_normSq (R.le_antisymm h3 (normSq_nn A))

/-- The parallelogram law with a real shift. -/
theorem dbp_par (w : Cx) (e : Q) :
    R.Eqv (normSq (w + ofR (R.ofQ e)) + normSq (w + -ofR (R.ofQ e)))
      (R.ofQ (mq 2) * normSq w + R.ofQ (mq 2 * (e * e))) :=
  RE.eqv [w.re, w.im]
    (e1 := .add (.add (.mul (.add (.var 0) (.const e)) (.add (.var 0) (.const e)))
        (.mul (.add (.var 1) (.const 0)) (.add (.var 1) (.const 0))))
      (.add (.mul (.add (.var 0) (.neg (.const e))) (.add (.var 0) (.neg (.const e))))
        (.mul (.add (.var 1) (.neg (.const 0))) (.add (.var 1) (.neg (.const 0))))))
    (e2 := .add (.mul (.const (mq 2)) (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))))
      (.const (mq 2 * (e * e)))) fun v => by dbq

/-- One good point `y` near `x` bounds `|h(x)|`. -/
theorem dbp_near {h : List Cx} {b x y : Cx} {k c : Nat}
    (H : ∀ y, Eqv (peval h y * (y + -b)) (ofR (R.ofQ 0)))
    (hy : R.Le (norm y) (norm x + R.ofQ 1)) (hxy : R.Le (norm (x + -y)) (R.ofQ (invSucc k)))
    (hg : R.Le (R.ofQ (invSucc c)) (normSq (y + -b))) :
    R.Le (norm (peval h x)) (R.ofQ 0 + R.ofQ (ofInt ((R.bound (Lp h (norm x + R.ofQ 1)) : Nat) : Int) * invSucc k)) := by
  have hρ : R.Le (R.ofQ 0) (norm x + R.ofQ 1) := R.add_nonneg' (norm_nonneg x) (R.ofQ_le (by decide))
  have hx : R.Le (norm x) (norm x + R.ofQ 1) :=
    R.le_of_eqv_of_le (RE.eqv [norm x] (e1 := .var 0) (e2 := .add (.var 0) (.const 0)) fun v => by dbq)
      (R.add_le_add (R.le_refl _) (R.ofQ_le (by decide)))
  have hy0 := dbp_zero_of_mul hg (H y)
  have hl := peval_lip hρ h x y hx hy
  have hL : R.Le (Lp h (norm x + R.ofQ 1)) (R.ofQ (mq (R.bound (Lp h (norm x + R.ofQ 1))))) :=
    R.le_trans (R.le_abs_self' _) (R.abs_le_bound _)
  have e1 : R.Eqv (norm (peval h x + -peval h y)) (norm (peval h x)) := by
    refine norm_respects (eqv_trans (add_respects (eqv_refl _) (show Eqv (-peval h y) (-ofR (R.ofQ 0)) from
      ⟨R.neg_respects hy0.1, R.neg_respects hy0.2⟩)) ?_)
    exact CE.eqv [peval h x] (e1 := .add (.var 0) (.neg (.const 0))) (e2 := .var 0) (fun v => by dbc) (fun v => by dbc)
  refine R.le_of_eqv_of_le (R.eqv_symm e1) (R.le_trans hl (R.le_trans (rmul_le2 hL hxy
    (R.le_trans (Lp_nonneg hρ h) hL) (norm_nonneg _)) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .mul (.const (mq (R.bound (Lp h (norm x + R.ofQ 1))))) (.const (invSucc k)))
    (e2 := .add (.const 0) (.mul (.const (ofInt ((R.bound (Lp h (norm x + R.ofQ 1)) : Nat) : Int))) (.const (invSucc k))))
    fun v => by dbq

theorem dbp_nshift (k : Nat) : R.Eqv (norm (ofR (R.ofQ (invSucc k)))) (R.ofQ (invSucc k)) :=
  norm_ofRq (invSucc_nonneg k)

/-- **Cancelling `(y − b)`**: `h(y)·(y − b) = 0` for every `y` gives `h(x) = 0` for every `x`. -/
theorem dbp_cancel (h : List Cx) (b : Cx) (H : ∀ y, Eqv (peval h y * (y + -b)) (ofR (R.ofQ 0))) (x : Cx) :
    Eqv (peval h x) (ofR (R.ofQ 0)) := by
  refine eqv_zero_of_norm (R.le_of_le_add_small (c := R.bound (Lp h (norm x + R.ofQ 1))) fun k => ?_)
  have hη1 : R.Le (R.ofQ (invSucc k)) (R.ofQ 1) := R.ofQ_le (invSucc_le_one k)
  have hn := dbp_nshift k
  -- the two candidate points
  have hy1 : R.Le (norm (x + ofR (R.ofQ (invSucc k)))) (norm x + R.ofQ 1) :=
    R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_refl _) (R.le_of_eqv_of_le hn hη1))
  have hy2 : R.Le (norm (x + -ofR (R.ofQ (invSucc k)))) (norm x + R.ofQ 1) :=
    R.le_trans (norm_add_le _ _) (R.add_le_add (R.le_refl _) (R.le_of_eqv_of_le (R.eqv_trans (norm_neg _) hn) hη1))
  have hd1 : R.Le (norm (x + -(x + ofR (R.ofQ (invSucc k))))) (R.ofQ (invSucc k)) := by
    refine R.le_of_eqv_of_le (R.eqv_trans (norm_respects ?_) (R.eqv_trans (norm_neg _) hn)) (R.le_refl _)
    exact CE.eqv [x, ofR (R.ofQ (invSucc k))] (e1 := .add (.var 0) (.neg (.add (.var 0) (.var 1))))
      (e2 := .neg (.var 1)) (fun v => by dbc) (fun v => by dbc)
  have hd2 : R.Le (norm (x + -(x + -ofR (R.ofQ (invSucc k))))) (R.ofQ (invSucc k)) := by
    refine R.le_of_eqv_of_le (R.eqv_trans (norm_respects ?_) hn) (R.le_refl _)
    exact CE.eqv [x, ofR (R.ofQ (invSucc k))] (e1 := .add (.var 0) (.neg (.add (.var 0) (.neg (.var 1)))))
      (e2 := .var 1) (fun v => by dbc) (fun v => by dbc)
  -- one of them is apart from `b`
  have ep1 : Eqv (x + ofR (R.ofQ (invSucc k)) + -b) ((x + -b) + ofR (R.ofQ (invSucc k))) :=
    CE.eqv [x, b, ofR (R.ofQ (invSucc k))] (e1 := .add (.add (.var 0) (.var 2)) (.neg (.var 1)))
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.var 2)) (fun v => by dbc) (fun v => by dbc)
  have ep2 : Eqv (x + -ofR (R.ofQ (invSucc k)) + -b) ((x + -b) + -ofR (R.ofQ (invSucc k))) :=
    CE.eqv [x, b, ofR (R.ofQ (invSucc k))] (e1 := .add (.add (.var 0) (.neg (.var 2))) (.neg (.var 1)))
      (e2 := .add (.add (.var 0) (.neg (.var 1))) (.neg (.var 2))) (fun v => by dbc) (fun v => by dbc)
  have hpar := dbp_par (x + -b) (invSucc k)
  have hsq : Q.Eqv (invSucc (k * k + k + k)) (invSucc k * invSucc k) := by
    unfold Q.Eqv invSucc; simp only [mul_num, mul_den]; push_cast; iring
  rcases (ltQ_margin (k * k + k + k)).cotrans (normSq (x + ofR (R.ofQ (invSucc k)) + -b)) with h1 | h1
  · exact dbp_near H hy1 hd1 (jg_le_of_lt h1)
  · refine dbp_near H hy2 hd2 (c := 2 * (k * k + k + k) + 1) ?_
    -- `|y₂ − b|² ≥ 2η² − |y₁ − b|² ≥ η²`
    have hs1 := R.le_of_le_of_eqv (jg_le_of_lt h1) (R.ofQ_eqv hsq)
    have hw := R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg 2)) (normSq_nn (x + -b))
    refine R.le_trans (R.ofQ_le ?_) (R.le_trans (R.le_of_eqv (RE.eqv []
      (e1 := .const (invSucc k * invSucc k)) (e2 := .add (.add (.const 0) (.const (mq 2 * (invSucc k * invSucc k))))
        (.neg (.const (invSucc k * invSucc k)))) fun v => by dbq)) ?_)
    · exact Q.le_trans (invSucc_anti (by omega)) (Q.le_of_eqv hsq)
    · have hs := R.add_le_add (R.add_le_add (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0)
        (e2 := .mul (.const (mq 2)) (.const 0)) fun v => by dbq)) hw) (R.le_refl (R.ofQ (mq 2 * (invSucc k * invSucc k)))))
        (R.neg_le_neg (R.le_trans (R.le_of_eqv (R.eqv_symm (normSq_respectsL ep1))) hs1))
      refine R.le_trans hs (R.le_of_eqv ?_)
      refine R.eqv_trans (R.add_respects (R.eqv_symm hpar) (R.eqv_refl _)) ?_
      refine R.eqv_trans ?_ (normSq_respectsL (eqv_symm ep2))
      exact RE.eqv [normSq ((x + -b) + ofR (R.ofQ (invSucc k))), normSq ((x + -b) + -ofR (R.ofQ (invSucc k)))]
        (e1 := .add (.add (.var 0) (.var 1)) (.neg (.var 0))) (e2 := .var 1) fun v => by dbq

/-! ## Peeling -/

theorem dbp_sub (A B : Cx) (h : Eqv (A + -(ofR (R.ofQ 1)) * B) (ofR (R.ofQ 0))) : Eqv A B :=
  eqv_trans (CE.eqv [A, B] (e1 := .var 0) (e2 := .add (.add (.var 0) (.mul (.neg (.const 1)) (.var 1))) (.var 1))
    (fun v => by dbc) (fun v => by dbc)) (eqv_trans (add_respects h (eqv_refl B))
      (CE.eqv [B] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) (fun v => by dbc) (fun v => by dbc)))

/-- **Peeling**: a monic `p` of degree `|B|` with `p·c = Π_B·d` and `c` apart from `0` on `B` is `Π_B`. -/
theorem dbp_peel : ∀ (B p c d : List Cx), p.length = B.length + 1 → Eqv (pcoef p B.length) (ofR (R.ofQ 1)) →
    (∀ x, Eqv (peval p x * peval c x) (prodLin B x * peval d x)) →
    (∀ b, b ∈ B → ∃ k, R.Le (R.ofQ (invSucc k)) (normSq (peval c b))) →
    ∀ x, Eqv (peval p x) (prodLin B x)
  | [], [a], _, _, _, hl, _, _, x => eqv_trans (fc3 a x) hl
  | [], [], _, _, h, _, _, _, _ => absurd h (by simp only [List.length_nil]; omega)
  | [], _ :: _ :: _, _, _, h, _, _, _, _ => absurd h (by simp only [List.length_cons, List.length_nil]; omega)
  | b :: B, p, c, d, hlen, hlead, hid, hap, x => by
    obtain ⟨k, hk⟩ := hap b List.mem_cons_self
    -- `p(b) = 0`
    have hpb : Eqv (peval p b) (ofR (R.ofQ 0)) := by
      refine dbp_zero_of_mul hk (eqv_trans (hid b) ?_)
      exact eqv_trans (mul_respects (prodLin_mem (b :: B) b List.mem_cons_self) (eqv_refl _))
        (CE.eqv [peval d b] (e1 := .mul (.const 0) (.var 0)) (e2 := .const 0) (fun v => by dbc) (fun v => by dbc))
    have hq : (pquo p b).length = B.length + 1 := by rw [pquo_length, hlen]; simp only [List.length_cons]; omega
    have hql : Eqv (pcoef (pquo p b) B.length) (ofR (R.ofQ 1)) :=
      eqv_trans (pquo_lead b p B.length (by rw [hlen]; simp only [List.length_cons])) hlead
    -- cancel `(x − b)`
    have hid' : ∀ x, Eqv (peval (pquo p b) x * peval c x) (prodLin B x * peval d x) := by
      intro x
      refine dbp_sub _ _ (eqv_trans (eqv_symm ?_) (dbp_cancel (padd (dbpM (pquo p b) c)
        (pscale (-(ofR (R.ofQ 1))) (dbpM (plin B) d))) b (fun y => ?_) x))
      · exact eqv_trans (peval_padd _ _ x) (add_respects (dbpM_eval c x _) (eqv_trans (peval_pscale _ _ x)
          (mul_respects (eqv_refl _) (eqv_trans (dbpM_eval d x _) (mul_respects (peval_plin B x) (eqv_refl _))))))
      · have ev : Eqv (peval (padd (dbpM (pquo p b) c) (pscale (-(ofR (R.ofQ 1))) (dbpM (plin B) d))) y)
            (peval (pquo p b) y * peval c y + -(ofR (R.ofQ 1)) * (prodLin B y * peval d y)) :=
          eqv_trans (peval_padd _ _ y) (add_respects (dbpM_eval c y _) (eqv_trans (peval_pscale _ _ y)
            (mul_respects (eqv_refl _) (eqv_trans (dbpM_eval d y _) (mul_respects (peval_plin B y) (eqv_refl _))))))
        refine eqv_trans (mul_respects ev (eqv_refl _)) ?_
        have e2 : Eqv ((peval (pquo p b) y * peval c y + -(ofR (R.ofQ 1)) * (prodLin B y * peval d y)) * (y + -b))
            (((y + -b) * peval (pquo p b) y) * peval c y + -(((y + -b) * prodLin B y) * peval d y)) :=
          CE.eqv [peval (pquo p b) y, peval c y, prodLin B y, peval d y, y, b]
            (e1 := .mul (.add (.mul (.var 0) (.var 1)) (.mul (.neg (.const 1)) (.mul (.var 2) (.var 3))))
              (.add (.var 4) (.neg (.var 5))))
            (e2 := .add (.mul (.mul (.add (.var 4) (.neg (.var 5))) (.var 0)) (.var 1))
              (.neg (.mul (.mul (.add (.var 4) (.neg (.var 5))) (.var 2)) (.var 3)))) (fun v => by dbc) (fun v => by dbc)
        refine eqv_trans e2 (eqv_trans (add_respects (mul_respects (eqv_symm (factor_thm hpb y)) (eqv_refl _))
          (eqv_refl _)) ?_)
        exact eqv_trans (add_respects (hid y) (eqv_refl _)) (sub_self_zero _)
    have ih := dbp_peel B (pquo p b) c d hq hql hid' (fun b' hb' => hap b' (List.mem_cons_of_mem _ hb')) x
    exact eqv_trans (factor_thm hpb x) (mul_respects (eqv_refl _) ih)

/-! ## The inner factor of a real polynomial is real -/

theorem dbp_prodLin_arg (L : List Cx) {x y : Cx} (h : Eqv x y) : Eqv (prodLin L x) (prodLin L y) :=
  eqv_trans (eqv_symm (peval_plin L x)) (eqv_trans (peval_respects_arg _ h) (peval_plin L y))

/-- **The inner factor is real.** `m` real monic with roots `L`; `f` splits `L`; every conjugated inner root is
  apart from every outer root (uniformly). Then `plin (L.filter f)` is real. -/
theorem dbp_real {m L : List Cx} (hM : ∀ x, Eqv (peval m x) (prodLin L x)) (hr : PReal m) (f : Cx → Bool)
    {k : Nat} (hgap : ∀ a o, a ∈ L.filter f → o ∈ L.filter (fun a => !f a) →
      R.Le (R.ofQ (invSucc k)) (normSq (conj a + -o))) :
    PReal (plin (L.filter f)) := by
  -- the factored identity `Π_{Li} Π_{Lo} = Π_{conj Li} Π_{conj Lo}`
  have hid : ∀ x, Eqv (peval (plin (L.filter f)) x * peval (plin (L.filter (fun a => !f a))) x)
      (prodLin ((L.filter f).map conj) x * peval (plin ((L.filter (fun a => !f a)).map conj)) x) := by
    intro x
    have l1 : Eqv (peval (plin (L.filter f)) x * peval (plin (L.filter (fun a => !f a))) x) (peval m x) :=
      eqv_trans (mul_respects (peval_plin _ x) (peval_plin _ x))
        (eqv_trans (eqv_symm (prodLin_filter f x L)) (eqv_symm (hM x)))
    have r1 : Eqv (prodLin ((L.filter f).map conj) x * peval (plin ((L.filter (fun a => !f a)).map conj)) x)
        (conj (prodLin (L.filter f) (conj x) * prodLin (L.filter (fun a => !f a)) (conj x))) :=
      eqv_trans (mul_respects (eqv_symm (prodLin_conj _ x)) (eqv_trans (peval_plin _ x)
        (eqv_symm (prodLin_conj _ x)))) (eqv_symm (conj_mul' _ _))
    have r2 : Eqv (conj (prodLin (L.filter f) (conj x) * prodLin (L.filter (fun a => !f a)) (conj x)))
        (peval m x) :=
      eqv_trans (dbn_conj_resp (eqv_trans (eqv_symm (prodLin_filter f (conj x) L)) (eqv_symm (hM (conj x)))))
        (eqv_trans (dbn_conj_resp (hr x)) (dbn_cc _))
    exact eqv_trans l1 (eqv_symm (eqv_trans r1 r2))
  have hap : ∀ b, b ∈ (L.filter f).map conj →
      ∃ j, R.Le (R.ofQ (invSucc j)) (normSq (peval (plin (L.filter (fun a => !f a))) b)) := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    exact ⟨_, R.le_of_le_of_eqv (prodLin_low _ fun o ho => hgap a o ha ho)
      (normSq_respectsL (eqv_symm (peval_plin _ _)))⟩
  have hlead : Eqv (pcoef (plin (L.filter f)) ((L.filter f).map conj).length) (ofR (R.ofQ 1)) := by
    rw [List.length_map]; exact dbr_plin_lead _
  have hpe := dbp_peel ((L.filter f).map conj) (plin (L.filter f)) _ _
    (by rw [dbr_plin_len, List.length_map]) hlead hid hap
  intro x
  refine eqv_trans (hpe (conj x)) (eqv_trans (eqv_symm (prodLin_conj _ (conj x))) (dbn_conj_resp ?_))
  exact eqv_trans (dbp_prodLin_arg _ (dbn_cc x)) (eqv_symm (peval_plin _ x))

end Cx

end TDLean.Constructive

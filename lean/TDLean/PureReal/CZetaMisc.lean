/-
  TDLean.PureReal.CZetaMisc -- **H45: bounds for `ζ`, `ζ'`, `η'`, uniqueness of inverses and derivatives, finite real
  sums, with no axioms at all** (the parts of `TDLean.Constructive.CxLogSieve`, `ThreeFourOne`, `CxZeta341`,
  `CxLogDeriv`, `CxZetaLine`, `CxZetaNear`, `VonMangoldt`, `CxLambdaSeries`, `CxRHalf`, `CxZetaDerivAgree`, `CxZetaHolo`,
  `CxZetaApart`, `CxZetaLip`, `CxZeroFree`, `CxNewmanG`, `CxNewmanGlobal`, `CxNewmanEst`, `CxNewmanConv`, `CxPNTPi` the RH
  chain uses).

  * `log (n+1) ≤ n` (`R.lnat_le_nat`); finite real sums `R.fsum` (nonnegativity, congruence, constant factors).
  * Bounds of generic Dirichlet sums and their limits (`C.dsum_n1_le`, `C.dlim_n1_le`), of `η'` (`C.etaD_n1_le`), of
    `ζ = 1/(s−1) + η` and `ζ'` away from `1` (`C.zetaC_n1_le`, `C.zetaCD_n1_le`); `|z|² ≤ (n1 z)²` (`C.normSq_le_sq`).
  * **Inverses are unique** (`C.inv_unique`, so `1/z` respects equality, `C.inv_resp`, and `ζ` does, `C.zetaC_resp`);
    **derivatives are unique** in the core form (`C.deriv_unique_core`).
  * Small real facts: `|x − x_N| ≤ 1/(N+1)` (`R.abs_sub_seq`), `|x| = −x` for `x ≤ 0` (`R.abs_of_nonpos'`),
    `e ≤ eN1` (`C.e_le`).
  The constructive `Cx.norm_ofR_mul` is the tower's `C.n1_ofR_mul_eqv` (CCauchy).

  Guards: `TDLean/Audit/PureRealWave85.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.CEuler
import TDLean.PureReal.CTermwise

namespace TDLean.PureReal

open Q (invSucc)
open R (qn)

/-- `log (n+1) ≤ n`. -/
theorem R.lnat_le_nat (n : Nat) : R.Le (R.lnat n) (R.ofQ (qn n)) :=
  R.le_of_exp_le (R.le_of_eqv_of_le (R.exp_lnat n) (R.le_of_eqv_of_le (RE.eqv [] (e1 := .const (qn (n + 1)))
    (e2 := .add (.const 1) (.const (qn n))) fun _ => show Q.Eqv (qn (n + 1)) (1 + qn n) by pring)
    (R.one_add_le_exp (R.ofQ_le (Q.ofNat_nonneg n)))))

theorem R.add_nonneg' {x y : R} (hx : R.Le (R.ofQ 0) x) (hy : R.Le (R.ofQ 0) y) : R.Le (R.ofQ 0) (x + y) :=
  R.le_of_eqv_of_le (RE.eqv [] (e1 := .const 0) (e2 := .add (.const 0) (.const 0)) fun _ => show Q.Eqv 0 (0 + 0) by decide)
    (R.add_le_add hx hy)

theorem R.zero_add0 (x : R) : R.Eqv (R.ofQ 0 + x) x :=
  RE.eqv [x] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by
    show Q.Eqv (0 + v 0) (v 0)
    generalize v 0 = a; pring

theorem R.add_zero0 (x : R) : R.Eqv (x + R.ofQ 0) x :=
  RE.eqv [x] (e1 := .add (.var 0) (.const 0)) (e2 := .var 0) fun v => by
    show Q.Eqv (v 0 + 0) (v 0)
    generalize v 0 = a; pring

theorem R.r4 (A B Cc D : R) : R.Eqv ((A + B) + (Cc + D)) ((A + Cc) + (B + D)) :=
  RE.eqv [A, B, Cc, D] (e1 := .add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3)))
    (e2 := .add (.add (.var 0) (.var 2)) (.add (.var 1) (.var 3))) fun v => by
    show Q.Eqv (v 0 + v 1 + (v 2 + v 3)) (v 0 + v 2 + (v 1 + v 3))
    generalize v 0 = a; generalize v 1 = b; generalize v 2 = c; generalize v 3 = d; pring

/-- `Σ_{i < n} f i` for real terms. -/
def R.fsum (f : Nat → R) : Nat → R
  | 0 => R.ofQ 0
  | n + 1 => R.fsum f n + f n

theorem R.fsum_nonneg {f : Nat → R} (h : ∀ i, R.Le (R.ofQ 0) (f i)) : ∀ n, R.Le (R.ofQ 0) (R.fsum f n)
  | 0 => R.le_refl _
  | n + 1 => R.le_of_eqv_of_le (R.eqv_symm (R.zero_add0 _)) (R.add_le_add (R.fsum_nonneg h n) (h n))

theorem R.fsum_congr {f g : Nat → R} {n : Nat} (h : ∀ i, i < n → R.Eqv (f i) (g i)) :
    ∀ m, m ≤ n → R.Eqv (R.fsum f m) (R.fsum g m)
  | 0, _ => R.eqv_refl _
  | m + 1, hm => R.add_respects (R.fsum_congr h m (Nat.le_of_succ_le hm)) (h m hm)

theorem R.fsum_smul (c : R) (f : Nat → R) : ∀ n, R.Eqv (c * R.fsum f n) (R.fsum (fun i => c * f i) n)
  | 0 => RE.eqv [c] (e1 := .mul (.var 0) (.const 0)) (e2 := .const 0) fun v => by
      show Q.Eqv (v 0 * 0) 0
      generalize v 0 = a; pring
  | n + 1 => R.eqv_trans (RE.eqv [c, R.fsum f n, f n] (e1 := .mul (.var 0) (.add (.var 1) (.var 2)))
      (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))) fun v => by
        show Q.Eqv (v 0 * (v 1 + v 2)) (v 0 * v 1 + v 0 * v 2)
        generalize v 0 = a; generalize v 1 = b; generalize v 2 = d; pring)
      (R.add_respects (R.fsum_smul c f n) (R.eqv_refl _))

/-- `|x − x_N| ≤ 1/(N+1)`. -/
theorem R.abs_sub_seq (x : R) (N : Nat) : R.Le (R.abs (x + -R.ofQ (x.seq N))) (R.ofQ (invSucc N)) := R.near_seq x N

theorem R.neg_le_of_abs_le {x : R} {c : Q} (h : R.Le (R.abs x) (R.ofQ c)) : R.Le (R.ofQ (-c)) x :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-c)) (e2 := .neg (.const c)) fun _ => Q.eqv_refl' _))
    (R.le_trans (R.neg_le_neg (R.le_trans (R.le_trans (R.le_abs_self' (-x)) (R.le_of_eqv (R.abs_neg_eqv x))) h))
      (R.le_of_eqv (RE.eqv [x] (e1 := .neg (.neg (.var 0))) (e2 := .var 0) fun v => by
        show Q.Eqv (-(-v 0)) (v 0)
        generalize v 0 = a; pring)))

/-- `|x| = −x` for `x ≤ 0`. -/
theorem R.abs_of_nonpos' {x : R} (hx : R.Le x (R.ofQ 0)) : R.Eqv (R.abs x) (-x) :=
  R.eqv_trans (R.eqv_symm (R.abs_neg_eqv x)) (R.abs_of_nonneg' (R.le_trans (R.le_of_eqv (R.eqv_symm R.neg_zero_eqv'))
    (R.neg_le_neg hx)))

namespace C

def addback_algL : CE := (.var 0)
def addback_algR : CE := (.add (.add (.var 0) (.neg (.var 1))) (.var 1))

theorem addback_alg (w s : C) : Eqv w ((w + (-s)) + s) := by
  have e : Eqv (addback_algL.toC [w, s]) (addback_algR.toC [w, s]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def uniq_algL : CE := (.add (.var 0) (.neg (.var 1)))
def uniq_algR : CE := (.add (.mul (.var 0) (.add (.ofQ 1) (.neg (.mul (.var 2) (.var 1))))) (.mul (.var 1) (.add (.mul (.var 2) (.var 0)) (.neg (.ofQ 1)))))

theorem uniq_alg (u v z : C) : Eqv (u + (-v)) ((u * ((ofR (R.ofQ 1)) + (-((z * v))))) + (v * ((z * u) + (-(ofR (R.ofQ 1)))))) := by
  have e : Eqv (uniq_algL.toC [u, v, z]) (uniq_algR.toC [u, v, z]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def du_algL : CE := (.mul (.add (.var 4) (.neg (.var 5))) (.var 6))
def du_algR : CE := (.add (.add (.neg (.add (.add (.var 1) (.neg (.var 0))) (.neg (.mul (.var 4) (.var 6))))) (.add (.add (.var 3) (.neg (.var 2))) (.neg (.mul (.var 5) (.var 6))))) (.add (.add (.var 1) (.neg (.var 3))) (.neg (.add (.var 0) (.neg (.var 2))))))

theorem du_alg (A0 A1 B0 B1 F G h : C) : Eqv ((F + (-G)) * h) (((-(((A1 + (-A0)) + (-((F * h)))))) + ((B1 + (-B0)) + (-((G * h))))) + ((A1 + (-B1)) + (-((A0 + (-B0)))))) := by
  have e : Eqv (du_algL.toC [A0, A1, B0, B1, F, G, h]) (du_algR.toC [A0, A1, B0, B1, F, G, h]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e

def ds_algL : CE := (.add (.add (.var 0) (.var 1)) (.neg (.add (.var 2) (.var 3))))
def ds_algR : CE := (.add (.add (.var 0) (.neg (.var 2))) (.add (.var 1) (.neg (.var 3))))

theorem ds_alg (A a B b : C) : Eqv ((A + a) + (-((B + b)))) ((A + (-B)) + (a + (-b))) := by
  have e : Eqv (ds_algL.toC [A, a, B, b]) (ds_algR.toC [A, a, B, b]) := CE.eqvQ _ (by decide +kernel) (by decide +kernel)
  exact e


theorem normSq_nonneg (z : C) : R.Le (R.ofQ 0) (normSq z) := R.add_nonneg' (R.sq_nonneg _) (R.sq_nonneg _)

theorem mq_add (a b : Nat) : R.Eqv (R.ofQ (qn a) + R.ofQ (qn b)) (R.ofQ (qn (a + b))) :=
  R.eqv_trans R.ofQ_add (R.ofQ_eqv (show Q.Eqv (qn a + qn b) (qn (a + b)) by pring))

theorem mq_succ_eqv (a : Nat) : R.Eqv (R.ofQ (qn (a + 1))) (R.ofQ (qn a) + R.ofQ 1) :=
  R.eqv_trans (R.ofQ_eqv (show Q.Eqv (qn (a + 1)) (qn a + 1) by pring)) (R.eqv_symm R.ofQ_add)

theorem le_mq_sum {x y : R} {A B : Nat} (hx : R.Le x (R.ofQ (qn A))) (hy : R.Le y (R.ofQ (qn B))) :
    R.Le (x + y) (R.ofQ (qn (A + B))) := R.le_of_le_of_eqv (R.add_le_add hx hy) (mq_add A B)

/-- The bound of `e`, as a natural number. -/
abbrev eN1 : Nat := R.bound (R.exp (R.ofQ 1))

theorem e_le : R.Le (R.exp (R.ofQ 1)) (R.ofQ (qn eN1)) := R.le_trans (R.le_abs_self' _) (R.abs_le_bound _)

/-- `c ≤ (A+1) Y` with `c ≥ 1/(K+1)·(A+1)` gives `Y ≥ 1/(K+1)`. -/
theorem div_out1 {Y : R} {c : Q} {A K : Nat} (h : R.Le (R.ofQ c) (R.ofQ (qn (A + 1)) * Y)) (hc : Q.Le (invSucc K * qn (A + 1)) c) :
    R.Le (R.ofQ (invSucc K)) Y :=
  R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (invSucc K)) (e2 := .mul (.const (invSucc K * qn (A + 1))) (.const (invSucc A))) fun _ =>
      show Q.Eqv (invSucc K) (invSucc K * qn (A + 1) * invSucc A) by generalize invSucc K = i; pring))
    (R.le_trans (R.mul_le_mul_right_r (R.le_trans (R.ofQ_le hc) h) (R.ofQ_le (Q.invSucc_nonneg _)))
      (R.le_of_eqv (RE.eqv [Y] (e1 := .mul (.mul (.const (qn (A + 1))) (.var 0)) (.const (invSucc A))) (e2 := .var 0) fun v => by
        show Q.Eqv (qn (A + 1) * v 0 * invSucc A) (v 0)
        generalize v 0 = y; pring)))

/-! ### Generic Dirichlet sums -/

theorem dsum_n1_le {f : Nat → C} {K j : Nat} (hf : DBound f K j) (N : Nat) : R.Le (n1 (dsum f N)) (R.ofQ (qn (K + K * (j + 1)))) := by
  have d := R.le_trans (dclose hf (Nat.zero_le N)) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (rpow_le_one _ (R.ofQ_le (Q.invSucc_nonneg j)) 0))
  have h1j : R.Le (R.ofQ 0) (R.ofQ 1 + R.ofQ (invSucc j)) := R.add_nonneg' (R.ofQ_le (by decide)) (R.ofQ_le (Q.invSucc_nonneg j))
  have f0 : R.Le (n1 (dsum f 0)) (R.ofQ (qn K) * R.ofQ 1) := R.le_trans (hf 0) (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) (rpow_le_one _ h1j 0))
  generalize dsum f N = SN at d ⊢
  generalize dsum f 0 = S0 at d f0
  refine R.le_of_eqv_of_le (n1_respects (addback_alg SN S0)) (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add d f0) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.mul (.const (qn (K * (j + 1)))) (.const 1)) (.mul (.const (qn K)) (.const 1))) (e2 := .const (qn (K + K * (j + 1)))) fun _ =>
    show Q.Eqv (qn (K * (j + 1)) * 1 + qn K * 1) (qn (K + K * (j + 1))) by pring

theorem dlim_n1_le {f : Nat → C} {K j : Nat} (hf : DBound f K j) : R.Le (n1 (dSeq f K j hf).lim) (R.ofQ (qn (K + K * (j + 1) + 2))) := by
  have e := (dSeq f K j hf).lim_spec 0 (dμ K j 0) (Nat.le_refl _)
  have hS := dsum_n1_le hf (dμ K j 0)
  change R.Le (n1 (dsum f (dμ K j 0) + -(dSeq f K j hf).lim)) _ at e
  generalize dsum f (dμ K j 0) = S at e hS
  generalize (dSeq f K j hf).lim = W at e ⊢
  refine R.le_of_eqv_of_le (n1_respects (sub_back S W)) (R.le_trans (n1_add_le _ _) (R.le_trans (R.add_le_add hS (R.le_of_eqv_of_le (n1_neg _) e)) (R.le_of_eqv ?_)))
  exact RE.eqv [] (e1 := .add (.const (qn (K + K * (j + 1)))) (.const (invSucc 0 + invSucc 0))) (e2 := .const (qn (K + K * (j + 1) + 2))) fun _ =>
    show Q.Eqv (qn (K + K * (j + 1)) + (invSucc 0 + invSucc 0)) (qn (K + K * (j + 1) + 2)) by generalize K + K * (j + 1) = c; pring

theorem dsum_sub (f g : Nat → C) : ∀ N, Eqv (dsum f N + -dsum g N) (dsum (fun n => f n + -g n) N)
  | 0 => eqv_refl _
  | N + 1 => eqv_trans (ds_alg _ _ _ _) (add_respects (dsum_sub f g N) (eqv_refl _))

/-! ### Bounds of `η'`, `ζ`, `ζ'` -/

def etaDB (j S : Nat) : Nat := eKd j S + eKd j S * (2 * j + 1 + 1) + 2

theorem etaD_n1_le {j S : Nat} {s : C} (hs : ZStrip j s) (hS : R.Le (n1 s) (R.ofQ (qn S))) : R.Le (n1 (etaD j S s hs hS)) (R.ofQ (qn (etaDB j S))) :=
  dlim_n1_le (cD_bound hs hS)

theorem normSq_le_sq (z : C) : R.Le (normSq z) (n1 z * n1 z) := by
  have h := R.mul_nonneg (R.abs_nonneg z.re) (R.abs_nonneg z.im)
  refine R.le_of_eqv_of_le (R.add_respects (R.eqv_symm (abs_sq_eqv z.re)) (R.eqv_symm (abs_sq_eqv z.im)))
    (R.le_trans (R.le_add_nonneg (R.ofQ_mul_nonneg (show Q.Le 0 2 by decide) h)) (R.le_of_eqv (RE.eqv [R.abs z.re, R.abs z.im]
      (e1 := .add (.add (.mul (.var 0) (.var 0)) (.mul (.var 1) (.var 1))) (.mul (.const 2) (.mul (.var 0) (.var 1))))
      (e2 := .mul (.add (.var 0) (.var 1)) (.add (.var 0) (.var 1))) fun v => by
        show Q.Eqv (v 0 * v 0 + v 1 * v 1 + 2 * (v 0 * v 1)) ((v 0 + v 1) * (v 0 + v 1))
        generalize v 0 = a; generalize v 1 = b; pring)))

theorem zetaC_n1_le {j S k : Nat} {s : C} (hs : CDom j S k s) :
    R.Le (n1 (zetaC j S s hs.1.1 hs.1.2 ⟨k, hs.2⟩)) (R.ofQ (qn (2 * (k + 1) + etaB j S))) :=
  R.le_trans (n1_add_le _ _) (le_mq_sum (n1_invA_le _ _) (eta_n1_le hs.1.1 hs.1.2))

theorem zetaCD_n1_le {j S k : Nat} {s : C} (hs : CDom j S k s) :
    R.Le (n1 (zetaCD j S k s hs)) (R.ofQ (qn (2 * (k + 1) * (2 * (k + 1)) + etaDB j S))) := by
  have hI := n1_invA_le _ (⟨k, hs.2⟩ : Apart0 _)
  have hI0 := n1_nonneg (pinv k s hs.2)
  exact R.le_trans (n1_add_le _ _) (le_mq_sum (R.le_of_eqv_of_le (n1_neg _)
    (R.le_trans (n1_mul_le _ _) (R.le_trans (R.mul_le_mul_right_r hI hI0) (R.le_trans
      (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) hI) (R.le_of_eqv (R.eqv_trans (R.ofQ_mulE _ _)
        (R.ofQ_eqv (show Q.Eqv (qn (2 * (k + 1)) * qn (2 * (k + 1))) (qn (2 * (k + 1) * (2 * (k + 1)))) by
          generalize 2 * (k + 1) = c; pring))))))))
    (etaD_n1_le hs.1.1 hs.1.2))

/-! ### Uniqueness of inverses and derivatives -/

theorem inv_unique {z u v : C} (hu : Eqv (z * u) (ofR (R.ofQ 1))) (hv : Eqv (z * v) (ofR (R.ofQ 1))) : Eqv u v :=
  eqv_of_n1_sub (R.le_of_eqv (n1_zero_eqv (eqv_trans (uniq_alg u v z) (eqv_trans
    (add_respects (eqv_trans (mul_respects (eqv_refl _) (eqv_trans (add_respects (eqv_refl _)
      (neg_respects hv)) (sub_self_zero _))) (mul_zero_eqv _)) (eqv_trans (mul_respects
        (eqv_refl _) (eqv_trans (add_respects hu (eqv_refl _)) (sub_self_zero _))) (mul_zero_eqv _))) (zero_add' _)))))

theorem inv_resp {a b : C} (h : Eqv a b) (ha : Apart0 a) (hb : Apart0 b) : Eqv (invA a ha) (invA b hb) :=
  inv_unique (mul_invA a ha) (eqv_trans (mul_respects h (eqv_refl _)) (mul_invA b hb))

theorem inv_respects {z z' : C} (h : Eqv z z') (a : Apart0 z) (a' : Apart0 z') : Eqv (invA z a) (invA z' a') := inv_resp h a a'

theorem zetaC_resp {j S k : Nat} {a b : C} (ha : CDom j S k a) (hb : CDom j S k b) (h : Eqv a b) :
    Eqv (zetaC j S a ha.1.1 ha.1.2 ⟨k, ha.2⟩) (zetaC j S b hb.1.1 hb.1.2 ⟨k, hb.2⟩) :=
  add_respects (inv_resp (add_respects h (eqv_refl _)) _ _) (eta_eqv _ _ _ _ h)

theorem CDom_respects {j S k : Nat} {a b : C} (h : Eqv a b) (ha : CDom j S k a) : CDom j S k b :=
  ⟨⟨R.le_trans ha.1.1 (R.le_of_eqv h.1), R.le_of_eqv_of_le (n1_respects (eqv_symm h)) ha.1.2⟩,
    R.le_trans ha.2 (R.le_of_eqv (n1_respects (add_respects h (eqv_refl _))))⟩

theorem deriv_unique_core {A0 A1 B0 B1 F G : C} {k M : Nat}
    (hA : R.Le (n1 (A1 + -A0 + -(F * ofR (R.ofQ (invSucc M))))) (R.ofQ (invSucc k) * n1 (ofR (R.ofQ (invSucc M)))))
    (hB : R.Le (n1 (B1 + -B0 + -(G * ofR (R.ofQ (invSucc M))))) (R.ofQ (invSucc k) * n1 (ofR (R.ofQ (invSucc M)))))
    (e1 : Eqv A1 B1) (e0 : Eqv A0 B0) : R.Le (n1 (F + -G)) (R.ofQ (invSucc k + invSucc k)) := by
  have ht := R.abs_of_nonneg' (R.ofQ_le (Q.invSucc_nonneg M))
  have hT : R.Eqv (n1 (ofR (R.ofQ (invSucc M)))) (R.ofQ (invSucc M)) := R.eqv_trans (n1_ofR _) ht
  have hX : R.Eqv (n1 ((F + -G) * ofR (R.ofQ (invSucc M)))) (R.ofQ (invSucc M) * n1 (F + -G)) :=
    R.eqv_trans (n1_respects (mul_comm _ _)) (R.eqv_trans (n1_ofR_mul_eqv _ _) (R.mul_respects ht (R.eqv_refl _)))
  have h0 : R.Le (n1 ((A1 + -B1) + -(A0 + -B0))) (R.ofQ 0) :=
    R.le_of_eqv (n1_zero_eqv (eqv_trans (add_respects (eqv_trans (add_respects e1 (eqv_refl _)) (sub_self_zero _))
      (neg_respects (eqv_trans (add_respects e0 (eqv_refl _)) (sub_self_zero _)))) (eqv_trans (add_respects (eqv_refl _) neg_zero_eqv) (zero_add' _))))
  have main : R.Le (R.ofQ (invSucc M) * n1 (F + -G)) ((R.ofQ (invSucc k) * R.ofQ (invSucc M) + R.ofQ (invSucc k) * R.ofQ (invSucc M)) + R.ofQ 0) :=
    R.le_of_eqv_of_le (R.eqv_symm hX) (R.le_of_eqv_of_le (n1_respects (du_alg A0 A1 B0 B1 F G _))
      (R.le_trans (n1_add_le _ _) (R.add_le_add (R.le_trans (n1_add_le _ _) (R.add_le_add
        (R.le_of_eqv_of_le (n1_neg _) (R.le_of_le_of_eqv hA (R.mul_respects (R.eqv_refl _) hT)))
        (R.le_of_le_of_eqv hB (R.mul_respects (R.eqv_refl _) hT)))) h0)))
  generalize n1 (F + -G) = X at main ⊢
  refine R.le_of_eqv_of_le (RE.eqv [X] (e1 := .var 0) (e2 := .mul (.const (qn (M + 1))) (.mul (.const (invSucc M)) (.var 0))) fun v => by
      show Q.Eqv (v 0) (qn (M + 1) * (invSucc M * v 0))
      generalize v 0 = y; pring)
    (R.le_trans (R.mul_le_mul_left (R.ofQ_le (Q.ofNat_nonneg _)) main) (R.le_of_eqv (RE.eqv []
      (e1 := .mul (.const (qn (M + 1))) (.add (.add (.mul (.const (invSucc k)) (.const (invSucc M))) (.mul (.const (invSucc k)) (.const (invSucc M)))) (.const 0)))
      (e2 := .const (invSucc k + invSucc k)) fun _ => by
        show Q.Eqv (qn (M + 1) * (invSucc k * invSucc M + invSucc k * invSucc M + 0)) (invSucc k + invSucc k)
        generalize invSucc k = i; pring)))

end C

end TDLean.PureReal

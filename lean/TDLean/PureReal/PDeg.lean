/-
  TDLean.PureReal.PDeg -- **H487: degrees and top coefficients of polynomials over a setoid ring, the computed
  degree over a discrete field, and the integral-domain facts for polynomials, with no axioms at all** (move 12).

  * `CR.DL p n` (`deg p ≤ n`: every coefficient past `n` is `0`) and `CR.TE p n c` (`deg p ≤ n` and the `n`-th
    coefficient is `c`), with a calculus for sums, negation, constants, `X`, products (**`CR.DL_mul`**: degrees
    add and top coefficients multiply) and powers;
  * over a discrete field `F : DF α`: the zero test `DF.allZ`, the computed degree `DF.dg` (`dg_DL`, `dg_top`),
    `DF.mul_ne` (no zero divisors in `F`), **`DF.cancel`** (`G·h ≈ G·h'`, `G ≠ 0` ⇒ `h ≈ h'`), **`DF.DL_of_mul`**
    (a degree bound for `G·h` with `G ≠ 0` bounds `h`), **`DF.monic_quot`** (`G` monic of degree `g`, `G·h` monic of
    degree `g + k` ⇒ `h` monic of degree `k`);
  * the height of a pair, `CR.HasH u v d` (`max(deg u, deg v) = d`), unique (`hasH_unique`) and existing for
    pairs that are not both zero (`DF.hasH_ex`); the Bezout relation `CR.Bez u v` (`∃ a b, a·u + b·v ≈ 1`);
  * `CR.eqv_lin1`, `CR.eqv_lin2`: an identity that holds up to multiples of quantities `≈ 0` holds (the way `cring`
    is used modulo hypotheses).

  Guards: `TDLean/Audit/PureRealWave587.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.PFp
import TDLean.PureReal.PHasseQuad

set_option autoImplicit false

namespace TDLean.PureReal

namespace CR

variable {α : Type} (S : CR α)

/-! ## Identities modulo hypotheses -/

theorem eqv_lin1 {l r k h : α} (e : S.eqv l (S.add r (S.mul k h))) (hh : S.eqv h S.zero) : S.eqv l r :=
  S.trans e (S.trans (S.resp_r r (S.trans (S.mresp_r k hh) (S.mul_zero k))) (S.add_zero r))

theorem eqv_lin2 {l r k1 h1 k2 h2 : α} (e : S.eqv l (S.add r (S.add (S.mul k1 h1) (S.mul k2 h2))))
    (hh1 : S.eqv h1 S.zero) (hh2 : S.eqv h2 S.zero) : S.eqv l r :=
  S.trans e (S.trans (S.resp_r r (S.trans (S.add_resp (S.trans (S.mresp_r k1 hh1) (S.mul_zero k1))
    (S.trans (S.mresp_r k2 hh2) (S.mul_zero k2))) (S.zero_add _))) (S.add_zero r))

/-! ## Degree bounds -/

/-- `deg p ≤ n`. -/
def DL (p : List α) (n : Nat) : Prop := ∀ k, n < k → S.eqv (S.coeff p k) S.zero

/-- `deg p ≤ n` and the `n`-th coefficient is `c`. -/
def TE (p : List α) (n : Nat) (c : α) : Prop := S.DL p n ∧ S.eqv (S.coeff p n) c

theorem DL_resp {p q : List α} {n : Nat} (h : S.PE p q) (hp : S.DL p n) : S.DL q n :=
  fun k hk => S.trans (S.symm (h k)) (hp k hk)

theorem DL_mono {p : List α} {n m : Nat} (hnm : n ≤ m) (hp : S.DL p n) : S.DL p m :=
  fun k hk => hp k (Nat.lt_of_le_of_lt hnm hk)

theorem DL_nil (n : Nat) : S.DL [] n := fun _ _ => S.refl _

theorem pe_nil_of_DL0 {a : α} {p : List α} (h : S.DL (a :: p) 0) : S.PE p [] :=
  fun k => h (k + 1) (Nat.succ_pos k)

theorem DL_tail {a : α} {p : List α} {n : Nat} (h : S.DL (a :: p) (n + 1)) : S.DL p n :=
  fun k hk => h (k + 1) (Nat.succ_lt_succ hk)

theorem DL_cons (a : α) {p : List α} {n : Nat} (h : S.DL p n) : S.DL (a :: p) (n + 1)
  | 0, hk => absurd hk (Nat.not_lt_zero _)
  | k + 1, hk => h k (Nat.lt_of_succ_lt_succ hk)

theorem DL_cons0 (a : α) {p : List α} (h : S.PE p []) : S.DL (a :: p) 0
  | 0, hk => absurd hk (Nat.lt_irrefl 0)
  | k + 1, _ => h k

theorem DL_len : ∀ p : List α, S.DL p p.length
  | [] => S.DL_nil 0
  | a :: p => S.DL_cons a (DL_len p)

theorem DL_add {p q : List α} {n : Nat} (hp : S.DL p n) (hq : S.DL q n) : S.DL ((S.polyCR).add p q) n :=
  fun k hk => S.trans (S.coeff_padd p q k) (S.trans (S.add_resp (hp k hk) (hq k hk)) (S.zero_add _))

theorem DL_neg {p : List α} {n : Nat} (hp : S.DL p n) : S.DL ((S.polyCR).neg p) n :=
  fun k hk => S.trans (S.coeff_pneg p k) (S.trans (S.neg_resp (hp k hk)) S.neg_zero)

theorem DL_smul (c : α) {p : List α} {n : Nat} (hp : S.DL p n) : S.DL (S.smul c p) n :=
  fun k hk => S.trans (S.coeff_smul c p k) (S.trans (S.mresp_r c (hp k hk)) (S.mul_zero c))

theorem DL_xsh {p : List α} {n : Nat} (hp : S.DL p n) : S.DL (S.xsh p) (n + 1) := S.DL_cons S.zero hp

/-- **Degrees add and top coefficients multiply.** -/
theorem DL_mul (q : List α) (n : Nat) (hq : S.DL q n) : ∀ (p : List α) (m : Nat), S.DL p m →
    S.DL ((S.polyCR).mul p q) (n + m) ∧
      S.eqv (S.coeff ((S.polyCR).mul p q) (n + m)) (S.mul (S.coeff p m) (S.coeff q n))
  | [], _, _ => ⟨S.DL_nil _, S.symm (S.zero_mul _)⟩
  | a :: p, 0, hp => by
    have h0 : S.PE (S.pmul p q) [] := S.pmul_zero_l q (S.pe_nil_of_DL0 hp)
    have e : S.PE (S.pmul (a :: p) q) (S.smul a q) :=
      S.pe_trans (S.padd_resp (S.pe_refl _) (S.xsh_of_nil h0)) (S.padd_nil_r _)
    refine ⟨S.DL_resp (S.pe_symm e) (S.DL_smul a hq), ?_⟩
    exact S.trans (e n) (S.coeff_smul a q n)
  | a :: p, m + 1, hp => by
    have ih := DL_mul q n hq p m (S.DL_tail hp)
    have hs : S.DL (S.smul a q) (n + (m + 1)) := S.DL_mono (Nat.le_add_right n (m + 1)) (S.DL_smul a hq)
    refine ⟨S.DL_add hs (S.DL_xsh ih.1), ?_⟩
    have hs2 : S.eqv (S.coeff (S.smul a q) (n + m + 1)) S.zero :=
      S.DL_smul a hq _ (Nat.lt_succ_of_le (Nat.le_add_right n m))
    exact S.trans (S.coeff_padd _ _ _) (S.trans (S.add_resp hs2 ih.2) (S.zero_add _))

theorem DL_C (c : α) : S.DL [c] 0 := S.DL_cons0 c (S.pe_refl [])

theorem DL_X : S.DL S.pX 1 := S.DL_cons S.zero (S.DL_C S.one)

/-! ## Top coefficients -/

theorem TE_resp {p q : List α} {n : Nat} {c c' : α} (h : S.PE p q) (hc : S.eqv c c') (hp : S.TE p n c) :
    S.TE q n c' := ⟨S.DL_resp h hp.1, S.trans (S.symm (h n)) (S.trans hp.2 hc)⟩

theorem TE_add {p q : List α} {n : Nat} {c d : α} (hp : S.TE p n c) (hq : S.TE q n d) :
    S.TE ((S.polyCR).add p q) n (S.add c d) :=
  ⟨S.DL_add hp.1 hq.1, S.trans (S.coeff_padd p q n) (S.add_resp hp.2 hq.2)⟩

theorem TE_neg {p : List α} {n : Nat} {c : α} (hp : S.TE p n c) : S.TE ((S.polyCR).neg p) n (S.neg c) :=
  ⟨S.DL_neg hp.1, S.trans (S.coeff_pneg p n) (S.neg_resp hp.2)⟩

theorem TE_mul {p q : List α} {m n : Nat} {c d : α} (hp : S.TE p m c) (hq : S.TE q n d) :
    S.TE ((S.polyCR).mul p q) (n + m) (S.mul c d) :=
  ⟨(S.DL_mul q n hq.1 p m hp.1).1, S.trans (S.DL_mul q n hq.1 p m hp.1).2 (S.mul_resp hp.2 hq.2)⟩

theorem TE_low {p : List α} {m n : Nat} (h : m < n) (hp : S.DL p m) : S.TE p n S.zero :=
  ⟨S.DL_mono (Nat.le_of_lt h) hp, hp n h⟩

theorem TE_C (c : α) : S.TE [c] 0 c := ⟨S.DL_C c, S.refl c⟩

theorem TE_X : S.TE S.pX 1 S.one := ⟨S.DL_X, S.refl _⟩

theorem TE_idx {p : List α} {n m : Nat} {c : α} (h : n = m) (hp : S.TE p n c) : S.TE p m c := h ▸ hp

theorem TE_pw {p : List α} {n : Nat} {c : α} (hp : S.TE p n c) :
    ∀ k, S.TE ((S.polyCR).pw p k) (n * k) (S.pw c k)
  | 0 => S.TE_C S.one
  | k + 1 => S.TE_idx (Nat.add_comm n (n * k)) (S.TE_mul (TE_pw hp k) hp)

theorem TE_sub {p q : List α} {n : Nat} {c d : α} (hp : S.TE p n c) (hq : S.TE q n d) :
    S.TE ((S.polyCR).sub p q) n (S.sub c d) := S.TE_add hp (S.TE_neg hq)

/-! ## Height of a pair, Bezout -/

/-- **`max(deg u, deg v) = d`**. -/
def HasH (u v : List α) (d : Nat) : Prop :=
  S.DL u d ∧ S.DL v d ∧ (¬ S.eqv (S.coeff u d) S.zero ∨ ¬ S.eqv (S.coeff v d) S.zero)

/-- **Bezout data**: `a·u + b·v ≈ 1`. -/
def Bez (u v : List α) : Prop := ∃ a b : List α, S.PE (S.padd (S.pmul a u) (S.pmul b v)) [S.one]

theorem le_of_top {p : List α} {n m : Nat} (h : ¬ S.eqv (S.coeff p n) S.zero) (hm : S.DL p m) : n ≤ m :=
  match Nat.lt_or_ge m n with
  | Or.inl hl => absurd (hm n hl) h
  | Or.inr hg => hg

theorem hasH_le {u v : List α} {d e : Nat} (h : S.HasH u v d) (hu : S.DL u e) (hv : S.DL v e) : d ≤ e :=
  match h.2.2 with
  | Or.inl h1 => S.le_of_top h1 hu
  | Or.inr h1 => S.le_of_top h1 hv

theorem hasH_unique {u v : List α} {d e : Nat} (h1 : S.HasH u v d) (h2 : S.HasH u v e) : d = e :=
  Nat.le_antisymm (S.hasH_le h1 h2.1 h2.2.1) (S.hasH_le h2 h1.1 h1.2.1)

theorem hasH_swap {u v : List α} {d : Nat} (h : S.HasH u v d) : S.HasH v u d :=
  ⟨h.2.1, h.1, match h.2.2 with
    | Or.inl h1 => Or.inr h1
    | Or.inr h1 => Or.inl h1⟩

theorem hasH_resp {u v u' v' : List α} {d : Nat} (hu : S.PE u u') (hv : S.PE v v') (h : S.HasH u v d) :
    S.HasH u' v' d :=
  ⟨S.DL_resp hu h.1, S.DL_resp hv h.2.1, match h.2.2 with
    | Or.inl h1 => Or.inl (fun e => h1 (S.trans (hu d) e))
    | Or.inr h1 => Or.inr (fun e => h1 (S.trans (hv d) e))⟩

theorem hasH_neg_l {u v : List α} {d : Nat} (h : S.HasH u v d) : S.HasH (S.pneg u) v d :=
  ⟨S.DL_neg h.1, h.2.1, match h.2.2 with
    | Or.inl h1 => Or.inl (fun e => h1 (S.trans (S.symm (S.neg_neg _))
        (S.trans (S.neg_resp (S.trans (S.symm (S.coeff_pneg u d)) e)) S.neg_zero)))
    | Or.inr h1 => Or.inr h1⟩

end CR

/-! ## Over a discrete field -/

namespace DF

variable {α : Type} (F : DF α)

/-- All coefficients are `0`. -/
def allZ : List α → Bool
  | [] => true
  | a :: p => F.isZ a && allZ p

/-- **The computed degree** (`0` for the zero polynomial). -/
def dg : List α → Nat
  | [] => 0
  | _ :: p => cond (F.allZ p) 0 (dg p + 1)

theorem and_t {x y : Bool} (h : (x && y) = true) : x = true ∧ y = true :=
  match x, y, h with
  | true, true, _ => ⟨rfl, rfl⟩

theorem allZ_t : ∀ {p : List α}, F.allZ p = true → F.R.PE p []
  | [], _ => F.R.pe_refl _
  | a :: p, h => F.R.pe_nil_cons (F.isZ_t a (and_t h).1) (allZ_t (and_t h).2)

theorem dg_of_allZ : ∀ {p : List α}, F.allZ p = true → F.dg p = 0
  | [], _ => rfl
  | _ :: p, h => by
    show cond (F.allZ p) 0 (F.dg p + 1) = 0
    rw [(and_t h).2]; rfl

theorem dg_DL : ∀ p : List α, F.R.DL p (F.dg p)
  | [] => F.R.DL_nil 0
  | a :: p => by
    show F.R.DL (a :: p) (cond (F.allZ p) 0 (F.dg p + 1))
    cases h : F.allZ p with
    | true => exact F.R.DL_cons0 a (F.allZ_t h)
    | false => exact F.R.DL_cons a (dg_DL p)

theorem dg_top : ∀ {p : List α}, F.allZ p = false → ¬ F.R.eqv (F.R.coeff p (F.dg p)) F.R.zero
  | [], h => absurd h (fun h' => Bool.noConfusion h')
  | a :: p, h => by
    show ¬ F.R.eqv (F.R.coeff (a :: p) (cond (F.allZ p) 0 (F.dg p + 1))) F.R.zero
    cases hp : F.allZ p with
    | true =>
      have ha : F.isZ a = false := by
        cases hz : F.isZ a with
        | false => rfl
        | true =>
          have : (F.isZ a && F.allZ p) = true := by rw [hz, hp]; rfl
          exact absurd (this.symm.trans h) (fun h' => Bool.noConfusion h')
      exact F.isZ_f a ha
    | false => exact dg_top hp

theorem not_pe_nil {p : List α} (h : F.allZ p = false) : ¬ F.R.PE p [] := fun e => F.dg_top h (e _)

/-- No zero divisors in `F`. -/
theorem mul_ne {a b : α} (ha : ¬ F.R.eqv a F.R.zero) (hb : ¬ F.R.eqv b F.R.zero) :
    ¬ F.R.eqv (F.R.mul a b) F.R.zero := fun h => ha (by
  refine F.R.trans (F.R.symm (F.R.mul_one a)) (F.R.trans (F.R.mresp_r a (F.R.symm (F.mul_inv b hb))) ?_)
  exact F.R.trans (F.R.symm (F.R.mul_assoc _ _ _)) (F.R.trans (F.R.mresp_l _ h) (F.R.zero_mul _)))

theorem ne_of_mul_ne {a b : α} (h : ¬ F.R.eqv (F.R.mul a b) F.R.zero) : ¬ F.R.eqv a F.R.zero :=
  fun ha => h (F.R.trans (F.R.mresp_l b ha) (F.R.zero_mul b))

theorem ne_of_mul_ne_r {a b : α} (h : ¬ F.R.eqv (F.R.mul a b) F.R.zero) : ¬ F.R.eqv b F.R.zero :=
  fun hb => h (F.R.trans (F.R.mresp_r a hb) (F.R.mul_zero a))

/-- **A degree bound for `G·h` with `G ≠ 0` bounds `h`.** -/
theorem DL_of_mul {G h : List α} {g k : Nat} (hG : F.R.DL G g) (hg : ¬ F.R.eqv (F.R.coeff G g) F.R.zero)
    (hm : F.R.DL (F.R.pmul G h) (k + g)) : F.R.DL h k := by
  cases hz : F.allZ h with
  | true => exact F.R.DL_resp (F.R.pe_symm (F.allZ_t hz)) (F.R.DL_nil k)
  | false =>
    have t := F.R.DL_mul h (F.dg h) (F.dg_DL h) G g hG
    have hne := F.mul_ne hg (F.dg_top hz)
    have hle : F.dg h + g ≤ k + g := F.R.le_of_top (fun e => hne (F.R.trans (F.R.symm t.2) e)) hm
    have hle' : F.dg h ≤ k := Hasse.le_cancel_left (c := g)
      (by rw [Nat.add_comm g, Nat.add_comm g]; exact hle)
    exact F.R.DL_mono hle' (F.dg_DL h)

/-- **Cancellation of a nonzero factor.** -/
theorem cancel0 {G h : List α} {g : Nat} (hG : F.R.DL G g) (hg : ¬ F.R.eqv (F.R.coeff G g) F.R.zero)
    (hm : F.R.PE (F.R.pmul G h) []) : F.R.PE h [] := by
  cases hz : F.allZ h with
  | true => exact F.allZ_t hz
  | false =>
    have t := F.R.DL_mul h (F.dg h) (F.dg_DL h) G g hG
    exact absurd (F.R.trans (F.R.symm t.2) (hm _)) (F.mul_ne hg (F.dg_top hz))

theorem cancel {G h h' : List α} {g : Nat} (hG : F.R.DL G g) (hg : ¬ F.R.eqv (F.R.coeff G g) F.R.zero)
    (hm : F.R.PE (F.R.pmul G h) (F.R.pmul G h')) : F.R.PE h h' := by
  have e : F.R.PE (F.R.pmul G ((F.R.polyCR).sub h h')) [] := by
    have e1 : (F.R.polyCR).eqv ((F.R.polyCR).mul G ((F.R.polyCR).sub h h'))
        ((F.R.polyCR).sub ((F.R.polyCR).mul G h) ((F.R.polyCR).mul G h')) := by cring
    exact F.R.pe_trans e1 (F.R.pe_trans (F.R.padd_resp hm (F.R.pe_refl _)) (F.R.padd_neg _))
  have e2 := F.cancel0 hG hg e
  have e3 : (F.R.polyCR).eqv h ((F.R.polyCR).add ((F.R.polyCR).sub h h') h') := by cring
  exact F.R.pe_trans e3 (F.R.pe_trans (F.R.padd_resp e2 (F.R.pe_refl _)) (F.R.pe_refl _))

/-- **Monic quotients**: `G` monic of degree `g` and `G·h` monic of degree `k + g` ⇒ `h` monic of degree `k`. -/
theorem monic_quot {G h : List α} {g k : Nat} (hG : F.R.TE G g F.R.one)
    (hm : F.R.TE (F.R.pmul G h) (k + g) F.R.one) : F.R.TE h k F.R.one := by
  have hg : ¬ F.R.eqv (F.R.coeff G g) F.R.zero := fun e => F.one_ne_zero (F.R.trans (F.R.symm hG.2) e)
  have hk := F.DL_of_mul hG.1 hg hm.1
  have t := F.R.DL_mul h k hk G g hG.1
  refine ⟨hk, ?_⟩
  exact F.R.trans (F.R.symm (F.R.one_mul _)) (F.R.trans (F.R.mresp_l _ (F.R.symm hG.2))
    (F.R.trans (F.R.symm t.2) hm.2))

/-- **The height exists** for a pair that is not both zero. -/
theorem hasH_ex {u v : List α} (h : ¬ (F.R.PE u [] ∧ F.R.PE v [])) : ∃ d, F.R.HasH u v d := by
  match Nat.lt_or_ge (F.dg u) (F.dg v) with
  | Or.inl hl =>
    cases hv : F.allZ v with
    | true => exact absurd (F.dg_of_allZ hv ▸ hl) (Nat.not_lt_zero _)
    | false => exact ⟨F.dg v, F.R.DL_mono (Nat.le_of_lt hl) (F.dg_DL u), F.dg_DL v, Or.inr (F.dg_top hv)⟩
  | Or.inr hg =>
    cases hu : F.allZ u with
    | false => exact ⟨F.dg u, F.dg_DL u, F.R.DL_mono hg (F.dg_DL v), Or.inl (F.dg_top hu)⟩
    | true =>
      cases hv : F.allZ v with
      | true => exact absurd ⟨F.allZ_t hu, F.allZ_t hv⟩ h
      | false =>
        have e0 : F.dg u = 0 := F.dg_of_allZ hu
        have e1 : F.dg v = F.dg u := Nat.le_antisymm hg (e0 ▸ Nat.zero_le _)
        exact ⟨F.dg u, F.dg_DL u, e1 ▸ F.dg_DL v, Or.inr (e1 ▸ F.dg_top hv)⟩

/-- `1 ≉ 0` in `F[t]`. -/
theorem one_ne_nil : ¬ F.R.PE [F.R.one] [] := fun e => F.one_ne_zero (e 0)

/-- A Bezout pair is not both zero. -/
theorem bez_nz {u v : List α} (h : F.R.Bez u v) : ¬ (F.R.PE u [] ∧ F.R.PE v []) := fun ⟨hu, hv⟩ =>
  match h with
  | ⟨a, b, e⟩ => F.one_ne_nil (F.R.pe_trans (F.R.pe_symm e) (F.R.pe_trans (F.R.padd_resp
      (F.R.pe_trans (F.R.pmul_resp_r hu a) (F.R.pmul_nil_r a))
      (F.R.pe_trans (F.R.pmul_resp_r hv b) (F.R.pmul_nil_r b))) (F.R.pe_refl _)))

end DF

end TDLean.PureReal

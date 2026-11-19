/-
  TDLean.PureReal.PFrob -- **H485: binomial coefficients, `p ∣ C(p, k)`, and the Frobenius identity
  `(a + b)^p = a^p + b^p` in every commutative ring of prime characteristic `p`, with no axioms at all** (move 12).

  * `CR.ch n k` (Pascal's recursion), `ch_zero_of_lt`, the absorption identity
    `(k + 1)·C(n + 1, k + 1) = (n + 1)·C(n, k)` (`ch_absorb`), and **`CR.prime_dvd_ch`**: `p` prime,
    `0 < k < p` ⇒ `p ∣ C(p, k)` (with `Factor.Pure.euclid_lemma`);
  * the binomial theorem in coefficient form: the coefficients of `(X + b)^n` in `S[X]` are `C(n, k)·b^{n−k}`
    (`coeff_lin_pw`);
  * **`CR.frob`**: if `p` is prime and `p·1 = 0` in `S`, then `(a + b)^p = a^p + b^p`; also `pw_mul`,
    `peval_pw` (evaluation commutes with powers).

  Guards: `TDLean/Audit/PureRealWave585.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.PPoly
import TDLean.Factor.PureUnique

set_option autoImplicit false

namespace TDLean.PureReal

namespace CR

/-! ## Binomial coefficients -/

/-- `C(n, k)`. -/
def ch : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => ch n k + ch n (k + 1)

theorem ch_zero_r : ∀ n : Nat, ch n 0 = 1
  | 0 => rfl
  | _ + 1 => rfl

theorem ch_zero_of_lt : ∀ {n k : Nat}, n < k → ch n k = 0
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | n + 1, k + 1, h => by
    show ch n k + ch n (k + 1) = 0
    rw [ch_zero_of_lt (Nat.lt_of_succ_lt_succ h), ch_zero_of_lt (Nat.lt_trans (Nat.lt_of_succ_lt_succ h)
      (Nat.lt_succ_self k))]

theorem ch_self : ∀ n : Nat, ch n n = 1
  | 0 => rfl
  | n + 1 => by
    show ch n n + ch n (n + 1) = 1
    rw [ch_self n, ch_zero_of_lt (Nat.lt_succ_self n)]

/-- **Absorption**: `(k + 1)·C(n + 1, k + 1) = (n + 1)·C(n, k)`. -/
theorem ch_absorb : ∀ (n k : Nat), (k + 1) * ch (n + 1) (k + 1) = (n + 1) * ch n k
  | 0, 0 => rfl
  | 0, k + 1 => by
    show (k + 2) * (ch 0 (k + 1) + ch 0 (k + 2)) = 1 * ch 0 (k + 1)
    rfl
  | n + 1, 0 => by
    show 1 * (ch (n + 1) 0 + ch (n + 1) 1) = (n + 2) * ch (n + 1) 0
    have h := ch_absorb n 0
    rw [ch_zero_r] at h
    rw [ch_zero_r]
    have e2 : ch (n + 1) 1 = n + 1 := by
      have h' : 1 * ch (n + 1) 1 = (n + 1) * 1 := h
      rw [Nat.one_mul, Nat.mul_one] at h'; exact h'
    rw [e2]
    show (_ : Nat) = _
    nring
  | n + 1, k + 1 => by
    show (k + 2) * (ch (n + 1) (k + 1) + ch (n + 1) (k + 2)) = (n + 2) * ch (n + 1) (k + 1)
    have h1 := ch_absorb n (k + 1)
    have h2 := ch_absorb n k
    have e : (k + 2) * (ch (n + 1) (k + 1) + ch (n + 1) (k + 2)) =
        (k + 1) * ch (n + 1) (k + 1) + ch (n + 1) (k + 1) + (k + 1 + 1) * ch (n + 1) (k + 1 + 1) := by nring
    rw [e, h1, h2]
    have e3 : ch (n + 1) (k + 1) = ch n k + ch n (k + 1) := rfl
    rw [e3]
    show (_ : Nat) = _
    nring

/-- `k < p` and `0 < k` ⇒ `p ∤ k`. -/
theorem not_dvd_small {p k : Nat} (h0 : 0 < k) (h : k < p) (hd : p ∣ k) : False :=
  Nat.lt_irrefl k (Nat.lt_of_lt_of_le h (Factor.EuclidLoop.le_of_dvd' h0 hd))

/-- **`p ∣ C(p, k)`** for a prime `p` and `0 < k < p`. -/
theorem prime_dvd_ch {p : Nat} (hp : Factor.EuclidLoop.IsPrime p) :
    ∀ {k : Nat}, 0 < k → k < p → p ∣ ch p k
  | 0, h0, _ => absurd h0 (Nat.lt_irrefl 0)
  | k + 1, _, hk =>
    match p, hp, hk with
    | 0, _, hk => absurd hk (Nat.not_succ_le_zero _)
    | n + 1, hp, hk => by
      have h : n + 1 ∣ (k + 1) * ch (n + 1) (k + 1) := ⟨ch n k, ch_absorb n k⟩
      match Factor.Pure.euclid_lemma hp _ _ h with
      | Or.inl hd => exact absurd hd (fun hd => not_dvd_small (Nat.succ_pos k) hk hd)
      | Or.inr hd => exact hd

variable {α : Type} (S : CR α)

/-! ## Powers -/

theorem pw_resp {a a' : α} (h : S.eqv a a') : ∀ n, S.eqv (S.pw a n) (S.pw a' n)
  | 0 => S.refl _
  | n + 1 => S.mul_resp (pw_resp h n) h

theorem pw_mul (a b : α) : ∀ n, S.eqv (S.pw (S.mul a b) n) (S.mul (S.pw a n) (S.pw b n))
  | 0 => S.symm (S.one_mul _)
  | n + 1 => S.trans (S.mresp_l _ (pw_mul a b n)) (S.mul4 _ _ _ _)

theorem pw_zero_succ (n : Nat) : S.eqv (S.pw S.zero (n + 1)) S.zero := S.mul_zero _

theorem peval_pw (x : α) (q : List α) : ∀ n, S.eqv (S.peval x ((S.polyCR).pw q n)) (S.pw (S.peval x q) n)
  | 0 => S.peval_pC x S.one
  | n + 1 => S.trans (S.peval_pmul x q _) (S.mresp_l _ (peval_pw x q n))

/-! ## The binomial theorem, in coefficient form -/

/-- `X + b`. -/
def lin (b : α) : List α := [b, S.one]

theorem pmul_one_r (q : List α) : S.PE (S.pmul q [S.one]) q :=
  S.pe_trans (S.pmul_comm _ q) (S.pmul_one q)

theorem lin_step (b : α) (q : List α) : S.PE (S.pmul q (S.lin b)) (S.padd (S.smul b q) (S.xsh q)) :=
  S.pe_trans (S.pmul_cons_r b [S.one] q) (S.padd_resp (S.pe_refl _) (S.xsh_resp (S.pmul_one_r q)))

theorem succ_sub_succ' (n : Nat) : ∀ k, (n + 1) - (k + 1) = n - k
  | 0 => rfl
  | k + 1 => by
    show Nat.pred ((n + 1) - (k + 1)) = Nat.pred (n - k)
    rw [succ_sub_succ' n k]

theorem sub_succ_succ : ∀ {n k : Nat}, k < n → n - k = (n - (k + 1)) + 1
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, 0, _ => rfl
  | n + 1, k + 1, h => by
    rw [succ_sub_succ' n k, succ_sub_succ' n (k + 1)]
    exact sub_succ_succ (Nat.lt_of_succ_lt_succ h)

/-- **The binomial theorem**: the `k`-th coefficient of `(X + b)^n` is `C(n, k)·b^{n−k}`. -/
theorem coeff_lin_pw (b : α) : ∀ (n k : Nat),
    S.eqv (S.coeff ((S.polyCR).pw (S.lin b) n) k) (S.mul (S.nc (ch n k)) (S.pw b (n - k)))
  | 0, 0 => S.symm (S.one_mul _)
  | 0, _ + 1 => S.symm (S.zero_mul _)
  | n + 1, 0 => by
    rw [ch_zero_r]
    refine S.trans (S.lin_step b _ 0) (S.trans (S.coeff_padd _ _ 0) ?_)
    refine S.trans (S.add_resp (S.coeff_smul b _ 0) (S.refl _)) ?_
    refine S.trans (S.add_resp (S.mresp_r b (coeff_lin_pw b n 0)) (S.refl _)) ?_
    rw [ch_zero_r]
    show S.eqv (S.add (S.mul b (S.mul (S.nc 1) (S.pw b n))) S.zero) (S.mul (S.nc 1) (S.mul (S.pw b n) b))
    generalize S.pw b n = u
    cring
  | n + 1, k + 1 => by
    refine S.trans (S.lin_step b _ (k + 1)) (S.trans (S.coeff_padd _ _ (k + 1)) ?_)
    refine S.trans (S.add_resp (S.coeff_smul b _ (k + 1)) (S.refl _)) ?_
    show S.eqv (S.add (S.mul b (S.coeff ((S.polyCR).pw (S.lin b) n) (k + 1)))
      (S.coeff ((S.polyCR).pw (S.lin b) n) k)) (S.mul (S.nc (ch n k + ch n (k + 1))) (S.pw b ((n + 1) - (k + 1))))
    refine S.trans (S.add_resp (S.mresp_r b (coeff_lin_pw b n (k + 1))) (coeff_lin_pw b n k)) ?_
    rw [succ_sub_succ' n k]
    refine S.symm (S.trans (S.mresp_l _ (S.nc_add _ _)) ?_)
    match Nat.lt_or_ge k n with
    | Or.inl hl =>
      rw [sub_succ_succ hl]
      show S.eqv (S.mul (S.add (S.nc (ch n k)) (S.nc (ch n (k + 1)))) (S.mul (S.pw b (n - (k + 1))) b))
        (S.add (S.mul b (S.mul (S.nc (ch n (k + 1))) (S.pw b (n - (k + 1)))))
          (S.mul (S.nc (ch n k)) (S.mul (S.pw b (n - (k + 1))) b)))
      generalize S.nc (ch n k) = c1
      generalize S.nc (ch n (k + 1)) = c2
      generalize S.pw b (n - (k + 1)) = u
      cring
    | Or.inr hg =>
      rw [ch_zero_of_lt (Nat.lt_succ_of_le hg)]
      show S.eqv (S.mul (S.add (S.nc (ch n k)) S.zero) (S.pw b (n - k)))
        (S.add (S.mul b (S.mul S.zero (S.pw b (n - (k + 1))))) (S.mul (S.nc (ch n k)) (S.pw b (n - k))))
      generalize S.nc (ch n k) = c1
      generalize S.pw b (n - k) = u
      generalize S.pw b (n - (k + 1)) = w
      cring

/-! ## Powers of `X` -/

theorem beq_false_of_lt : ∀ {k n : Nat}, k < n → Nat.beq k n = false
  | 0, 0, h => absurd h (Nat.lt_irrefl 0)
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => absurd h (Nat.not_succ_le_zero _)
  | k + 1, n + 1, h => beq_false_of_lt (k := k) (n := n) (Nat.lt_of_succ_lt_succ h)

theorem beq_self' : ∀ n : Nat, Nat.beq n n = true
  | 0 => rfl
  | n + 1 => beq_self' n

theorem coeff_X_pw : ∀ (n k : Nat), S.eqv (S.coeff ((S.polyCR).pw S.pX n) k) (cond (Nat.beq k n) S.one S.zero)
  | 0, 0 => S.refl _
  | 0, _ + 1 => S.refl _
  | n + 1, k => by
    have e : S.PE ((S.polyCR).pw S.pX (n + 1)) (S.xsh ((S.polyCR).pw S.pX n)) :=
      S.pe_trans (S.pmul_cons_r S.zero [S.one] _) (S.pe_trans (S.padd_resp (S.smul_zero_c _)
        (S.xsh_resp (S.pmul_one_r _))) (S.pe_refl _))
    refine S.trans (e k) ?_
    match k with
    | 0 => exact S.refl _
    | k + 1 => exact coeff_X_pw n k

/-! ## Frobenius -/

/-- **Frobenius**: in a commutative ring where the prime `p` is `0`, `(a + b)^p = a^p + b^p`. -/
theorem frob {p : Nat} (hp : Factor.EuclidLoop.IsPrime p) (hc : S.eqv (S.nc p) S.zero) (a b : α) :
    S.eqv (S.pw (S.add a b) p) (S.add (S.pw a p) (S.pw b p)) := by
  -- the polynomial identity `(X + b)^p = b^p + X^p`, coefficientwise
  have hP : S.PE ((S.polyCR).pw (S.lin b) p) (S.padd (CR.pC (S.pw b p)) ((S.polyCR).pw S.pX p)) := by
    intro k
    refine S.trans (S.coeff_lin_pw b p k) (S.symm (S.trans (S.coeff_padd _ _ k) ?_))
    refine S.trans (S.resp_r _ (S.coeff_X_pw p k)) ?_
    have hp2 : 2 ≤ p := hp.1
    match k with
    | 0 =>
      rw [beq_false_of_lt (Nat.lt_of_lt_of_le (Nat.zero_lt_two) hp2), ch_zero_r]
      show S.eqv (S.add (S.pw b p) S.zero) (S.mul S.one (S.pw b p))
      generalize S.pw b p = u
      cring
    | k + 1 =>
      show S.eqv (S.add (S.coeff [] k) (cond (Nat.beq (k + 1) p) S.one S.zero))
        (S.mul (S.nc (ch p (k + 1))) (S.pw b (p - (k + 1))))
      match Nat.lt_or_ge (k + 1) p with
      | Or.inl hl =>
        rw [beq_false_of_lt hl]
        match prime_dvd_ch hp (Nat.succ_pos k) hl with
        | ⟨c, hc'⟩ =>
          rw [hc']
          refine S.symm (S.trans (S.mresp_l _ (S.trans (S.nc_mul _ _) (S.trans (S.mresp_l _ hc) (S.zero_mul _))))
            (S.trans (S.zero_mul _) ?_))
          show S.eqv S.zero (S.add S.zero S.zero)
          cring
      | Or.inr hg =>
        match Nat.lt_or_ge p (k + 1) with
        | Or.inl hl =>
          rw [ch_zero_of_lt hl]
          have hne : Nat.beq (k + 1) p = false := by
            match h : Nat.beq (k + 1) p with
            | false => rfl
            | true => exact absurd (Nat.eq_of_beq_eq_true h ▸ hl) (Nat.lt_irrefl _)
          rw [hne]
          show S.eqv (S.add S.zero S.zero) (S.mul S.zero (S.pw b (p - (k + 1))))
          generalize S.pw b (p - (k + 1)) = u
          cring
        | Or.inr hg2 =>
          have he : k + 1 = p := Nat.le_antisymm hg2 hg
          rw [← he, beq_self' (k + 1), ch_self (k + 1), Nat.sub_self]
          show S.eqv (S.add S.zero S.one) (S.mul S.one S.one)
          cring
  refine S.trans (S.pw_resp (S.symm (?_ : S.eqv (S.peval a (S.lin b)) (S.add a b))) p) ?_
  · show S.eqv (S.add b (S.mul a (S.add S.one (S.mul a S.zero)))) (S.add a b)
    cring
  refine S.trans (S.symm (S.peval_pw a _ p)) (S.trans (S.peval_resp a hP) (S.trans (S.peval_padd a _ _) ?_))
  refine S.trans (S.add_resp (S.peval_pC a _) (S.trans (S.peval_pw a _ p) (S.pw_resp (S.peval_pX a) p))) ?_
  exact S.add_comm _ _

end CR

end TDLean.PureReal

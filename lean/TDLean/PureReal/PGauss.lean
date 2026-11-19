/-
  TDLean.PureReal.PGauss -- **H493: heights of binary quadratic forms over `F[t]`: the form `W` of a point of
  height `d` has height `2d + 2`, and Gauss's lemma for a product of two linear forms (heights add), with no
  axioms at all** (move 12).

  For a binary form with coefficients in `F[t]` (`F` a discrete field) the height is the largest `t`-degree of
  its coefficients (`CR.HasH3` for quadratic forms, `CR.HasH` for linear forms / pairs).
  * `CR.hasH3_unique`, `CR.hasH3_resp`; `CR.TE_nc` (constants `k·1`);
  * **`DF.hW`**: if `max(deg u, deg v) = d` then the form `W₀X² + W₁XY + W₂Y²` of `PBiquad` (over `F[t]`, with
    `t = X`, constants `A`, `B`) has height `(d + 1) + (d + 1)`: the `t^{2d+2}`-coefficients of `W₀` and `W₂` are
    `v_d²` and `u_d²`;
  * **`DF.gauss`**: `(pX + qY)(rX + sY)` has height `H(p, q) + H(r, s)`: the top coefficients form a product of two
    nonzero linear forms over `F`, which is nonzero (no zero divisors).

  Guards: `TDLean/Audit/PureRealWave593.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.PBiquad

set_option autoImplicit false

namespace TDLean.PureReal

namespace CR

variable {α : Type} (S : CR α)

/-- **Height of a binary quadratic form** `w₀X² + w₁XY + w₂Y²` over `S[t]`. -/
def HasH3 (w0 w1 w2 : List α) (n : Nat) : Prop :=
  S.DL w0 n ∧ S.DL w1 n ∧ S.DL w2 n ∧
    (¬ S.eqv (S.coeff w0 n) S.zero ∨ ¬ S.eqv (S.coeff w1 n) S.zero ∨ ¬ S.eqv (S.coeff w2 n) S.zero)

theorem hasH3_le {w0 w1 w2 : List α} {n m : Nat} (h : S.HasH3 w0 w1 w2 n) (h0 : S.DL w0 m) (h1 : S.DL w1 m)
    (h2 : S.DL w2 m) : n ≤ m :=
  match h.2.2.2 with
  | Or.inl e => S.le_of_top e h0
  | Or.inr (Or.inl e) => S.le_of_top e h1
  | Or.inr (Or.inr e) => S.le_of_top e h2

theorem hasH3_unique {w0 w1 w2 : List α} {n m : Nat} (h : S.HasH3 w0 w1 w2 n) (h' : S.HasH3 w0 w1 w2 m) :
    n = m :=
  Nat.le_antisymm (S.hasH3_le h h'.1 h'.2.1 h'.2.2.1) (S.hasH3_le h' h.1 h.2.1 h.2.2.1)

theorem hasH3_resp {w0 w1 w2 w0' w1' w2' : List α} {n : Nat} (e0 : S.PE w0 w0') (e1 : S.PE w1 w1')
    (e2 : S.PE w2 w2') (h : S.HasH3 w0 w1 w2 n) : S.HasH3 w0' w1' w2' n :=
  ⟨S.DL_resp e0 h.1, S.DL_resp e1 h.2.1, S.DL_resp e2 h.2.2.1, match h.2.2.2 with
    | Or.inl e => Or.inl (fun x => e (S.trans (e0 n) x))
    | Or.inr (Or.inl e) => Or.inr (Or.inl (fun x => e (S.trans (e1 n) x)))
    | Or.inr (Or.inr e) => Or.inr (Or.inr (fun x => e (S.trans (e2 n) x)))⟩

theorem TE_nc : ∀ k : Nat, S.TE ((S.polyCR).nc k) 0 (S.nc k)
  | 0 => ⟨S.DL_nil 0, S.refl _⟩
  | 1 => S.TE_C S.one
  | k + 2 => S.TE_add (TE_nc (k + 1)) (S.TE_C S.one)

theorem DL_of_TE {p : List α} {n : Nat} {c : α} (h : S.TE p n c) : S.DL p n := h.1

end CR

namespace DF

variable {α : Type} (F : DF α)

local notation "PP" => CR.polyCR F.R

theorem dd_eq (d : Nat) : (d + 1) + (d + 1) = (d + d) + 2 := by nring
theorem dd_lt (d : Nat) : (d + 1) + d < (d + 1) + (d + 1) := Nat.lt_succ_self _
theorem dd_le (d : Nat) : d + d ≤ (d + 1) + (d + 1) := by
  rw [dd_eq]; exact Nat.le_add_right _ _

/-- **The form of a point of height `d` has height `2d + 2`.** -/
theorem hW (A B : α) {u v : List α} {d : Nat} (h : F.R.HasH u v d) :
    F.R.HasH3 (Manin.W0 (PP) F.R.pX u v) (Manin.W1 (PP) F.R.pX (CR.pC A) (CR.pC B) u v)
      (Manin.W2 (PP) F.R.pX (CR.pC A) (CR.pC B) u v) ((d + 1) + (d + 1)) := by
  have hu : F.R.TE u d (F.R.coeff u d) := ⟨h.1, F.R.refl _⟩
  have hv : F.R.TE v d (F.R.coeff v d) := ⟨h.2.1, F.R.refl _⟩
  have hu1 : F.R.TE u (d + 1) F.R.zero := F.R.TE_low (Nat.lt_succ_self d) h.1
  have htv : F.R.TE ((PP).mul F.R.pX v) (d + 1) (F.R.mul F.R.one (F.R.coeff v d)) := F.R.TE_mul F.R.TE_X hv
  have hut : F.R.TE ((PP).mul u F.R.pX) (d + 1) (F.R.mul (F.R.coeff u d) F.R.one) :=
    F.R.TE_idx (Nat.add_comm 1 d) (F.R.TE_mul hu F.R.TE_X)
  have hAv : F.R.TE ((PP).mul (CR.pC A) v) (d + 1) F.R.zero :=
    F.R.TE_low (Nat.lt_succ_self d) (F.R.TE_mul (F.R.TE_C A) hv).1
  have hBv : F.R.DL ((PP).mul (CR.pC B) v) d := (F.R.TE_mul (F.R.TE_C B) hv).1
  have he := F.R.TE_sub hu1 htv
  have hf := F.R.TE_sub hut hAv
  have hs := F.R.TE_add hu1 htv
  -- `W₀`
  have h0 := F.R.TE_mul he he
  -- `W₂`
  have hq : F.R.DL ((PP).mul ((PP).mul ((PP).nc 4) (CR.pC B)) ((PP).mul v ((PP).add u ((PP).mul F.R.pX v))))
      ((d + 1) + d) := by
    have t1 := F.R.TE_mul (F.R.TE_nc 4) (F.R.TE_C B)
    have t2 := F.R.TE_mul hv hs
    exact (F.R.TE_mul t1 t2).1
  have h2' := F.R.TE_sub (F.R.TE_mul hf hf) (F.R.TE_low (dd_lt d) hq)
  -- `W₁`
  have h1b : F.R.DL ((PP).mul ((PP).mul ((PP).nc 2) (CR.pC B)) ((PP).mul v v)) (d + d) :=
    (F.R.TE_mul (F.R.TE_mul (F.R.TE_nc 2) (F.R.TE_C B)) (F.R.TE_mul hv hv)).1
  have h1 : F.R.DL (Manin.W1 (PP) F.R.pX (CR.pC A) (CR.pC B) u v) ((d + 1) + (d + 1)) := by
    unfold Manin.W1
    have hX : F.R.DL ((PP).add ((PP).mul ((PP).add u ((PP).mul F.R.pX v))
        ((PP).add ((PP).mul u F.R.pX) ((PP).mul (CR.pC A) v)))
        ((PP).mul ((PP).mul ((PP).mul ((PP).nc 2) (CR.pC B)) v) v)) ((d + 1) + (d + 1)) :=
      F.R.DL_add (F.R.DL_mul _ _ (F.R.TE_add hut hAv).1 _ _ hs.1).1 (F.R.DL_mono (dd_le d) (F.R.DL_resp (by
        show (PP).eqv _ _
        cring) h1b))
    exact F.R.DL_neg (F.R.DL_mul _ _ hX ((PP).nc 2) 0 (F.R.TE_nc 2).1).1
  refine ⟨?_, h1, ?_, ?_⟩
  · unfold Manin.W0; exact h0.1
  · unfold Manin.W2
    refine F.R.DL_resp ?_ h2'.1
    show (PP).eqv _ _
    cring
  · -- the top coefficients `v_d²` (of `W₀`) and `u_d²` (of `W₂`)
    have c0 : F.R.eqv (F.R.coeff (Manin.W0 (PP) F.R.pX u v) ((d + 1) + (d + 1)))
        (F.R.mul (F.R.coeff v d) (F.R.coeff v d)) := by
      unfold Manin.W0
      refine F.R.trans h0.2 ?_
      generalize F.R.coeff v d = y
      cring
    have c2 : F.R.eqv (F.R.coeff (Manin.W2 (PP) F.R.pX (CR.pC A) (CR.pC B) u v) ((d + 1) + (d + 1)))
        (F.R.mul (F.R.coeff u d) (F.R.coeff u d)) := by
      have e : (PP).eqv (Manin.W2 (PP) F.R.pX (CR.pC A) (CR.pC B) u v)
          ((PP).sub ((PP).mul ((PP).sub ((PP).mul u F.R.pX) ((PP).mul (CR.pC A) v))
            ((PP).sub ((PP).mul u F.R.pX) ((PP).mul (CR.pC A) v)))
            ((PP).mul ((PP).mul ((PP).nc 4) (CR.pC B)) ((PP).mul v ((PP).add u ((PP).mul F.R.pX v))))) := by
        unfold Manin.W2; cring
      refine F.R.trans (e _) (F.R.trans h2'.2 ?_)
      generalize F.R.coeff u d = y
      cring
    match h.2.2 with
    | Or.inl hu0 => exact Or.inr (Or.inr (fun x => F.mul_ne hu0 hu0 (F.R.trans (F.R.symm c2) x)))
    | Or.inr hv0 => exact Or.inl (fun x => F.mul_ne hv0 hv0 (F.R.trans (F.R.symm c0) x))

/-- **Gauss's lemma for linear forms**: heights add under multiplication. -/
theorem gauss {p q r s : List α} {m n : Nat} (h1 : F.R.HasH p q m) (h2 : F.R.HasH r s n) :
    F.R.HasH3 ((PP).mul p r) ((PP).add ((PP).mul p s) ((PP).mul q r)) ((PP).mul q s) (n + m) := by
  have tpr := F.R.DL_mul r n h2.1 p m h1.1
  have tps := F.R.DL_mul s n h2.2.1 p m h1.1
  have tqr := F.R.DL_mul r n h2.1 q m h1.2.1
  have tqs := F.R.DL_mul s n h2.2.1 q m h1.2.1
  refine ⟨tpr.1, F.R.DL_add tps.1 tqr.1, tqs.1, ?_⟩
  have cmid : F.R.eqv (F.R.coeff ((PP).add ((PP).mul p s) ((PP).mul q r)) (n + m))
      (F.R.add (F.R.mul (F.R.coeff p m) (F.R.coeff s n)) (F.R.mul (F.R.coeff q m) (F.R.coeff r n))) :=
    F.R.trans (F.R.coeff_padd _ _ _) (F.R.add_resp tps.2 tqr.2)
  cases hp : F.isZ (F.R.coeff p m) with
  | false =>
    have hp' := F.isZ_f _ hp
    cases hr : F.isZ (F.R.coeff r n) with
    | false => exact Or.inl (fun x => F.mul_ne hp' (F.isZ_f _ hr) (F.R.trans (F.R.symm tpr.2) x))
    | true =>
      have hr' := F.isZ_t _ hr
      have hs' : ¬ F.R.eqv (F.R.coeff s n) F.R.zero := match h2.2.2 with
        | Or.inl e => absurd hr' e
        | Or.inr e => e
      refine Or.inr (Or.inl (fun x => F.mul_ne hp' hs' ?_))
      refine F.R.trans ?_ (F.R.trans (F.R.symm cmid) x)
      exact F.R.symm (F.R.trans (F.R.resp_r _ (F.R.trans (F.R.mresp_r _ hr') (F.R.mul_zero _))) (F.R.add_zero _))
  | true =>
    have hp' := F.isZ_t _ hp
    have hq' : ¬ F.R.eqv (F.R.coeff q m) F.R.zero := match h1.2.2 with
      | Or.inl e => absurd hp' e
      | Or.inr e => e
    cases hr : F.isZ (F.R.coeff r n) with
    | false =>
      refine Or.inr (Or.inl (fun x => F.mul_ne hq' (F.isZ_f _ hr) ?_))
      refine F.R.trans ?_ (F.R.trans (F.R.symm cmid) x)
      exact F.R.symm (F.R.trans (F.R.resp_l _ (F.R.trans (F.R.mresp_l _ hp') (F.R.zero_mul _))) (F.R.zero_add _))
    | true =>
      have hr' := F.isZ_t _ hr
      have hs' : ¬ F.R.eqv (F.R.coeff s n) F.R.zero := match h2.2.2 with
        | Or.inl e => absurd hr' e
        | Or.inr e => e
      exact Or.inr (Or.inr (fun x => F.mul_ne hq' hs' (F.R.trans (F.R.symm tqs.2) x)))

end DF

end TDLean.PureReal

/-
  TDLean.Millennium.BSDCubeDerM -- **cheap kernel checks for the certificate `Λ_p'(1) # 0` of
  `x³ + y³ = p`, `p ≡ 4, 7, 8 (mod 9)`, long heads** (choice-free).

  The certificate `cube_der_apartC/K` of `BSDCubeDer3` has two costs that grow badly with the head `N0`:
  the theta table `ThOKX` evaluates `χ̃_{−27p²}` on a box of `~ n` points per coefficient, through `qX`, `cubX`
  (least factors of `27p²`, a Legendre symbol by counting squares, a root of `w² + w + 1` by search, unreduced
  powers), and the rational check `CcE` holds the whole exact sum of `N0` terms at once. Here, as in
  `BSDCubeCertM1–3` (rank 0) and `BSDp5Gen5`:

  * **`chiX_eqM`**: `χ̃_{−27p²} = chiXM p w` for a prime `p ≥ 5` and `w = wS p`, with the local symbol at `p`
    by powers mod `p` (`chiSM`, `chiIM`) and the factors at `3`, `p` written out;
  * **`ThRowXM.theta`**: the theta coefficient by rows (`row_eqM`, `O(√n)` points);
  * **`tb_aNX`**: from the decidable `TbOKXR` (zero off `n ≡ 1 (mod 3)`, a coprime split, or rows),
    `aₙ = tr[n − 1]` for the whole head;
  * `LwEF`, **`LwE_ge_step`**, **`CcE_of_Lw`**: the head sum `LwE` continued from checkpoints, so the
    rational check splits into pieces;
  * **`cube_der_apartCM`**, **`cube_der_apartKM`**: the certificates of `BSDCubeDer3` with these.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Millennium.BSDCubeDer3
import TDLean.Millennium.BSDCubeCertM3

namespace TDLean.Millennium.BSD.SX.CS.AD

open TDLean.Constructive TDLean.Constructive.Cx Q MCx
open TDLean.Factor.EuclidLoop (IsPrime)
open TDLean.Millennium.BSD.CF
open ZW

set_option linter.unusedSectionVars false
set_option linter.style.show false
set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

/-! ## 1. The character `χ̃_{−27p²}` with powers mod `p` -/

/-- `t^e mod l` for an integer `t`. -/
def ipwM (l t : ℤ) (e : ℕ) : ℤ := (pwM l (t : ZW) e).re

theorem ipw_cong (l t : ℤ) (e : ℕ) : l ∣ ipwM l t e - t ^ e := by
  have h := (pw_cong l (t : ZW) e).1
  rwa [← Int.cast_pow, re_intCast] at h

/-- The sextic index with the fast power. -/
def chiK6M (p : ℕ) (w t : ℤ) : ℕ :=
  if t % p = 0 then 6
  else if (ipwM p t (p / 6) - zz w 0) % p = 0 then 0
  else if (ipwM p t (p / 6) - zz w 1) % p = 0 then 1
  else if (ipwM p t (p / 6) - zz w 2) % p = 0 then 2
  else if (ipwM p t (p / 6) - zz w 3) % p = 0 then 3
  else if (ipwM p t (p / 6) - zz w 4) % p = 0 then 4 else 5

theorem chiK6M_eq (p : ℕ) (w t : ℤ) : chiK6 p w t = chiK6M p w t := by
  have e : ∀ c : ℤ, (t ^ (p / 6) - c) % (p : ℤ) = (ipwM p t (p / 6) - c) % p := fun c =>
    (emod_congM (ipw_cong (p : ℤ) t (p / 6)) c).symm
  unfold chiK6 chiK6M
  simp only [e]

/-- The cubic symbol at a split prime with the fast power. -/
def chiSM (l : ℕ) (w : ℤ) (z : ZW) : ZW :=
  uW (chiK6M l w (rhoW w z)) ^ 2 * cjW (uW (chiK6M l w (rhoW (-1 - w) z)) ^ 2)

theorem chiSM_eq (l : ℕ) (w : ℤ) (z : ZW) : chiS l w z = chiSM l w z := by
  unfold chiS c3 chi6 chiSM
  rw [chiK6M_eq, chiK6M_eq]

/-- The local cubic symbol at `p` with the fast powers (`w` a root of `w² + w + 1` mod `p`). -/
def chiLM (p : ℕ) (w : ℤ) (z : ZW) : ZW :=
  if p % 3 = 1 then chiSM p w z else if p % 3 = 2 then chiIM p z else 1

theorem chiLM_eq {p : ℕ} {w : ℤ} (hw : wS p = w) (z : ZW) : chiL p z = chiLM p w z := by
  unfold chiL chiLM
  rw [hw, chiSM_eq, chiIM_eq]

/-- **`χ̃_{−27p²}` written out**: `(N/3)³ [p ∤ N] · conj (χ₃³ χ_p²)`. -/
def chiXM (p : ℕ) (w : ℤ) (z : ZW) : ZW :=
  ((leg 3 (nW z) ^ 3 * (if nW z % (p : ℤ) = 0 then 0 else 1) : ℤ) : ZW) * cjW (chi3S z ^ 3 * chiLM p w z ^ 2)

theorem leg_sqM {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p) (u : ℤ) :
    leg p u ^ 2 = if u % (p : ℤ) = 0 then 0 else 1 := by
  cases Int.decEq (u % (p : ℤ)) 0 with
  | isTrue e =>
    rw [leg_dvd hp (Int.dvd_of_emod_eq_zero e), if_pos e]; rfl
  | isFalse ne =>
    rw [if_neg ne]
    rcases leg_unit hp (by omega) u (fun hd => ne (Int.emod_eq_zero_of_dvd hd)) with h | h <;> rw [h] <;> rfl

/-- **`χ̃_{−27p²} = chiXM p w`** for a prime `p ≥ 5`, `w = wS p`. -/
theorem chiX_eqM {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p) {w : ℤ} (hw : wS p = w) : chiX (Ec p) = chiXM p w :=
  funext fun z => by
    have h2 : p ≠ 2 := by omega
    have h3 : p ≠ 3 := by omega
    unfold chiX qX cubX chiXM
    rw [Ec_natAbs, pf_27p2 _ hp h2 h3, pf_27p2 _ hp h2 h3]
    have hc3 : chiL' 3 z = chi3S z := by unfold chiL'; rw [if_pos rfl]
    have hcp : chiL' p z = chiLM p w z := by unfold chiL'; rw [if_neg h3, chiLM_eq hw]
    rw [hc3, hcp, leg_sqM hp h5]

/-! ## 2. Theta coefficients by rows -/

/-- The theta weight of `χ̃_{−27p²}` with the fast symbol. -/
abbrev WfXM (p : ℕ) (w : ℤ) : ℤ → ℤ → ℤ := fun x y => trW (psiG (chiXM p w) ⟨x, y⟩)

/-- **The row statement for one table entry** with value `v`. -/
abbrev ThRowXM (p : ℕ) (w : ℤ) (v : ℤ) (m : ℕ) : Prop :=
  4 * (m + 1) < 3 * ((mbSc (m + 1) + 1) * (mbSc (m + 1) + 1)) ∧ mbSc (m + 1) ≤ m + 1 ∧
    (∀ i, i < 2 * mbSc (m + 1) + 1 → rowOKM (m + 1) ((i : ℤ) - mbSc (m + 1))) ∧
    tcS (fun i => rowVM (m + 1) (WfXM p w) ((i : ℤ) - mbSc (m + 1))) (2 * mbSc (m + 1) + 1) = 2 * v

instance (p : ℕ) (w v : ℤ) (m : ℕ) : Decidable (ThRowXM p w v m) := by unfold ThRowXM; infer_instance

theorem ThRowXM.theta {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p) {w : ℤ} (hw : wS p = w) {v : ℤ} {m : ℕ}
    (h : ThRowXM p w v m) : thetaG (chiX (Ec p)) (m + 1) = 2 * v := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rw [chiX_eqM hp h5 hw, thetaG_smallG (chiXM p w) h1 h2, ← h4]
  unfold tcBox
  exact tcS_congr _ fun i hi => row_eqM (WfXM p w) h1 (h3 i hi)

/-! ## 3. The table check -/

/-- One table entry: zero off `n ≡ 1 (mod 3)`, a coprime split, or rows. -/
abbrev TbOKXR (p : ℕ) (w : ℤ) (tr : BTM ℤ) (st : BTM ℕ) (m : ℕ) : Prop :=
  ((m + 1) % 3 = 1 ∨ tr.get 0 m = 0) ∧
  ((m + 1) % 3 = 1 →
    (st.get 0 m = 0 ∧ ThRowXM p w (tr.get 0 m) m) ∨
    (1 < st.get 0 m ∧ 1 < (m + 1) / st.get 0 m ∧ st.get 0 m * ((m + 1) / st.get 0 m) = m + 1 ∧
      Nat.gcd (st.get 0 m) ((m + 1) / st.get 0 m) = 1 ∧
      tr.get 0 m = tr.get 0 (st.get 0 m - 1) * tr.get 0 ((m + 1) / st.get 0 m - 1)))

instance (p : ℕ) (w : ℤ) (tr : BTM ℤ) (st : BTM ℕ) (m : ℕ) : Decidable (TbOKXR p w tr st m) := by
  unfold TbOKXR; infer_instance

section Tab

variable {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p) {w : ℤ} (hw : wS p = w) {k : ℤ} (hk : 4 * k + 1 = Ec p)
include hp h5 hw hk

theorem tb_aNX {tr : BTM ℤ} {st : BTM ℕ} {N : ℕ} (h : ∀ m, m < N + 1 → TbOKXR p w tr st m) :
    ∀ m, m < N + 1 → CF.aN (SX.WXc k) (m + 1) = tr.get 0 m := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro hm
    have hth := (SXT.L_WX_cont k).1 m
    rw [hk] at hth
    obtain ⟨h1, h2⟩ := h m hm
    by_cases h3 : (m + 1) % 3 = 1
    · rcases h2 h3 with ⟨-, hb⟩ | ⟨hu, hv, huv, hg, ht⟩
      · have := hb.theta hp h5 hw
        omega
      · generalize st.get 0 m = u at hu hv huv hg ht
        generalize (m + 1) / u = v at hv huv hg ht
        obtain ⟨lu, lv⟩ := lt_of_mul_gt1M hu hv huv
        have iu := ih (u - 1) (by omega) (by omega)
        have iv := ih (v - 1) (by omega) (by omega)
        rw [show u - 1 + 1 = u by omega] at iu
        rw [show v - 1 + 1 = v by omega] at iv
        rw [ht, ← huv, aN_copM _ (by omega) (by omega) hg, iu, iv]
    · have h0 := thetaG_mod3M (chiX (Ec p)) h3
      rcases h1 with h1 | h1
      · exact absurd h1 h3
      · omega

theorem tb_aNX_list {tr : BTM ℤ} {st : BTM ℕ} {N : ℕ} (h : ∀ m, m < N + 1 → TbOKXR p w tr st m) :
    ∀ m, m < N + 1 → (tr.toL (N + 1)).getD m 0 ≤ CF.aN (SX.WXc k) (m + 1) := fun m hm =>
  Int.le_of_eq ((BTM.toL_get tr hm).trans (tb_aNX hp h5 hw hk h m hm).symm)

end Tab

/-! ## 4. The head sum from checkpoints -/

/-- `LwE` continued for `k` more steps from the value `x` at `N`. -/
def LwEF (g : GQ) (U L : List Q) (A : List Int) (x : Q) (N : Nat) : Nat → Q
  | 0 => x
  | k + 1 => if A.getD (N + k + 1) 0 = 0 then LwEF g U L A x N k else LwEF g U L A x N k + hdE g U L A (N + k + 1)

theorem LwE_LwEF (g : GQ) (U L : List Q) (A : List Int) (N : Nat) :
    ∀ k, LwE g U L A (N + k) = LwEF g U L A (LwE g U L A N) N k
  | 0 => rfl
  | k + 1 => by
    show (if A.getD (N + k + 1) 0 = 0 then LwE g U L A (N + k)
      else LwE g U L A (N + k) + hdE g U L A (N + k + 1)) = _
    rw [LwE_LwEF g U L A N k]; rfl

theorem LwEF_mono (g : GQ) (U L : List Q) (A : List Int) {x y : Q} (h : Q.Le x y) (N : Nat) :
    ∀ k, Q.Le (LwEF g U L A x N k) (LwEF g U L A y N k)
  | 0 => h
  | k + 1 => by
    show Q.Le (if A.getD (N + k + 1) 0 = 0 then LwEF g U L A x N k else LwEF g U L A x N k + hdE g U L A (N + k + 1))
      (if A.getD (N + k + 1) 0 = 0 then LwEF g U L A y N k else LwEF g U L A y N k + hdE g U L A (N + k + 1))
    cases Int.decEq (A.getD (N + k + 1) 0) 0 with
    | isTrue hz => rw [if_pos hz, if_pos hz]; exact LwEF_mono g U L A h N k
    | isFalse hz => rw [if_neg hz, if_neg hz]; exact Q.add_le_add (LwEF_mono g U L A h N k) (Q.le_refl _)

/-- One checkpoint step: `x ≤ LwE N` and `X ≤ LwEF x N k` give `X ≤ LwE (N + k)`. -/
theorem LwE_ge_step {g : GQ} {U L : List Q} {A : List Int} {N k : Nat} {x X : Q}
    (h1 : Q.Le x (LwE g U L A N)) (h2 : Q.Le X (LwEF g U L A x N k)) : Q.Le X (LwE g U L A (N + k)) := by
  rw [LwE_LwEF g U L A N k]; exact Q.le_trans h2 (LwEF_mono g U L A h1 N k)

/-! The same continuation as one pass over the list suffixes (no indexed lookups in the kernel). -/

theorem dropS_tail {α : Type} : ∀ (l : List α) (n : Nat), (l.drop n).tail = l.drop (n + 1)
  | [], 0 => rfl
  | [], _ + 1 => rfl
  | _ :: _, 0 => rfl
  | _ :: l, n + 1 => dropS_tail l n

theorem dropS_head {α : Type} : ∀ (l : List α) (n : Nat) (d : α), (l.drop n).headD d = l.getD n d
  | [], 0, _ => rfl
  | [], _ + 1, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: l, n + 1, d => (dropS_head l n d).trans List.getD_cons_succ.symm

/-- The head term from its data. -/
def hdV (g : GQ) (u l : Q) (a : Int) (m : Nat) : Q :=
  if a < 0 then -(mq (-a).toNat * (UmE g m * u)) else mq a.toNat * (iLoE g m * l)

/-- One step of the head sum. -/
def stpE (g : GQ) (u l : Q) (a : Int) (m : Nat) (x : Q) : Q := if a = 0 then x else x + hdV g u l a m

/-- `k` steps of the head sum from `x`, the data read off the fronts of the lists, the term index from `m`. -/
def LwS (g : GQ) : List Q → List Q → List Int → Nat → Nat → Q → Q
  | _, _, _, _, 0, x => x
  | Us, Ls, As, m, k + 1, x => LwS g Us.tail Ls.tail As.tail (m + 1) k (stpE g (Us.headD 0) (Ls.headD 0) (As.headD 0) m x)

theorem LwEF_succ_left (g : GQ) (U L : List Q) (A : List Int) : ∀ (k : Nat) (x : Q) (N : Nat),
    LwEF g U L A x N (k + 1) =
      LwEF g U L A (stpE g (lgQ U (N + 1)) (lgQ L (N + 1)) (A.getD (N + 1) 0) (N + 1) x) (N + 1) k
  | 0, _, _ => rfl
  | k + 1, x, N => by
    show stpE g (lgQ U (N + (k + 1) + 1)) (lgQ L (N + (k + 1) + 1)) (A.getD (N + (k + 1) + 1) 0) (N + (k + 1) + 1)
        (LwEF g U L A x N (k + 1)) =
      stpE g (lgQ U (N + 1 + k + 1)) (lgQ L (N + 1 + k + 1)) (A.getD (N + 1 + k + 1) 0) (N + 1 + k + 1)
        (LwEF g U L A (stpE g (lgQ U (N + 1)) (lgQ L (N + 1)) (A.getD (N + 1) 0) (N + 1) x) (N + 1) k)
    rw [LwEF_succ_left g U L A k x N, show N + (k + 1) + 1 = N + 1 + k + 1 by omega]

theorem LwEF_eq_LwS (g : GQ) (U L : List Q) (A : List Int) : ∀ (k : Nat) (x : Q) (N : Nat),
    LwEF g U L A x N k = LwS g (U.drop (N + 1)) (L.drop (N + 1)) (A.drop (N + 1)) (N + 1) k x
  | 0, _, _ => rfl
  | k + 1, x, N => by
    rw [LwEF_succ_left, LwEF_eq_LwS g U L A k _ (N + 1)]
    show _ = LwS g (U.drop (N + 1)).tail (L.drop (N + 1)).tail (A.drop (N + 1)).tail (N + 1 + 1) k
      (stpE g ((U.drop (N + 1)).headD 0) ((L.drop (N + 1)).headD 0) ((A.drop (N + 1)).headD 0) (N + 1) x)
    rw [dropS_tail, dropS_tail, dropS_tail, dropS_head, dropS_head, dropS_head]
    rfl

/-- A checkpoint step with the streamed continuation. -/
theorem LwE_ge_stepS {g : GQ} {U L : List Q} {A : List Int} {N k : Nat} {x X : Q}
    (h1 : Q.Le x (LwE g U L A N))
    (h2 : Q.Le X (LwS g (U.drop (N + 1)) (L.drop (N + 1)) (A.drop (N + 1)) (N + 1) k x)) :
    Q.Le X (LwE g U L A (N + k)) :=
  LwE_ge_step h1 (by rw [LwEF_eq_LwS]; exact h2)

/-! ## 5. The tables `U`, `L` in one pass with running powers

The conditions `hU`, `hL` of `TabsE` at `m` contain `r^{m+1}` (and `e₀^{m+2}`), recomputed from scratch at every
index by `pwQ`; here a chunk of entries is one pass carrying the powers (`pwQ r (m + 2) = pwQ r (m + 1) · r`
definitionally) over the list suffixes. -/

/-- The condition `hU` of `TabsE` at `m`. -/
abbrev PU (g : GQ) (r : Q) (k : Nat) (U : List Q) (m : Nat) : Prop :=
  Q.Le (lgQ U (m + 1) + invSucc m * (pwQ r (m + 1) + invSucc k * (UmE g m * pwQ r (m + 1)))) (lgQ U m)

/-- The condition `hL` of `TabsE` at `m`. -/
abbrev PL (g : GQ) (r e0 : Q) (k : Nat) (L : List Q) (m : Nat) : Prop :=
  Q.Le (lgQ L m) (lgQ L (m + 1) + invSucc (m + 1) * (pwQ e0 (m + 2) + -(invSucc k * (UmE g (m + 1) * pwQ r (m + 2)))))

/-- `c` entries of `hU` from `m`, with `pr = r^{m+1}` and `Us` the suffix of `U` at `m`. -/
def chkU (g : GQ) (r : Q) (k : Nat) : List Q → Nat → Q → Nat → Bool
  | _, _, _, 0 => true
  | Us, m, pr, c + 1 =>
    if Q.Le (Us.tail.headD 0 + invSucc m * (pr + invSucc k * (UmE g m * pr))) (Us.headD 0) then
      chkU g r k Us.tail (m + 1) (pr * r) c
    else false

/-- `c` entries of `hL` from `m`, with `pe = e₀^{m+2}`, `pr = r^{m+2}`. -/
def chkL (g : GQ) (r e0 : Q) (k : Nat) : List Q → Nat → Q → Q → Nat → Bool
  | _, _, _, _, 0 => true
  | Ls, m, pe, pr, c + 1 =>
    if Q.Le (Ls.headD 0) (Ls.tail.headD 0 + invSucc (m + 1) * (pe + -(invSucc k * (UmE g (m + 1) * pr)))) then
      chkL g r e0 k Ls.tail (m + 1) (pe * e0) (pr * r) c
    else false

theorem chkU_ok (g : GQ) (r : Q) (k : Nat) (U : List Q) :
    ∀ (c m : Nat), chkU g r k (U.drop m) m (pwQ r (m + 1)) c = true → ∀ i, i < c → PU g r k U (m + i)
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | c + 1, m, h, i, hi => by
    have e1 : (U.drop m).tail = U.drop (m + 1) := dropS_tail U m
    have e2 : (U.drop m).headD 0 = lgQ U m := dropS_head U m 0
    have e3 : (U.drop (m + 1)).headD 0 = lgQ U (m + 1) := dropS_head U (m + 1) 0
    unfold chkU at h
    rw [e1, e2, e3] at h
    split at h
    · rename_i hq
      cases i with
      | zero => exact hq
      | succ j =>
        have := chkU_ok g r k U c (m + 1) h j (by omega)
        rwa [show m + 1 + j = m + (j + 1) by omega] at this
    · exact absurd h (by decide)

theorem chkL_ok (g : GQ) (r e0 : Q) (k : Nat) (L : List Q) :
    ∀ (c m : Nat), chkL g r e0 k (L.drop m) m (pwQ e0 (m + 2)) (pwQ r (m + 2)) c = true →
      ∀ i, i < c → PL g r e0 k L (m + i)
  | 0, _, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | c + 1, m, h, i, hi => by
    have e1 : (L.drop m).tail = L.drop (m + 1) := dropS_tail L m
    have e2 : (L.drop m).headD 0 = lgQ L m := dropS_head L m 0
    have e3 : (L.drop (m + 1)).headD 0 = lgQ L (m + 1) := dropS_head L (m + 1) 0
    unfold chkL at h
    rw [e1, e2, e3] at h
    split at h
    · rename_i hq
      cases i with
      | zero => exact hq
      | succ j =>
        have := chkL_ok g r e0 k L c (m + 1) h j (by omega)
        rwa [show m + 1 + j = m + (j + 1) by omega] at this
    · exact absurd h (by decide)

/-- The last check: `X ≤ LwE N` and `T ≤ X − Kt·At·r^{N+2}` give `T ≤ CcE … N`. -/
theorem CcE_of_Lw {g : GQ} {a b Bt : Nat} {U L : List Q} {A : List Int} {N : Nat} {X T : Q}
    (hX : Q.Le X (LwE g U L A N)) (hT : Q.Le T (X + -(Ktg a b * AtE g Bt (N + 1) * pwQ (rr a b) (N + 2)))) :
    Q.Le T (CcE g a b Bt U L A N) :=
  Q.le_trans hT (Q.add_le_add hX (Q.le_refl _))

/-! ## 6. The certificates -/

section Cert

variable {p : ℕ} (hp : IsPrime p) (h5 : 5 ≤ p) {w : ℤ} (hw : wS p = w) {k : ℤ} (hk : 4 * k + 1 = Ec p)
include hp hw hk

/-- **The certificate at `scC p`** (`p ≡ 4, 8 (mod 9)`) with the row table `TbOKXR`. -/
def cube_der_apartCM {B : ℕ} (hb : CBd (CF.aN (SX.WXc k)) B) {g : GQ} (V : GQValidC p h5 g) {a b : ℕ} {e0 : Q}
    (hG : R.Le (GkE g 1) (R.ofQ (rr a b))) (he0 : R.Le (R.ofQ e0) (R.exp (-R.exp (LbPE (scC p h5) 0))))
    (he00 : Q.Le 0 e0) {kk : ℕ} {U L : List Q} {M : ℕ} (ht : TabsE g (rr a b) e0 kk U L M) (tr : BTM ℤ)
    (st : BTM ℕ) (N0 : ℕ) (hNM : N0 ≤ M) (htb : ∀ m, m < N0 + 1 → TbOKXR p w tr st m) {T : Q}
    (hC : Q.Le T (CcE g a b 12 U L (tr.toL (N0 + 1)) N0)) {d : ℕ} (hT : Q.Le (invSucc d) (T + T)) :
    Apart0 (LamPED (scC p h5) (-1) (CF.aN (SX.WXc k)) hb oneB) :=
  apart_of_re (d := d) (R.le_trans (R.ofQ_le hT) (LamPED_one_geE (scC p h5) g V.ok (CF.aN (SX.WXc k)) hb hG he0 he00
    ht (tr.toL (N0 + 1)) N0 hNM (tb_aNX_list hp h5 hw hk htb) (a_kX_bd k) hC))

/-- **The certificate at `scK p`** (`p ≡ 7 (mod 9)`) with the row table `TbOKXR`. -/
def cube_der_apartKM {B : ℕ} (hb : CBd (CF.aN (SX.WXc k)) B) {g : GQ} (V : GQValidK p h5 g) {a b : ℕ} {e0 : Q}
    (hG : R.Le (GkE g 1) (R.ofQ (rr a b))) (he0 : R.Le (R.ofQ e0) (R.exp (-R.exp (LbPE (scK p h5) 0))))
    (he00 : Q.Le 0 e0) {kk : ℕ} {U L : List Q} {M : ℕ} (ht : TabsE g (rr a b) e0 kk U L M) (tr : BTM ℤ)
    (st : BTM ℕ) (N0 : ℕ) (hNM : N0 ≤ M) (htb : ∀ m, m < N0 + 1 → TbOKXR p w tr st m) {T : Q}
    (hC : Q.Le T (CcE g a b 12 U L (tr.toL (N0 + 1)) N0)) {d : ℕ} (hT : Q.Le (invSucc d) (T + T)) :
    Apart0 (LamPED (scK p h5) (-1) (CF.aN (SX.WXc k)) hb oneB) :=
  apart_of_re (d := d) (R.le_trans (R.ofQ_le hT) (LamPED_one_geE (scK p h5) g V.ok (CF.aN (SX.WXc k)) hb hG he0 he00
    ht (tr.toL (N0 + 1)) N0 hNM (tb_aNX_list hp h5 hw hk htb) (a_kX_bd k) hC))

end Cert

end TDLean.Millennium.BSD.SX.CS.AD

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.chiX_eqM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.chiX_eqM

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.tb_aNX' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.tb_aNX

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.LwE_ge_step' depends on axioms: [propext] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.LwE_ge_step

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.cube_der_apartCM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.cube_der_apartCM

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.cube_der_apartKM' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.cube_der_apartKM

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.LwE_ge_stepS' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.LwE_ge_stepS

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.chkU_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.chkU_ok

/-- info: 'TDLean.Millennium.BSD.SX.CS.AD.chkL_ok' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms TDLean.Millennium.BSD.SX.CS.AD.chkL_ok

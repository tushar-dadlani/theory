/-
  TDLean.PureReal.PRoots -- **H489: the root bound for polynomials over a discrete field, monic polynomials
  determined by their roots, and distinct points of `F_p`, with no axioms at all** (move 12).

  * **`DF.root_bound`**: a polynomial of degree `≤ n` with nonzero `n`-th coefficient has no `n + 1` (or more)
    pairwise distinct roots;
  * **`DF.eq_prodLin`**: a monic polynomial of degree `n` vanishing at `n` pairwise distinct points `L` is
    `Π_{c ∈ L} (X − c)`; `DF.pe_of_TE0` (degree `0`: a constant);
  * in `F_p` (`p = j + 2`): `Fp.ne_of_lt` (`c' < c < p` ⇒ `c' ≢ c`), lists with decreasing entries below `p` are
    pairwise distinct (`Fp.dist_desc`), `Fp.rangeD m = [m − 1, …, 1, 0]` (`rangeD_desc`).

  Guards: `TDLean/Audit/PureRealWave589.lean` (every headline: "does not depend on any axioms").
-/
import TDLean.PureReal.PSynth

set_option autoImplicit false

namespace TDLean.PureReal

namespace DF

variable {α : Type} (F : DF α)

/-- **The root bound.** -/
theorem root_bound {h : List α} {n : Nat} {c : α} (hh : F.R.TE h n c) (hc : ¬ F.R.eqv c F.R.zero)
    {L : List α} (hd : F.R.Dist L) (hv : F.R.AllV h L) (hl : n < L.length) : False := by
  have e := F.divL L h hd hv
  have tP := F.R.prodLin_TE L
  cases hz : F.allZ (F.quoL L h) with
  | true =>
    have e2 : F.R.PE h [] := F.R.pe_trans e (F.R.pe_trans (F.R.pmul_resp_r (F.allZ_t hz) _) (F.R.pmul_nil_r _))
    exact hc (F.R.trans (F.R.symm hh.2) (e2 n))
  | false =>
    have t := F.R.DL_mul _ _ (F.dg_DL (F.quoL L h)) _ _ tP.1
    have hne : ¬ F.R.eqv (F.R.coeff (F.R.pmul (F.R.prodLin L) (F.quoL L h)) (F.dg (F.quoL L h) + L.length))
        F.R.zero := fun x => F.mul_ne (fun y => F.one_ne_zero (F.R.trans (F.R.symm tP.2) y)) (F.dg_top hz)
        (F.R.trans (F.R.symm t.2) x)
    have hlt : n < F.dg (F.quoL L h) + L.length := Nat.lt_of_lt_of_le hl (Nat.le_add_left _ _)
    exact hne (F.R.trans (F.R.symm (e _)) (hh.1 _ hlt))

/-- Degree `0`: a constant. -/
theorem pe_of_TE0 {q : List α} {c : α} (h : F.R.TE q 0 c) : F.R.PE q [c]
  | 0 => h.2
  | k + 1 => F.R.trans (h.1 (k + 1) (Nat.succ_pos k)) (match k with
    | 0 => F.R.refl _
    | _ + 1 => F.R.refl _)

/-- **A monic polynomial of degree `|L|` vanishing on `L` is `Π_{c∈L}(X − c)`.** -/
theorem eq_prodLin {h : List α} {L : List α} (hh : F.R.TE h L.length F.R.one) (hd : F.R.Dist L)
    (hv : F.R.AllV h L) : F.R.PE h (F.R.prodLin L) := by
  have e := F.divL L h hd hv
  have hq : F.R.TE (F.quoL L h) 0 F.R.one :=
    F.monic_quot (F.R.prodLin_TE L) (F.R.TE_resp e (F.R.refl _) (F.R.TE_idx (Nat.zero_add _).symm hh))
  exact F.R.pe_trans e (F.R.pe_trans (F.R.pmul_resp_r (F.pe_of_TE0 hq) _) (F.R.pe_trans (F.R.pmul_comm _ _)
    (F.R.pmul_one _)))

end DF

namespace Fp

variable (q : Nat)

/-- `c' + e ≢ c'` for `0 < e < p`, in the form used by `CR.AllNe`. -/
theorem ne_shift {c' e : Nat} (he : 0 < e) (hl : e < q + 1) : ¬ FE q (c' + q * (c' + e)) 0 := fun h => by
  have h1 : FE q (c' + q * (c' + e) + e) (0 + e) := fe_add q h (fe_refl q e)
  have h2 : FE q (c' + q * (c' + e) + e) 0 := zero_of_dvd q ⟨c' + e, by nring⟩
  have h3 : FE q e 0 := fe_trans q (fe_trans q (fe_of_eq q (Nat.zero_add e).symm) (fe_symm q h1)) h2
  have := eq_zero_of_dvd_lt q (dvd_of_zero q h3) hl
  rw [this] at he
  exact Nat.lt_irrefl 0 he

theorem ex_add_of_lt {a b : Nat} (h : a < b) : ∃ e, b = a + e ∧ 0 < e :=
  match ex_le h with
  | ⟨c, hc⟩ => ⟨c + 1, by rw [hc]; exact (Nat.succ_add a c), Nat.succ_pos c⟩

/-- `c' < c < p` ⇒ `c' ≢ c`. -/
theorem ne_of_lt {c' c : Nat} (h : c' < c) (hc : c < q + 1) : ¬ FE q (c' + q * c) 0 :=
  match ex_add_of_lt h with
  | ⟨e, he, hpos⟩ => by
    rw [he]
    exact ne_shift q hpos (Nat.lt_of_le_of_lt (Nat.le_add_left e c') (he ▸ hc))

/-- All entries are below `c`. -/
def AllLt (c : Nat) : List Nat → Prop
  | [] => True
  | c' :: L => c' < c ∧ AllLt c L

/-- Entries strictly decreasing. -/
def Desc : List Nat → Prop
  | [] => True
  | c :: L => AllLt c L ∧ Desc L

theorem allLt_mono {c d : Nat} (h : c ≤ d) : ∀ L : List Nat, AllLt c L → AllLt d L
  | [], _ => trivial
  | _ :: L, ⟨h1, h2⟩ => ⟨Nat.lt_of_lt_of_le h1 h, allLt_mono h L h2⟩

theorem allNe_of (j : Nat) (hp : Factor.EuclidLoop.IsPrime (j + 2)) {c : Nat} (hc : c < j + 2) :
    ∀ L : List Nat, AllLt c L → (fpDF j hp).R.AllNe c L
  | [], _ => trivial
  | _ :: L, ⟨h1, h2⟩ => ⟨ne_of_lt (j + 1) h1 hc, allNe_of j hp hc L h2⟩

/-- **Decreasing lists below `p` are pairwise distinct in `F_p`.** -/
theorem dist_desc (j : Nat) (hp : Factor.EuclidLoop.IsPrime (j + 2)) :
    ∀ L : List Nat, Desc L → AllLt (j + 2) L → (fpDF j hp).R.Dist L
  | [], _, _ => trivial
  | _ :: L, ⟨d1, d2⟩, ⟨l1, l2⟩ => ⟨allNe_of j hp l1 L d1, dist_desc j hp L d2 l2⟩

/-- `[m − 1, …, 1, 0]`. -/
def rangeD : Nat → List Nat
  | 0 => []
  | m + 1 => m :: rangeD m

theorem rangeD_lt : ∀ m : Nat, AllLt m (rangeD m)
  | 0 => trivial
  | m + 1 => ⟨Nat.lt_succ_self m, allLt_mono (Nat.le_succ m) _ (rangeD_lt m)⟩

theorem rangeD_desc : ∀ m : Nat, Desc (rangeD m)
  | 0 => trivial
  | m + 1 => ⟨rangeD_lt m, rangeD_desc m⟩

theorem rangeD_len : ∀ m : Nat, (rangeD m).length = m
  | 0 => rfl
  | m + 1 => congrArg Nat.succ (rangeD_len m)

end Fp

end TDLean.PureReal

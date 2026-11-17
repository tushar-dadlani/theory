/-
  TDLean.Constructive.CxGramCert -- **W880: the Gram interval certificate in the constructive reals** (move 10 of
  `docs/rh_status.md`: the Weil Gram-matrix certificates, transferred from the axiom-free tower).

  The certificate and its checker live in the PureReal tower (`TDLean.PureReal.Ram.gramCert`, plain rational
  arithmetic, decided by the kernel; soundness `Ram.gram_psd_of_cert`, no axioms). Here it is transferred through the
  R8 bridge (`PureBridge.toR`/`ofR`, mutually inverse, order and arithmetic preserved):
  * `Cx.InBoxC lo hi W`: a constructive real matrix with `lo_ij ≤ W_ij ≤ hi_ij` (the endpoints are the certificate's
    pure rationals, read through `PureBridge.toQ`);
  * `Cx.qfC W c c = Σᵢ cᵢ Σⱼ cⱼ W_ij` for constructive reals;
  * **`Cx.gram_psd_cx`**: `gramCert k D d B K ρ lo hi = true`, `InBoxC lo hi W` ⇒ `qfC W c c ≥ 0` for every constructive
    real vector `c` of length `k`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.PureReal.PRamGram
import TDLean.PureReal.Bridge

namespace TDLean.Constructive

open Q

namespace Cx

open PureBridge

/-- A row of the box. -/
def InBoxRowC : List PureReal.Q → List PureReal.Q → List R → Prop
  | [], [], [] => True
  | l :: lo, h :: hi, x :: xs => R.Le (R.ofQ (toQ l)) x ∧ R.Le x (R.ofQ (toQ h)) ∧ InBoxRowC lo hi xs
  | [], [], _ :: _ => False
  | [], _ :: _, _ => False
  | _ :: _, [], _ => False
  | _ :: _, _ :: _, [] => False

/-- **The box** `lo ≤ W ≤ hi`, entrywise. -/
def InBoxC : List (List PureReal.Q) → List (List PureReal.Q) → List (List R) → Prop
  | [], [], [] => True
  | l :: lo, h :: hi, x :: xs => InBoxRowC l h x ∧ InBoxC lo hi xs
  | [], [], _ :: _ => False
  | [], _ :: _, _ => False
  | _ :: _, [], _ => False
  | _ :: _, _ :: _, [] => False

def innerC : List R → List R → R
  | [], _ => R.ofQ 0
  | _ :: _, [] => R.ofQ 0
  | x :: r, b :: v => b * x + innerC r v

/-- **`Σᵢ uᵢ (Wᵢ · v)`.** -/
def qfC : List (List R) → List R → List R → R
  | [], _, _ => R.ofQ 0
  | _ :: _, _, [] => R.ofQ 0
  | r :: rs, v, a :: u => a * innerC r v + qfC rs v u

theorem le_of_box {l : PureReal.Q} {x : R} (h : R.Le (R.ofQ (toQ l)) x) :
    PureReal.R.Le (PureReal.R.ofQ l) (PureBridge.ofR x) :=
  le_iffR.mpr (R.le_trans (R.le_of_eqv (toR_ofQ l)) (R.le_trans h (R.le_of_eqv (R.eqv_symm (toR_ofR x)))))

theorem ge_of_box {h : PureReal.Q} {x : R} (hx : R.Le x (R.ofQ (toQ h))) :
    PureReal.R.Le (PureBridge.ofR x) (PureReal.R.ofQ h) :=
  le_iffR.mpr (R.le_trans (R.le_of_eqv (toR_ofR x)) (R.le_trans hx (R.le_of_eqv (R.eqv_symm (toR_ofQ h)))))

theorem box_row : ∀ (lo hi : List PureReal.Q) (x : List R), InBoxRowC lo hi x →
    PureReal.Ram.InBoxRowR lo hi (x.map PureBridge.ofR)
  | [], [], [], _ => trivial
  | l :: lo, h :: hi, x :: xs, hb => ⟨le_of_box hb.1, ge_of_box hb.2.1, box_row lo hi xs hb.2.2⟩
  | [], [], _ :: _, hb => hb.elim
  | [], _ :: _, _, hb => hb.elim
  | _ :: _, [], _, hb => hb.elim
  | _ :: _, _ :: _, [], hb => hb.elim

theorem box_mat : ∀ (lo hi : List (List PureReal.Q)) (X : List (List R)), InBoxC lo hi X →
    PureReal.Ram.InBoxR lo hi (X.map (fun r => r.map PureBridge.ofR))
  | [], [], [], _ => trivial
  | l :: lo, h :: hi, x :: X, hb => ⟨box_row l h x hb.1, box_mat lo hi X hb.2⟩
  | [], [], _ :: _, hb => hb.elim
  | [], _ :: _, _, hb => hb.elim
  | _ :: _, [], _, hb => hb.elim
  | _ :: _, _ :: _, [], hb => hb.elim

theorem toR_zero : R.Eqv (PureBridge.toR (PureReal.R.ofQ 0)) (R.ofQ 0) :=
  R.eqv_trans (toR_ofQ 0) (R.ofQ_eqv (by decide))

theorem toR_inner : ∀ (r v : List R),
    R.Eqv (PureBridge.toR (PureReal.Ram.innerRR (r.map PureBridge.ofR) (v.map PureBridge.ofR))) (innerC r v)
  | [], _ => toR_zero
  | _ :: _, [] => toR_zero
  | x :: r, b :: v => R.eqv_trans (toR_add _ _) (R.add_respects (R.eqv_trans (toR_mul _ _)
      (R.mul_respects (toR_ofR b) (toR_ofR x))) (toR_inner r v))

theorem toR_qf (v : List R) : ∀ (X : List (List R)) (u : List R),
    R.Eqv (PureBridge.toR (PureReal.Ram.qfRR (X.map (fun r => r.map PureBridge.ofR)) (v.map PureBridge.ofR) (u.map PureBridge.ofR))) (qfC X v u)
  | [], _ => toR_zero
  | _ :: _, [] => toR_zero
  | x :: X, a :: u => R.eqv_trans (toR_add _ _) (R.add_respects (R.eqv_trans (toR_mul _ _)
      (R.mul_respects (toR_ofR a) (toR_inner x v))) (toR_qf v X u))

theorem map_len' {α β : Type} (f : α → β) : ∀ l : List α, (l.map f).length = l.length
  | [] => rfl
  | _ :: l => congrArg Nat.succ (map_len' f l)

/-- **Gram positivity from a certificate, in the constructive reals.** -/
theorem gram_psd_cx {k : Nat} {D : PureReal.Q} {d B : Nat} {K Rs : List (List PureReal.Z)}
    {lo hi : List (List PureReal.Q)} (hc : PureReal.Ram.gramCert k D d B K Rs lo hi = true)
    (W : List (List R)) (hW : InBoxC lo hi W) (c : List R) (hl : c.length = k) : R.Le (R.ofQ 0) (qfC W c c) := by
  have h := PureReal.Ram.gram_psd_of_cert hc _ (box_mat lo hi W hW) (c.map PureBridge.ofR) (by rw [map_len']; exact hl)
  have h2 := le_iffR.mp h
  exact R.le_trans (R.le_of_eqv (R.eqv_symm toR_zero)) (R.le_trans h2 (R.le_of_eqv (toR_qf c W c)))

end Cx

end TDLean.Constructive

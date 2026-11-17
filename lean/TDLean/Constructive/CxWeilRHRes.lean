/-
  TDLean.Constructive.CxWeilRHRes -- **W875: weighted residues at the roots of a polynomial** (Move 7, stage 4,
  route M step 3).

  For a list of points `zs` away from `∂r` (`Cx.BdFar r E w`) and a weight `h` holomorphic on a big square:
  * `Cx.hIns r E zs`: the points of `zs` whose rational approximant (index `wE (wE E)`) lies inside `r` with margin
    `1/(wE E + 1)` (a computable sublist, independent of `h`);
  * **`Cx.hres_in`**: for such a point, `∮_{∂r} h(z)/(z − w) dz = 2πi h(w)` (`Cx.windh_lin` at the approximant);
  * **`Cx.hres_out`**: for the others, `|z − w|` is bounded below on all of `r` and `∮_{∂r} h(z)/(z − w) dz = 0`
    (`Cx.windh_zero` with `G = z − w`);
  * **`Cx.hres_list`**: `∮_{∂r} h · Σⱼ 1/(z − zⱼ) = 2πi Σ_{w ∈ hIns} h(w)` — no separation, repetitions allowed;
  * `Cx.hres_count` (`h ≡ 1`): `∮_{∂r} Σⱼ 1/(z − zⱼ) = 2πi · #hIns`;
  * **`Cx.poly_wres`**: for a monic polynomial `p` with `|p| ≥ 1/(c+1)` on `∂r`, its roots (`Cx.pfactor`) give both
    identities, every listed inside root is in `r` and is a root of `p`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxWindWeight
import TDLean.Constructive.CxRootSep

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The inside list -/

/-- The approximant of `w` (index `wE (wE E)`) is inside `r` with margin `1/(wE E + 1)`. -/
abbrev HIn (r : Rct) (E : Nat) (w : Cx) : Prop :=
  WIn r (w.re.seq (wE (wE E))) (w.im.seq (wE (wE E))) (invSucc (wE E))

/-- The points of the list declared inside. -/
def hIns (r : Rct) (E : Nat) : List Cx → List Cx
  | [] => []
  | w :: zs => if HIn r E w then w :: hIns r E zs else hIns r E zs

/-- `Σ_{w ∈ l} h(w)`. -/
def hsumL (h : Cx → Cx) : List Cx → Cx
  | [] => ofR (R.ofQ 0)
  | w :: l => h w + hsumL h l

theorem hIns_mem (r : Rct) (E : Nat) : ∀ (zs : List Cx) (w : Cx), w ∈ hIns r E zs → w ∈ zs ∧ HIn r E w
  | [], _, h => nomatch h
  | v :: zs, w, h => by
    by_cases hv : HIn r E v
    · have h' : w ∈ v :: hIns r E zs := by
        have e : hIns r E (v :: zs) = v :: hIns r E zs := if_pos hv
        rw [e] at h; exact h
      rcases List.mem_cons.1 h' with e | e
      · exact ⟨e ▸ List.Mem.head _, e ▸ hv⟩
      · exact ⟨List.Mem.tail _ (hIns_mem r E zs w e).1, (hIns_mem r E zs w e).2⟩
    · have h' : w ∈ hIns r E zs := by
        have e : hIns r E (v :: zs) = hIns r E zs := if_neg hv
        rw [e] at h; exact h
      exact ⟨List.Mem.tail _ (hIns_mem r E zs w h').1, (hIns_mem r E zs w h').2⟩

theorem wE_mono {a b : Nat} (h : a ≤ b) : wE a ≤ wE b := by show 2 * (2 * a + 1) + 1 ≤ 2 * (2 * b + 1) + 1; omega
theorem wE_le_wE2 (E : Nat) : wE E ≤ wE (wE E) := wE_mono (wE_ge E)

/-- A point declared inside is in `r`. -/
theorem hin_in {r : Rct} {E : Nat} {w : Cx} (hI : HIn r E w) : r.In w :=
  ⟨in_of hI.1.1 hI.1.2 (invSucc_anti (wE_le_wE2 E)) (R.lower_seq _ _) (R.upper_seq _ _),
   in_of hI.2.1 hI.2.2 (invSucc_anti (wE_le_wE2 E)) (R.lower_seq _ _) (R.upper_seq _ _)⟩

theorem hIns_in {r : Rct} {E : Nat} {zs : List Cx} {w : Cx} (h : w ∈ hIns r E zs) : w ∈ zs ∧ r.In w :=
  ⟨(hIns_mem r E zs w h).1, hin_in (hIns_mem r E zs w h).2⟩

/-! ## The approximant -/

theorem hq_eps (E0 : Nat) :
    Q.Le ((invSucc (wE E0) + invSucc (wE E0)) + invSucc (2 * E0 + 1)) (invSucc E0) :=
  Q.le_trans (Q.add_le_add (Q.le_of_eqv (invSucc_double (2 * E0 + 1))) (Q.le_refl _)) (Q.le_of_eqv (invSucc_double E0))

theorem hq_he (E : Nat) : Q.Lt (invSucc (wE E) + invSucc (wE (wE E))) (invSucc E) := by
  have h1 : Q.Le (invSucc (wE E) + invSucc (wE (wE E))) (invSucc (2 * E + 1)) :=
    Q.le_trans (Q.add_le_add (Q.le_refl _) (invSucc_anti (wE_le_wE2 E)))
      (Q.le_of_eqv_of_le (Q.eqv_symm (invSucc_double (2 * E + 1))) (Q.le_refl _))
  have h2 : Q.Lt (invSucc (2 * E + 1)) (invSucc E) := by
    unfold Q.Lt invSucc; simp only; push_cast; omega
  exact Q.lt_of_le_of_lt h1 h2

theorem hq_near (w : Cx) (N : Nat) :
    R.Le (norm (w + -ctr (w.re.seq N) (w.im.seq N))) (R.ofQ (invSucc N + invSucc N)) :=
  R.le_trans (R.le_of_eqv (norm_sub_comm w _))
    (ctr_near (near_abs (R.lower_seq _ _) (R.upper_seq _ _)) (near_abs (R.lower_seq _ _) (R.upper_seq _ _)))

/-- Neither inside nor outside: contradicts `BdFar`. -/
theorem hq_edge {r : Rct} {w : Cx} {E : Nat} (hfar : BdFar r E w)
    (hI : ¬ HIn r E w) (hO : ¬ WOut r (w.re.seq (wE (wE E))) (w.im.seq (wE (wE E))) (invSucc (wE E))) : False := by
  have hρ0 := invSucc_nonneg (wE E)
  have o1 : Q.Le r.x1 (w.re.seq (wE (wE E)) + invSucc (wE E)) := Q.le_of_not_lt' fun h => hO (Or.inl h)
  have o2 : Q.Le (w.re.seq (wE (wE E)) + -invSucc (wE E)) r.x2 := Q.le_of_not_lt' fun h => hO (Or.inr (Or.inl h))
  have o3 : Q.Le r.y1 (w.im.seq (wE (wE E)) + invSucc (wE E)) :=
    Q.le_of_not_lt' fun h => hO (Or.inr (Or.inr (Or.inl h)))
  have o4 : Q.Le (w.im.seq (wE (wE E)) + -invSucc (wE E)) r.y2 :=
    Q.le_of_not_lt' fun h => hO (Or.inr (Or.inr (Or.inr h)))
  have hx1 := R.lower_seq w.re (wE (wE E))
  have hx2 := R.upper_seq w.re (wE (wE E))
  have hy1 := R.lower_seq w.im (wE (wE E))
  have hy2 := R.upper_seq w.im (wE (wE E))
  match (inferInstance : Decidable (Q.Lt r.x1 (w.re.seq (wE (wE E)) + -invSucc (wE E)))) with
  | isFalse a1 => exact (edge_v (Q.le_of_lt r.hy) hρ0 (fun t => (hfar t).2.2.1) (Q.le_of_not_lt' a1) o1 o3 o4
      hx1 hx2 hy1 hy2 (hq_he E))
  | isTrue a1 =>
    match (inferInstance : Decidable (Q.Lt (w.re.seq (wE (wE E)) + invSucc (wE E)) r.x2)) with
    | isFalse a2 => exact (edge_v (Q.le_of_lt r.hy) hρ0 (fun t => (hfar t).2.2.2) o2 (Q.le_of_not_lt' a2) o3 o4
        hx1 hx2 hy1 hy2 (hq_he E))
    | isTrue a2 =>
      match (inferInstance : Decidable (Q.Lt r.y1 (w.im.seq (wE (wE E)) + -invSucc (wE E)))) with
      | isFalse a3 => exact (edge_h (Q.le_of_lt r.hx) hρ0 (fun t => (hfar t).1) (Q.le_of_not_lt' a3) o3 o1 o2
          hx1 hx2 hy1 hy2 (hq_he E))
      | isTrue a3 =>
        match (inferInstance : Decidable (Q.Lt (w.im.seq (wE (wE E)) + invSucc (wE E)) r.y2)) with
        | isFalse a4 => exact (edge_h (Q.le_of_lt r.hx) hρ0 (fun t => (hfar t).2.1) o4 (Q.le_of_not_lt' a4) o1 o2
            hx1 hx2 hy1 hy2 (hq_he E))
        | isTrue a4 => exact hI ⟨⟨a1, a2⟩, ⟨a3, a4⟩⟩

/-! ## One point -/

/-- On `∂r` the kernels of index `wE E + 1` and `wE c' + 1` agree (`c' ≥ E`). -/
theorem hres_pt {h : Cx → Cx} {w z : Cx} {E c' : Nat} (hc : E ≤ c') (hz : Far 0 0 E (z + -w)) :
    Eqv (h z * wkn w (wE E + 1) z)
      (wFh h (fun z => z + -w) (fun _ => ofR (R.ofQ 1)) (2 * (2 * c' + 1) + 1 + 1) z) :=
  mul_respects (eqv_refl _) (eqv_trans (kern0_inv (Nat.le_refl _) (far_low hz))
    (eqv_trans (eqv_symm (kern0_inv (c := E) (E' := 2 * (2 * c' + 1) + 1) (wE_mono hc) (far_low hz)))
      (eqv_symm (one_mul_eqv _))))

/-- Transfer along the boundary. -/
theorem hres_bd {r : Rct} {h : Cx → Cx} {w : Cx} {E c' M : Nat} (hc : E ≤ c') (hfar : BdFar r E w)
    {ω1 ω2 : Nat → Nat} (hU : UCS r.In (fun z => h z * wkn w (wE E + 1) z) ω1)
    (hV : UCS r.In (wFh h (fun z => z + -w) (fun _ => ofR (R.ofQ 1)) (2 * (2 * c' + 1) + 1 + 1)) ω2) (hM : r.Bd M) :
    Eqv (rint (fun z => h z * wkn w (wE E + 1) z) r hU hM)
      (rint (wFh h (fun z => z + -w) (fun _ => ofR (R.ofQ 1)) (2 * (2 * c' + 1) + 1 + 1)) r hV hM) :=
  rint_congr_bd hU hV hM hM
    (fun y t hy => by
      rcases hy with rfl | rfl
      · exact hres_pt hc (hfar t).1
      · exact hres_pt hc (hfar t).2.1)
    (fun x t hx => by
      rcases hx with rfl | rfl
      · exact hres_pt hc (hfar t).2.2.1
      · exact hres_pt hc (hfar t).2.2.2)

section Pt
variable {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {w : Cx} {E : Nat} (hfar : BdFar r E w)
  {rB : Rct} {h h' : Cx → Cx} (hHB : HoloR rB h h') (z0 : Cx) (L' : Nat)
  (hsub : ∀ z, R.Le (norm (z + -z0)) (R.ofQ (mq (4 * (L' + 1)))) → rB.In z)
  (hin : ∀ z, r.In z → R.Le (norm (z + -z0)) (R.ofQ (mq (L' + 1) * invSucc 3)))

/-- The weight on `r`. -/
abbrev hHr : HoloR r h h' := hHB.restrict (fun z hz => hsub z (R.le_trans (hin z hz) (R.ofQ_le (q_quarter_le L'))))

include hM hM1 hfar hHB hsub hin in
/-- **Inside**: `∮_{∂r} h(z)/(z − w) dz = 2πi h(w)`. -/
theorem hres_in (hI : HIn r E w) {ω : Nat → Nat} (hU : UCS r.In (fun z => h z * wkn w (wE E + 1) z) ω) :
    Eqv (rint (fun z => h z * wkn w (wE E + 1) z) r hU hM) (c2pi * h w) := by
  have hwin : r.In w := hin_in hI
  have hρ0 := invSucc_nonneg (wE E)
  have hpx := abs_between (Q.le_of_lt (Q.lt_of_lt_of_le hI.1.1 (Q.sub_le_nn hρ0)))
    (Q.le_of_lt (Q.lt_of_le_of_lt (Q.le_add_of_nonneg_right hρ0) hI.1.2)) hM.x1 hM.x2
  have hpy := abs_between (Q.le_of_lt (Q.lt_of_lt_of_le hI.2.1 (Q.sub_le_nn hρ0)))
    (Q.le_of_lt (Q.lt_of_le_of_lt (Q.le_add_of_nonneg_right hρ0) hI.2.2)) hM.y1 hM.y2
  have hL := windh_lin hM hwin hI.1.1 hI.1.2 hI.2.1 hI.2.2 (hq_near w (wE (wE E))) (hq_eps (wE E)) hHB z0 L' hsub hin
    hM1 hpx hpy (hHr hHB z0 L' hsub hin)
  exact eqv_trans (hres_bd (c' := 2 * wE E + 1) (by unfold wE; omega) hfar hU _ hM) hL

include hM hM1 hfar hHB hsub hin in
/-- **Outside**: `∮_{∂r} h(z)/(z − w) dz = 0`. -/
theorem hres_out (hI : ¬ HIn r E w) {Bw MB : Nat} (hnw : R.Le (norm w) (R.ofQ (mq Bw))) (hMB : rB.Bd MB)
    {ω : Nat → Nat} (hU : UCS r.In (fun z => h z * wkn w (wE E + 1) z) ω) :
    Eqv (rint (fun z => h z * wkn w (wE E + 1) z) r hU hM) (ofR (R.ofQ 0)) := by
  have hO : WOut r (w.re.seq (wE (wE E))) (w.im.seq (wE (wE E))) (invSucc (wE E)) :=
    match (inferInstance : Decidable (WOut r (w.re.seq (wE (wE E))) (w.im.seq (wE (wE E))) (invSucc (wE E)))) with
    | isTrue hO => hO
    | isFalse hO => False.elim (hq_edge hfar hI hO)
  have hfq : ∀ z, r.In z → Far (w.re.seq (wE (wE E))) (w.im.seq (wE (wE E))) (wE E) z := fun z hz => by
    rcases hO with h | h | h | h
    · exact Or.inl (far_lo (Q.le_of_lt h) hz.1.1)
    · exact Or.inl (far_hi (Q.le_of_lt h) hz.1.2)
    · exact Or.inr (far_lo (Q.le_of_lt h) hz.2.1)
    · exact Or.inr (far_hi (Q.le_of_lt h) hz.2.2)
  have hlow : ∀ z, r.In z → R.Le (R.ofQ (invSucc (2 * wE E + 1))) (norm (z + -w)) := fun z hz => by
    have e : Eqv (z + -ctr (w.re.seq (wE (wE E))) (w.im.seq (wE (wE E))))
        ((z + -w) + (w + -ctr (w.re.seq (wE (wE E))) (w.im.seq (wE (wE E))))) :=
      CE.eqv [z, w, ctr (w.re.seq (wE (wE E))) (w.im.seq (wE (wE E)))] (e1 := .add (.var 0) (.neg (.var 2)))
        (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.var 2)))) (fun v => by cering) (fun v => by cering)
    have h1 := R.le_trans (farw_norm (hfq z hz)) (R.le_trans (R.le_of_eqv (norm_respects e)) (norm_add_le _ _))
    have h2 := R.le_trans h1 (R.add_le_add (R.le_refl _) (hq_near w (wE (wE E))))
    have q : Q.Le (invSucc (2 * wE E + 1) + (invSucc (wE (wE E)) + invSucc (wE (wE E)))) (invSucc (wE E)) :=
      Q.le_trans (Q.add_le_add (Q.le_refl _) (Q.le_of_eqv (invSucc_double (2 * wE E + 1)))) (Q.le_of_eqv (invSucc_double (wE E)))
    exact R.le_of_add_le_add_r (Y := R.ofQ (invSucc (wE (wE E)) + invSucc (wE (wE E))))
      (R.le_trans (R.le_of_eqv_of_le R.ofQ_add (R.ofQ_le q)) h2)
  have hsub3 : ∀ z, r.In z → ∀ v, DB z 3 v → rB.In v := fun z hz v hv => by
    refine hsub v ?_
    have e : Eqv (v + -z0) ((v + -z) + (z + -z0)) :=
      CE.eqv [v, z, z0] (e1 := .add (.var 0) (.neg (.var 2)))
        (e2 := .add (.add (.var 0) (.neg (.var 1))) (.add (.var 1) (.neg (.var 2)))) (fun v => by cering) (fun v => by cering)
    refine R.le_trans (R.le_of_eqv (norm_respects e)) (R.le_trans (norm_add_le _ _) ?_)
    refine R.le_trans (R.add_le_add hv (hin z hz)) (R.le_trans (R.le_of_eqv R.ofQ_add) (R.ofQ_le ?_))
    exact q_db _ (Nat.le_add_left 1 L')
  have h0 := windh_zero (holoLin0 hMB w hnw) hsub3 hlow (hHr hHB z0 L' hsub hin) hM hM1 (holoLin0 hM w hnw)
  exact eqv_trans (hres_bd (c' := 2 * wE E + 1) (by unfold wE; omega) hfar hU _ hM) h0

end Pt

/-! ## The list -/

/-- Uniform continuity of `h · wkn w` on `r`. -/
def hwkn_ucs {r : Rct} {h h' : Cx → Cx} (hH : HoloR r h h') (w : Cx) (m : Nat) {B : Nat}
    (hb : ∀ z, r.In z → PBox 0 0 B (z + -w)) : {ω : Nat → Nat // UCS r.In (fun z => h z * wkn w m z) ω} :=
  ⟨_, ucs_mul hH.uF (wkn_ucs w m hb) hH.bF (fun z hz => kern_bd_box (hb z hz))⟩

theorem hmul_zero_alg (a : Cx) : Eqv (a * ofR (R.ofQ 0)) (ofR (R.ofQ 0)) := fc6 a

/-- Uniform continuity of `h · Σⱼ wkn zⱼ` on `r`, the modulus as data. -/
def hws_ucs {r : Rct} {h h' : Cx → Cx} (hH : HoloR r h h') (m : Nat) {B : Nat} : (zs : List Cx) →
    (∀ w, w ∈ zs → ∀ z, r.In z → PBox 0 0 B (z + -w)) → {ω : Nat → Nat // UCS r.In (fun z => h z * wsumL zs m z) ω}
  | [], _ => ⟨fun k => k, ucs_congr' (ucs_const r.In (ofR (R.ofQ 0))) (fun z => eqv_symm (hmul_zero_alg (h z)))⟩
  | w :: zs, hb => ⟨_, ucs_congr' (ucs_add (hwkn_ucs hH w m (hb w (List.Mem.head _))).2
      (hws_ucs hH m zs (fun w' hw' => hb w' (List.Mem.tail _ hw'))).2) (fun z => eqv_symm (mul_add _ _ _))⟩

theorem hc2_alg (c a S : Cx) : Eqv (c * a + c * S) (c * (a + S)) := eqv_symm (mul_add _ _ _)

theorem hc0_alg (c S : Cx) : Eqv (ofR (R.ofQ 0) + c * S) (c * S) := zero_add' _

section List
variable {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {E B Bw : Nat}
  {rB : Rct} {MB : Nat} (hMB : rB.Bd MB) {h h' : Cx → Cx} (hHB : HoloR rB h h') (z0 : Cx) (L' : Nat)
  (hsub : ∀ z, R.Le (norm (z + -z0)) (R.ofQ (mq (4 * (L' + 1)))) → rB.In z)
  (hin : ∀ z, r.In z → R.Le (norm (z + -z0)) (R.ofQ (mq (L' + 1) * invSucc 3)))

include hM hM1 hMB hHB hsub hin in
/-- **Weighted residues at a list of points**: `∮_{∂r} h · Σⱼ 1/(z − zⱼ) = 2πi Σ_{w ∈ hIns} h(w)`. -/
theorem hres_list : ∀ (zs : List Cx) (_hb : ∀ w, w ∈ zs → ∀ z, r.In z → PBox 0 0 B (z + -w))
    (_hf : ∀ w, w ∈ zs → BdFar r E w) (_hn : ∀ w, w ∈ zs → R.Le (norm w) (R.ofQ (mq Bw)))
    {ω : Nat → Nat} (hU : UCS r.In (fun z => h z * wsumL zs (wE E + 1) z) ω),
    Eqv (rint (fun z => h z * wsumL zs (wE E + 1) z) r hU hM) (c2pi * hsumL h (hIns r E zs))
  | [], _, _, _, _, hU => eqv_trans (rint_congr hU (ucs_const r.In (ofR (R.ofQ 0))) hM hM
      (fun z _ => hmul_zero_alg (h z))) (eqv_trans (rint_zero _ hM) (eqv_symm (hmul_zero_alg c2pi)))
  | w :: zs, hb, hf, hn, _, hU => by
    have hH := hHr hHB z0 L' hsub hin
    have U1 := (hwkn_ucs hH w (wE E + 1) (hb w (List.Mem.head _))).2
    have U2 := (hws_ucs hH (wE E + 1) zs (fun w' hw' => hb w' (List.Mem.tail _ hw'))).2
    have hS := ucs_add U1 U2
    have e1 : Eqv (rint (fun z => h z * wsumL (w :: zs) (wE E + 1) z) r hU hM)
        (rint (fun z => h z * wkn w (wE E + 1) z) r U1 hM + rint (fun z => h z * wsumL zs (wE E + 1) z) r U2 hM) :=
      eqv_trans (rint_congr hU hS hM hM (fun z _ => mul_add _ _ _)) (rint_add U1 U2 hS hM)
    have ih := hres_list zs (fun w' hw' => hb w' (List.Mem.tail _ hw')) (fun w' hw' => hf w' (List.Mem.tail _ hw'))
      (fun w' hw' => hn w' (List.Mem.tail _ hw')) U2
    by_cases hv : HIn r E w
    · have e : hIns r E (w :: zs) = w :: hIns r E zs := if_pos hv
      rw [e]
      exact eqv_trans e1 (eqv_trans (add_respects (hres_in hM hM1 (hf w (List.Mem.head _)) hHB z0 L' hsub hin hv U1) ih)
        (hc2_alg _ _ _))
    · have e : hIns r E (w :: zs) = hIns r E zs := if_neg hv
      rw [e]
      exact eqv_trans e1 (eqv_trans (add_respects (hres_out hM hM1 (hf w (List.Mem.head _)) hHB z0 L' hsub hin hv
        (hn w (List.Mem.head _)) hMB U1) ih) (hc0_alg _ _))

end List

theorem hsumL_one : ∀ l : List Cx, Eqv (hsumL (fun _ => ofR (R.ofQ 1)) l) (ofR (R.ofQ (mq l.length)))
  | [] => eqv_symm ofR_mq0
  | _ :: l => eqv_trans (add_respects (eqv_refl _) (hsumL_one l))
      (eqv_trans (add_respects (eqv_symm ofR_mq1) (eqv_refl _)) (ofR_mq_add 1 l.length))

/-- **The count** (`h ≡ 1`): `∮_{∂r} Σⱼ 1/(z − zⱼ) = 2πi · #hIns`. -/
theorem hres_count {r : Rct} {M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {E B Bw : Nat} {rB : Rct} {MB : Nat}
    (hMB : rB.Bd MB) (z0 : Cx) (L' : Nat)
    (hsub : ∀ z, R.Le (norm (z + -z0)) (R.ofQ (mq (4 * (L' + 1)))) → rB.In z)
    (hin : ∀ z, r.In z → R.Le (norm (z + -z0)) (R.ofQ (mq (L' + 1) * invSucc 3)))
    (zs : List Cx) (hb : ∀ w, w ∈ zs → ∀ z, r.In z → PBox 0 0 B (z + -w))
    (hf : ∀ w, w ∈ zs → BdFar r E w) (hn : ∀ w, w ∈ zs → R.Le (norm w) (R.ofQ (mq Bw)))
    {ω : Nat → Nat} (hU : UCS r.In (wsumL zs (wE E + 1)) ω) :
    Eqv (rint (wsumL zs (wE E + 1)) r hU hM) (c2pi * ofR (R.ofQ (mq (hIns r E zs).length))) := by
  have U := (hws_ucs (holoOne r) (wE E + 1) zs hb).2
  have e := hres_list hM hM1 hMB (holoOne rB) z0 L' hsub hin zs hb hf hn U
  exact eqv_trans (rint_congr hU U hM hM (fun z _ => eqv_symm (one_mul_eqv _)))
    (eqv_trans e (mul_respects (eqv_refl _) (hsumL_one _)))

/-! ## Polynomials -/

/-- The computed roots of a monic polynomial lie in the disc of radius `sepρ`. -/
theorem root_norm_sep {M m : Nat} {p : List Cx} (hlen : p.length = m + 2) (hlead : Eqv (pcoef p (m + 1)) (ofR (R.ofQ 1)))
    {w : Cx} (hw : w ∈ (pfactor (m + 1) p hlen hlead).1) : R.Le (norm w) (R.ofQ (mq (sepρ p m M))) := by
  have hpw := parts_le (root_bound hlen hlead (pfactor_root hlen hlead hw))
  exact R.le_trans (norm_le_parts (R.le_trans hpw.1 (le_bound_succ _)) (R.le_trans hpw.2 (le_bound_succ _)))
    (R.ofQ_le (ofInt_le (Int.ofNat_le.2 (by show 2 * (1 + R.bound (rbT p m)) ≤ 2 * M + 2 * (1 + R.bound (rbT p m)); omega))))

/-- **Weighted residues for a monic polynomial.** For `p` monic of degree `m + 1` with `|p| ≥ 1/(c+1)` on `∂r`
  and a weight `h` holomorphic on a big square, the computed roots inside `r` (`hIns`, repetitions allowed) satisfy
  `∮_{∂r} h · Σⱼ 1/(z − zⱼ) = 2πi Σ_{w ∈ hIns} h(w)` and `∮_{∂r} Σⱼ 1/(z − zⱼ) = 2πi · #hIns`; each of them is in `r`
  and is a root of `p`. (On `∂r`, `Σⱼ 1/(z − zⱼ) = p′/p`: `Cx.poly_wind_lb`.) -/
theorem poly_wres {r : Rct} {M m c : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {p : List Cx} (hlen : p.length = m + 2)
    (hlead : Eqv (pcoef p (m + 1)) (ofR (R.ofQ 1))) (hlow : BdLow r p c) {rB : Rct} {MB : Nat} (hMB : rB.Bd MB)
    {h h' : Cx → Cx} (hHB : HoloR rB h h') (z0 : Cx) (L' : Nat)
    (hsub : ∀ z, R.Le (norm (z + -z0)) (R.ofQ (mq (4 * (L' + 1)))) → rB.In z)
    (hin : ∀ z, r.In z → R.Le (norm (z + -z0)) (R.ofQ (mq (L' + 1) * invSucc 3)))
    {ω ω' : Nat → Nat}
    (hU : UCS r.In (fun z => h z * wsumL (pfactor (m + 1) p hlen hlead).1 (wE (sepE p m M c) + 1) z) ω)
    (hU' : UCS r.In (wsumL (pfactor (m + 1) p hlen hlead).1 (wE (sepE p m M c) + 1)) ω') :
    Eqv (rint (fun z => h z * wsumL (pfactor (m + 1) p hlen hlead).1 (wE (sepE p m M c) + 1) z) r hU hM)
        (c2pi * hsumL h (hIns r (sepE p m M c) (pfactor (m + 1) p hlen hlead).1)) ∧
      Eqv (rint (wsumL (pfactor (m + 1) p hlen hlead).1 (wE (sepE p m M c) + 1)) r hU' hM)
        (c2pi * ofR (R.ofQ (mq (hIns r (sepE p m M c) (pfactor (m + 1) p hlen hlead).1).length))) ∧
      ∀ w, w ∈ hIns r (sepE p m M c) (pfactor (m + 1) p hlen hlead).1 → r.In w ∧ Eqv (peval p w) (ofR (R.ofQ 0)) :=
  ⟨hres_list hM hM1 hMB hHB z0 L' hsub hin _ (lb_box hM hlen hlead) (lb_far hM hlen hlead hlow)
      (fun w hw => root_norm_sep (M := M) hlen hlead hw) hU,
    hres_count hM hM1 hMB z0 L' hsub hin _ (lb_box hM hlen hlead) (lb_far hM hlen hlead hlow)
      (fun w hw => root_norm_sep (M := M) hlen hlead hw) hU',
    fun w hw => ⟨(hIns_in hw).2, pfactor_root hlen hlead (hIns_in hw).1⟩⟩

end Cx

end TDLean.Constructive

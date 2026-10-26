/-
  TDLean.Constructive.CxRoucheSc -- **W433: Rouché counting for a rescaled model**, toward pointwise ⇒ uniform RH.

  Two monic models `f`, `g` of the same function come with different scales (`G ≈ κ_f f ≈ κ_g g`), so Rouché is
  applied to `κ f` against `g`.  The winding number does not see the constant: on `∂r`,
  `(κ f)′ · kern₀(κ f) = f′ · kern₀(f)` (`Cx.wF_scale`), so `∮ (κf)′/(κf) = 2πi · #{roots of f inside}`
  (`Cx.poly_count_sc`), and **`κ f`, `g` with `|κf − g| + 1/(c+1) ≤ |g|` on `∂r`, `|κ| ≤ 1`, have the same number of
  roots inside** (`Cx.rouche_count_sc`).  The inside/outside split of `Cx.poly_wind_lb` covers every computed root
  (`Cx.wcount_cover`), so **a root inside `r` makes the inside list non-empty** (`Cx.ins_pos`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxRouchePoly
import TDLean.Constructive.CxArgMul

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

theorem peval_pder_pscale (c : Cx) : ∀ (p : List Cx) (x : Cx), Eqv (peval (pder (pscale c p)) x) (c * peval (pder p) x)
  | [], _ => eqv_symm (mul_zero_eqv _)
  | a :: p, x => eqv_trans (peval_pder_cons (c * a) (pscale c p) x) (eqv_trans (add_respects (peval_pscale c p x)
      (mul_respects (eqv_refl _) (peval_pder_pscale c p x))) (eqv_trans (pi3 _ _ _ _)
        (mul_respects (eqv_refl _) (eqv_symm (peval_pder_cons a p x)))))

/-- `(κP′) · kern₀(κP) = P′ · kern₀(P)` where both are bounded below. -/
theorem wF_scale {κ P P' Q' : Cx} {cP cK E1 E2 : Nat} (h1 : 2 * (2 * cP + 1) + 1 ≤ E1) (h2 : 2 * (2 * cK + 1) + 1 ≤ E2)
    (hP : R.Le (R.ofQ (invSucc cP)) (norm P)) (hK : R.Le (R.ofQ (invSucc cK)) (norm Q')) (hQ : Eqv Q' (κ * P))
    (ak : Apart0 κ) {D : Cx} (hD : Eqv D (κ * P')) :
    Eqv (D * kern 0 0 (E2 + 1) Q') (P' * kern 0 0 (E1 + 1) P) := by
  have hK' : R.Le (R.ofQ (invSucc cK)) (norm (κ * P)) := R.le_trans hK (R.le_of_eqv (norm_respects hQ))
  have e1 : Eqv (kern 0 0 (E2 + 1) Q') (inv κ ak * inv P ⟨cP, hP⟩) :=
    eqv_trans (kern_respects 0 0 _ hQ) (eqv_trans (kern0_inv h2 hK') (inv_mul_split ak ⟨cP, hP⟩ ⟨cK, hK'⟩))
  exact eqv_trans (mul_respects hD e1) (eqv_trans (m4_alg _ _ _ _) (eqv_trans (mul_respects (mul_inv κ ak) (eqv_refl _))
    (eqv_trans (one_mul_eqv _) (mul_respects (eqv_refl _) (eqv_symm (kern0_inv h1 hP))))))

/-- **The winding number of `κ p`** is the number of roots of `p` inside. -/
theorem poly_count_sc {r : Rct} {M m c c' E' : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {p : List Cx} (hlen : p.length = m + 2)
    (hlead : Eqv (pcoef p (m + 1)) (ofR (R.ofQ 1))) (hlow : BdLow r p c) {κ : Cx} (ak : Apart0 κ)
    (hlowK : BdLow r (pscale κ p) c') (hE : 2 * (2 * c' + 1) + 1 ≤ E') :
    Eqv (windI (polyHolo (pscale κ p) hM) (E' + 1) hM)
      (c2pi * ofR (R.ofQ (mq (poly_wind_lb hM hM1 hlen hlead hlow).1.1.length))) := by
  have hE0 : 2 * (2 * c + 1) + 1 ≤ 2 * (2 * c + 1) + 1 := Nat.le_refl _
  have key : ∀ x, R.Le (R.ofQ (invSucc c)) (norm (peval p x)) → R.Le (R.ofQ (invSucc c')) (norm (peval (pscale κ p) x)) →
      Eqv (wF (peval (pscale κ p)) (peval (pder (pscale κ p))) (E' + 1) x)
        (wF (peval p) (peval (pder p)) (2 * (2 * c + 1) + 1 + 1) x) :=
    fun x h1 h2 => wF_scale hE0 hE h1 h2 (peval_pscale κ p x) ak (peval_pder_pscale κ p x)
  refine eqv_trans (rint_congr_bd ((polyHolo (pscale κ p) hM).ucs (E' + 1)).2
    ((polyHolo p hM).ucs (2 * (2 * c + 1) + 1 + 1)).2 hM hM ?_ ?_) (poly_count hM hM1 hlen hlead hlow hE0)
  · intro y t hy
    rcases hy with rfl | rfl
    · exact key _ (hlow t).1 (hlowK t).1
    · exact key _ (hlow t).2.1 (hlowK t).2.1
  · intro x t hx
    rcases hx with rfl | rfl
    · exact key _ (hlow t).2.2.1 (hlowK t).2.2.1
    · exact key _ (hlow t).2.2.2 (hlowK t).2.2.2

theorem low_of_scale {κ : Cx} (hκ : R.Le (norm κ) (R.ofQ 1)) {p : List Cx} {x : Cx} {c : Nat}
    (h : R.Le (R.ofQ (invSucc c)) (norm (peval (pscale κ p) x))) : R.Le (R.ofQ (invSucc c)) (norm (peval p x)) :=
  R.le_trans h (R.le_trans (R.le_of_eqv (norm_respects (peval_pscale κ p x))) (R.le_trans (norm_mul_le _ _)
    (R.le_trans (R.mul_le_mul_nonneg hκ (norm_nonneg _)) (R.le_of_eqv (RE.eqv [norm (peval p x)]
      (e1 := .mul (.const 1) (.var 0)) (e2 := .var 0) fun v => by qr2)))))

theorem lowf_sc {r : Rct} {κ : Cx} (hκ : R.Le (norm κ) (R.ofQ 1)) {p : List Cx} {c : Nat}
    (h : BdLow r (pscale κ p) c) : BdLow r p c := fun t =>
  ⟨low_of_scale hκ (h t).1, low_of_scale hκ (h t).2.1, low_of_scale hκ (h t).2.2.1, low_of_scale hκ (h t).2.2.2⟩

/-- **Rouché's theorem, counting roots, for a rescaled model**: monic `f`, `g`, `|κ| ≤ 1`,
  `|κf − g| + 1/(c+1) ≤ |g|` on `∂r` ⇒ `f` and `g` have the same number of roots inside `r`. -/
theorem rouche_count_sc {r : Rct} {M c mf mg : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {f g : List Cx}
    (hf : f.length = mf + 2) (hfl : Eqv (pcoef f (mf + 1)) (ofR (R.ofQ 1)))
    (hg : g.length = mg + 2) (hgl : Eqv (pcoef g (mg + 1)) (ofR (R.ofQ 1)))
    {κ : Cx} (ak : Apart0 κ) (hκ : R.Le (norm κ) (R.ofQ 1)) (hR : BdRou r (peval (pscale κ f)) (peval g) c) :
    (poly_wind_lb hM hM1 hf hfl (lowf_sc hκ (rou_lowF hR))).1.1.length =
      (poly_wind_lb hM hM1 hg hgl (rou_lowG hR)).1.1.length := by
  have hE : 2 * (2 * c + 1) + 1 ≤ 2 * (2 * c + 1) + 1 := Nat.le_refl _
  have eF := poly_count_sc hM hM1 hf hfl (lowf_sc hκ (rou_lowF hR)) ak (rou_lowF hR) hE
  have eG := poly_count hM hM1 hg hgl (rou_lowG hR) hE
  have eR := rouche (polyHolo (pscale κ f) hM) (polyHolo g hM) hE hM hM1 hR
  have h0 : R.Le (norm (c2pi * ofR (R.ofQ (ofInt ((poly_wind_lb hM hM1 hf hfl (lowf_sc hκ (rou_lowF hR))).1.1.length : Int))) +
      -(c2pi * ofR (R.ofQ (ofInt ((poly_wind_lb hM hM1 hg hgl (rou_lowG hR)).1.1.length : Int)))))) (R.ofQ 1) :=
    R.le_trans (R.le_of_eqv (norm_zero_eqv (eqv_trans (add_respects (eqv_symm (eqv_trans (eqv_symm eR) eF)) (eqv_refl _))
      (eqv_trans (add_respects (eqv_refl _) (neg_respects (eqv_symm eG))) (sub_self_zero _)))))
      (R.ofQ_le (by unfold Q.Le; decide))
  exact Int.ofNat.inj (int_close h0)

/-- **Rouché counting, both models rescaled**: monic `f`, `g`, `|κ_f|, |κ_g| ≤ 1`,
  `|κ_f f − κ_g g| + 1/(c+1) ≤ |κ_g g|` on `∂r` ⇒ the same number of roots of `f` and `g` inside `r`. -/
theorem rouche_count_sc2 {r : Rct} {M c mf mg : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {f g : List Cx}
    (hf : f.length = mf + 2) (hfl : Eqv (pcoef f (mf + 1)) (ofR (R.ofQ 1)))
    (hg : g.length = mg + 2) (hgl : Eqv (pcoef g (mg + 1)) (ofR (R.ofQ 1)))
    {κf κg : Cx} (af : Apart0 κf) (hκf : R.Le (norm κf) (R.ofQ 1)) (ag : Apart0 κg) (hκg : R.Le (norm κg) (R.ofQ 1))
    (hR : BdRou r (peval (pscale κf f)) (peval (pscale κg g)) c) :
    (poly_wind_lb hM hM1 hf hfl (lowf_sc hκf (rou_lowF hR))).1.1.length =
      (poly_wind_lb hM hM1 hg hgl (lowf_sc hκg (rou_lowG hR))).1.1.length := by
  have hE : 2 * (2 * c + 1) + 1 ≤ 2 * (2 * c + 1) + 1 := Nat.le_refl _
  have eF := poly_count_sc hM hM1 hf hfl (lowf_sc hκf (rou_lowF hR)) af (rou_lowF hR) hE
  have eG := poly_count_sc hM hM1 hg hgl (lowf_sc hκg (rou_lowG hR)) ag (rou_lowG hR) hE
  have eR := rouche (polyHolo (pscale κf f) hM) (polyHolo (pscale κg g) hM) hE hM hM1 hR
  have h0 : R.Le (norm (c2pi * ofR (R.ofQ (ofInt ((poly_wind_lb hM hM1 hf hfl (lowf_sc hκf (rou_lowF hR))).1.1.length : Int))) +
      -(c2pi * ofR (R.ofQ (ofInt ((poly_wind_lb hM hM1 hg hgl (lowf_sc hκg (rou_lowG hR))).1.1.length : Int)))))) (R.ofQ 1) :=
    R.le_trans (R.le_of_eqv (norm_zero_eqv (eqv_trans (add_respects (eqv_symm (eqv_trans (eqv_symm eR) eF)) (eqv_refl _))
      (eqv_trans (add_respects (eqv_refl _) (neg_respects (eqv_symm eG))) (sub_self_zero _)))))
      (R.ofQ_le (by unfold Q.Le; decide))
  exact Int.ofNat.inj (int_close h0)

/-! ## Every computed root is inside or outside -/

theorem wcount_cover {r : Rct} {E B M : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) : ∀ (zs : List Cx)
    (hb : ∀ w, w ∈ zs → ∀ z, r.In z → PBox 0 0 B (z + -w)) (hf : ∀ w, w ∈ zs → BdFar r E w) (w : Cx), w ∈ zs →
    w ∈ (wcount hM hM1 zs hb hf).1.1 ∨ w ∈ (wcount hM hM1 zs hb hf).1.2
  | [], _, _, _, h => nomatch h
  | a :: zs, hb, hf, w, h => by
    have ih := wcount_cover hM hM1 zs (fun w' hw' => hb w' (List.Mem.tail _ hw')) (fun w' hw' => hf w' (List.Mem.tail _ hw')) w
    unfold wcount
    dsimp only
    split
    · rcases List.mem_cons.1 h with rfl | h'
      · exact Or.inl (List.Mem.head _)
      · rcases ih h' with h1 | h2
        · exact Or.inl (List.Mem.tail _ h1)
        · exact Or.inr h2
    · rcases List.mem_cons.1 h with rfl | h'
      · exact Or.inr (List.Mem.head _)
      · rcases ih h' with h1 | h2
        · exact Or.inl h1
        · exact Or.inr (List.Mem.tail _ h2)

/-- **A root inside `r` makes the inside list non-empty.** -/
theorem ins_pos {r : Rct} {M m c : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {p : List Cx} (hlen : p.length = m + 2)
    (hlead : Eqv (pcoef p (m + 1)) (ofR (R.ofQ 1))) (hlow : BdLow r p c) {w : Cx}
    (hw : w ∈ (pfactor (m + 1) p hlen hlead).1) (hin : r.In w) : 1 ≤ (poly_wind_lb hM hM1 hlen hlead hlow).1.1.length := by
  have hc := wcount_cover hM hM1 _ (lb_box hM hlen hlead) (lb_far hM hlen hlead hlow) w hw
  have hs := (poly_wind_lb hM hM1 hlen hlead hlow).2
  rcases hc with h1 | h2
  · exact List.length_pos_of_mem h1
  · exact absurd hin (hs.2.2.1 w h2).1

/-- Members of the inside list are computed roots inside `r`. -/
theorem ins_mem {r : Rct} {M m c : Nat} (hM : r.Bd M) (hM1 : 1 ≤ M) {p : List Cx} (hlen : p.length = m + 2)
    (hlead : Eqv (pcoef p (m + 1)) (ofR (R.ofQ 1))) (hlow : BdLow r p c) {w : Cx}
    (hw : w ∈ (poly_wind_lb hM hM1 hlen hlead hlow).1.1) : w ∈ (pfactor (m + 1) p hlen hlead).1 ∧ r.In w :=
  (wcount hM hM1 _ (lb_box hM hlen hlead) (lb_far hM hlen hlead hlow)).2.2.1 w hw

/-- The first computed root inside `r` (data). -/
def insHead : List Cx → Cx
  | [] => ofR (R.ofQ 0)
  | a :: _ => a

theorem insHead_mem : ∀ {L : List Cx}, 1 ≤ L.length → insHead L ∈ L
  | [], h => absurd h (by simp)
  | _ :: _, _ => List.Mem.head _

end Cx

end TDLean.Constructive

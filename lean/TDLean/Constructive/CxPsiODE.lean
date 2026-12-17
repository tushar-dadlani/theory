/-
  TDLean.Constructive.CxPsiODE -- **W430: `G′ = −(η + E)G` on the half-plane of a power saving**.

  With `G = (s−1)ζ = 1 + (s−1)η`, `G′ = η + (s−1)η′` and `E = Σ (ψ(n+1) − (n+1))Δₙ` (W428), the function
  `F = G′ + (η + E)G` (`Cx.pF`) is holomorphic on `MDom` (W427, W429) and vanishes on `Re s > 1`, where
  `η + E = Σ Λ(n)n^{−s} − 1/(s−1) = −G′/G` (`Cx.pF_zero_right`); the identity principle along W381's horizontal
  chains gives **`Cx.psi_G_identity`**: `F = 0`, i.e. `G′ = −(η + E)G`, on all of `Re s ≥ θ + 1/(L+1)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEtaDM
import TDLean.Constructive.CxPsiSer
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- **`F = G′ + (η + E)G`** on `MDom`. -/
def pF {σ0 : R} {C : Nat} (hP : CBnd cψ σ0 C) (h0 : R.Le (R.ofQ 0) σ0) (j S : Nat) (s : Cx)
    (hs : MDom σ0 j j S s) : Cx :=
  (eta j S s (md_edom h0 hs).1 (md_edom h0 hs).2 + (s + -ofR (R.ofQ 1)) * etaD j S s (md_edom h0 hs).1 (md_edom h0 hs).2) +
    (eta j S s (md_edom h0 hs).1 (md_edom h0 hs).2 + dcSer cψ hP hs.2 (mdom_re hs)) *
      zeta1 j S s (md_edom h0 hs).1 (md_edom h0 hs).2

theorem pF_resp {σ0 : R} {C : Nat} (hP : CBnd cψ σ0 C) (h0 : R.Le (R.ofQ 0) σ0) (j S : Nat)
    (a b : Cx) (ha : MDom σ0 j j S a) (hb : MDom σ0 j j S b) (h : Eqv a b) :
    Eqv (pF hP h0 j S a ha) (pF hP h0 j S b hb) :=
  add_respects (add_respects (eta_eqv _ _ _ _ h) (mul_respects (add_respects h (eqv_refl _)) (etaD_eqv _ _ _ _ h)))
    (mul_respects (add_respects (eta_eqv _ _ _ _ h) (dcSer_resp cψ hP _ _ _ _ h)) (zeta1_resp _ _ _ _ h))

theorem pF_holo {σ0 : R} {C : Nat} (hP : CBnd cψ σ0 C) (h0 : R.Le (R.ofQ 0) σ0) (j S : Nat) :
    HoloOn (MDom σ0 j j S) (pF hP h0 j S) := by
  have hη := holo_mono (D := EDom j S) (D' := MDom σ0 j j S) (F := fun s hs => eta j S s hs.1 hs.2)
    (fun _ hz => md_edom h0 hz) (eta_holoE j S)
  exact holo_add (holo_add hη (holo_mul (sub1_holoD j S) (etaD_holoM h0 j S)))
    (holo_mul (holo_add hη (dcSer_holo cψ hP j S)) (zeta1_holoD h0 j S))

theorem pf_alg (η L I : Cx) : Eqv (η + (L + -(I + η))) (L + -I) :=
  ⟨RE.eqv [η.re, L.re, I.re] (e1 := .add (.var 0) (.add (.var 1) (.neg (.add (.var 2) (.var 0)))))
      (e2 := .add (.var 1) (.neg (.var 2))) fun v => by qr2,
   RE.eqv [η.im, L.im, I.im] (e1 := .add (.var 0) (.add (.var 1) (.neg (.add (.var 2) (.var 0)))))
      (e2 := .add (.var 1) (.neg (.var 2))) fun v => by qr2⟩

/-- **`F = 0` on `Re s ≥ 1 + 1/(k+1)`.** -/
theorem pF_zero_right {σ0 : R} {C : Nat} (hP : CBnd cψ σ0 C) (h0 : R.Le (R.ofQ 0) σ0)
    {j S k : Nat} {s : Cx} (hs : MDom σ0 j j S s) (hk : ZHalf k s) :
    Eqv (pF hP h0 j S s hs) (ofR (R.ofQ 0)) := by
  have lg := lam_G hk (md_edom h0 hs) (pdom_of_zhalf hk)
  have ps := psiSer_eq hP hs.2 (mdom_re hs) hk
  have zc := zeta_eqv_zetaC hk (md_edom h0 hs).1 (md_edom h0 hs).2 ⟨k, pdom_of_zhalf hk⟩
  have e : Eqv (eta j S s (md_edom h0 hs).1 (md_edom h0 hs).2 + dcSer cψ hP hs.2 (mdom_re hs))
      (Lam k s hk + -inv (s + -ofR (R.ofQ 1)) ⟨k, pdom_of_zhalf hk⟩) :=
    eqv_trans (add_respects (eqv_refl _) (eqv_trans ps (add_respects (eqv_refl _) (neg_respects zc)))) (pf_alg _ _ _)
  exact eqv_trans (add_respects (eqv_refl _) (eqv_trans (mul_respects e (eqv_refl _)) lg)) (sub_self_zero _)

/-- **`F = 0` on the start circle** (`Re ≥ 3/2`). -/
theorem start_zeroP {σ0 : R} {C : Nat} (hM : CBnd cψ σ0 C) (h0 : R.Le (R.ofQ 0) σ0) {j S m : Nat}
    {d x y : Q} (hx : Q.Le (-invSucc (64 * m + 63)) x) (t : R)
    (ht : MDom σ0 j j S (cpath (ctr (hPth d x y 0).1 (hPth d x y 0).2) (R.ofQ (rho (32 * m + 31))) t)) :
    Eqv (pF hM h0 j S _ ht) (ofR (R.ofQ 0)) := by
  refine pF_zero_right hM h0 (k := 1) ht ?_
  have hc := R.le_trans (abs_re_le _) (norm_cpath_sub (ctr (hPth d x y 0).1 (hPth d x y 0).2)
    (rho (32 * m + 31)) (invSucc_nonneg _) t)
  have lo := hi_of_abs hc
  exact R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_add' _ _))) (R.le_trans (R.ofQ_le (Q.le_trans (c0M m)
    (Q.add_le_add (Q.add_le_add hx (rr_two0 d)) (Q.le_refl _)))) (R.le_trans (R.le_of_eqv (ofQ_sub _ _)) lo))

/-- **`F = G′ + (η + E)G = 0`** for every `s` with `Re s ≥ σ₀ + 1/(L+1)`, `‖s‖ ≤ S`. -/
theorem psi_G_identity {σ0 : R} {C : Nat} (hM : CBnd cψ σ0 C) (h0 : R.Le (R.ofQ 0) σ0)
    {L S : Nat} {s : Cx} (hre : R.Le (σ0 + R.ofQ (invSucc L)) s.re) (hS : R.Le (norm s) (R.ofQ (mq S)))
    (hs : MDom σ0 (4 * L + 3) (4 * L + 3) (S + 3) s) :
    Eqv (pF hM h0 (4 * L + 3) (S + 3) s hs) (ofR (R.ofQ 0)) := by
  obtain ⟨m, hm⟩ : ∃ m, m = 64 * L + 63 := ⟨_, rfl⟩
  have ex := R.abs_sub_seq s.re (64 * m + 63)
  have ey := R.abs_sub_seq s.im (64 * m + 63)
  generalize s.re.seq (64 * m + 63) = x at ex
  generalize s.im.seq (64 * m + 63) = y at ey
  have hd : Q.Le 0 (invSucc (16 * m + 15)) := invSucc_nonneg _
  have hδ0 : Q.Le 0 (invSucc (64 * m + 63)) := invSucc_nonneg _
  have good := path_goodG (d := invSucc (16 * m + 15)) hre hS ex ey (cδ m) hδ0 hd
  have hx : Q.Le (-invSucc (64 * m + 63)) x := by
    have hre0 : R.Le (R.ofQ 0) s.re := R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 0)
      (e2 := .add (.const 0) (.const 0)) fun v => by qr2)) (R.add_le_add h0 (R.ofQ_le (invSucc_nonneg L)))) hre
    refine R.ofQ_le_reflect (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const (-invSucc (64 * m + 63)))
      (e2 := .add (.const 0) (.neg (.const (invSucc (64 * m + 63))))) fun v => by qringc))
      (R.le_trans (R.add_le_add hre0 (R.le_refl _)) (lo_of_abs ex)))
  have hwb : Q.Le 0 (mq 4 * rho m) := Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)
  have hbox : ∀ i z, Box (hPth (invSucc (16 * m + 15)) x y i).1 (hPth (invSucc (16 * m + 15)) x y i).2
      (mq 4 * rho m) z → MDom σ0 (4 * L + 3) (4 * L + 3) (S + 3) z := fun i z hb =>
    mD_respects (eqv_symm (cz_eqv z)) (box_MD (good i) hb (t := R.ofQ 0) (R.le_refl _)
      (R.ofQ_le (invSucc_nonneg m)) (cJM hm) (cS hm S))
  have hsh : ∀ i z, Box (hPth (invSucc (16 * m + 15)) x y i).1 (hPth (invSucc (16 * m + 15)) x y i).2
      (mq 4 * rho m) z → ∀ M, m ≤ M → MDom σ0 (4 * L + 3) (4 * L + 3) (S + 3) (z + ofR (R.ofQ (invSucc M))) :=
    fun i z hb M hM' => box_MD (good i) hb (R.ofQ_le (invSucc_nonneg M)) (R.ofQ_le (invSucc_anti hM'))
      (cJM hm) (cS hm S)
  have ch := chain_spread (E := MDom σ0 (4 * L + 3) (4 * L + 3) (S + 3)) (fun h ha => mD_respects h ha)
    (pF_resp hM h0 _ _) (pF_holo hM h0 _ _) (hPth (invSucc (16 * m + 15)) x y) hwb hbox hsh
    (m := m) (M := 32 * m + 31) (Q.le_refl _) (cM m) (add_nonneg hd hd) (fun i => hPth_step hd i)
    (fun t ht => start_zeroP hM h0 hx t ht)
  refine ch (32 * m + 32) s ?_ hs
  show R.Le (R.abs (s.re + -R.ofQ (x + rr (invSucc (16 * m + 15)) 2 (32 * m + 32))) +
    R.abs (s.im + -R.ofQ y)) _
  rw [rr_end2 hd (cId2 m) (Nat.le_refl _)]
  have e1 : R.Eqv (R.ofQ (x + 0)) (R.ofQ x) := R.ofQ_eqv (by
    unfold Q.Eqv; simp only [add_num, add_den, show (0 : Q).num = 0 from rfl,
      show (0 : Q).den = 1 from rfl]; push_cast; iring)
  exact R.le_trans (R.add_le_add (R.le_of_eqv_of_le (R.abs_respects (R.add_respects (R.eqv_refl _)
    (R.neg_respects e1))) ex) ey) (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_add' _ _))) (R.ofQ_le (cδq m)))

end Cx

end TDLean.Constructive

/-
  TDLean.Constructive.CxZetaEpsD -- **L2: `1/ζ ≪ T^ε` with the constant as data.**

  The proofs of `Cx.zeta_cover`, `Cx.zeta_three_upper`, `Cx.eps_bits`, `Cx.zeta_eps_upper` and `Cx.zeta_eps` use their
  zero-free hypothesis as a proposition everywhere except in one place: the rate at the single box `(m₀, 7)` taken in
  `zeta_cover`. Here each of them is restated with the earlier constants as parameters (`Cx.zeta_coverP`, …,
  `Cx.zeta_epsP`, the proofs otherwise unchanged), and the witness of `eps_bits` is named (`Cx.epsZ`). Fed with a
  zero-free half-plane whose rate is data (`ZeroFreeHalfPlaneUD`, W740), the constant of `1/ζ ≪ T^ε` becomes an explicit
  function of that one rate (`Cx.epsCD`, **`Cx.zeta_epsD`**); under RH, through `Cx.rh_zfhpUD`, **`Cx.zeta_epsRH`**:
  `|s − 1|² ≤ C·2^{log₂(T+7)/(n+1)}·|(s−1)ζ(s)|²` on `sLo₃ ≤ Re s ≤ 2`, `|Im s| ≤ T`, with `C = Cx.epsCRH hRH m₀ j m n`. For ξ (`w = s/2`), with the `Γ`-factor's lower bound `Cx.GFd_low`
  (W618): **`Cx.xi_epsD`**, **`Cx.xi_epsRH`**, `|1/ξ(w)|² ≤ (2(g+1)²+1)·C·2^{log₂(T+7)/(n+1)}` with `g = gfLowC S K`.

  Honest scope: the rate `(hD m₀ 7).1`, and with it `C`, is computable relative to RH only — under `rh_zfhpUD` it is
  the output of searches that halt because RH holds (W740). The constant is an explicit formula in that rate, not an
  unconditional number.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaEps
import TDLean.Constructive.CxRHUData3
import TDLean.Constructive.CxGFLow
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-- push_cast-free copy (core `push_cast` loops here). -/
local macro "qrpN" : tactic =>
  `(tactic| (simp only [RE.ev]; unfold Q.Eqv; simp only [add_num, add_den, neg_num, neg_den,
    mul_num, mul_den, mq, ofInt, invSucc, Int.natCast_mul, show (0 : Q).num = 0 from rfl,
    show (0 : Q).den = 1 from rfl, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl,
    show (4 : Q).num = 4 from rfl, show (4 : Q).den = 1 from rfl]; try iring))


/-! ## The constants as parameters -/

/-- The rate of the zero-free half-plane at the box `(m₀, 7)`: what `zeta_cover` takes from `hz m₀ 7`. -/
abbrev CovRate (σ0 : Q) (m0 k : Nat) : Prop :=
  ∀ (j S' : Nat) (s : Cx) (hs : ZStrip j s) (hS' : R.Le (norm s) (R.ofQ (mq S'))),
    R.Le (norm s) (R.ofQ (mq 7)) → R.Le (R.ofQ σ0 + R.ofQ (invSucc m0)) s.re →
      R.Le (R.ofQ (invSucc k)) (norm (zeta1 j S' s hs hS'))

/-- The conclusion of `zeta_cover` for a given `K₀`. -/
abbrev CoverK (σ0 : Q) (m0 j m K0 : Nat) : Prop :=
  ∀ (T : Nat) {s : Cx} {j' S' : Nat} (hs' : ZStrip j' s) (hS' : R.Le (norm s) (R.ofQ (mq S'))),
    R.Le (R.ofQ (sLo σ0 m0 m)) s.re → R.Le (R.abs s.im) (R.ofQ (mq T)) →
      R.Le (R.ofQ (invSucc (K0 + kCov j m T))) (norm (zeta1 j' S' s hs' hS'))

/-- The conclusion of `zeta_three_upper` for a given `K₀`. -/
abbrev ThreeK (σ0 : Q) (m0 j m K0 : Nat) : Prop :=
  ∀ (T β : Nat), β0 m ≤ β → Az j (T + 1) * (2 * (K0 + kCov j m (T + 1) + 1)) ≤ 2 ^ (2 ^ β - 1) →
    ∀ {s : Cx} {j' S' : Nat} (hs' : ZStrip j' s) (hS' : R.Le (norm s) (R.ofQ (mq S'))),
    R.Le (R.ofQ (sLo3 σ0 m0 m)) s.re → R.Le s.re (R.ofQ 2) → R.Le (R.ofQ 3) s.im → R.Le s.im (R.ofQ (mq T)) →
    R.Le (normSq (s + -ofR (R.ofQ 1)))
      (R.ofQ (mq 1440) * (normSq (zeta1 j' S' s hs' hS') * R.exp (R.ofQ (mq (Nexp m β)) + R.ofQ (mq (Nexp m β)))))

/-- The conclusion of `zeta_eps_upper` for a given `C`. -/
abbrev EpsUK (σ0 : Q) (m0 m n C : Nat) : Prop :=
  ∀ (T : Nat) {s : Cx} {j' S' : Nat} (hs' : ZStrip j' s) (hS' : R.Le (norm s) (R.ofQ (mq S'))),
    R.Le (R.ofQ (sLo3 σ0 m0 m)) s.re → R.Le s.re (R.ofQ 2) → R.Le (R.ofQ 3) s.im → R.Le s.im (R.ofQ (mq T)) →
    R.Le (normSq (s + -ofR (R.ofQ 1)))
      (R.ofQ (mq (C * 2 ^ (Nat.log2 (T + 7) / (n + 1)))) * normSq (zeta1 j' S' s hs' hS'))

/-- The constant of `zeta_eps` from those of its two steps. -/
def epsC (j m Cu K0 : Nat) : Nat := Cu + 25 * (2 * (K0 + kCov j m 4 + 1) * (K0 + kCov j m 4 + 1) + 1)

theorem zeta_coverP {σ0 : Q} (hz : ZeroFreeHalfPlaneU (R.ofQ σ0)) {m0 j m : Nat}
    (hj : Q.Le (invSucc j) (σ0 + invSucc m0)) (h0 : Q.Le 0 (σ0 + invSucc m0)) (h1 : Q.Le (σ0 + invSucc m0) 1)
    (hm : Q.Le (mq 4 * rho m) 1) (k0 : Nat) (hk0 : CovRate σ0 m0 k0) :
    ∀ (T : Nat) {s : Cx} {j' S' : Nat} (hs' : ZStrip j' s) (hS' : R.Le (norm s) (R.ofQ (mq S'))),
      R.Le (R.ofQ (sLo σ0 m0 m)) s.re → R.Le (R.abs s.im) (R.ofQ (mq T)) →
      R.Le (R.ofQ (invSucc (k0 + 15 + kCov j m T))) (norm (zeta1 j' S' s hs' hS')) := by
  intro T s j' S' hs' hS' hre hT
  have hθ := q_th_nn m
  have h4 : Q.Le 0 (mq 4 * rho m) := mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)
  have hσ : Q.Le (σ0 + invSucc m0) (sLo σ0 m0 m) :=
    Q.le_trans (le_add_of_nonneg_right h4) (le_add_of_nonneg_right hθ)
  have ey := R.abs_sub_seq s.im 63
  generalize s.im.seq 63 = y at ey
  rcases q_le_total q193 y with hy | hy
  · have him : R.Le (R.ofQ 3) s.im := R.le_trans (R.ofQ_le (Q.le_trans (by decide : Q.Le 3 (q193 + -invSucc 63))
      (Q.add_le_add hy (Q.le_refl _)))) (lo_of_absQ ey)
    exact R.le_trans (R.ofQ_le (invSucc_anti (by omega)))
      (upper_half hz hj h0 h1 hm T hre him (R.le_trans (R.le_abs_self' _) hT) hs' hS')
  rcases q_le_total y (-q193) with hy' | hy'
  · have him : R.Le s.im (R.ofQ (-3)) := R.le_trans (hi_of_absQ ey)
      (R.ofQ_le (Q.le_trans (Q.add_le_add hy' (Q.le_refl _)) (by decide : Q.Le (-q193 + invSucc 63) (-3))))
    exact R.le_trans (R.ofQ_le (invSucc_anti (by omega)))
      (lower_half hz hj h0 h1 hm T hre him (R.le_trans (R.neg_le_abs _) hT) hs' hS')
  -- the low box `|Im s| ≤ 4`
  have hib : R.Le (R.abs s.im) (R.ofQ 4) := R.abs_le_of_both
    (R.le_trans (hi_of_absQ ey) (R.ofQ_le (Q.le_trans (Q.add_le_add hy (Q.le_refl _))
      (by decide : Q.Le (q193 + invSucc 63) 4))))
    (R.le_trans (R.neg_le_neg (lo_of_absQ ey)) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (y + -invSucc 63)))
      (e2 := .const (-(y + -invSucc 63))) fun _ => Q.eqv_refl _))
      (R.ofQ_le (Q.le_trans (q_neg_box hy') (by decide : Q.Le (q193 + invSucc 63) 4)))))
  have ex := R.abs_sub_seq s.re 63
  generalize s.re.seq 63 = x at ex
  rcases q_le_total q52 x with hx | hx
  · have h2 : R.Le (R.ofQ 2) s.re := R.le_trans (R.ofQ_le (Q.le_trans (by decide : Q.Le 2 (q52 + -invSucc 63))
      (Q.add_le_add hx (Q.le_refl _)))) (lo_of_absQ ex)
    have hz0 : ZHalf 0 s := R.le_trans (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_add' 1 (invSucc 0))))
      (R.ofQ_le (by decide : Q.Le (1 + invSucc 0) 2))) h2
    have hk : R.Le (R.ofQ 1) (norm (s + -ofR (R.ofQ 1))) :=
      R.le_trans (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .add (.const 2) (.neg (.const 1)))
        fun _ => by simp only [RE.ev]; decide)) (R.add_le_add h2 (R.le_refl _)))
        (R.le_trans (R.le_abs_self' _) (abs_re_le (s + -ofR (R.ofQ 1))))
    exact R.le_trans (R.ofQ_le (Q.le_trans (invSucc_anti (by omega : 15 ≤ k0 + 15 + kCov j m T))
      (by unfold Q.Le invSucc; decide : Q.Le (invSucc 15) (invSucc (2 * (0 + 2) + 2 - 1) * invSucc 1))))
      (right_case hz0 hk hs' hS')
  · have hre0 : R.Le (R.ofQ 0) s.re := R.le_trans (R.ofQ_le (Q.le_trans h0 hσ)) hre
    have hrb : R.Le (R.abs s.re) (R.ofQ 3) := R.abs_le_of_both
      (R.le_trans (hi_of_absQ ex) (R.ofQ_le (Q.le_trans (Q.add_le_add hx (Q.le_refl _))
        (by decide : Q.Le (q52 + invSucc 63) 3))))
      (R.le_trans (R.neg_le_neg hre0) (R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const 0))
        (e2 := .const (-0)) fun _ => Q.eqv_refl _)) (R.ofQ_le (by decide))))
    have hn : R.Le (norm s) (R.ofQ (mq 7)) := R.le_trans (R.add_le_add hrb hib)
      (R.le_of_eqv (RE.eqv [] (e1 := .add (.const 3) (.const 4)) (e2 := .const (mq 7))
        fun _ => by simp only [RE.ev]; decide))
    have hre1 : R.Le (R.ofQ σ0 + R.ofQ (invSucc m0)) s.re :=
      R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_add' _ _))) (R.le_trans (R.ofQ_le hσ) hre)
    exact R.le_trans (R.ofQ_le (invSucc_anti (by omega))) (hk0 j' S' s hs' hS' hn hre1)

theorem zeta_three_upperP {σ0 : Q} (hz : ZeroFreeHalfPlaneU (R.ofQ σ0)) {m0 j m : Nat}
    (hj : Q.Le (invSucc j) (σ0 + invSucc m0)) (h0 : Q.Le 0 (σ0 + invSucc m0)) (h1 : Q.Le (σ0 + invSucc m0) 1)
    (hm : Q.Le (mq 4 * rho m) 1) (K0 : Nat) (hK0 : CoverK σ0 m0 j m K0) :
    ∀ (T β : Nat), β0 m ≤ β → Az j (T + 1) * (2 * (K0 + kCov j m (T + 1) + 1)) ≤ 2 ^ (2 ^ β - 1) →
      ∀ {s : Cx} {j' S' : Nat} (hs' : ZStrip j' s) (hS' : R.Le (norm s) (R.ofQ (mq S'))),
      R.Le (R.ofQ (sLo3 σ0 m0 m)) s.re → R.Le s.re (R.ofQ 2) → R.Le (R.ofQ 3) s.im → R.Le s.im (R.ofQ (mq T)) →
      R.Le (normSq (s + -ofR (R.ofQ 1)))
        (R.ofQ (mq 1440) * (normSq (zeta1 j' S' s hs' hS') * R.exp (R.ofQ (mq (Nexp m β)) + R.ofQ (mq (Nexp m β))))) := by
  intro T β hβ hlamβ s j' S' hs' hS' hre hre2 him him2
  have h3 : Q.Le (σ0 + invSucc m0) 3 := Q.le_trans h1 (by decide)
  have h4 : Q.Le 0 (mq 4 * rho m) := Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)
  have hθ := q_th_nn m
  have hσs : Q.Le (σ0 + invSucc m0) (sLo σ0 m0 m) :=
    Q.le_trans (le_add_of_nonneg_right h4) (le_add_of_nonneg_right hθ)
  have hs1 : Q.Le (sLo σ0 m0 m) (sLo σ0 m0 m + invSucc m0) := le_add_of_nonneg_right (invSucc_nonneg _)
  have hs2 : Q.Le (sLo σ0 m0 m + invSucc m0) ((sLo σ0 m0 m + invSucc m0) + mq 4 * rho (8 * m + 7)) :=
    le_add_of_nonneg_right (Q.mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _))
  have h0' : Q.Le 0 (sLo σ0 m0 m + invSucc m0) := Q.le_trans h0 (Q.le_trans hσs hs1)
  obtain ⟨y, J, hy, hy2, hJb, hrange', hsR, hsJ⟩ :=
    upper_read (σ0 := sLo σ0 m0 m) (m0 := m0) (m := 8 * m + 7) h0' (q_rho87 m) T hre hre2 him him2
  have hσ' : Q.Le ((σ0 + invSucc m0) + mq 4 * rho m) ((sLo σ0 m0 m + invSucc m0) + mq 4 * rho (8 * m + 7)) :=
    Q.le_trans (le_add_of_nonneg_right hθ) (Q.le_trans hs1 hs2)
  have hrange := chain_hrange hσ' hm (fun i hi => (hrange' i hi).1)
  -- the chain of `(s−1)ζ(s)` on the strip piece at height `y`
  obtain ⟨K, hK⟩ := hz m0 (T + 1 + 4)
  obtain ⟨ω, hd⟩ := zeta1_hasDerivE j (T + 1 + 4)
  have hder := Gz_der hj h0 h3 hy hd
  have low : ∀ w, Reg (σ0 + invSucc m0) y w → R.Le (R.ofQ (invSucc K)) (norm (Gz hj h0 h3 hy w)) := fun w _ =>
    hK j (T + 1 + 4) (clR (σ0 + invSucc m0) y w) (clR_strip hj w) (clR_norm h0 h3 hy w) (clR_norm h0 h3 hy w)
      (R.le_trans (R.le_of_eqv R.ofQ_add) (R.clampQ_lo _ _ _))
  have lip : ∀ w w', Reg (σ0 + invSucc m0) y w → Reg (σ0 + invSucc m0) y w' →
      R.Le (norm (Gz hj h0 h3 hy w + -Gz hj h0 h3 hy w'))
        (R.ofQ (mq (0 + (1 * etaB j (T + 1 + 4) + (T + 1 + 4 + 1) * etaDB j (T + 1 + 4)) + 1)) * norm (w + -w')) :=
    fun w w' hw hw' => reg_lip h0 (fun h => Gz_resp hj h0 h3 hy h)
      (fun a b ha hb hab => deriv_lip (fun h ha => reg_resp h ha) hder (fun z _ => Gz'_bd hj h0 h3 hy z)
        (fun h => Gz_resp hj h0 h3 hy h) ha hb hab) hw hw'
  let C : ChainHyp := ⟨Gz hj h0 h3 hy, Gz' hj h0 h3 hy, σ0 + invSucc m0, y, m, K,
    0 + (1 * etaB j (T + 1 + 4) + (T + 1 + 4 + 1) * etaDB j (T + 1 + 4)) + 1,
    0 + (1 * etaB j (T + 1 + 4) + (T + 1 + 4 + 1) * etaDB j (T + 1 + 4)),
    Az j (T + 1), ω, fun h => Gz_resp hj h0 h3 hy h, fun h => Gz'_resp hj h0 h3 hy h, hm, Nat.mul_pos (by omega) (by omega),
    low, lip, fun w hw => Gz_poly_bd hj h0 h3 hy hy2 hw, fun w _ => Gz'_bd hj h0 h3 hy w, hder⟩
  -- the centre bounds from the cover
  have hyy : R.Le (R.abs (R.ofQ y + -R.ofQ y)) (R.ofQ 1) :=
    R.le_trans (R.le_of_eqv (R.eqv_trans (R.abs_respects (RE.eqv [] (e1 := .add (.const y) (.neg (.const y)))
      (e2 := .const 0) fun v => by qr2)) (R.abs_of_nonneg (R.le_refl _)))) (R.ofQ_le (by decide))
  have hk : ∀ i, i ≤ J → R.Le (R.ofQ (invSucc (K0 + kCov j m (T + 1))))
      (norm (C.G (ctr (2 + -(mq i * (mq 2 * C.R1C))) C.y0))) := fun i hi => by
    have hr := hrange i hi
    have hxi : Q.Le (sLo σ0 m0 m) (2 + -(mq i * (mq 2 * invSucc (256 * (2 * m + 1) + 255)))) :=
      Q.le_of_le_of_eqv (Q.le_trans (Q.le_trans hs1 hs2) (hrange' i hi).1) (q_xi m i)
    have hreg : Reg (σ0 + invSucc m0) y (ctr (2 + -(mq i * (mq 2 * invSucc (256 * (2 * m + 1) + 255)))) y) :=
      ⟨R.ofQ_le (Q.le_trans (le_add_of_nonneg_right h4) hr.1), R.ofQ_le (Q.le_trans (le_add_of_nonneg_right h4) hr.2), hyy⟩
    have e := reg_edom hj h0 h3 hy hreg
    exact R.le_of_le_of_eqv (hK0 (T + 1) e.1 e.2 (R.ofQ_le hxi) (abs_ofQ_le hy))
      (norm_respects (eqv_symm (Gz_eq hj h0 h3 hy hreg e.1 e.2)))
  -- the parameters
  have hε1 := C.εC_le_one
  have hJ14 : 14 ≤ gaps (β - 4) J := Nat.le_trans (gaps_big hβ) (gaps_anti _ hJb)
  have hβ4 : 4 ≤ β := Nat.le_trans (Nat.le_add_left _ _) hβ
  have hlam := lam_le (A := C.A) (k := K0 + kCov j m (T + 1)) hε1
    (Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)) hlamβ
  have ha0 := a0_le hε1 hβ4
  -- the start bound
  have hc0 : Eqv (ctr (C.xT 2 J 0) C.y0) (ctr 2 y) := q_x0 (mq 2 * C.R1C) y (min 0 J) (Nat.zero_min J)
  have hM : ∀ w, R.Le (norm (w + -(C.mkTChain 2 J hrange _ hk (fun i => gaps (β - 4) i / 5 + 1)).c 0))
      (R.ofQ (mq 2 * (C.mkTChain 2 J hrange _ hk (fun i => gaps (β - 4) i / 5 + 1)).R1)) →
      R.Le (normSq ((C.mkTChain 2 J hrange _ hk (fun i => gaps (β - 4) i / 5 + 1)).G w))
        (R.ofQ (mq (14111 + 1)) * normSq ((C.mkTChain 2 J hrange _ hk (fun i => gaps (β - 4) i / 5 + 1)).G
          ((C.mkTChain 2 J hrange _ hk (fun i => gaps (β - 4) i / 5 + 1)).c 0))) := fun w hw =>
    start_ratio hj h0 h3 hy h1 hc0 (R.le_trans hw (R.ofQ_le (q_R1_3 m)))
  have hA0 := (C.mkTChain 2 J hrange _ hk (fun i => gaps (β - 4) i / 5 + 1)).re0_le hM
  -- `s` is near the last centre
  have hz4 : R.Le (norm (s + -ctr (C.xT 2 J J) C.y0)) (R.ofQ (mq 4 * C.R1C)) := by
    show R.Le (norm (s + -ctr (2 + -(mq (min J J) * (mq 2 * C.R1C))) y)) _
    rw [Nat.min_self]
    exact R.le_trans (R.le_of_eqv (norm_respects (add_respects (eqv_refl _) (neg_respects (ChainHyp.ctr_eqv y (Q.eqv_symm (q_xi m J)))))))
      (R.le_trans hsJ (R.ofQ_le (q_th4 m)))
  have key := C.three_low 2 J hrange _ hk (fun i => gaps (β - 4) i / 5 + 1) (R.lnat_nonneg 14111) hA0 s hz4
  have hS := (C.mkTChain 2 J hrange _ hk (fun i => gaps (β - 4) i / 5 + 1)).S_bits (ε := C.εC)
    (lam := R.lnat (C.A * (2 * (K0 + kCov j m (T + 1) + 1)) - 1)) (β := β) (D := β - 4) (J := J)
    (a0 := R.lnat 14111) C.εC_nonneg hε1 (R.lnat_nonneg _) (fun i α => rfl) hlam (Nat.sub_le β 4) hJ14
    (R.lnat_nonneg _) ha0 J (Nat.le_refl J)
  have hSN := R.le_trans hS (R.ofQ_le (ofInt_le (Int.ofNat_le.mpr (S_to_Nexp (β := β) hJb))))
  -- `G` at `s`
  have hRs : Reg (σ0 + invSucc m0) y s := ⟨R.le_trans (R.ofQ_le (Q.le_trans hσs hs1)) hsR.1, hsR.2.1, hsR.2.2⟩
  have eG : Eqv (C.G s) (zeta1 j' S' s hs' hS') := Gz_eq hj h0 h3 hy hRs hs' hS'
  have hend := end_ratio hj h0 h3 hy h1 hc0 (R.le_trans (R.ofQ_le h0') hsR.1) hre2 hsR.2.2
  refine R.le_trans hend (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _)) (R.le_trans key ?_))
  exact R.le_trans (R.le_of_eqv (R.mul_respects (normSq_respects eG) (R.eqv_refl _)))
    (R.mul_le_mul_left' (nsq_nonneg _) (R.exp_mono (R.add_le_add hSN hSN)))

/-- The explicit constant of `eps_bits`. -/
def epsZ (m c n : Nat) : Nat :=
  2 ^ (4 * 3 ^ (Jm m + 1) + 115 * 5 ^ (Jm m + 1)) *
    (E1 * 2 * (Jm m + 1) * (n + 1) * (2 ^ (β0 m + 1) * c)) ^ (5 ^ (Jm m + 1) - 3 ^ (Jm m + 1) + 1) + 3

theorem epsZ_spec (m c n : Nat) (hc : 1 ≤ c) : ∀ t L : Nat, 1 ≤ t → t ≤ c * (L + 2) →
    E1 * (Nexp m (βT m t) + Nexp m (βT m t)) ≤ L / (n + 1) + epsZ m c n := by
  intro t L ht htc
  unfold epsZ
  have hβ4 : 4 ≤ βT m t := by show 4 ≤ 129 * 5 ^ Jm m + 4 + Nat.log2 t + 1; omega
  have hX : 2 ^ βT m t ≤ 2 ^ (β0 m + 1) * c * (L + 2) := by
    show 2 ^ (β0 m + Nat.log2 t + 1) ≤ _
    rw [show β0 m + Nat.log2 t + 1 = (β0 m + 1) + Nat.log2 t by omega, Nat.pow_add, Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.le_trans (Nat.log2_self_le (by omega)) htc)
  have hYp := Y_pow (Jm m + 1) (βT m t) hβ4
  have h31 : 1 ≤ 3 ^ (Jm m + 1) := Nat.one_le_pow _ _ (by omega)
  have h35 : 3 ^ (Jm m + 1) ≤ 5 ^ (Jm m + 1) := Nat.pow_le_pow_left (by decide) _
  have hYp' := Nat.le_trans hYp (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hX (5 ^ (Jm m + 1) - 3 ^ (Jm m + 1))))
  have ab := absorb (M := E1 * 2 * (Jm m + 1) * (n + 1) * (2 ^ (β0 m + 1) * c)) (by omega) Nat.one_le_two_pow hYp'
  unfold Nexp
  generalize 2 ^ (βT m t - gaps (βT m t - 4) (Jm m + 1)) = Y at ab ⊢
  generalize 2 ^ (4 * 3 ^ (Jm m + 1) + 115 * 5 ^ (Jm m + 1)) *
    (E1 * 2 * (Jm m + 1) * (n + 1) * (2 ^ (β0 m + 1) * c)) ^ (5 ^ (Jm m + 1) - 3 ^ (Jm m + 1) + 1) = Z0 at ab ⊢
  have hG : 1 ≤ 2 ^ (β0 m + 1) * c := Nat.mul_pos Nat.one_le_two_pow hc
  generalize 2 ^ (β0 m + 1) * c = G at ab hG
  have e1 : E1 * ((Jm m + 1) * Y + (Jm m + 1) * Y) = E1 * 2 * (Jm m + 1) * Y := by iring
  rw [e1]
  generalize E1 * 2 * (Jm m + 1) = H at ab ⊢
  have e2 : H * (n + 1) * G * Y = G * ((n + 1) * (H * Y)) := by iring
  have hZG : Z0 ≤ G * Z0 := Nat.le_mul_of_pos_left _ hG
  have e3 : G * (L + 2 + Z0) = G * (L + 2) + G * Z0 := by iring
  have h1 : G * ((n + 1) * (H * Y)) ≤ G * (L + 2 + Z0) := by omega
  have h2 : (n + 1) * (H * Y) ≤ L + 2 + Z0 := Nat.le_of_mul_le_mul_left h1 hG
  generalize H * Y = W at h2 ⊢
  have hd := Nat.div_add_mod L (n + 1)
  have hm := Nat.mod_lt L (show n + 1 > 0 by omega)
  generalize L / (n + 1) = w at hd ⊢
  generalize L % (n + 1) = r at hd hm
  rcases Nat.lt_or_ge W (w + Z0 + 4) with h | h
  · omega
  · exfalso
    have h3 := Nat.mul_le_mul_left (n + 1) h
    have e4 : (n + 1) * (w + Z0 + 4) = (n + 1) * w + (n + 1) * Z0 + 4 * (n + 1) := by iring
    have h5 : Z0 ≤ (n + 1) * Z0 := Nat.le_mul_of_pos_left _ (by omega)
    omega

theorem zeta_eps_upperP {σ0 : Q} (hz : ZeroFreeHalfPlaneU (R.ofQ σ0)) {m0 j m : Nat}
    (hj : Q.Le (invSucc j) (σ0 + invSucc m0)) (h0 : Q.Le 0 (σ0 + invSucc m0)) (h1 : Q.Le (σ0 + invSucc m0) 1)
    (hm : Q.Le (mq 4 * rho m) 1) (n : Nat) (K0 : Nat) (hK : ThreeK σ0 m0 j m K0) :
    ∀ (T : Nat) {s : Cx} {j' S' : Nat} (hs' : ZStrip j' s) (hS' : R.Le (norm s) (R.ofQ (mq S'))),
      R.Le (R.ofQ (sLo3 σ0 m0 m)) s.re → R.Le s.re (R.ofQ 2) → R.Le (R.ofQ 3) s.im → R.Le s.im (R.ofQ (mq T)) →
      R.Le (normSq (s + -ofR (R.ofQ 1)))
        (R.ofQ (mq (1440 * 2 ^ epsZ m (cTe j m K0) n * 2 ^ (Nat.log2 (T + 7) / (n + 1)))) * normSq (zeta1 j' S' s hs' hS')) := by
  have hZ := epsZ_spec m (cTe j m K0) n (by unfold cTe; omega)
  generalize epsZ m (cTe j m K0) n = Z at hZ ⊢
  intro T s j' S' hs' hS' hre hre2 him him2
  have htc := t_log j m K0 T
  generalize hV : Az j (T + 1) * (2 * (K0 + kCov j m (T + 1) + 1)) = V at htc
  have hβ : β0 m ≤ βT m (Nat.log2 V + 1) := by unfold βT; omega
  have hlam : V ≤ 2 ^ (2 ^ βT m (Nat.log2 V + 1) - 1) := by
    have h1 : V < 2 ^ (Nat.log2 V + 1) := Nat.lt_log2_self
    have h2 : Nat.log2 V + 1 < 2 ^ (Nat.log2 (Nat.log2 V + 1) + 1) := Nat.lt_log2_self
    have h3 : 2 ^ (Nat.log2 (Nat.log2 V + 1) + 1) ≤ 2 ^ βT m (Nat.log2 V + 1) :=
      Nat.pow_le_pow_right (by decide) (by unfold βT; omega)
    exact Nat.le_trans (Nat.le_of_lt h1) (Nat.pow_le_pow_right (by decide) (by omega))
  have key := hK T (βT m (Nat.log2 V + 1)) hβ (hV ▸ hlam) hs' hS' hre hre2 him him2
  have hNZ := hZ (Nat.log2 V + 1) (Nat.log2 (T + 7)) (by omega) htc
  generalize Nexp m (βT m (Nat.log2 V + 1)) = N at key hNZ
  have hE := R.le_trans (exp_bits N) (R.ofQ_le (ofInt_le (Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide) hNZ))))
  refine R.le_trans key (R.le_trans (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg _))
    (R.mul_le_mul_left' (nsq_nonneg _) hE)) (R.le_of_eqv ?_))
  rw [Nat.pow_add]
  exact RE.eqv [normSq (zeta1 j' S' s hs' hS')]
    (e1 := .mul (.const (mq 1440)) (.mul (.var 0) (.const (mq (2 ^ (Nat.log2 (T + 7) / (n + 1)) * 2 ^ Z)))))
    (e2 := .mul (.const (mq (1440 * 2 ^ Z * 2 ^ (Nat.log2 (T + 7) / (n + 1))))) (.var 0)) fun v => by qrpN

theorem zeta_epsP {σ0 : Q} (hz : ZeroFreeHalfPlaneU (R.ofQ σ0)) {m0 j m : Nat}
    (hj : Q.Le (invSucc j) (σ0 + invSucc m0)) (h0 : Q.Le 0 (σ0 + invSucc m0)) (h1 : Q.Le (σ0 + invSucc m0) 1)
    (hm : Q.Le (mq 4 * rho m) 1) (n : Nat) (Cu K0 : Nat) (hU : EpsUK σ0 m0 m n Cu)
    (hK0 : CoverK σ0 m0 j m K0) :
    ∀ (T : Nat) {s : Cx} {j' S' : Nat} (hs' : ZStrip j' s) (hS' : R.Le (norm s) (R.ofQ (mq S'))),
      R.Le (R.ofQ (sLo3 σ0 m0 m)) s.re → R.Le s.re (R.ofQ 2) → R.Le (R.abs s.im) (R.ofQ (mq T)) →
      R.Le (normSq (s + -ofR (R.ofQ 1)))
        (R.ofQ (mq (epsC j m Cu K0 * 2 ^ (Nat.log2 (T + 7) / (n + 1)))) * normSq (zeta1 j' S' s hs' hS')) := by
  intro T s j' S' hs' hS' hre hre2 hT
  unfold epsC
  have hP : 1 ≤ 2 ^ (Nat.log2 (T + 7) / (n + 1)) := Nat.one_le_two_pow
  have hs0 : R.Le (R.ofQ 0) s.re := R.le_trans (R.ofQ_le (sLo3_nonneg h0)) hre
  have hup : R.Le s.im (R.ofQ (mq T)) := R.le_trans (R.le_abs_self' _) hT
  have hdn : R.Le (-s.im) (R.ofQ (mq T)) := R.le_trans (R.neg_le_abs _) hT
  have hmono : Cu * 2 ^ (Nat.log2 (T + 7) / (n + 1)) ≤
      (Cu + 25 * (2 * (K0 + kCov j m 4 + 1) * (K0 + kCov j m 4 + 1) + 1)) * 2 ^ (Nat.log2 (T + 7) / (n + 1)) :=
    Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have ey := R.abs_sub_seq s.im 1
  generalize s.im.seq 1 = y at ey
  rcases q_le_total q72 y with hy | hy
  · -- above height `3`
    have him : R.Le (R.ofQ 3) s.im := R.le_trans (R.ofQ_le (Q.le_trans (by decide : Q.Le 3 (q72 + -invSucc 1))
      (Q.add_le_add hy (Q.le_refl _)))) (lo_of_absQ ey)
    exact R.le_trans (hU T hs' hS' hre hre2 him hup) (mq_mono_mul hmono (nsq_nonneg _))
  rcases q_le_total y qm72 with hy' | hy'
  · -- below height `−3`, by conjugation
    have hc' : ZStrip j' (conj s) := hs'
    have hC' : R.Le (norm (conj s)) (R.ofQ (mq S')) := R.le_trans (R.le_of_eqv (cj_norm s)) hS'
    have him : R.Le s.im (R.ofQ (-3)) := R.le_trans (hi_of_absQ ey)
      (R.ofQ_le (Q.le_trans (Q.add_le_add hy' (Q.le_refl _)) (by decide : Q.Le (qm72 + invSucc 1) (-3))))
    have him' : R.Le (R.ofQ 3) (conj s).im := R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 3)
      (e2 := .neg (.const (-3))) fun _ => by simp only [RE.ev]; decide)) (R.neg_le_neg him)
    have u := hU T hc' hC' hre hre2 him' hdn
    refine R.le_trans (R.le_of_eqv (R.eqv_symm (nsq_conj_sub1 s))) (R.le_trans u (R.le_trans (R.le_of_eqv
      (R.mul_respects (R.eqv_refl _) (R.eqv_trans (normSq_respects (zeta1_conj_eqv hs' hS' hc' hC')) (nsq_conj _))))
      (mq_mono_mul hmono (nsq_nonneg _))))
  · -- near the real axis, by the cover
    have hi4 : R.Le (R.abs s.im) (R.ofQ 4) := by
      refine R.abs_le_of_both (R.le_trans (hi_of_absQ ey) (R.ofQ_le (Q.le_trans (Q.add_le_add hy (Q.le_refl _))
        (by decide : Q.Le (q72 + invSucc 1) 4)))) ?_
      refine R.le_trans (R.neg_le_neg (R.le_trans (R.ofQ_le (Q.add_le_add hy' (Q.le_refl (-invSucc 1)))) (lo_of_absQ ey)))
        (R.le_of_eqv (RE.eqv [] (e1 := .neg (.const (qm72 + -invSucc 1))) (e2 := .const 4) fun _ => by
          simp only [RE.ev]; unfold Q.Eqv; decide))
    have hc := hK0 4 hs' hS' (R.le_trans (R.ofQ_le sLo_le_sLo3) hre) (R.le_trans hi4 (R.ofQ_le (by decide)))
    refine R.le_trans (mid_bound hs0 hre2 hi4 hc) (mq_mono_mul ?_ (nsq_nonneg _))
    have := Nat.mul_le_mul_left (25 * (2 * (K0 + kCov j m 4 + 1) * (K0 + kCov j m 4 + 1) + 1)) hP
    rw [Nat.mul_one] at this
    exact Nat.le_trans this (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))

/-! ## The constants as data -/

/-- A zero-free half-plane with its rate as data gives the propositional form. -/
theorem zfhpUD_U {σ0 : R} (hD : ZeroFreeHalfPlaneUD σ0) : ZeroFreeHalfPlaneU σ0 :=
  fun m S => ⟨(hD m S).1, (hD m S).2⟩

/-- The constant `K₀` of the cover: the rate at the box `(m₀, 7)` plus `15`. -/
def coverKD {σ0 : Q} (hD : ZeroFreeHalfPlaneUD (R.ofQ σ0)) (m0 : Nat) : Nat := (hD m0 7).1 + 15

/-- **The constant of `1/ζ ≪ T^ε` as data**: an explicit formula in the rate at `(m₀, 7)`. -/
def epsCD {σ0 : Q} (hD : ZeroFreeHalfPlaneUD (R.ofQ σ0)) (m0 j m n : Nat) : Nat :=
  epsC j m (1440 * 2 ^ epsZ m (cTe j m (coverKD hD m0)) n) (coverKD hD m0)

/-- **L2 for ζ: `1/ζ ≪ T^ε` with the constant as data.** Under a zero-free half-plane `Re s > σ₀` whose rate is data:
`|s − 1|² ≤ epsCD·2^{log₂(T+7)/(n+1)}·|(s−1)ζ(s)|²` on `sLo₃ ≤ Re s ≤ 2`, `|Im s| ≤ T`. -/
theorem zeta_epsD {σ0 : Q} (hD : ZeroFreeHalfPlaneUD (R.ofQ σ0)) {m0 j m : Nat}
    (hj : Q.Le (invSucc j) (σ0 + invSucc m0)) (h0 : Q.Le 0 (σ0 + invSucc m0)) (h1 : Q.Le (σ0 + invSucc m0) 1)
    (hm : Q.Le (mq 4 * rho m) 1) (n : Nat) :
    ∀ (T : Nat) {s : Cx} {j' S' : Nat} (hs' : ZStrip j' s) (hS' : R.Le (norm s) (R.ofQ (mq S'))),
      R.Le (R.ofQ (sLo3 σ0 m0 m)) s.re → R.Le s.re (R.ofQ 2) → R.Le (R.abs s.im) (R.ofQ (mq T)) →
      R.Le (normSq (s + -ofR (R.ofQ 1)))
        (R.ofQ (mq (epsCD hD m0 j m n * 2 ^ (Nat.log2 (T + 7) / (n + 1)))) * normSq (zeta1 j' S' s hs' hS')) := by
  have hz := zfhpUD_U hD
  have hk0 : CovRate σ0 m0 (hD m0 7).1 := (hD m0 7).2
  have hC := zeta_coverP hz hj h0 h1 hm _ hk0
  have hT := zeta_three_upperP hz hj h0 h1 hm _ hC
  have hU := zeta_eps_upperP hz hj h0 h1 hm n _ hT
  exact zeta_epsP hz hj h0 h1 hm n _ _ hU hC

/-- The constant of `1/ζ ≪ T^ε` under RH: a function of RH's local searches (W740). -/
def epsCRH (hRH : RiemannHypothesis) (m0 j m n : Nat) : Nat := epsCD (rh_zfhpUD hRH) m0 j m n

/-- **L2 under RH.** `|s − 1|² ≤ epsCRH·2^{log₂(T+7)/(n+1)}·|(s−1)ζ(s)|²` on `sLo₃ ≤ Re s ≤ 2`, `|Im s| ≤ T`
(`σ₀ = 1/2`): `|1/ζ(σ + it)| ≪ (|t|+7)^{1/(2n+2)}`, the constant an explicit formula in one rate of `rh_zfhpUD`. -/
theorem zeta_epsRH (hRH : RiemannHypothesis) {m0 j m : Nat}
    (hj : Q.Le (invSucc j) (invSucc 1 + invSucc m0)) (h0 : Q.Le 0 (invSucc 1 + invSucc m0))
    (h1 : Q.Le (invSucc 1 + invSucc m0) 1) (hm : Q.Le (mq 4 * rho m) 1) (n : Nat) :
    ∀ (T : Nat) {s : Cx} {j' S' : Nat} (hs' : ZStrip j' s) (hS' : R.Le (norm s) (R.ofQ (mq S'))),
      R.Le (R.ofQ (sLo3 (invSucc 1) m0 m)) s.re → R.Le s.re (R.ofQ 2) → R.Le (R.abs s.im) (R.ofQ (mq T)) →
      R.Le (normSq (s + -ofR (R.ofQ 1)))
        (R.ofQ (mq (epsCRH hRH m0 j m n * 2 ^ (Nat.log2 (T + 7) / (n + 1)))) * normSq (zeta1 j' S' s hs' hS')) :=
  zeta_epsD (rh_zfhpUD hRH) hj h0 h1 hm n

/-! ## The ξ version (A1 for ξ) -/

theorem two_im_ge3 {w : Cx} (him : R.Le (R.ofQ (mq 2)) w.im) : R.Le (R.ofQ 3) (w + w).im :=
  R.le_trans (R.le_trans (R.ofQ_le (by decide : Q.Le 3 (mq 2 + mq 2))) (R.le_of_eqv (ofQ_add' _ _)))
    (R.add_le_add him him)

/-- **A1 for ξ, with the constant as data.** In `w = s/2`, on the strip domain `FD jw Sw kw`, for `1/4 ≤ Re w ≤ K`,
`Im w ≥ 2` and `s = 2w` in the region of `Cx.zeta_epsD`: **`|1/ξ(w)|² ≤ (2(g+1)²+1)·epsCD·2^{log₂(T+7)/(n+1)}`**, with
`g = gfLowC Sw K` the explicit lower bound of the `Γ`-factor (W618). Under RH (`hD = rh_zfhpUD hRH`) the constant is
computable relative to RH only; `g` grows with `Sw` like the decay of `π^{−w}Γ(w)`. -/
theorem xi_epsD {σ0 : Q} (hD : ZeroFreeHalfPlaneUD (R.ofQ σ0)) {m0 j m : Nat}
    (hj : Q.Le (invSucc j) (σ0 + invSucc m0)) (h0 : Q.Le 0 (σ0 + invSucc m0)) (h1 : Q.Le (σ0 + invSucc m0) 1)
    (hm : Q.Le (mq 4 * rho m) 1) (n : Nat) {jw Sw kw K : Nat} (T : Nat) {w : Cx} (hw : FD jw Sw kw w)
    (hre : R.Le (R.ofQ (sLo3 σ0 m0 m)) (w + w).re) (hre2 : R.Le (w + w).re (R.ofQ 2))
    (hT : R.Le (R.abs (w + w).im) (R.ofQ (mq T)))
    (hq : R.Le (R.ofQ (invSucc 3)) w.re) (hK : R.Le w.re (R.ofQ (mq K))) (him : R.Le (R.ofQ (mq 2)) w.im) :
    R.Le (R.ofQ 1) (R.ofQ (mq ((2 * (gfLowC Sw K + 1) * (gfLowC Sw K + 1) + 1) *
      (epsCD hD m0 j m n * 2 ^ (Nat.log2 (T + 7) / (n + 1))))) * normSq (Xi w)) := by
  have hc := FD_cdom hw
  have hz := zeta_epsD hD hj h0 h1 hm n T hc.1.1 hc.1.2 hre hre2 hT
  have hX : Eqv (Xi w) (GFd jw Sw w (FD_gd hw) * zetaC jw (Sw + Sw) (w + w) hc.1.1 hc.1.2 ⟨kw, hc.2⟩) :=
    eqv_trans (Xi_strip hw) (eqv_symm (mul_assoc _ _ _))
  have hXn := R.eqv_trans (normSq_respects hX) (normSq_mul _ _)
  have e1 := zeta1_eq hc.1.1 hc.1.2 ⟨kw, hc.2⟩
  have eN := R.eqv_trans (normSq_respects (eqv_symm e1)) (normSq_mul _ _)
  have hG := one_le_nsq (GFd_low (FD_gd hw) hq hK him)
  have hA1 := one_le_nsq (k := 0) (R.le_trans (R.ofQ_le (by decide : Q.Le (invSucc 0) 1)) (im_one (two_im_ge3 him)))
  generalize zetaC jw (Sw + Sw) (w + w) hc.1.1 hc.1.2 ⟨kw, hc.2⟩ = Z at hXn eN
  generalize GFd jw Sw w (FD_gd hw) = G at hXn hG
  generalize epsCD hD m0 j m n * 2 ^ (Nat.log2 (T + 7) / (n + 1)) = M at hz ⊢
  generalize gfLowC Sw K = g at hG ⊢
  generalize normSq ((w + w) + -ofR (R.ofQ 1)) = A at hz eN hA1
  generalize normSq (zeta1 jw (Sw + Sw) (w + w) hc.1.1 hc.1.2) = Y at hz eN
  generalize normSq Z = Zn at hXn eN
  generalize normSq G = nG at hXn hG
  generalize 2 * (0 + 1) * (0 + 1) + 1 = k0 at hA1
  -- `A ≤ M·(A·Zn)`, times `c = k₀`, then cancel `c·A ≥ 1`
  have hz' : R.Le A (R.ofQ (mq M) * (A * Zn)) := R.le_trans hz (R.le_of_eqv (R.mul_respects (R.eqv_refl _) eN))
  have hc3 := R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg k0)) hz'
  have hcan : R.Le ((R.ofQ (mq k0) * A) * R.ofQ 1) ((R.ofQ (mq k0) * A) * (R.ofQ (mq M) * Zn)) :=
    R.le_trans (R.le_of_eqv (RE.eqv [A] (e1 := .mul (.mul (.const (mq k0)) (.var 0)) (.const 1))
        (e2 := .mul (.const (mq k0)) (.var 0)) fun v => by qrp))
      (R.le_trans hc3 (R.le_of_eqv (RE.eqv [A, Zn]
        (e1 := .mul (.const (mq k0)) (.mul (.const (mq M)) (.mul (.var 0) (.var 1))))
        (e2 := .mul (.mul (.const (mq k0)) (.var 0)) (.mul (.const (mq M)) (.var 1))) fun v => by qrp)))
  have hB : R.Le (R.ofQ (invSucc 0)) (R.ofQ (mq k0) * A) :=
    R.le_trans (R.ofQ_le (by decide : Q.Le (invSucc 0) 1)) hA1
  have hZ1 := R.le_of_mul_le_mul_pos (R.posBound_of_ge 0 hB) hcan
  -- multiply the two lower bounds
  have hGn : R.Le (R.ofQ 0) (R.ofQ (mq (2 * (g + 1) * (g + 1) + 1)) * nG) :=
    R.le_trans (R.ofQ_le (by decide : Q.Le 0 1)) hG
  have hp := rmul_le2 hG hZ1 hGn (R.ofQ_le (by decide : Q.Le 0 1))
  refine R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 1) (e2 := .mul (.const 1) (.const 1)) fun v => by simp only [RE.ev]; unfold Q.Eqv; decide))
    (R.le_trans hp (R.le_of_eqv (R.eqv_trans ?_ (R.mul_respects (R.eqv_refl _) (R.eqv_symm hXn)))))
  exact RE.eqv [nG, Zn]
    (e1 := .mul (.mul (.const (mq (2 * (g + 1) * (g + 1) + 1))) (.var 0)) (.mul (.const (mq M)) (.var 1)))
    (e2 := .mul (.const (mq ((2 * (g + 1) * (g + 1) + 1) * M))) (.mul (.var 0) (.var 1))) fun v => by qrp

/-- **A1 for ξ under RH**, the constant an explicit formula in one rate of `rh_zfhpUD` (computable relative to RH). -/
theorem xi_epsRH (hRH : RiemannHypothesis) {m0 j m : Nat}
    (hj : Q.Le (invSucc j) (invSucc 1 + invSucc m0)) (h0 : Q.Le 0 (invSucc 1 + invSucc m0))
    (h1 : Q.Le (invSucc 1 + invSucc m0) 1) (hm : Q.Le (mq 4 * rho m) 1) (n : Nat) {jw Sw kw K : Nat} (T : Nat)
    {w : Cx} (hw : FD jw Sw kw w)
    (hre : R.Le (R.ofQ (sLo3 (invSucc 1) m0 m)) (w + w).re) (hre2 : R.Le (w + w).re (R.ofQ 2))
    (hT : R.Le (R.abs (w + w).im) (R.ofQ (mq T)))
    (hq : R.Le (R.ofQ (invSucc 3)) w.re) (hK : R.Le w.re (R.ofQ (mq K))) (him : R.Le (R.ofQ (mq 2)) w.im) :
    R.Le (R.ofQ 1) (R.ofQ (mq ((2 * (gfLowC Sw K + 1) * (gfLowC Sw K + 1) + 1) *
      (epsCRH hRH m0 j m n * 2 ^ (Nat.log2 (T + 7) / (n + 1))))) * normSq (Xi w)) :=
  xi_epsD (rh_zfhpUD hRH) hj h0 h1 hm n T hw hre hre2 hT hq hK him

end Cx

end TDLean.Constructive

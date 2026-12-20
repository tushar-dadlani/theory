/-
  TDLean.Constructive.CxThreeEps -- **W413: `1/ζ ≪ T^ε` above height `3`**.

  The bits of the three-circles chain (`Cx.zeta_three_upper`): with `β(T) = β₀ + log₂ t(T) + 1`,
  `t(T) = O(log T)` the bit length of the centre bound, the exponent `N(β) = (J_m+1)·2^{β − d_{J_m+1}}` obeys
  `Y^{5^q} ≤ K·(2^β)^{5^q − 3^q}` (`Y = 2^{β − d_q}`, `q = J_m + 1`), and a power below one is absorbed
  (`Cx.absorb`): **`E₁·2N ≤ log₂(T+7)/(n+1) + Z(n)`** for every `n` (`Cx.eps_bits`). Hence
  **`Cx.zeta_eps_upper`**: `|s − 1|² ≤ C(n)·2^{log₂(T+7)/(n+1)}·|(s−1)ζ(s)|²` on `sLo₃ ≤ Re s ≤ 2`, `3 ≤ Im s ≤ T`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxThreeZetaUp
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


/-! ## Absorbing a power below one -/

/-- **`Y^Q ≤ K X^P`, `P < Q` ⇒ `MY ≤ X + K M^{P+1}`.** -/
theorem absorb {Y X K M P Qe : Nat} (hQ : P + 1 ≤ Qe) (hY : 1 ≤ Y) (h : Y ^ Qe ≤ K * X ^ P) :
    M * Y ≤ X + K * M ^ (P + 1) := by
  rcases Nat.lt_or_ge X (M * Y) with hx | hx
  · have h1 : X ^ P ≤ (M * Y) ^ P := Nat.pow_le_pow_left (Nat.le_of_lt hx) P
    have e1 : Y ^ Qe = Y ^ (Qe - P) * Y ^ P := by rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    have h2 : Y ^ (Qe - P) * Y ^ P ≤ (K * M ^ P) * Y ^ P := by
      rw [← e1, Nat.mul_assoc, ← Nat.mul_pow]
      exact Nat.le_trans h (Nat.mul_le_mul_left _ h1)
    have hYP : 0 < Y ^ P := Nat.pow_pos hY
    have h3 : Y ^ (Qe - P) ≤ K * M ^ P := Nat.le_of_mul_le_mul_right h2 hYP
    have h4 : Y ≤ Y ^ (Qe - P) := by
      have := Nat.pow_le_pow_right hY (show 1 ≤ Qe - P by omega); rwa [Nat.pow_one] at this
    have h5 : M * Y ≤ M * (K * M ^ P) := Nat.mul_le_mul_left _ (Nat.le_trans h4 h3)
    have e2 : M * (K * M ^ P) = K * M ^ (P + 1) := by rw [Nat.pow_succ]; iring
    omega
  · omega

/-- The gap after `q` steps: `5^q(β − d_q) + 3^q β ≤ 5^q β + 4·3^q + 115·5^q`. -/
theorem gap_E (q β : Nat) (hβ : 4 ≤ β) :
    5 ^ q * (β - gaps (β - 4) q) + 3 ^ q * β ≤ 5 ^ q * β + 4 * 3 ^ q + 115 * 5 ^ q := by
  have r := gap_rec (β - 4) q
  have hg : gaps (β - 4) q ≤ β - 4 := gaps_anti (β - 4) (Nat.zero_le q)
  have e1 : 5 ^ q * (β - gaps (β - 4) q) + 5 ^ q * gaps (β - 4) q = 5 ^ q * β := by
    rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
  have e2 : 3 ^ q * (β - 4) + 4 * 3 ^ q = 3 ^ q * β := by
    rw [Nat.mul_comm 4, ← Nat.mul_add, Nat.sub_add_cancel hβ]
  omega

/-- **`Y^{5^q} ≤ 2^{4·3^q + 115·5^q}·(2^β)^{5^q − 3^q}`** for `Y = 2^{β − d_q}`. -/
theorem Y_pow (q β : Nat) (hβ : 4 ≤ β) :
    (2 ^ (β - gaps (β - 4) q)) ^ (5 ^ q) ≤ 2 ^ (4 * 3 ^ q + 115 * 5 ^ q) * (2 ^ β) ^ (5 ^ q - 3 ^ q) := by
  have g := gap_E q β hβ
  have h35 : 3 ^ q ≤ 5 ^ q := Nat.pow_le_pow_left (by decide) q
  have e : β * (5 ^ q - 3 ^ q) + β * 3 ^ q = β * 5 ^ q := by rw [← Nat.mul_add, Nat.sub_add_cancel h35]
  rw [← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_add]
  refine Nat.pow_le_pow_right (by decide) ?_
  have c1 : (β - gaps (β - 4) q) * 5 ^ q = 5 ^ q * (β - gaps (β - 4) q) := Nat.mul_comm _ _
  have c2 : β * 3 ^ q = 3 ^ q * β := Nat.mul_comm _ _
  have c3 : β * 5 ^ q = 5 ^ q * β := Nat.mul_comm _ _
  omega

/-! ## The bits of `T` -/

/-- **The centre bound in bits**: `K₀ + kCov(T+1) + 1 ≤ 2^{P(8a + 14 + e)}`, `a = c₁(L+1)`, `T + 7 ≤ 2^L`. -/
theorem kc_bits (j m K0 T L : Nat) (hL : T + 7 ≤ 2 ^ L) :
    K0 + kCov j m (T + 1) + 1 ≤ 2 ^ (10 ^ (64 * m + 65 + 1) *
      (8 * ((2 * ((Cbd 1 + 2) + j + 5) * (j + 2) + 20) * (L + 1)) + 14 + (eN1 + K0))) := by
  have hA := Az_bits j (T + 1) L (by omega)
  generalize (2 * ((Cbd 1 + 2) + j + 5) * (j + 2) + 20) * (L + 1) = a at hA ⊢
  have hk : kCov j m (T + 1) + 1 ≤ 2 ^ (9 * (10 ^ (64 * m + 65) * (8 * a + 14 + eN1)) + 8 * a + 10 + eN1) :=
    stepK_bits (iterK_bits hA (64 * m + 65)) hA
  rw [Nat.pow_succ]
  have hP : 1 ≤ 10 ^ (64 * m + 65) := Nat.one_le_pow _ _ (by omega)
  generalize 10 ^ (64 * m + 65) = P at hk hP ⊢
  generalize kCov j m (T + 1) = x at hk ⊢
  have h2K : K0 + 1 ≤ 2 ^ K0 := Nat.lt_two_pow_self
  have hx : K0 + (x + 1) ≤ 2 ^ K0 * (x + 1) := by
    have := Nat.mul_le_mul_right (x + 1) h2K
    have e : (K0 + 1) * (x + 1) = K0 * (x + 1) + (x + 1) := by iring
    have := Nat.le_mul_of_pos_right K0 (show 0 < x + 1 by omega)
    omega
  refine Nat.le_trans (show K0 + x + 1 ≤ 2 ^ K0 * (x + 1) by omega)
    (Nat.le_trans (Nat.mul_le_mul_left _ hk) ?_)
  rw [← Nat.pow_add]
  refine Nat.pow_le_pow_right (by decide) ?_
  have h1 : 8 * a + 14 + eN1 ≤ P * (8 * a + 14 + eN1) := Nat.le_mul_of_pos_left _ hP
  have h2 : K0 ≤ P * K0 := Nat.le_mul_of_pos_left _ hP
  have e : P * 10 * (8 * a + 14 + (eN1 + K0)) = 10 * (P * (8 * a + 14 + eN1)) + 10 * (P * K0) := by iring
  rw [e]; omega

/-- The slope of `t(T)` in `log₂(T+7)`. -/
abbrev cTe (j m K0 : Nat) : Nat :=
  (1 + 8 * 10 ^ (64 * m + 65 + 1)) * (2 * ((Cbd 1 + 2) + j + 5) * (j + 2) + 20) +
    10 ^ (64 * m + 65 + 1) * (14 + (eN1 + K0)) + 2

/-- **`t(T) = O(log T)`**: the bit length of the centre bound. -/
theorem t_log (j m K0 T : Nat) :
    Nat.log2 (Az j (T + 1) * (2 * (K0 + kCov j m (T + 1) + 1))) + 1 ≤ cTe j m K0 * (Nat.log2 (T + 7) + 2) := by
  have hL : T + 7 ≤ 2 ^ (Nat.log2 (T + 7) + 1) := Nat.le_of_lt Nat.lt_log2_self
  have hA := Az_bits j T _ (show T + 6 ≤ 2 ^ (Nat.log2 (T + 7) + 1) by omega)
  have hA1 : 1 ≤ Az j (T + 1) := Nat.mul_pos (by omega) (by omega)
  exact tT_gen (k := K0 + kCov j m (T + 1)) hA1 (kc_bits j m K0 T _ hL) hA (Nat.le_refl _)

/-! ## `N(β(T)) ≤ log₂ T/(n+1) + Z` -/

/-- `β(t) = β₀ + log₂ t + 1`. -/
abbrev βT (m t : Nat) : Nat := β0 m + Nat.log2 t + 1

/-- **The exponent is below every power of `log T`**: `E₁·2N(β(t)) ≤ L/(n+1) + Z` whenever `t ≤ c(L+2)`. -/
theorem eps_bits (m c n : Nat) (hc : 1 ≤ c) : ∃ Z : Nat, ∀ t L : Nat, 1 ≤ t → t ≤ c * (L + 2) →
    E1 * (Nexp m (βT m t) + Nexp m (βT m t)) ≤ L / (n + 1) + Z := by
  refine ⟨2 ^ (4 * 3 ^ (Jm m + 1) + 115 * 5 ^ (Jm m + 1)) *
    (E1 * 2 * (Jm m + 1) * (n + 1) * (2 ^ (β0 m + 1) * c)) ^ (5 ^ (Jm m + 1) - 3 ^ (Jm m + 1) + 1) + 3,
    fun t L ht htc => ?_⟩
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

/-! ## `1/ζ ≪ T^ε` above height `3` -/

/-- `e^{2N} ≤ 2^{E₁·2N}`. -/
theorem exp_bits (N : Nat) : R.Le (R.exp (R.ofQ (mq N) + R.ofQ (mq N))) (R.ofQ (mq (2 ^ (E1 * (N + N))))) := by
  refine R.le_trans (R.le_of_eqv (R.exp_respects (RE.eqv [] (e1 := .add (.const (mq N)) (.const (mq N)))
    (e2 := .const (mq (N + N))) fun _ => by
      simp only [RE.ev]; unfold Q.Eqv mq ofInt; simp only [add_num, add_den]; push_cast; iring))) ?_
  refine R.le_trans (exp_le_E1 (N + N)) (R.le_trans (R.le_of_eqv (pw_mq E1 (N + N)))
    (R.ofQ_le (ofInt_le (Int.ofNat_le.mpr ?_))))
  exact p2_pow (N + N) (p2_self E1)

/-- **Step 3 above height `3`: `1/ζ ≪ T^ε`.** Under a uniform zero-free half-plane `Re s > σ₀`: for every `n` there
is `C` with **`|s − 1|² ≤ C·2^{log₂(T+7)/(n+1)}·|(s−1)ζ(s)|²`** on `sLo₃ ≤ Re s ≤ 2`, `3 ≤ Im s ≤ T`; i.e.
`|1/ζ(s)| ≪ T^{1/(2n+2)}`. -/
theorem zeta_eps_upper {σ0 : Q} (hz : ZeroFreeHalfPlaneU (R.ofQ σ0)) {m0 j m : Nat}
    (hj : Q.Le (invSucc j) (σ0 + invSucc m0)) (h0 : Q.Le 0 (σ0 + invSucc m0)) (h1 : Q.Le (σ0 + invSucc m0) 1)
    (hm : Q.Le (mq 4 * rho m) 1) (n : Nat) :
    ∃ C : Nat, ∀ (T : Nat) {s : Cx} {j' S' : Nat} (hs' : ZStrip j' s) (hS' : R.Le (norm s) (R.ofQ (mq S'))),
      R.Le (R.ofQ (sLo3 σ0 m0 m)) s.re → R.Le s.re (R.ofQ 2) → R.Le (R.ofQ 3) s.im → R.Le s.im (R.ofQ (mq T)) →
      R.Le (normSq (s + -ofR (R.ofQ 1)))
        (R.ofQ (mq (C * 2 ^ (Nat.log2 (T + 7) / (n + 1)))) * normSq (zeta1 j' S' s hs' hS')) := by
  obtain ⟨K0, hK⟩ := zeta_three_upper hz hj h0 h1 hm
  obtain ⟨Z, hZ⟩ := eps_bits m (cTe j m K0) n (by unfold cTe; omega)
  refine ⟨1440 * 2 ^ Z, fun T s j' S' hs' hS' hre hre2 him him2 => ?_⟩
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

end Cx

end TDLean.Constructive

/-
  TDLean.Constructive.CxZetaCover -- **W391–392: covering the half-plane by chains**.

  * `Cx.stepK_ge`, `Cx.stepK_mono`, `Cx.iterK_mono`: the chain's rate only grows with the number of steps;
  * `Cx.nfl`, `Cx.nfl_spec`: the floor of a nonnegative rational, `⌊u⌋ ≤ u ≤ ⌊u⌋ + 1`;
  * `Cx.round_lo`, `Cx.round_hi`: the nearest chain centre `2 − Jθ` to a reading `x` is within `θ/2`;
  * `Cx.upper_read`, `Cx.chain_upper` (W391): for `σ_L + 4ρ + θ ≤ Re s ≤ 2`, `3 ≤ Im s ≤ T`, the row height `y₀` and the number of
    steps `J ≤ 64m+65` are read off rational approximations of `s`, and
    `|(s−1)ζ(s)| ≥ 1/(stepK (iterK 11 A J_max) A 1 + 1)`, `A = A(T)` polynomial in `T`;
  * `Cx.upper_half`, `Cx.lower_half`: `Im s ≥ 3` (chain or `G_right`) and `Im s ≤ −3` (by conjugation);
  * **`Cx.zeta_cover`** (W392, step 1): under `ZeroFreeHalfPlaneU σ₀` there is `K₀` with
    **`|(s−1)ζ(s)| ≥ 1/(K₀ + kCov(T) + 1)`** on all of `Re s ≥ σ_L + 4ρ + θ`, `|Im s| ≤ T`; the low box `|Im s| ≤ 4`
    uses the half-plane's own uniform rate at radius `7`.

  `kCov(T)` is a polynomial in `T` for each fixed margin, but of degree about `9^{64m}`: an honest
  `|ζ(s)|^{-1} ≪ T^{C(δ)}`, with no claim on `C(δ)`.

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxZetaChain
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ### Monotonicity of the rate -/

theorem stepK_ge (k A n : Nat) (hA : 1 ≤ A) : k ≤ stepK k A n := by
  have hX : 1 ≤ A * (2 * (k + 1)) := Nat.le_trans hA (Nat.le_mul_of_pos_right _ (by omega))
  have p1 : 1 ≤ (A * (2 * (k + 1))) ^ (4 * (n + 1)) := Nat.one_le_pow _ _ hX
  have e2 := eN1_ge2
  have p2 : 1 * 1 ≤ (A * (2 * (k + 1))) ^ (4 * (n + 1)) * eN1 := Nat.mul_le_mul p1 (by omega)
  have p3 : (k + 1) * 2 ≤ (k + 1) * (2 * ((A * (2 * (k + 1))) ^ (4 * (n + 1)) * eN1)) :=
    Nat.mul_le_mul_left _ (by omega)
  show k ≤ (k + 1) * (2 * ((A * (2 * (k + 1))) ^ (4 * (n + 1)) * eN1)) - 1
  omega

theorem iterK_mono (k A : Nat) (hA : 1 ≤ A) : ∀ {i J : Nat}, i ≤ J → iterK k A i ≤ iterK k A J := by
  intro i J h
  induction J with
  | zero => rw [show i = 0 by omega]
  | succ J ih =>
    rcases Nat.lt_or_ge i (J + 1) with hi | hi
    · exact Nat.le_trans (ih (by omega)) (stepK_ge _ _ _ hA)
    · rw [show i = J + 1 by omega]

/-! ### The floor of a rational -/

/-- `⌊u⌋` for `u ≥ 0`. -/
def nfl (u : Q) : Nat := u.num.toNat / u.den

theorem nfl_spec {u : Q} (hu : Q.Le 0 u) : Q.Le (mq (nfl u)) u ∧ Q.Le u (mq (nfl u) + 1) := by
  have h0 : 0 ≤ u.num := by
    unfold Q.Le at hu; simp only [show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at hu
    have := u.den_pos; omega
  have hn : (u.num.toNat : Int) = u.num := Int.toNat_of_nonneg h0
  have hb := u.den_pos
  have d1 := Nat.div_mul_le_self u.num.toNat u.den
  have d2 : u.num.toNat < (u.num.toNat / u.den + 1) * u.den := by
    have := Nat.div_add_mod u.num.toNat u.den
    have := Nat.mod_lt u.num.toNat hb
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]; omega
  have i1 : ((u.num.toNat / u.den : Nat) : Int) * (u.den : Int) ≤ (u.num.toNat : Int) := by
    rw [← Int.natCast_mul]; exact Int.ofNat_le.2 d1
  have i2 : (u.num.toNat : Int) ≤ ((u.num.toNat / u.den : Nat) : Int) * (u.den : Int) + (u.den : Int) := by
    have := Int.ofNat_le.2 (Nat.le_of_lt d2); push_cast at this; rw [Int.add_mul, Int.one_mul] at this; exact this
  unfold nfl
  generalize u.num.toNat / u.den = J at i1 i2
  rw [hn] at i1 i2
  constructor
  · unfold Q.Le mq ofInt; simp only; push_cast; omega
  · unfold Q.Le mq ofInt; simp only [add_num, add_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]
    push_cast; iring_nf; iring_nf at i1 i2; omega

/-! ### Rounding to the nearest centre -/

/-- The disk step of a chain with margin `m`: `θ = 1/(32m+32)`. -/
abbrev thS (m : Nat) : Q := invSucc 1 * invSucc (8 * (2 * m + 1) + 7)

/-- The number of steps to the nearest centre left of `2`: `u = (2 − x)/θ + 1/2`. -/
abbrev uS (x : Q) (m : Nat) : Q := (2 + -x) * mq (32 * m + 32) + invSucc 1

theorem round_lo (x : Q) (m J : Nat) (h : Q.Le (mq J) (uS x m)) :
    Q.Le (x + -(invSucc 1 * thS m)) (2 + -(mq J * thS m)) := by
  unfold uS thS at *; unfold Q.Le mq ofInt invSucc at h ⊢
  simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den, show (2 : Q).num = 2 from rfl,
    show (2 : Q).den = 1 from rfl] at h ⊢
  push_cast at h ⊢
  have hd : (0 : Int) ≤ (m : Int) := Int.natCast_nonneg m
  have h1 := Int.mul_le_mul_of_nonneg_right h (show (0 : Int) ≤ (m : Int) + 1 by omega)
  have h2 := Int.mul_le_mul_of_nonneg_right h1 (show (0 : Int) ≤ (m : Int) + 1 by omega)
  iring_nf at h h1 h2 ⊢
  omega

theorem round_hi (x : Q) (m J : Nat) (h : Q.Le (uS x m) (mq J + 1)) :
    Q.Le (2 + -(mq J * thS m)) (x + invSucc 1 * thS m) := by
  unfold uS thS at *; unfold Q.Le mq ofInt invSucc at h ⊢
  simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den, show (1 : Q).num = 1 from rfl,
    show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl] at h ⊢
  push_cast at h ⊢
  have hd : (0 : Int) ≤ (m : Int) := Int.natCast_nonneg m
  have h1 := Int.mul_le_mul_of_nonneg_right h (show (0 : Int) ≤ (m : Int) + 1 by omega)
  have h2 := Int.mul_le_mul_of_nonneg_right h1 (show (0 : Int) ≤ (m : Int) + 1 by omega)
  iring_nf at h h1 h2 ⊢
  omega

/-! ### Small rational facts -/

macro "qcv" : tactic =>
  `(tactic| (unfold Q.Eqv; simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den, invSucc, mq, ofInt,
    Int.natCast_mul, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl, show (2 : Q).num = 2 from rfl,
    show (2 : Q).den = 1 from rfl]; push_cast; iring))

/-- The reading precision: `ε = θ/4`. -/
abbrev eS (m : Nat) : Q := invSucc (64 * (2 * m + 1) + 63)

/-- The growth constant of the chain at height `≤ Sy`. -/
abbrev Az (j Sy : Nat) : Nat := (Sy + 4 + 1) * (2 * (Npoly j Sy + 1) + 4 * (Npoly j Sy + 2) + 1)

theorem stepK_mono {k k' : Nat} (A n : Nat) (h : k ≤ k') : stepK k A n ≤ stepK k' A n := by
  show (k + 1) * (2 * ((A * (2 * (k + 1))) ^ (4 * (n + 1)) * eN1)) - 1 ≤
    (k' + 1) * (2 * ((A * (2 * (k' + 1))) ^ (4 * (n + 1)) * eN1)) - 1
  have p : (A * (2 * (k + 1))) ^ (4 * (n + 1)) ≤ (A * (2 * (k' + 1))) ^ (4 * (n + 1)) :=
    Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (by omega)) _
  have := Nat.mul_le_mul (show k + 1 ≤ k' + 1 by omega) (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right eN1 p))
  omega

theorem q_th_nn (m : Nat) : Q.Le 0 (thS m) := mul_nonneg (invSucc_nonneg _) (invSucc_nonneg _)

theorem q_e_le1 (m : Nat) : Q.Le (eS m) 1 := Q.le_trans (invSucc_anti (Nat.zero_le _)) (by decide)

theorem q_mv_left {x X d : Q} (h : Q.Le (x + -d) X) : Q.Le (x + -X) d := by
  unfold Q.Le at h ⊢; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul] at h ⊢
  iring_nf at h ⊢; omega

theorem q_mv_right {x X d : Q} (h : Q.Le X (x + d)) : Q.Le (-d) (x + -X) := by
  unfold Q.Le at h ⊢; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul] at h ⊢
  iring_nf at h ⊢; omega

theorem q_add_sub {y e b c : Q} (h : Q.Le (y + -e) b) (he : Q.Le e c) : Q.Le y (b + c) :=
  Q.le_of_eqv_of_le (by qcv) (Q.add_le_add h he)

theorem q_sub_of_le {y e b : Q} (h : Q.Le b (y + e)) : Q.Le (b + -e) y :=
  Q.le_of_le_of_eqv (Q.add_le_add h (Q.le_refl (-e))) (by qcv)

theorem u_nonneg (x : Q) (m : Nat) (h : Q.Le x (2 + eS m)) : Q.Le 0 (uS x m) := by
  unfold uS eS at *; simp only [Q.Le, mq, ofInt, invSucc] at h ⊢
  simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den, show (2 : Q).num = 2 from rfl,
    show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at h ⊢
  push_cast at h ⊢
  have := x.den_pos
  iring_nf at h ⊢; omega

theorem J_bound (x : Q) (m J : Nat) (hx : Q.Le 0 (x + eS m)) (h : Q.Le (mq J) (uS x m)) : J ≤ 64 * m + 65 := by
  rcases Nat.lt_or_ge J (64 * m + 66) with h' | h'
  · omega
  · exfalso
    unfold uS eS at *; simp only [Q.Le, mq, ofInt, invSucc] at h hx
    simp only [add_num, add_den, mul_num, mul_den, neg_num, neg_den, show (2 : Q).num = 2 from rfl,
      show (2 : Q).den = 1 from rfl, show (0 : Q).num = 0 from rfl, show (0 : Q).den = 1 from rfl] at h hx
    push_cast at h hx
    have hd := x.den_pos
    have hJ : (64 * (m : Int) + 66) * (x.den : Int) ≤ (J : Int) * (x.den : Int) :=
      Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
    iring_nf at h hx hJ; omega

theorem q_two_le (m : Nat) : Q.Le 2 (3 + -eS m) := by
  unfold eS Q.Le invSucc
  simp only [add_num, add_den, neg_num, neg_den, show (2 : Q).num = 2 from rfl, show (2 : Q).den = 1 from rfl,
    show (3 : Q).num = 3 from rfl, show (3 : Q).den = 1 from rfl]
  push_cast; omega

/-! ### The cover above height `3` -/

/-- **Reading a point above height `3`**: for `σ_L + 4ρ + θ ≤ Re s ≤ 2`, `3 ≤ Im s ≤ T`, reading `s` to precision
`θ/4` gives a row height `y₀ ≥ 2` and a number of steps `J ≤ 64m+65` with `s` within `θ` of the `J`-th centre. -/
theorem upper_read {σ0 : Q} {m0 m : Nat} (h0 : Q.Le 0 (σ0 + invSucc m0)) (hm : Q.Le (mq 4 * rho m) 1) (T : Nat)
    {s : Cx} (hre : R.Le (R.ofQ (((σ0 + invSucc m0) + mq 4 * rho m) + thS m)) s.re) (hre2 : R.Le s.re (R.ofQ 2))
    (him : R.Le (R.ofQ 3) s.im) (him2 : R.Le s.im (R.ofQ (mq T))) :
    ∃ y : Q, ∃ J : Nat, Q.Le (Q.abs y) (mq (T + 1)) ∧ Q.Le 2 y ∧ J ≤ 64 * m + 65 ∧
      (∀ i, i ≤ J → Q.Le ((σ0 + invSucc m0) + mq 4 * rho m) (2 + -(mq i * thS m)) ∧
        Q.Le ((2 + -(mq i * thS m)) + mq 4 * rho m) 3) ∧
      Reg (σ0 + invSucc m0) y s ∧ R.Le (norm (s + -ctr (2 + -(mq J * thS m)) y)) (R.ofQ (thS m)) := by
  have ex := R.abs_sub_seq s.re (64 * (2 * m + 1) + 63)
  have ey := R.abs_sub_seq s.im (64 * (2 * m + 1) + 63)
  generalize s.re.seq (64 * (2 * m + 1) + 63) = x at ex
  generalize s.im.seq (64 * (2 * m + 1) + 63) = y at ey
  have h4 : Q.Le 0 (mq 4 * rho m) := mul_nonneg (ofInt_nonneg _) (invSucc_nonneg _)
  have hθ := q_th_nn m
  have he : Q.Le 0 (eS m) := invSucc_nonneg _
  -- the readings
  have hxlo : Q.Le (((σ0 + invSucc m0) + mq 4 * rho m) + thS m) (x + eS m) :=
    R.ofQ_le_reflect (R.le_trans hre (hi_of_absQ ex))
  have hxhi : Q.Le x (2 + eS m) := q_add_sub (R.ofQ_le_reflect (R.le_trans (lo_of_absQ ex) hre2)) (Q.le_refl _)
  have hu := u_nonneg x m hxhi
  obtain ⟨hJ1, hJ2⟩ := nfl_spec hu
  generalize nfl (uS x m) = J at hJ1 hJ2
  have hlo := round_lo x m J hJ1
  have hhi := round_hi x m J hJ2
  have hx0 : Q.Le 0 (x + eS m) :=
    Q.le_trans (add_nonneg (add_nonneg h0 h4) hθ) hxlo
  have hJb := J_bound x m J hx0 hJ1
  have hy2 : Q.Le 2 y :=
    Q.le_trans (q_two_le m) (q_sub_of_le (R.ofQ_le_reflect (R.le_trans him (hi_of_absQ ey))))
  have hyT : Q.Le y (mq (T + 1)) :=
    Q.le_of_le_of_eqv (q_add_sub (R.ofQ_le_reflect (R.le_trans (lo_of_absQ ey) him2)) (q_e_le1 m)) (by qcv)
  have hy : Q.Le (Q.abs y) (mq (T + 1)) :=
    Q.le_of_eqv_of_le (Q.eqv_symm (Q.abs_of_nonneg (Q.le_trans (by decide) hy2))) hyT
  have hs : Reg (σ0 + invSucc m0) y s :=
    ⟨R.le_trans (R.ofQ_le (Q.le_trans (le_add_of_nonneg_right h4) (le_add_of_nonneg_right hθ))) hre,
     R.le_trans hre2 (R.ofQ_le (by decide)), R.le_trans ey (R.ofQ_le (q_e_le1 m))⟩
  have r1 : Q.Le ((σ0 + invSucc m0) + mq 4 * rho m) ((x + eS m) + -thS m) :=
    Q.le_of_eqv_of_le (by qcv) (Q.add_le_add hxlo (Q.le_refl (-thS m)))
  have r2 : Q.Le ((σ0 + invSucc m0) + mq 4 * rho m) (x + -(invSucc 1 * thS m)) :=
    Q.le_trans (Q.le_of_le_of_eqv r1 (show Q.Eqv _ ((x + -(invSucc 1 * thS m)) + -eS m) by qcv)) (Q.sub_le_nn he)
  have hrange : ∀ i, i ≤ J → Q.Le ((σ0 + invSucc m0) + mq 4 * rho m) (2 + -(mq i * thS m)) ∧
      Q.Le ((2 + -(mq i * thS m)) + mq 4 * rho m) 3 := fun i hi => by
    have hmul : Q.Le (mq i * thS m) (mq J * thS m) :=
      Q.le_of_eqv_of_le (Q.mul_comm _ _) (Q.le_of_le_of_eqv (Q.mul_le_mul_left' hθ (ofInt_le (Int.ofNat_le.mpr hi))) (Q.mul_comm _ _))
    exact ⟨Q.le_trans (Q.le_trans r2 hlo) (Q.add_le_add (Q.le_refl 2) (Q.neg_le_neg' hmul)),
      Q.le_trans (Q.add_le_add (Q.sub_le_nn (mul_nonneg (ofInt_nonneg _) hθ)) hm) (by decide)⟩
  have hq : Q.Le (Q.abs (x - (2 + -(mq J * thS m)))) (invSucc 1 * thS m) :=
    Q.abs_le_of_bounds (q_mv_left hlo) (q_mv_right hhi)
  have hre' : R.Le (R.abs (s.re + -R.ofQ (2 + -(mq J * thS m)))) (R.ofQ (eS m) + R.ofQ (invSucc 1 * thS m)) :=
    R.le_trans (R.abs_le_sub_add _ (R.ofQ x + -R.ofQ (2 + -(mq J * thS m))))
      (R.add_le_add (R.le_of_eqv_of_le (R.abs_respects (RE.eqv [s.re, R.ofQ x, R.ofQ (2 + -(mq J * thS m))]
        (e1 := .add (.add (.var 0) (.neg (.var 2))) (.neg (.add (.var 1) (.neg (.var 2)))))
        (e2 := .add (.var 0) (.neg (.var 1))) fun v => by qring)) ex) (R.abs_ofQ_sub_le hq))
  have hsJ : R.Le (norm (s + -ctr (2 + -(mq J * thS m)) y)) (R.ofQ (thS m)) := by
    show R.Le (R.abs (s.re + -R.ofQ (2 + -(mq J * thS m))) + R.abs (s.im + -R.ofQ y)) _
    refine R.le_trans (R.add_le_add hre' ey) (R.le_of_eqv (RE.eqv []
      (e1 := .add (.add (.const (eS m)) (.const (invSucc 1 * thS m))) (.const (eS m))) (e2 := .const (thS m))
      fun _ => ?_))
    simp only [RE.ev]; qcv
  exact ⟨y, J, hy, hy2, hJb, hrange, hs, hsJ⟩

/-- **The chain reaches every point `s` with `σ_L + 4ρ + θ ≤ Re s ≤ 2`, `3 ≤ Im s ≤ T`**: the chain's lower bound at
the `J`-th centre (`J ≤ 64m+65`) covers `s`. -/
theorem chain_upper {σ0 : Q} (hz : ZeroFreeHalfPlaneU (R.ofQ σ0)) {m0 j m : Nat}
    (hj : Q.Le (invSucc j) (σ0 + invSucc m0)) (h0 : Q.Le 0 (σ0 + invSucc m0)) (h1 : Q.Le (σ0 + invSucc m0) 1)
    (hm : Q.Le (mq 4 * rho m) 1) (T : Nat) {s : Cx}
    (hre : R.Le (R.ofQ (((σ0 + invSucc m0) + mq 4 * rho m) + thS m)) s.re) (hre2 : R.Le s.re (R.ofQ 2))
    (him : R.Le (R.ofQ 3) s.im) (him2 : R.Le s.im (R.ofQ (mq T)))
    {j' S' : Nat} (hs' : ZStrip j' s) (hS' : R.Le (norm s) (R.ofQ (mq S'))) :
    R.Le (R.ofQ (invSucc (stepK (iterK 11 (Az j (T + 1)) (64 * m + 65)) (Az j (T + 1)) 1)))
      (norm (zeta1 j' S' s hs' hS')) := by
  obtain ⟨y, J, hy, hy2, hJb, hrange, hs, hsJ⟩ := upper_read h0 hm T hre hre2 him him2
  have hc := zeta_chain_poly hz hj h0 h1 hm hy hy2 J hrange hs hsJ hs' hS'
  exact R.le_trans (R.ofQ_le (invSucc_anti (stepK_mono _ _ (iterK_mono 11 _ (Nat.mul_pos (by omega) (by omega))
    hJb)))) hc

/-! ## The cover of `Re s ≥ σ_L + 4ρ + θ`, `|Im s| ≤ T` -/

/-- The left edge of the cover. -/
abbrev sLo (σ0 : Q) (m0 m : Nat) : Q := ((σ0 + invSucc m0) + mq 4 * rho m) + thS m

/-- The chain's rate at height `≤ T`. -/
abbrev kCov (j m T : Nat) : Nat := stepK (iterK 11 (Az j (T + 1)) (64 * m + 65)) (Az j (T + 1)) 1

abbrev q158 : Q := ⟨15, 8, by decide⟩
abbrev q52 : Q := ⟨5, 2, by decide⟩
abbrev q193 : Q := ⟨193, 64, by decide⟩

theorem q_le_total (a b : Q) : Q.Le a b ∨ Q.Le b a := Int.le_total _ _

theorem q_neg_box {c y e : Q} (h : Q.Le (-c) y) : Q.Le (-(y + -e)) (c + e) := by
  unfold Q.Le at h ⊢; simp only [add_num, add_den, neg_num, neg_den, Int.natCast_mul] at h ⊢
  have h2 := Int.mul_le_mul_of_nonneg_right h (Int.mul_nonneg (Int.natCast_nonneg e.den) (Int.natCast_nonneg e.den))
  iring_nf at h2 ⊢; omega

theorem zeta1_conj_norm {j S : Nat} {s : Cx} (hs : ZStrip j s) (hS : R.Le (norm s) (R.ofQ (mq S)))
    (hs' : ZStrip j (conj s)) (hS' : R.Le (norm (conj s)) (R.ofQ (mq S))) :
    R.Eqv (norm (zeta1 j S (conj s) hs' hS')) (norm (zeta1 j S s hs hS)) :=
  R.eqv_trans (norm_respects (eqv_symm (eqv_trans (G_conj_alg s _) (add_respects (eqv_refl _)
    (mul_respects (eqv_refl _) (eta_conj hs hS hs' hS')))))) (cj_norm _)

/-- `G_right` for any `zeta1`. -/
theorem right_case {jj j' S' : Nat} {s : Cx} (hz : ZHalf jj s) (hk : R.Le (R.ofQ 1) (norm (s + -ofR (R.ofQ 1))))
    (hs' : ZStrip j' s) (hS' : R.Le (norm s) (R.ofQ (mq S'))) :
    R.Le (R.ofQ (invSucc (2 * (jj + 2) + 2 - 1) * invSucc 1)) (norm (zeta1 j' S' s hs' hS')) := by
  have h1 : ZStrip 1 s := R.le_trans (R.le_trans (R.ofQ_le (Q.le_trans (by decide : Q.Le (invSucc 1) 1)
    (le_add_of_nonneg_right (invSucc_nonneg jj)))) (R.le_of_eqv (ofQ_add' 1 (invSucc jj)))) hz
  have g : R.Le (R.ofQ (invSucc (2 * (jj + 2) + 2 - 1) * invSucc 1)) (norm (zeta1 1 S' s h1 hS')) :=
    G_right hz hk h1 hS'
  exact R.le_trans g (R.le_of_eqv (norm_respects (zeta1_resp h1 hS' hs' hS' (eqv_refl _))))

theorem im_one {s : Cx} (h : R.Le (R.ofQ 3) s.im) : R.Le (R.ofQ 1) (norm (s + -ofR (R.ofQ 1))) := by
  refine R.le_trans (R.le_trans (R.ofQ_le (by decide : Q.Le 1 3)) (R.le_trans h (R.le_of_eqv
    (RE.eqv [s.im] (e1 := .var 0) (e2 := .add (.var 0) (.neg (.const 0))) fun v => by qr2))))
    (R.le_trans (R.le_abs_self' _) (abs_im_le (s + -ofR (R.ofQ 1))))

/-- **Above height `3`**: `|(s−1)ζ(s)| ≥ 1/(16 + kCov(T))`. -/
theorem upper_half {σ0 : Q} (hz : ZeroFreeHalfPlaneU (R.ofQ σ0)) {m0 j m : Nat}
    (hj : Q.Le (invSucc j) (σ0 + invSucc m0)) (h0 : Q.Le 0 (σ0 + invSucc m0)) (h1 : Q.Le (σ0 + invSucc m0) 1)
    (hm : Q.Le (mq 4 * rho m) 1) (T : Nat) {s : Cx} (hre : R.Le (R.ofQ (sLo σ0 m0 m)) s.re)
    (him : R.Le (R.ofQ 3) s.im) (him2 : R.Le s.im (R.ofQ (mq T)))
    {j' S' : Nat} (hs' : ZStrip j' s) (hS' : R.Le (norm s) (R.ofQ (mq S'))) :
    R.Le (R.ofQ (invSucc (15 + kCov j m T))) (norm (zeta1 j' S' s hs' hS')) := by
  have ex := R.abs_sub_seq s.re 63
  generalize s.re.seq 63 = x at ex
  rcases q_le_total q158 x with h | h
  · have hz1 : ZHalf 1 s := R.le_trans (R.le_trans (R.le_of_eqv (R.eqv_symm (ofQ_add' 1 (invSucc 1))))
      (R.ofQ_le (Q.le_trans (by decide : Q.Le (1 + invSucc 1) (q158 + -invSucc 63))
        (Q.add_le_add h (Q.le_refl _))))) (lo_of_absQ ex)
    exact R.le_trans (R.ofQ_le (Q.le_trans (invSucc_anti (by omega : 15 ≤ 15 + kCov j m T))
      (by unfold Q.Le invSucc; decide : Q.Le (invSucc 15) (invSucc (2 * (1 + 2) + 2 - 1) * invSucc 1))))
      (right_case hz1 (im_one him) hs' hS')
  · have hre2 : R.Le s.re (R.ofQ 2) := R.le_trans (hi_of_absQ ex)
      (R.ofQ_le (Q.le_trans (Q.add_le_add h (Q.le_refl _)) (by decide : Q.Le (q158 + invSucc 63) 2)))
    exact R.le_trans (R.ofQ_le (invSucc_anti (Nat.le_add_left _ 15)))
      (chain_upper hz hj h0 h1 hm T hre hre2 him him2 hs' hS')

/-- **Below height `−3`**, by conjugation. -/
theorem lower_half {σ0 : Q} (hz : ZeroFreeHalfPlaneU (R.ofQ σ0)) {m0 j m : Nat}
    (hj : Q.Le (invSucc j) (σ0 + invSucc m0)) (h0 : Q.Le 0 (σ0 + invSucc m0)) (h1 : Q.Le (σ0 + invSucc m0) 1)
    (hm : Q.Le (mq 4 * rho m) 1) (T : Nat) {s : Cx} (hre : R.Le (R.ofQ (sLo σ0 m0 m)) s.re)
    (him : R.Le s.im (R.ofQ (-3))) (him2 : R.Le (-s.im) (R.ofQ (mq T)))
    {j' S' : Nat} (hs' : ZStrip j' s) (hS' : R.Le (norm s) (R.ofQ (mq S'))) :
    R.Le (R.ofQ (invSucc (15 + kCov j m T))) (norm (zeta1 j' S' s hs' hS')) := by
  have hc' : ZStrip j' (conj s) := hs'
  have hC' : R.Le (norm (conj s)) (R.ofQ (mq S')) := R.le_trans (R.le_of_eqv (cj_norm s)) hS'
  have him' : R.Le (R.ofQ 3) (conj s).im := R.le_trans (R.le_of_eqv (RE.eqv [] (e1 := .const 3)
    (e2 := .neg (.const (-3))) fun _ => by simp only [RE.ev]; decide)) (R.neg_le_neg him)
  exact R.le_trans (upper_half hz hj h0 h1 hm T (s := conj s) hre him' him2 hc' hC')
    (R.le_of_eqv (zeta1_conj_norm hs' hS' hc' hC'))

/-- **Step 1: the cover.** Under a uniform zero-free half-plane `Re s > σ₀`, with `σ_L = σ₀ + 1/(m₀+1)`: there is
`K₀` such that **`|(s−1)ζ(s)| ≥ 1/(K₀ + kCov(T) + 1)`** for every `s` with `Re s ≥ σ_L + 4ρ + θ` and `|Im s| ≤ T`.
`kCov(T)` is explicit: the chain's rate with `A(T)` polynomial in `T` and `64m+65` steps. -/
theorem zeta_cover {σ0 : Q} (hz : ZeroFreeHalfPlaneU (R.ofQ σ0)) {m0 j m : Nat}
    (hj : Q.Le (invSucc j) (σ0 + invSucc m0)) (h0 : Q.Le 0 (σ0 + invSucc m0)) (h1 : Q.Le (σ0 + invSucc m0) 1)
    (hm : Q.Le (mq 4 * rho m) 1) :
    ∃ K0 : Nat, ∀ (T : Nat) {s : Cx} {j' S' : Nat} (hs' : ZStrip j' s) (hS' : R.Le (norm s) (R.ofQ (mq S'))),
      R.Le (R.ofQ (sLo σ0 m0 m)) s.re → R.Le (R.abs s.im) (R.ofQ (mq T)) →
      R.Le (R.ofQ (invSucc (K0 + kCov j m T))) (norm (zeta1 j' S' s hs' hS')) := by
  obtain ⟨k0, hk0⟩ := hz m0 7
  refine ⟨k0 + 15, fun T s j' S' hs' hS' hre hT => ?_⟩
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

end Cx

end TDLean.Constructive

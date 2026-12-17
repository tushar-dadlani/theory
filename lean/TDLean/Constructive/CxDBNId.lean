/-
  TDLean.Constructive.CxDBNId -- **W1219: the N-step cosine flow of H_0 is the Rademacher moment series; it tends to
  H_t at rate 1/N** (de Bruijn plan, Part C, last module).

  The cosine step of Part A on *functions*: `cos(λD)G (x) = (G(x + iλ) + G(x − iλ))/2` (`Cx.dbZ`), iterated `k` times
  (`Cx.dbZk`). In the coordinate `y = iz` the shifts are real, `y ↦ y ∓ λ`.

  * `Cx.dbZk_congr`, `Cx.dbZk_add`, `Cx.dbZk_cmul`, `Cx.dbZk_dsum` (linear), **`Cx.dbZk_peval`**: on a polynomial it is
    Part A's `dbIter` (`peval (dbIter λ k p) x ≈ dbZk λ k (peval p) x`);
  * **`Cx.dbZk_close`** (sample-point bound): if `‖G w − G' w‖ ≤ ε` for `‖w‖ ≤ U`, then
    `‖cos(λD)ᵏG (x) − cos(λD)ᵏG' (x)‖ ≤ ε` whenever `‖x‖ + kλ ≤ U` (an average over points within `kλ` of `x`);
  * `Cx.dbz_binom` (binomial theorem in `Cx`), `Cx.dbz_negpow`, `Cx.dbz_even`, **`Cx.dbz_step`**:
    `((Y − L)^{2j} + (Y + L)^{2j})/2 = Σ_{i ≤ j} C(2j,2i)·(L²)ⁱ·Y^{2j−2i}`;
  * `Cx.dbz_tri` (triangular reindexing), `Cx.dbz_coef`, **`Cx.dbz_mono`**: `cos(λD)ᴺ (iz)^{2m} =
    Σ_{k ≤ m} (2m)!/(2m−2k)!·c_{N,k}·λ^{2k}·(iz)^{2m−2k}` (`c_{N,k}` the coefficients of `coshᴺ`, `Cx.dbrC`);
  * **`Cx.dbn_cos_id`**: `cos(λD)ᴺ H_0 (z) = F_w(iz)` for any weights `w_k ≈ c_{N,k}λ^{2k}` (term by term, the tail
    controlled by the sample-point bound);
  * **`Cx.dbn_cos_conv`**: with `λ ≥ 0`, `λ² = 2t/N`, `N = n + 1`:
    `‖cos(λD)ᴺ H_0 (z) − H_t(z)‖ ≤ (1/N)·2·hdK (4·R.bound t) (cxM (iz))` (with `Cx.dbn_rad_conv`, W1218).
    So the backward heat flow `H_t = e^{−t∂²}H_0` is the limit of the cosine flows `cos(√(2t/N) D)ᴺ H_0`.

  Unconditional statements about the deformations `H_t`; RH (`Λ ≤ 0`) is open and nothing here bears on it.
  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxDBNRw
import TDLean.Constructive.CxRootsUnity
import TDLean.Core.Ring

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false

namespace Cx

/-! ## The cosine step on functions -/

/-- **`cos(λD)G (x) = (G(x + iλ) + G(x − iλ))/2`**, matching `Cx.dbStep`. -/
def dbZ (l : R) (G : Cx → Cx) (x : Cx) : Cx :=
  ofR (R.ofQ (invSucc 1)) * (G (dbI l + x) + G (dbI (-l) + x))

/-- `cos(λD)ᵏ G`. -/
def dbZk (l : R) : Nat → (Cx → Cx) → Cx → Cx
  | 0, G => G
  | k + 1, G => dbZ l (dbZk l k G)

theorem dbZk_succ (l : R) (k : Nat) (G : Cx → Cx) (x : Cx) :
    dbZk l (k + 1) G x = ofR (R.ofQ (invSucc 1)) * (dbZk l k G (dbI l + x) + dbZk l k G (dbI (-l) + x)) := rfl

theorem dbZk_congr (l : R) {G G' : Cx → Cx} (h : ∀ x, Eqv (G x) (G' x)) :
    ∀ k x, Eqv (dbZk l k G x) (dbZk l k G' x)
  | 0, x => h x
  | k + 1, x => by
    rw [dbZk_succ, dbZk_succ]
    exact mul_respects (eqv_refl _) (add_respects (dbZk_congr l h k _) (dbZk_congr l h k _))

theorem dbZk_add (l : R) (G G' : Cx → Cx) :
    ∀ k x, Eqv (dbZk l k (fun x => G x + G' x) x) (dbZk l k G x + dbZk l k G' x)
  | 0, x => eqv_refl _
  | k + 1, x => by
    rw [dbZk_succ, dbZk_succ, dbZk_succ]
    refine eqv_trans (mul_respects (eqv_refl _) (add_respects (dbZk_add l G G' k _) (dbZk_add l G G' k _))) ?_
    exact CE.eqv [dbZk l k G (dbI l + x), dbZk l k G' (dbI l + x), dbZk l k G (dbI (-l) + x),
      dbZk l k G' (dbI (-l) + x)]
      (e1 := .mul (.const (invSucc 1)) (.add (.add (.var 0) (.var 1)) (.add (.var 2) (.var 3))))
      (e2 := .add (.mul (.const (invSucc 1)) (.add (.var 0) (.var 2))) (.mul (.const (invSucc 1)) (.add (.var 1) (.var 3))))
      (fun v => by dbc) (fun v => by dbc)

theorem dbZk_cmul (l : R) (c : Cx) (G : Cx → Cx) :
    ∀ k x, Eqv (dbZk l k (fun x => c * G x) x) (c * dbZk l k G x)
  | 0, x => eqv_refl _
  | k + 1, x => by
    rw [dbZk_succ, dbZk_succ]
    refine eqv_trans (mul_respects (eqv_refl _) (add_respects (dbZk_cmul l c G k _) (dbZk_cmul l c G k _))) ?_
    exact CE.eqv [c, dbZk l k G (dbI l + x), dbZk l k G (dbI (-l) + x)]
      (e1 := .mul (.const (invSucc 1)) (.add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))))
      (e2 := .mul (.var 0) (.mul (.const (invSucc 1)) (.add (.var 1) (.var 2))))
      (fun v => by dbc) (fun v => by dbc)

theorem dbZk_dsum (l : R) (f : Nat → Cx → Cx) (k : Nat) :
    ∀ M x, Eqv (dbZk l k (fun x => dsum (fun m => f m x) M) x) (dsum (fun m => dbZk l k (f m) x) M)
  | 0, x => eqv_refl _
  | M + 1, x => eqv_trans (dbZk_add l (fun x => dsum (fun m => f m x) M) (f (M + 1)) k x)
      (add_respects (dbZk_dsum l f k M x) (eqv_refl _))

/-- **On polynomials the function-level flow is Part A's `dbIter`.** -/
theorem dbZk_peval (l : R) (p : List Cx) : ∀ k x, Eqv (peval (dbIter l k p) x) (dbZk l k (peval p) x)
  | 0, x => eqv_refl _
  | k + 1, x => by
    rw [dbZk_succ]
    exact eqv_trans (dbStep_eval l (dbIter l k p) x)
      (mul_respects (eqv_refl _) (add_respects (dbZk_peval l p k _) (dbZk_peval l p k _)))

/-! ## The sample-point bound -/

theorem dbz_norm_dbI {l : R} (hl : R.Le (R.ofQ 0) l) : R.Le (norm (dbI l)) l := by
  show R.Le (R.abs (R.ofQ 0) + R.abs l) l
  refine R.le_of_eqv (R.eqv_trans (R.add_respects (R.abs_of_nonneg (R.le_refl _)) (R.abs_of_nonneg hl)) ?_)
  exact RE.eqv [l] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by dbq

theorem dbz_norm_dbIn {l : R} (hl : R.Le (R.ofQ 0) l) : R.Le (norm (dbI (-l))) l := by
  show R.Le (R.abs (R.ofQ 0) + R.abs (-l)) l
  have e : R.Eqv (R.abs (-l)) (R.abs l) :=
    RE.eqv [l] (e1 := .abs (.neg (.var 0))) (e2 := .abs (.var 0)) fun _ => by simp only [RE.ev]; exact abs_neg _
  refine R.le_of_eqv (R.eqv_trans (R.add_respects (R.abs_of_nonneg (R.le_refl _))
    (R.eqv_trans e (R.abs_of_nonneg hl))) ?_)
  exact RE.eqv [l] (e1 := .add (.const 0) (.var 0)) (e2 := .var 0) fun v => by dbq

theorem dbz_pt {l U : R} {d x : Cx} {k : Nat} (hd : R.Le (norm d) l)
    (hx : R.Le (norm x + R.ofQ (mq (k + 1)) * l) U) : R.Le (norm (d + x) + R.ofQ (mq k) * l) U := by
  refine R.le_trans (R.add_le_add (R.le_trans (norm_add_le _ _) (R.add_le_add hd (R.le_refl _))) (R.le_refl _))
    (R.le_of_eqv_of_le ?_ hx)
  exact RE.eqv [l, norm x] (e1 := .add (.add (.var 0) (.var 1)) (.mul (.const (mq k)) (.var 0)))
    (e2 := .add (.var 1) (.mul (.const (mq (k + 1))) (.var 0))) fun v => by dbq

theorem dbz_half_le {A B : Cx} {ε : R} (hA : R.Le (norm A) ε) (hB : R.Le (norm B) ε) :
    R.Le (norm (ofR (R.ofQ (invSucc 1)) * (A + B))) ε := by
  refine R.le_trans (R.le_of_eqv (norm_ofR_mul _ _)) (R.le_trans (R.mul_le_mul_left' (R.abs_nonneg _)
    (R.le_trans (norm_add_le _ _) (R.add_le_add hA hB))) (R.le_of_eqv ?_))
  refine R.eqv_trans (R.mul_respects (R.abs_of_nonneg (R.ofQ_le (invSucc_nonneg 1))) (R.eqv_refl _)) ?_
  exact RE.eqv [ε] (e1 := .mul (.const (invSucc 1)) (.add (.var 0) (.var 0))) (e2 := .var 0) fun v => by dbq

/-- **The sample-point bound**: `‖G − G'‖ ≤ ε` on `‖w‖ ≤ U` gives `‖cos(λD)ᵏG − cos(λD)ᵏG'‖ ≤ ε` at every `x` with
`‖x‖ + kλ ≤ U`. -/
theorem dbZk_close {l : R} (hl : R.Le (R.ofQ 0) l) {G G' : Cx → Cx} {U ε : R}
    (h : ∀ w, R.Le (norm w) U → R.Le (norm (G w + -G' w)) ε) :
    ∀ k x, R.Le (norm x + R.ofQ (mq k) * l) U → R.Le (norm (dbZk l k G x + -dbZk l k G' x)) ε
  | 0, x, hx => h x (R.le_trans (R.le_of_eqv (RE.eqv [norm x, l] (e1 := .var 0)
      (e2 := .add (.var 0) (.mul (.const (mq 0)) (.var 1))) fun v => by dbq)) hx)
  | k + 1, x, hx => by
    rw [dbZk_succ, dbZk_succ]
    have h1 := dbZk_close hl h k (dbI l + x) (dbz_pt (dbz_norm_dbI hl) hx)
    have h2 := dbZk_close hl h k (dbI (-l) + x) (dbz_pt (dbz_norm_dbIn hl) hx)
    refine R.le_of_eqv_of_le (norm_respects ?_) (dbz_half_le h1 h2)
    exact CE.eqv [dbZk l k G (dbI l + x), dbZk l k G (dbI (-l) + x), dbZk l k G' (dbI l + x),
      dbZk l k G' (dbI (-l) + x)]
      (e1 := .add (.mul (.const (invSucc 1)) (.add (.var 0) (.var 1)))
        (.neg (.mul (.const (invSucc 1)) (.add (.var 2) (.var 3)))))
      (e2 := .mul (.const (invSucc 1)) (.add (.add (.var 0) (.neg (.var 2))) (.add (.var 1) (.neg (.var 3)))))
      (fun v => by dbc) (fun v => by dbc)

/-! ## The binomial theorem and the even part -/

theorem dbz_dsum_le {f g : Nat → Cx} : ∀ N, (∀ n, n ≤ N → Eqv (f n) (g n)) → Eqv (dsum f N) (dsum g N)
  | 0, h => h 0 (Nat.le_refl 0)
  | N + 1, h => add_respects (dbz_dsum_le N fun n hn => h n (Nat.le_succ_of_le hn)) (h _ (Nat.le_refl _))

theorem dbz_dsum_mulr (f : Nat → Cx) (s : Cx) : ∀ N, Eqv (dsum (fun i => f i * s) N) (dsum f N * s)
  | 0 => eqv_refl _
  | N + 1 => eqv_trans (add_respects (dbz_dsum_mulr f s N) (eqv_refl _))
      (CE.eqv [dsum f N, f (N + 1), s] (e1 := .add (.mul (.var 0) (.var 2)) (.mul (.var 1) (.var 2)))
        (e2 := .mul (.add (.var 0) (.var 1)) (.var 2)) (fun v => by dbc) (fun v => by dbc))

/-- `C(n,j)` as a complex number. -/
abbrev dbzB (n j : Nat) : Cx := ofR (R.ofQ (mq (bin n j)))

theorem dbz_B0 (n : Nat) : Eqv (dbzB n 0) (ofR (R.ofQ 1)) := by
  show Eqv (ofR (R.ofQ (mq (bin n 0)))) (ofR (R.ofQ 1))
  rw [bin_zero_right]
  exact CE.eqv [] (e1 := .const (mq 1)) (e2 := .const 1) (fun v => by dbc) (fun v => by dbc)

theorem dbz_Bsucc (n j : Nat) : Eqv (dbzB (n + 1) (j + 1)) (dbzB n j + dbzB n (j + 1)) := by
  show Eqv (ofR (R.ofQ (mq (bin n j + bin n (j + 1))))) (ofR (R.ofQ (mq (bin n j))) + ofR (R.ofQ (mq (bin n (j + 1)))))
  exact CE.eqv [] (e1 := .const (mq (bin n j + bin n (j + 1)))) (e2 := .add (.const (mq (bin n j)))
    (.const (mq (bin n (j + 1))))) (fun v => by dbc) (fun v => by dbc)

theorem dbz_Bbig (n : Nat) : Eqv (dbzB n (n + 1)) (ofR (R.ofQ 0)) := by
  show Eqv (ofR (R.ofQ (mq (bin n (n + 1))))) (ofR (R.ofQ 0))
  rw [bin_lt n (n + 1) (Nat.lt_succ_self n)]
  exact CE.eqv [] (e1 := .const (mq 0)) (e2 := .const 0) (fun v => by dbc) (fun v => by dbc)

theorem dbz_binY (Y L : Cx) (n : Nat) :
    Eqv (dsum (fun j => dbzB n j * pow L j * pow Y (n - j)) n * Y)
      (pow Y (n + 1) + dsum (fun j => dbzB n (j + 1) * pow L (j + 1) * pow Y (n - j)) n) := by
  refine eqv_trans (eqv_symm (dbz_dsum_mulr _ Y n)) ?_
  have e1 : Eqv (dsum (fun j => dbzB n j * pow L j * pow Y (n - j) * Y) n)
      (dsum (fun j => dbzB n j * pow L j * pow Y (n + 1 - j)) n) := dbz_dsum_le n fun j hj => by
    rw [show n + 1 - j = n - j + 1 from by omega]
    exact CE.eqv [dbzB n j, pow L j, pow Y (n - j), Y] (e1 := .mul (.mul (.mul (.var 0) (.var 1)) (.var 2)) (.var 3))
      (e2 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3))) (fun v => by dbc) (fun v => by dbc)
  have e2 : Eqv (dsum (fun j => dbzB n j * pow L j * pow Y (n + 1 - j)) n)
      (dsum (fun j => dbzB n j * pow L j * pow Y (n + 1 - j)) (n + 1)) := by
    show Eqv _ (dsum (fun j => dbzB n j * pow L j * pow Y (n + 1 - j)) n +
      dbzB n (n + 1) * pow L (n + 1) * pow Y (n + 1 - (n + 1)))
    refine eqv_trans ?_ (add_respects (eqv_refl _) (eqv_symm (mul_respects (mul_respects (dbz_Bbig n) (eqv_refl _))
      (eqv_refl _))))
    exact CE.eqv [dsum (fun j => dbzB n j * pow L j * pow Y (n + 1 - j)) n, pow L (n + 1), pow Y (n + 1 - (n + 1))]
      (e1 := .var 0) (e2 := .add (.var 0) (.mul (.mul (.const 0) (.var 1)) (.var 2))) (fun v => by dbc) (fun v => by dbc)
  refine eqv_trans e1 (eqv_trans e2 (eqv_trans (dsum_succ _ n) (add_respects ?_ (dsum_respects (fun j => ?_) n))))
  · show Eqv (dbzB n 0 * pow L 0 * pow Y (n + 1)) (pow Y (n + 1))
    refine eqv_trans (mul_respects (mul_respects (dbz_B0 n) (eqv_refl _)) (eqv_refl _)) ?_
    exact CE.eqv [pow Y (n + 1)] (e1 := .mul (.mul (.const 1) (.const 1)) (.var 0)) (e2 := .var 0)
      (fun v => by dbc) (fun v => by dbc)
  · show Eqv (dbzB n (j + 1) * pow L (j + 1) * pow Y (n + 1 - (j + 1))) (dbzB n (j + 1) * pow L (j + 1) * pow Y (n - j))
    rw [Nat.add_sub_add_right]; exact eqv_refl _

/-- **The binomial theorem** `(Y + L)ⁿ = Σ_{j ≤ n} C(n,j)·Lʲ·Y^{n−j}`. -/
theorem dbz_binom (Y L : Cx) : ∀ n, Eqv (pow (Y + L) n) (dsum (fun j => dbzB n j * pow L j * pow Y (n - j)) n)
  | 0 => CE.eqv [] (e1 := .const 1) (e2 := .mul (.mul (.const (mq 1)) (.const 1)) (.const 1))
      (fun v => by dbc) (fun v => by dbc)
  | n + 1 => by
    have ih := dbz_binom Y L n
    have hY := dbz_binY Y L n
    have hL := dbz_dsum_mulr (fun j => dbzB n j * pow L j * pow Y (n - j)) L n
    have hS : Eqv (dsum (fun j => dbzB (n + 1) j * pow L j * pow Y (n + 1 - j)) (n + 1))
        (pow Y (n + 1) + (dsum (fun j => dbzB n j * pow L j * pow Y (n - j) * L) n +
          dsum (fun j => dbzB n (j + 1) * pow L (j + 1) * pow Y (n - j)) n)) := by
      refine eqv_trans (dsum_succ _ n) (add_respects ?_ (eqv_trans (dsum_respects (fun j => ?_) n) (dsum_add' _ _ n)))
      · show Eqv (dbzB (n + 1) 0 * pow L 0 * pow Y (n + 1)) (pow Y (n + 1))
        refine eqv_trans (mul_respects (mul_respects (dbz_B0 (n + 1)) (eqv_refl _)) (eqv_refl _)) ?_
        exact CE.eqv [pow Y (n + 1)] (e1 := .mul (.mul (.const 1) (.const 1)) (.var 0)) (e2 := .var 0)
          (fun v => by dbc) (fun v => by dbc)
      · show Eqv (dbzB (n + 1) (j + 1) * pow L (j + 1) * pow Y (n + 1 - (j + 1)))
          (dbzB n j * pow L j * pow Y (n - j) * L + dbzB n (j + 1) * pow L (j + 1) * pow Y (n - j))
        rw [Nat.add_sub_add_right]
        refine eqv_trans (mul_respects (mul_respects (dbz_Bsucc n j) (eqv_refl _)) (eqv_refl _)) ?_
        exact CE.eqv [dbzB n j, dbzB n (j + 1), pow L j, L, pow Y (n - j)]
          (e1 := .mul (.mul (.add (.var 0) (.var 1)) (.mul (.var 2) (.var 3))) (.var 4))
          (e2 := .add (.mul (.mul (.mul (.var 0) (.var 2)) (.var 4)) (.var 3))
            (.mul (.mul (.var 1) (.mul (.var 2) (.var 3))) (.var 4))) (fun v => by dbc) (fun v => by dbc)
    refine eqv_trans (mul_respects ih (eqv_refl _)) (eqv_trans ?_ (eqv_symm hS))
    generalize dsum (fun j => dbzB n j * pow L j * pow Y (n - j)) n = S at hY hL
    generalize dsum (fun j => dbzB n j * pow L j * pow Y (n - j) * L) n = SL at hL
    generalize dsum (fun j => dbzB n (j + 1) * pow L (j + 1) * pow Y (n - j)) n = D at hY
    refine eqv_trans (CE.eqv [S, Y, L] (e1 := .mul (.var 0) (.add (.var 1) (.var 2)))
      (e2 := .add (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2))) (fun v => by dbc) (fun v => by dbc))
      (eqv_trans (add_respects hY (eqv_symm hL)) ?_)
    exact CE.eqv [pow Y (n + 1), D, SL] (e1 := .add (.add (.var 0) (.var 1)) (.var 2))
      (e2 := .add (.var 0) (.add (.var 2) (.var 1))) (fun v => by dbc) (fun v => by dbc)

theorem dbz_negpow (L : Cx) : ∀ i, Eqv (pow (-L) (2 * i)) (pow L (2 * i)) ∧
    Eqv (pow (-L) (2 * i + 1)) (-pow L (2 * i + 1))
  | 0 => ⟨eqv_refl _, CE.eqv [L] (e1 := .mul (.const 1) (.neg (.var 0))) (e2 := .neg (.mul (.const 1) (.var 0)))
      (fun v => by dbc) (fun v => by dbc)⟩
  | i + 1 => by
    have ih := dbz_negpow L i
    rw [show 2 * (i + 1) = 2 * i + 1 + 1 from by omega]
    have h1 : Eqv (pow (-L) (2 * i + 1 + 1)) (pow L (2 * i + 1 + 1)) := by
      show Eqv (pow (-L) (2 * i + 1) * -L) (pow L (2 * i + 1) * L)
      refine eqv_trans (mul_respects ih.2 (eqv_refl _)) ?_
      exact CE.eqv [pow L (2 * i + 1), L] (e1 := .mul (.neg (.var 0)) (.neg (.var 1))) (e2 := .mul (.var 0) (.var 1))
        (fun v => by dbc) (fun v => by dbc)
    refine ⟨h1, ?_⟩
    show Eqv (pow (-L) (2 * i + 1 + 1) * -L) (-(pow L (2 * i + 1 + 1) * L))
    refine eqv_trans (mul_respects h1 (eqv_refl _)) ?_
    exact CE.eqv [pow L (2 * i + 1 + 1), L] (e1 := .mul (.var 0) (.neg (.var 1))) (e2 := .neg (.mul (.var 0) (.var 1)))
      (fun v => by dbc) (fun v => by dbc)

theorem dbz_even {f : Nat → Cx} (h : ∀ i, Eqv (f (2 * i + 1)) (ofR (R.ofQ 0))) :
    ∀ j, Eqv (dsum f (2 * j)) (dsum (fun i => f (2 * i)) j)
  | 0 => eqv_refl _
  | j + 1 => by
    have ih := dbz_even h j
    have e : 2 * (j + 1) = 2 * j + 1 + 1 := by omega
    show Eqv (dsum f (2 * (j + 1))) (dsum (fun i => f (2 * i)) j + f (2 * (j + 1)))
    rw [e]
    show Eqv (dsum f (2 * j) + f (2 * j + 1) + f (2 * j + 1 + 1)) _
    refine eqv_trans (add_respects (add_respects ih (h j)) (eqv_refl _)) ?_
    exact CE.eqv [dsum (fun i => f (2 * i)) j, f (2 * j + 1 + 1)] (e1 := .add (.add (.var 0) (.const 0)) (.var 1))
      (e2 := .add (.var 0) (.var 1)) (fun v => by dbc) (fun v => by dbc)

/-- **One cosine step on an even power**: `((Y − L)^{2j} + (Y + L)^{2j})/2 = Σ_{i ≤ j} C(2j,2i)(L²)ⁱY^{2j−2i}`. -/
theorem dbz_step (Y L : Cx) (j : Nat) :
    Eqv (ofR (R.ofQ (invSucc 1)) * (pow (Y + -L) (2 * j) + pow (Y + L) (2 * j)))
      (dsum (fun i => dbzB (2 * j) (2 * i) * pow (L * L) i * pow Y (2 * j - 2 * i)) j) := by
  have hA := dbz_binom Y (-L) (2 * j)
  have hB := dbz_binom Y L (2 * j)
  have hs : Eqv (ofR (R.ofQ (invSucc 1)) * (pow (Y + -L) (2 * j) + pow (Y + L) (2 * j)))
      (dsum (fun l => dbzB (2 * j) l * (ofR (R.ofQ (invSucc 1)) * (pow (-L) l + pow L l)) * pow Y (2 * j - l))
        (2 * j)) := by
    refine eqv_trans (mul_respects (eqv_refl _) (eqv_trans (add_respects hA hB) (eqv_symm (dsum_add' _ _ _))))
      (eqv_trans (eqv_symm (dsum_cmul _ _ _)) (dsum_respects (fun l => ?_) _))
    exact CE.eqv [dbzB (2 * j) l, pow (-L) l, pow L l, pow Y (2 * j - l)]
      (e1 := .mul (.const (invSucc 1)) (.add (.mul (.mul (.var 0) (.var 1)) (.var 3)) (.mul (.mul (.var 0) (.var 2)) (.var 3))))
      (e2 := .mul (.mul (.var 0) (.mul (.const (invSucc 1)) (.add (.var 1) (.var 2)))) (.var 3))
      (fun v => by dbc) (fun v => by dbc)
  refine eqv_trans hs (eqv_trans (dbz_even (fun i => ?_) j) (dsum_respects (fun i => ?_) j))
  · have h2 := (dbz_negpow L i).2
    refine eqv_trans (mul_respects (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (add_respects h2
      (eqv_refl _)))) (eqv_refl _)) ?_
    exact CE.eqv [dbzB (2 * j) (2 * i + 1), pow L (2 * i + 1), pow Y (2 * j - (2 * i + 1))]
      (e1 := .mul (.mul (.var 0) (.mul (.const (invSucc 1)) (.add (.neg (.var 1)) (.var 1)))) (.var 2))
      (e2 := .const 0) (fun v => by dbc) (fun v => by dbc)
  · have h1 := (dbz_negpow L i).1
    refine eqv_trans (mul_respects (mul_respects (eqv_refl _) (mul_respects (eqv_refl _) (add_respects h1
      (eqv_refl _)))) (eqv_refl _)) ?_
    refine eqv_trans ?_ (mul_respects (mul_respects (eqv_refl _) (jg_pow2 L i)) (eqv_refl _))
    exact CE.eqv [dbzB (2 * j) (2 * i), pow L (2 * i), pow Y (2 * j - 2 * i)]
      (e1 := .mul (.mul (.var 0) (.mul (.const (invSucc 1)) (.add (.var 1) (.var 1)))) (.var 2))
      (e2 := .mul (.mul (.var 0) (.var 1)) (.var 2)) (fun v => by dbc) (fun v => by dbc)

/-! ## The flow on even powers of `iz` -/

theorem dbz_dbI (l : R) : Eqv (dbI l) (cI * ofR l) :=
  ⟨RE.eqv [l] (e1 := .const 0) (e2 := .add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.const 0))))
      fun v => by dbq,
   RE.eqv [l] (e1 := .var 0) (e2 := .add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.var 0))) fun v => by dbq⟩

theorem dbz_dbIn (l : R) : Eqv (dbI (-l)) (-(cI * ofR l)) :=
  ⟨RE.eqv [l] (e1 := .const 0) (e2 := .neg (.add (.mul (.const 0) (.var 0)) (.neg (.mul (.const 1) (.const 0)))))
      fun v => by dbq,
   RE.eqv [l] (e1 := .neg (.var 0)) (e2 := .neg (.add (.mul (.const 0) (.const 0)) (.mul (.const 1) (.var 0))))
      fun v => by dbq⟩

theorem dbz_shift1 (l : R) (x : Cx) : Eqv (cI * (dbI l + x)) (cI * x + -ofR l) :=
  eqv_trans (mul_respects (eqv_refl _) (add_respects (dbz_dbI l) (eqv_refl _)))
    (CE.eqv [ofR l, x] (e1 := .mul .ci (.add (.mul .ci (.var 0)) (.var 1))) (e2 := .add (.mul .ci (.var 1)) (.neg (.var 0)))
      (fun v => by dbc) (fun v => by dbc))

theorem dbz_shift2 (l : R) (x : Cx) : Eqv (cI * (dbI (-l) + x)) (cI * x + ofR l) :=
  eqv_trans (mul_respects (eqv_refl _) (add_respects (dbz_dbIn l) (eqv_refl _)))
    (CE.eqv [ofR l, x] (e1 := .mul .ci (.add (.neg (.mul .ci (.var 0))) (.var 1))) (e2 := .add (.mul .ci (.var 1)) (.var 0))
      (fun v => by dbc) (fun v => by dbc))

/-- **One step on `(iz)^{2j}`.** -/
theorem dbz_mono_step (l : R) (j : Nat) (x : Cx) :
    Eqv (dbZ l (fun x => pow (cI * x) (2 * j)) x)
      (dsum (fun i => dbzB (2 * j) (2 * i) * pow (ofR (l * l)) i * pow (cI * x) (2 * j - 2 * i)) j) := by
  show Eqv (ofR (R.ofQ (invSucc 1)) * (pow (cI * (dbI l + x)) (2 * j) + pow (cI * (dbI (-l) + x)) (2 * j))) _
  refine eqv_trans (mul_respects (eqv_refl _) (add_respects (pow_respects (dbz_shift1 l x) _)
    (pow_respects (dbz_shift2 l x) _))) (eqv_trans (dbz_step (cI * x) (ofR l) j) (dsum_respects (fun i => ?_) j))
  exact mul_respects (mul_respects (eqv_refl _) (pow_respects (eqv_symm (ofR_mul' l l)) i)) (eqv_refl _)

/-- **Triangular reindexing** `Σ_{k ≤ m} Σ_{i ≤ m−k} a(k,i) = Σ_{k' ≤ m} Σ_{k ≤ k'} a(k, k'−k)`. -/
theorem dbz_tri (a : Nat → Nat → Cx) : ∀ m,
    Eqv (dsum (fun k => dsum (fun i => a k i) (m - k)) m) (dsum (fun k' => dsum (fun k => a k (k' - k)) k') m)
  | 0 => eqv_refl _
  | m + 1 => by
    have ih := dbz_tri a m
    have e1 : Eqv (dsum (fun k => dsum (fun i => a k i) (m + 1 - k)) m)
        (dsum (fun k => dsum (fun i => a k i) (m - k)) m + dsum (fun k => a k (m + 1 - k)) m) :=
      eqv_trans (dbz_dsum_le m fun k hk => by
        show Eqv (dsum (fun i => a k i) (m + 1 - k)) (dsum (fun i => a k i) (m - k) + a k (m + 1 - k))
        rw [show m + 1 - k = m - k + 1 from by omega]; exact eqv_refl _) (dsum_add' _ _ m)
    show Eqv (dsum (fun k => dsum (fun i => a k i) (m + 1 - k)) m + dsum (fun i => a (m + 1) i) (m + 1 - (m + 1)))
      (dsum (fun k' => dsum (fun k => a k (k' - k)) k') m + (dsum (fun k => a k (m + 1 - k)) m + a (m + 1) (m + 1 - (m + 1))))
    rw [Nat.sub_self]
    refine eqv_trans (add_respects (eqv_trans e1 (add_respects ih (eqv_refl _))) (eqv_refl _)) ?_
    exact CE.eqv [dsum (fun k' => dsum (fun k => a k (k' - k)) k') m, dsum (fun k => a k (m + 1 - k)) m, a (m + 1) 0]
      (e1 := .add (.add (.var 0) (.var 1)) (.var 2)) (e2 := .add (.var 0) (.add (.var 1) (.var 2)))
      (fun v => by dbc) (fun v => by dbc)

theorem dbz_binfact (a b : Nat) : Q.Eqv (mq (bin (a + b) a) * tm (mq 1) (a + b)) (tm (mq 1) a * tm (mq 1) b) := by
  have h := bin_mul_fact a b
  rw [dbs_nfact, dbs_nfact, dbs_nfact] at h
  have fa := tm_fact a
  have fb := tm_fact b
  have fab := tm_fact (a + b)
  rw [← h] at fab
  generalize tm (mq 1) a = A at fa ⊢
  generalize tm (mq 1) b = B at fb ⊢
  generalize tm (mq 1) (a + b) = C at fab ⊢
  have e1 : Q.Eqv (mq (bin (a + b) a) * C) (mq (bin (a + b) a) * C * ((mq (fact a) * A) * (mq (fact b) * B))) := by
    refine Q.eqv_trans ?_ (Q.mul_respects (Q.eqv_refl _) (Q.eqv_symm (Q.mul_respects fa fb)))
    generalize mq (bin (a + b) a) * C = X
    unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; iring
  have e2 : Q.Eqv (mq (bin (a + b) a) * C * ((mq (fact a) * A) * (mq (fact b) * B)))
      (mq (bin (a + b) a * fact a * fact b) * C * (A * B)) := by
    unfold Q.Eqv mq ofInt; simp only [mul_num, mul_den, Int.natCast_mul]; push_cast; iring
  refine Q.eqv_trans e1 (Q.eqv_trans e2 (Q.eqv_trans (Q.mul_respects fab (Q.eqv_refl _)) ?_))
  unfold Q.Eqv; simp only [mul_num, mul_den, show (1 : Q).num = 1 from rfl, show (1 : Q).den = 1 from rfl]; iring

/-- **The coefficient identity** `(2m)!/(2m−2k)!·C(2m−2k, 2i) = (2m)!/(2m−2k−2i)!·1/(2i)!`. -/
theorem dbz_coef (m k i : Nat) (h : k + i ≤ m) (c : Q) :
    Q.Eqv (dbCo m k * c * mq (bin (2 * (m - k)) (2 * i))) (dbCo m (k + i) * (c * tm (mq 1) (2 * i))) := by
  unfold dbCo
  rw [show 2 * (m - k) = 2 * i + (2 * m - 2 * (k + i)) from by omega,
    show 2 * m - 2 * k = 2 * i + (2 * m - 2 * (k + i)) from by omega]
  have hb := dbz_binfact (2 * i) (2 * m - 2 * (k + i))
  generalize mq (bin (2 * i + (2 * m - 2 * (k + i))) (2 * i)) = P at hb ⊢
  generalize tm (mq 1) (2 * i + (2 * m - 2 * (k + i))) = C at hb ⊢
  generalize tm (mq 1) (2 * i) = A at hb ⊢
  generalize tm (mq 1) (2 * m - 2 * (k + i)) = B at hb ⊢
  generalize mq (fact (2 * m)) = F
  have e1 : Q.Eqv (F * C * c * P) (F * c * (P * C)) := by unfold Q.Eqv; simp only [mul_num, mul_den]; iring
  refine Q.eqv_trans e1 (Q.eqv_trans (Q.mul_respects (Q.eqv_refl _) hb) ?_)
  unfold Q.Eqv; simp only [mul_num, mul_den]; iring

theorem dbz_sumTo (f : Nat → Q) (q : Q) (P : Cx) : ∀ K,
    Eqv (dsum (fun k => ofR (R.ofQ (q * f k)) * P) K) (ofR (R.ofQ (q * sumTo f K)) * P)
  | 0 => eqv_refl _
  | K + 1 => by
    refine eqv_trans (add_respects (dbz_sumTo f q P K) (eqv_refl _)) ?_
    show Eqv (ofR (R.ofQ (q * sumTo f K)) * P + ofR (R.ofQ (q * f (K + 1))) * P)
      (ofR (R.ofQ (q * (sumTo f K + f (K + 1)))) * P)
    generalize sumTo f K = s; generalize f (K + 1) = r
    exact CE.eqv [P] (e1 := .add (.mul (.const (q * s)) (.var 0)) (.mul (.const (q * r)) (.var 0)))
      (e2 := .mul (.const (q * (s + r))) (.var 0)) (fun v => by dbc) (fun v => by dbc)

/-- **`cos(λD)ᴺ (iz)^{2m} = Σ_{k ≤ m} (2m)!/(2m−2k)!·c_{N,k}·λ^{2k}·(iz)^{2m−2k}`.** -/
theorem dbz_mono (l : R) : ∀ N m x, Eqv (dbZk l N (fun x => pow (cI * x) (2 * m)) x)
    (dsum (fun k => ofR (R.ofQ (dbCo m k * dbrC N k)) * pow (ofR (l * l)) k * pow (cI * x) (2 * m - 2 * k)) m)
  | 0, m, x => by
    refine eqv_symm (eqv_trans (dbd_dsum_head (fun k => ?_) m) ?_)
    · show Eqv (ofR (R.ofQ (dbCo m (k + 1) * 0)) * pow (ofR (l * l)) (k + 1) * pow (cI * x) (2 * m - 2 * (k + 1)))
        (ofR (R.ofQ 0))
      generalize dbCo m (k + 1) = q
      exact CE.eqv [pow (ofR (l * l)) (k + 1), pow (cI * x) (2 * m - 2 * (k + 1))]
        (e1 := .mul (.mul (.const (q * 0)) (.var 0)) (.var 1)) (e2 := .const 0) (fun v => by dbc) (fun v => by dbc)
    · show Eqv (ofR (R.ofQ (dbCo m 0 * 1)) * pow (ofR (l * l)) 0 * pow (cI * x) (2 * m - 2 * 0)) (pow (cI * x) (2 * m))
      rw [Nat.mul_zero, Nat.sub_zero]
      refine eqv_trans (mul_respects (mul_respects (dbd_ofRq (Q.mul_respects (dbd_co0 m) (Q.eqv_refl 1)))
        (eqv_refl _)) (eqv_refl _)) ?_
      exact CE.eqv [pow (cI * x) (2 * m)] (e1 := .mul (.mul (.const (1 * 1)) (.const 1)) (.var 0)) (e2 := .var 0)
        (fun v => by dbc) (fun v => by dbc)
  | N + 1, m, x => by
    have ih := dbz_mono l N m
    -- one step applied to the level-`N` polynomial
    have s1 : Eqv (dbZk l (N + 1) (fun x => pow (cI * x) (2 * m)) x)
        (dsum (fun k => ofR (R.ofQ (dbCo m k * dbrC N k)) * pow (ofR (l * l)) k *
          dbZk l 1 (fun x => pow (cI * x) (2 * m - 2 * k)) x) m) :=
      eqv_trans (dbZk_congr l ih 1 x) (eqv_trans (dbZk_dsum l _ 1 m x) (dsum_respects (fun k =>
        dbZk_cmul l _ (fun x => pow (cI * x) (2 * m - 2 * k)) 1 x) m))
    have s2 : ∀ k, Eqv (dbZk l 1 (fun x => pow (cI * x) (2 * m - 2 * k)) x)
        (dsum (fun i => dbzB (2 * (m - k)) (2 * i) * pow (ofR (l * l)) i * pow (cI * x) (2 * (m - k) - 2 * i)) (m - k)) := by
      intro k; rw [show 2 * m - 2 * k = 2 * (m - k) from by omega]; exact dbz_mono_step l (m - k) x
    refine eqv_trans s1 (eqv_trans (dsum_respects (fun k => eqv_trans (mul_respects (eqv_refl _) (s2 k))
      (eqv_trans (eqv_symm (dsum_cmul _ _ _)) (dsum_respects (fun i => ?_) _))) m) (eqv_trans (dbz_tri (fun k i =>
        ofR (R.ofQ (dbCo m k * dbrC N k * mq (bin (2 * (m - k)) (2 * i)))) * pow (ofR (l * l)) (k + i) *
          pow (cI * x) (2 * m - 2 * (k + i))) m) (dbz_dsum_le m fun k' hk' => ?_)))
    · -- termwise: A_k · B_{k,i} = a(k,i)
      show Eqv (ofR (R.ofQ (dbCo m k * dbrC N k)) * pow (ofR (l * l)) k * (dbzB (2 * (m - k)) (2 * i) *
          pow (ofR (l * l)) i * pow (cI * x) (2 * (m - k) - 2 * i)))
        (ofR (R.ofQ (dbCo m k * dbrC N k * mq (bin (2 * (m - k)) (2 * i)))) * pow (ofR (l * l)) (k + i) *
          pow (cI * x) (2 * m - 2 * (k + i)))
      rw [show 2 * (m - k) - 2 * i = 2 * m - 2 * (k + i) from by omega]
      refine eqv_trans ?_ (mul_respects (mul_respects (eqv_refl _) (eqv_symm (pow_addN _ k i))) (eqv_refl _))
      exact CE.eqv [pow (ofR (l * l)) k, pow (ofR (l * l)) i, pow (cI * x) (2 * m - 2 * (k + i))]
        (e1 := .mul (.mul (.const (dbCo m k * dbrC N k)) (.var 0)) (.mul (.mul (.const (mq (bin (2 * (m - k)) (2 * i))))
          (.var 1)) (.var 2)))
        (e2 := .mul (.mul (.const (dbCo m k * dbrC N k * mq (bin (2 * (m - k)) (2 * i)))) (.mul (.var 0) (.var 1))) (.var 2))
        (fun v => by dbc) (fun v => by dbc)
    · -- collect the diagonal `k + i = k'`
      refine eqv_trans (dbz_dsum_le k' fun k hk => ?_) (eqv_trans (dbz_sumTo (fun k => dbrC N k * tm (mq 1) (2 * (k' - k)))
        (dbCo m k') (pow (ofR (l * l)) k' * pow (cI * x) (2 * m - 2 * k')) k') ?_)
      · have hc := dbz_coef m k (k' - k) (by omega) (dbrC N k)
        rw [show k + (k' - k) = k' from by omega] at hc
        show Eqv (ofR (R.ofQ (dbCo m k * dbrC N k * mq (bin (2 * (m - k)) (2 * (k' - k))))) *
            pow (ofR (l * l)) (k + (k' - k)) * pow (cI * x) (2 * m - 2 * (k + (k' - k))))
          (ofR (R.ofQ (dbCo m k' * (dbrC N k * tm (mq 1) (2 * (k' - k))))) *
            (pow (ofR (l * l)) k' * pow (cI * x) (2 * m - 2 * k')))
        rw [show k + (k' - k) = k' from by omega]
        refine eqv_trans (mul_respects (mul_respects (dbd_ofRq hc) (eqv_refl _)) (eqv_refl _)) ?_
        exact CE.eqv [pow (ofR (l * l)) k', pow (cI * x) (2 * m - 2 * k')]
          (e1 := .mul (.mul (.const (dbCo m k' * (dbrC N k * tm (mq 1) (2 * (k' - k))))) (.var 0)) (.var 1))
          (e2 := .mul (.const (dbCo m k' * (dbrC N k * tm (mq 1) (2 * (k' - k))))) (.mul (.var 0) (.var 1)))
          (fun v => by dbc) (fun v => by dbc)
      · show Eqv (ofR (R.ofQ (dbCo m k' * dbrC (N + 1) k')) * (pow (ofR (l * l)) k' * pow (cI * x) (2 * m - 2 * k')))
          (ofR (R.ofQ (dbCo m k' * dbrC (N + 1) k')) * pow (ofR (l * l)) k' * pow (cI * x) (2 * m - 2 * k'))
        exact CE.eqv [pow (ofR (l * l)) k', pow (cI * x) (2 * m - 2 * k')]
          (e1 := .mul (.const (dbCo m k' * dbrC (N + 1) k')) (.mul (.var 0) (.var 1)))
          (e2 := .mul (.mul (.const (dbCo m k' * dbrC (N + 1) k')) (.var 0)) (.var 1))
          (fun v => by dbc) (fun v => by dbc)

/-! ## The cosine flow of `H_0` -/

/-- The partial sums `Σ_{m ≤ M} a_m (iz)^{2m}` of `H_0`. -/
def dbzP (M : Nat) (x : Cx) : Cx := dsum (fun m => ofR (hdA m) * pow (cI * x) (2 * m)) M

theorem dbz_poly {l : R} {N : Nat} {w : Nat → Cx}
    (hwk : ∀ k, Eqv (w k) (ofR (R.ofQ (dbrC N k)) * pow (ofR (l * l)) k)) (m : Nat) (x : Cx) :
    Eqv (dbZk l N (fun x => pow (cI * x) (2 * m)) x) (dbV w m (cI * x)) :=
  eqv_trans (dbz_mono l N m x) (dsum_respects (fun k => by
    refine eqv_trans ?_ (mul_respects (mul_respects (eqv_refl _) (eqv_symm (hwk k))) (eqv_refl _))
    exact CE.eqv [pow (ofR (l * l)) k, pow (cI * x) (2 * m - 2 * k)]
      (e1 := .mul (.mul (.const (dbCo m k * dbrC N k)) (.var 0)) (.var 1))
      (e2 := .mul (.mul (.const (dbCo m k)) (.mul (.const (dbrC N k)) (.var 0))) (.var 1))
      (fun v => by dbc) (fun v => by dbc)) m)

/-- The flow of a partial sum is the partial sum of the moment series with the weights `w`. -/
theorem dbz_flowP {l : R} {N : Nat} {w : Nat → Cx}
    (hwk : ∀ k, Eqv (w k) (ofR (R.ofQ (dbrC N k)) * pow (ofR (l * l)) k)) (M : Nat) (x : Cx) :
    Eqv (dbZk l N (dbzP M) x) (dsum (dbTerm w (cI * x)) M) :=
  eqv_trans (dbZk_dsum l (fun m x => ofR (hdA m) * pow (cI * x) (2 * m)) N M x) (dsum_respects (fun m =>
    eqv_trans (dbZk_cmul l (ofR (hdA m)) (fun x => pow (cI * x) (2 * m)) N x)
      (mul_respects (eqv_refl _) (dbz_poly hwk m x))) M)

theorem dbz_norm_cI (w : Cx) {U : Nat} (h : R.Le (norm w) (R.ofQ (mq U))) : R.Le (norm (cI * w)) (R.ofQ (mq U)) := by
  have hcI : R.Le (norm cI) (R.ofQ 1) := R.le_of_eqv (RE.eqv [] (e1 := .add (.abs (.const 0)) (.abs (.const 1)))
    (e2 := .const 1) fun v => by simp only [RE.ev]; unfold Q.Eqv; decide)
  refine R.le_trans (norm_mul_le _ _) (R.le_trans (rmul_le2 hcI h (R.ofQ_le (by decide)) (norm_nonneg _))
    (R.le_of_eqv (RE.eqv [] (e1 := .mul (.const 1) (.const (mq U))) (e2 := .const (mq U)) fun v => by dbq)))

/-- **The tail of `H_0`, uniformly on `‖w‖ ≤ U`.** -/
theorem dbz_tail {U k M : Nat} (hM : dbgμ (hdK (R.bound (R.ofQ 0)) U) k ≤ M) (w' : Cx)
    (hw' : R.Le (norm w') (R.ofQ (mq U))) :
    R.Le (norm (dbzP M w' + -Hdb (R.ofQ 0) w')) (R.ofQ (invSucc k + invSucc k)) := by
  have hy := dbz_norm_cI w' hw'
  have e1 : Eqv (dbzP M w') (dsum (dbTerm (dbHw (R.ofQ 0)) (cI * w')) M) :=
    dsum_respects (fun m => mul_respects (eqv_refl _) (eqv_symm (dbV_zero m (cI * w')))) M
  have e2 : Eqv (Hdb (R.ofQ 0) w') (hdF (dbHw (R.ofQ 0)) (R.bound (R.ofQ 0)) U (dbHw_bd _) (cI * w') hy) :=
    hdF_congr _ _ _ _ (eqv_refl _)
  exact R.le_of_eqv_of_le (norm_respects (add_respects e1 (neg_respects e2)))
    (dbG_spec (dbTerm_bd (dbHw_bd (R.ofQ 0)) hy) k M hM)

theorem dbz_rad {l x : Cx} {lr : R} (hl : R.Le (R.ofQ 0) lr) (N : Nat) :
    R.Le (norm x + R.ofQ (mq N) * lr) (R.ofQ (mq (cxM x + N * R.bound lr))) := by
  have h1 : R.Le lr (R.ofQ (mq (R.bound lr))) :=
    R.le_trans (R.le_of_eqv (R.eqv_symm (R.abs_of_nonneg hl))) (R.abs_le_bound lr)
  refine R.le_trans (R.add_le_add (norm_le_cxM x) (R.mul_le_mul_left' (R.ofQ_le (ofInt_nonneg N)) h1))
    (R.le_of_eqv ?_)
  exact RE.eqv [] (e1 := .add (.const (mq (cxM x))) (.mul (.const (mq N)) (.const (mq (R.bound lr)))))
    (e2 := .const (mq (cxM x + N * R.bound lr))) fun v => by dbq

/-- **`cos(λD)ᴺ H_0 (z) = F_w(iz)`** for weights `w_k ≈ c_{N,k}·λ^{2k}`. -/
theorem dbn_cos_id {l : R} (hl : R.Le (R.ofQ 0) l) (N : Nat) {w : Nat → Cx} {T U : Nat} (hw : WBd w T)
    (hwk : ∀ k, Eqv (w k) (ofR (R.ofQ (dbrC N k)) * pow (ofR (l * l)) k)) (x : Cx)
    (hy : R.Le (norm (cI * x)) (R.ofQ (mq U))) :
    Eqv (dbZk l N (Hdb (R.ofQ 0)) x) (hdF w T U hw (cI * x) hy) := by
  have hU := dbz_rad (l := x) (x := x) hl N
  refine eqv_symm (dbG_eqv_of (dbTerm_bd hw hy) (C := 2)
    (fun k => dbgμ (hdK (R.bound (R.ofQ 0)) (cxM x + N * R.bound l)) k) fun k M hM => ?_)
  have hc := dbZk_close hl (G := dbzP M) (G' := Hdb (R.ofQ 0)) (fun w' hw' => dbz_tail hM w' hw') N x hU
  refine R.le_of_eqv_of_le (norm_respects (add_respects (eqv_symm (dbz_flowP hwk M x)) (eqv_refl _)))
    (R.le_trans hc (R.le_of_eqv (R.ofQ_eqv ?_)))
  unfold Q.Eqv ofInt invSucc; simp only [add_num, add_den, mul_num, mul_den]; push_cast; iring

/-- **The cosine flows converge to the heat flow**: for `λ ≥ 0` with `λ² = 2t/N`, `N = n + 1`,
`‖cos(λD)ᴺ H_0 (z) − H_t(z)‖ ≤ (1/N)·2·hdK (4·R.bound t) (cxM (iz))`. -/
theorem dbn_cos_conv (t : R) (n : Nat) {l : R} (hl : R.Le (R.ofQ 0) l)
    (hl2 : R.Eqv (l * l) (R.ofQ (mq 2 * invSucc n) * t)) (x : Cx) :
    R.Le (norm (dbZk l (n + 1) (Hdb (R.ofQ 0)) x + -Hdb t x))
      (R.ofQ (invSucc n * mq (2 * hdK (4 * R.bound t) (cxM (cI * x))))) := by
  have hwk : ∀ k, Eqv (dbRw t n k) (ofR (R.ofQ (dbrC (n + 1) k)) * pow (ofR (l * l)) k) := fun k => by
    have e1 : Eqv (pow (ofR (l * l)) k) (ofR (R.ofQ (liPq (mq 2 * invSucc n) k)) * pow (ofR t) k) :=
      eqv_trans (pow_respects (eqv_trans (show Eqv (ofR (l * l)) (ofR (R.ofQ (mq 2 * invSucc n) * t)) from
        ⟨hl2, R.eqv_refl _⟩) (ofR_mul' _ _)) k)
        (eqv_trans (pow_mul _ _ k) (mul_respects (lx_powQ _ k) (eqv_refl _)))
    refine eqv_trans ?_ (mul_respects (eqv_refl _) (eqv_symm e1))
    show Eqv (ofR (R.ofQ (liPq (mq 2 * invSucc n) k * dbrC (n + 1) k)) * pow (ofR t) k) _
    generalize liPq (mq 2 * invSucc n) k = p; generalize dbrC (n + 1) k = c
    exact CE.eqv [pow (ofR t) k] (e1 := .mul (.const (p * c)) (.var 0))
      (e2 := .mul (.const c) (.mul (.const p) (.var 0))) (fun v => by dbc) (fun v => by dbc)
  have hid := dbn_cos_id hl (n + 1) (dbRw_bd t n) hwk x (norm_le_cxM (cI * x))
  exact R.le_of_eqv_of_le (norm_respects (add_respects hid (eqv_refl _)))
    (dbn_rad_conv t n (cxM (cI * x)) (cI * x) (norm_le_cxM _))

end Cx

end TDLean.Constructive

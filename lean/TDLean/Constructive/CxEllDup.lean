/-
  TDLean.Constructive.CxEllDup -- **C3-5, part 4: the homogeneous doubling recursion and the orbit closure
  `Φ_k(X(w)) = 0`** (docs/c3_scoping.md §3), choice-free and division-free.

  The recursion (`Cx.ellHN`, `Cx.ellHD`): `(N₀, D₀) = (n, d)`,
  `N_{j+1} = (N_j² + D_j²)² = G(N_j, D_j)`, `D_{j+1} = 4N_jD_j(N_j² − D_j²) = F(N_j, D_j)`.
  * **`Cx.ellX_rec`**: `(N_j, D_j)(XN(w), XD(w)) = λ_j·(XN(2^j w), XD(2^j w))` with
    `λ₀ = 1`, `λ_{j+1} = λ_j⁴·θ₃(0)⁶` (`Cx.ellLam`). This is the strong DUP of `CxEllX2` iterated: no
    cancellation and no apartness at all.
  * **`Cx.ellPhi_hom`** (orbit closure, homogeneous): if `X(2^k w) = X(w)` projectively (`Cx.ellXEq`, e.g. from
    `2^k w = ±w + γ`, `Cx.ellX_close_pos`/`_neg`), then `N_k·XD(w) = XN(w)·D_k`, i.e.
    `Φ_k(X(w)) = N_k(x) − x·D_k(x) = 0` in homogeneous form.
  * **Value forms**, where `x` represents `X(w)` (`XN(w) = x·XD(w)`) and an inverse of the relevant
    denominator is supplied (this is the only place apartness enters; it is C3-7's data):
    - **`Cx.ellPhi_val`**: `N_k(x, 1) = x·D_k(x, 1)`, i.e. `Φ_k(x) = 0` (`Cx.ellPhi`, `Cx.ellPhi_zero`);
      applied to `w` or to `(1+i)w` this is `Φ_k(X(w)) = 0` and `Φ_k(x_M) = 0`;
    - **`Cx.ellPhi_rev`**: for `y` with `XD(w) = y·XN(w)` (`y = 1/X(w)`, e.g. `1/x₂` at the point `2w`):
      `D_k(1, y) = y·N_k(1, y)`, the reversed relation (`c3_dup.py` `rev_ok`);
    - **`Cx.ellX_orbit_v`**: `X(2^j w)·D_j(x) = N_j(x)`;
    - **`Cx.ellX_step_v`** (`InvOrbit.step`): `x'·4x(x² − 1) = (x² + 1)²` for `x' = X(2z)`, `x = X(z)`;
    - **`Cx.ellX_per_v`** (`InvOrbit.per`): `X(2^k w) = X(w)` as values.
  Homogeneity (`Cx.ellHND_hom`): `(N_j, D_j)(cn, cd) = c^{4^j}·(N_j, D_j)(n, d)` (`Cx.ellPw j c = c^{4^j}`).

  Nothing here uses `Classical.choice`.
-/
import TDLean.Constructive.CxEllX2

namespace TDLean.Constructive

open Q

set_option linter.unusedSimpArgs false
set_option linter.style.longLine false

namespace Cx

/-! ## Ring identities (generated, `CE.eqv`) -/

theorem elxd_Gh (L n d : Cx) :
    Eqv ((((L * n) * (L * n)) + ((L * d) * (L * d))) * (((L * n) * (L * n)) + ((L * d) * (L * d)))) (((L * L) * (L * L)) * (((n * n) + (d * d)) * ((n * n) + (d * d)))) :=
  CE.eqv [L, n, d]
    (e1 := .mul (.add (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) (.mul (.mul (.var 0) (.var 2)) (.mul (.var 0) (.var 2)))) (.add (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) (.mul (.mul (.var 0) (.var 2)) (.mul (.var 0) (.var 2)))))
    (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.mul (.var 0) (.var 0))) (.mul (.add (.mul (.var 1) (.var 1)) (.mul (.var 2) (.var 2))) (.add (.mul (.var 1) (.var 1)) (.mul (.var 2) (.var 2)))))
    (fun v => by cering) (fun v => by cering)

theorem elxd_Fh (L n d : Cx) :
    Eqv (((ofZ 4) * ((L * n) * (L * d))) * (((L * n) * (L * n)) + (-((L * d) * (L * d))))) (((L * L) * (L * L)) * (((ofZ 4) * (n * d)) * ((n * n) + (-(d * d))))) :=
  CE.eqv [L, n, d]
    (e1 := .mul (.mul (.const (ofInt 4)) (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 2)))) (.add (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) (.neg (.mul (.mul (.var 0) (.var 2)) (.mul (.var 0) (.var 2))))))
    (e2 := .mul (.mul (.mul (.var 0) (.var 0)) (.mul (.var 0) (.var 0))) (.mul (.mul (.const (ofInt 4)) (.mul (.var 1) (.var 2))) (.add (.mul (.var 1) (.var 1)) (.neg (.mul (.var 2) (.var 2))))))
    (fun v => by cering) (fun v => by cering)

theorem elxd_phi (L m N D : Cx) :
    Eqv ((L * (m * N)) * D) (N * (L * (m * D))) :=
  CE.eqv [L, m, N, D]
    (e1 := .mul (.mul (.var 0) (.mul (.var 1) (.var 2))) (.var 3))
    (e2 := .mul (.var 2) (.mul (.var 0) (.mul (.var 1) (.var 3))))
    (fun v => by cering) (fun v => by cering)

theorem elxd_pw (P Q : Cx) :
    Eqv (((P * P) * (P * P)) * ((Q * Q) * (Q * Q))) (((P * Q) * (P * Q)) * ((P * Q) * (P * Q))) :=
  CE.eqv [P, Q]
    (e1 := .mul (.mul (.mul (.var 0) (.var 0)) (.mul (.var 0) (.var 0))) (.mul (.mul (.var 1) (.var 1)) (.mul (.var 1) (.var 1))))
    (e2 := .mul (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))) (.mul (.mul (.var 0) (.var 1)) (.mul (.var 0) (.var 1))))
    (fun v => by cering) (fun v => by cering)

theorem elxd_c (x D : Cx) :
    Eqv (x * D) (D * x) :=
  CE.eqv [x, D]
    (e1 := .mul (.var 0) (.var 1))
    (e2 := .mul (.var 1) (.var 0))
    (fun v => by cering) (fun v => by cering)

theorem elxd_c1 (D : Cx) :
    Eqv D (D * (ofR (R.ofQ 1))) :=
  CE.eqv [D]
    (e1 := .var 0)
    (e2 := .mul (.var 0) (.const 1))
    (fun v => by cering) (fun v => by cering)

theorem elxd_F1 (x : Cx) :
    Eqv (((ofZ 4) * (x * (ofR (R.ofQ 1)))) * ((x * x) + (-((ofR (R.ofQ 1)) * (ofR (R.ofQ 1)))))) (((ofZ 4) * x) * ((x * x) + (-(ofR (R.ofQ 1))))) :=
  CE.eqv [x]
    (e1 := .mul (.mul (.const (ofInt 4)) (.mul (.var 0) (.const 1))) (.add (.mul (.var 0) (.var 0)) (.neg (.mul (.const 1) (.const 1)))))
    (e2 := .mul (.mul (.const (ofInt 4)) (.var 0)) (.add (.mul (.var 0) (.var 0)) (.neg (.const 1))))
    (fun v => by cering) (fun v => by cering)

theorem elxd_G1 (x : Cx) :
    Eqv (((x * x) + ((ofR (R.ofQ 1)) * (ofR (R.ofQ 1)))) * ((x * x) + ((ofR (R.ofQ 1)) * (ofR (R.ofQ 1))))) (((x * x) + (ofR (R.ofQ 1))) * ((x * x) + (ofR (R.ofQ 1)))) :=
  CE.eqv [x]
    (e1 := .mul (.add (.mul (.var 0) (.var 0)) (.mul (.const 1) (.const 1))) (.add (.mul (.var 0) (.var 0)) (.mul (.const 1) (.const 1))))
    (e2 := .mul (.add (.mul (.var 0) (.var 0)) (.const 1)) (.add (.mul (.var 0) (.var 0)) (.const 1)))
    (fun v => by cering) (fun v => by cering)

theorem elxd_v1 (h P D : Cx) :
    Eqv (h * (P * D)) ((P * h) * D) :=
  CE.eqv [h, P, D]
    (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (e2 := .mul (.mul (.var 1) (.var 0)) (.var 2))
    (fun v => by cering) (fun v => by cering)

theorem elxd_v2 (x h P D : Cx) :
    Eqv ((x * h) * (P * D)) ((x * D) * (P * h)) :=
  CE.eqv [x, h, P, D]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
    (e2 := .mul (.mul (.var 0) (.var 3)) (.mul (.var 2) (.var 1)))
    (fun v => by cering) (fun v => by cering)

theorem elxd_r1 (y h P N : Cx) :
    Eqv ((y * h) * (P * N)) ((P * h) * (y * N)) :=
  CE.eqv [y, h, P, N]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.mul (.var 2) (.var 3)))
    (e2 := .mul (.mul (.var 2) (.var 1)) (.mul (.var 0) (.var 3)))
    (fun v => by cering) (fun v => by cering)

theorem elxd_r2 (h P N : Cx) :
    Eqv (h * (P * N)) (N * (P * h)) :=
  CE.eqv [h, P, N]
    (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (e2 := .mul (.var 2) (.mul (.var 1) (.var 0)))
    (fun v => by cering) (fun v => by cering)

theorem elxd_d1 (a F c : Cx) :
    Eqv ((a * F) * c) (a * (c * F)) :=
  CE.eqv [a, F, c]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2))
    (e2 := .mul (.var 0) (.mul (.var 2) (.var 1)))
    (fun v => by cering) (fun v => by cering)

theorem elxd_d2 (a K X : Cx) :
    Eqv (a * (K * X)) (K * (a * X)) :=
  CE.eqv [a, K, X]
    (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (e2 := .mul (.var 1) (.mul (.var 0) (.var 2)))
    (fun v => by cering) (fun v => by cering)

theorem elxd_p1 (m x D : Cx) :
    Eqv (m * (x * D)) (x * (m * D)) :=
  CE.eqv [m, x, D]
    (e1 := .mul (.var 0) (.mul (.var 1) (.var 2)))
    (e2 := .mul (.var 1) (.mul (.var 0) (.var 2)))
    (fun v => by cering) (fun v => by cering)

theorem elxd_o1 (x h P : Cx) :
    Eqv ((x * h) * P) (x * (P * h)) :=
  CE.eqv [x, h, P]
    (e1 := .mul (.mul (.var 0) (.var 1)) (.var 2))
    (e2 := .mul (.var 0) (.mul (.var 2) (.var 1)))
    (fun v => by cering) (fun v => by cering)


local notation "c1" => ofR (R.ofQ 1)

theorem elxd_one : Eqv ((c1 * c1) * (c1 * c1)) c1 :=
  eqv_trans (mul_respects (one_mul_eqv _) (one_mul_eqv _)) (one_mul_eqv _)

/-- Cancellation by an explicit inverse. -/
theorem elxd_canc {a b c e : Cx} (h : Eqv (a * c) (b * c)) (he : Eqv (c * e) c1) : Eqv a b :=
  eqv_trans (elxd_c1 a) (eqv_trans (mul_respects (eqv_refl _) (eqv_symm he)) (eqv_trans (elx2_t2 _ _ _)
    (eqv_trans (mul_respects h (eqv_refl _)) (eqv_trans (eqv_symm (elx2_t2 _ _ _))
      (eqv_trans (mul_respects (eqv_refl _) he) (eqv_symm (elxd_c1 b)))))))

/-! ## `G`, `F`: congruence and homogeneity -/

theorem ellG_congr {n n' d d' : Cx} (hn : Eqv n n') (hd : Eqv d d') : Eqv (ellG n d) (ellG n' d') := by
  unfold ellG
  exact mul_respects (add_respects (mul_respects hn hn) (mul_respects hd hd))
    (add_respects (mul_respects hn hn) (mul_respects hd hd))

theorem ellF_congr {n n' d d' : Cx} (hn : Eqv n n') (hd : Eqv d d') : Eqv (ellF n d) (ellF n' d') := by
  unfold ellF
  exact mul_respects (mul_respects (eqv_refl _) (mul_respects hn hd))
    (add_respects (mul_respects hn hn) (neg_respects (mul_respects hd hd)))

theorem ellG_hom (L n d : Cx) : Eqv (ellG (L * n) (L * d)) (((L * L) * (L * L)) * ellG n d) := by
  unfold ellG; exact elxd_Gh L n d

theorem ellF_hom (L n d : Cx) : Eqv (ellF (L * n) (L * d)) (((L * L) * (L * L)) * ellF n d) := by
  unfold ellF; exact elxd_Fh L n d

/-! ## The recursion -/

/-- `(N_j, D_j)`: `(n, d) ↦ (G(n, d), F(n, d))` iterated `j` times. -/
def ellHND : Nat → Cx → Cx → Cx × Cx
  | 0, n, d => (n, d)
  | j + 1, n, d => (ellG (ellHND j n d).1 (ellHND j n d).2, ellF (ellHND j n d).1 (ellHND j n d).2)

/-- `N_j(n, d)`. -/
def ellHN (j : Nat) (n d : Cx) : Cx := (ellHND j n d).1
/-- `D_j(n, d)`. -/
def ellHD (j : Nat) (n d : Cx) : Cx := (ellHND j n d).2

theorem ellHN_succ (j : Nat) (n d : Cx) : ellHN (j + 1) n d = ellG (ellHN j n d) (ellHD j n d) := rfl
theorem ellHD_succ (j : Nat) (n d : Cx) : ellHD (j + 1) n d = ellF (ellHN j n d) (ellHD j n d) := rfl

/-- `Φ_k(x) = N_k(x, 1) − x·D_k(x, 1)`. -/
def ellPhi (k : Nat) (x : Cx) : Cx := ellHN k x c1 + -(x * ellHD k x c1)

/-- `λ₀ = 1`, `λ_{j+1} = λ_j⁴·θ₃(0)⁶`. -/
def ellLam : Nat → Cx
  | 0 => c1
  | j + 1 => ((ellLam j * ellLam j) * (ellLam j * ellLam j)) * elK

/-- `c^{4^j}`. -/
def ellPw : Nat → Cx → Cx
  | 0, c => c
  | j + 1, c => (ellPw j c * ellPw j c) * (ellPw j c * ellPw j c)

/-- **The doubling recursion on theta values**: `(N_j, D_j)(XN(w), XD(w)) = λ_j·(XN(2^j w), XD(2^j w))`. -/
theorem ellX_rec (w : Cx) (j : Nat) :
    Eqv (ellHN j (ellXN w) (ellXD w)) (ellLam j * ellXN (ellD2 j w)) ∧
      Eqv (ellHD j (ellXN w) (ellXD w)) (ellLam j * ellXD (ellD2 j w)) := by
  induction j with
  | zero => exact ⟨eqv_symm (one_mul_eqv _), eqv_symm (one_mul_eqv _)⟩
  | succ j ih =>
    obtain ⟨hN, hD⟩ := ih
    rw [ellHN_succ, ellHD_succ]
    refine ⟨eqv_trans (ellG_congr hN hD) (eqv_trans (ellG_hom _ _ _) ?_),
      eqv_trans (ellF_congr hN hD) (eqv_trans (ellF_hom _ _ _) ?_)⟩
    · exact eqv_trans (mul_respects (eqv_refl _) (eqv_symm (ellX_dupN _))) (elx2_t2 _ _ _)
    · exact eqv_trans (mul_respects (eqv_refl _) (eqv_symm (ellX_dupD _))) (elx2_t2 _ _ _)

/-- **Orbit closure, homogeneous form**: if `X(2^k w) = X(w)` projectively then
`N_k(XN w, XD w)·XD(w) = XN(w)·D_k(XN w, XD w)`, i.e. `Φ_k(X(w)) = 0`. -/
theorem ellPhi_hom {k : Nat} {w : Cx} (hX : ellXEq (ellD2 k w) w) :
    Eqv (ellHN k (ellXN w) (ellXD w) * ellXD w) (ellXN w * ellHD k (ellXN w) (ellXD w)) := by
  obtain ⟨μ, ν, _, hN, hD⟩ := hX
  obtain ⟨rN, rD⟩ := ellX_rec w k
  exact eqv_trans (mul_respects (eqv_trans rN (mul_respects (eqv_refl _) hN)) (eqv_refl _))
    (eqv_trans (elxd_phi _ _ _ _) (mul_respects (eqv_refl _) (eqv_symm (eqv_trans rD (mul_respects (eqv_refl _) hD)))))

/-! ## Homogeneity -/

theorem ellPw_congr (j : Nat) {a b : Cx} (h : Eqv a b) : Eqv (ellPw j a) (ellPw j b) := by
  induction j with
  | zero => exact h
  | succ j ih => exact mul_respects (mul_respects ih ih) (mul_respects ih ih)

theorem ellPw_mul (j : Nat) (a b : Cx) : Eqv (ellPw j a * ellPw j b) (ellPw j (a * b)) := by
  induction j with
  | zero => exact eqv_refl _
  | succ j ih => exact eqv_trans (elxd_pw _ _) (mul_respects (mul_respects ih ih) (mul_respects ih ih))

theorem ellPw_one (j : Nat) : Eqv (ellPw j c1) c1 := by
  induction j with
  | zero => exact eqv_refl _
  | succ j ih => exact eqv_trans (mul_respects (mul_respects ih ih) (mul_respects ih ih)) elxd_one

/-- An inverse of `c` gives an inverse of `c^{4^j}`. -/
theorem ellPw_inv (j : Nat) {c e : Cx} (h : Eqv (c * e) c1) : Eqv (ellPw j c * ellPw j e) c1 :=
  eqv_trans (ellPw_mul j c e) (eqv_trans (ellPw_congr j h) (ellPw_one j))

theorem ellHND_congr (j : Nat) {n n' d d' : Cx} (hn : Eqv n n') (hd : Eqv d d') :
    Eqv (ellHN j n d) (ellHN j n' d') ∧ Eqv (ellHD j n d) (ellHD j n' d') := by
  induction j with
  | zero => exact ⟨hn, hd⟩
  | succ j ih =>
    rw [ellHN_succ, ellHD_succ, ellHN_succ, ellHD_succ]
    exact ⟨ellG_congr ih.1 ih.2, ellF_congr ih.1 ih.2⟩

/-- **Homogeneity**: `(N_j, D_j)(cn, cd) = c^{4^j}·(N_j, D_j)(n, d)`. -/
theorem ellHND_hom (j : Nat) (c n d : Cx) :
    Eqv (ellHN j (c * n) (c * d)) (ellPw j c * ellHN j n d) ∧
      Eqv (ellHD j (c * n) (c * d)) (ellPw j c * ellHD j n d) := by
  induction j with
  | zero => exact ⟨eqv_refl _, eqv_refl _⟩
  | succ j ih =>
    rw [ellHN_succ, ellHD_succ, ellHN_succ, ellHD_succ]
    exact ⟨eqv_trans (ellG_congr ih.1 ih.2) (ellG_hom _ _ _), eqv_trans (ellF_congr ih.1 ih.2) (ellF_hom _ _ _)⟩

/-- The recursion at `(XN, XD) = D·(x, 1)`. -/
theorem ellHND_val (j : Nat) {w x : Cx} (hx : Eqv (ellXN w) (x * ellXD w)) :
    Eqv (ellHN j (ellXN w) (ellXD w)) (ellPw j (ellXD w) * ellHN j x c1) ∧
      Eqv (ellHD j (ellXN w) (ellXD w)) (ellPw j (ellXD w) * ellHD j x c1) := by
  obtain ⟨c1', c2'⟩ := ellHND_congr j (eqv_trans hx (elxd_c _ _)) (elxd_c1 (ellXD w))
  obtain ⟨h1, h2⟩ := ellHND_hom j (ellXD w) x c1
  exact ⟨eqv_trans c1' h1, eqv_trans c2' h2⟩

/-! ## Value forms -/

/-- **`Φ_k(x) = 0`**: if `XN(w) = x·XD(w)`, `XD(w)` has an inverse and `X(2^k w) = X(w)` projectively, then
`N_k(x, 1) = x·D_k(x, 1)`. -/
theorem ellPhi_val {k : Nat} {w x d : Cx} (hX : ellXEq (ellD2 k w) w) (hx : Eqv (ellXN w) (x * ellXD w))
    (hd : Eqv (ellXD w * d) c1) : Eqv (ellHN k x c1) (x * ellHD k x c1) := by
  have hP := ellPhi_hom hX
  obtain ⟨v1, v2⟩ := ellHND_val k hx
  have he : Eqv ((ellPw k (ellXD w) * ellXD w) * (ellPw k d * d)) c1 :=
    eqv_trans (elx2_t1 _ _ _ _) (eqv_trans (mul_respects (ellPw_inv k hd) hd) (one_mul_eqv _))
  refine elxd_canc ?_ he
  exact eqv_trans (elxd_v1 _ _ _) (eqv_trans (mul_respects (eqv_symm v1) (eqv_refl _)) (eqv_trans hP
    (eqv_trans (mul_respects hx v2) (eqv_symm (elxd_v2 _ _ _ _)))))

theorem ellPhi_zero {k : Nat} {w x d : Cx} (hX : ellXEq (ellD2 k w) w) (hx : Eqv (ellXN w) (x * ellXD w))
    (hd : Eqv (ellXD w * d) c1) : Eqv (ellPhi k x) (ofR (R.ofQ 0)) :=
  eqv_trans (add_respects (ellPhi_val hX hx hd) (eqv_refl _)) (elx_sub0 _)

/-- **The reversed relation** (`y = 1/X(w)`): if `XD(w) = y·XN(w)`, `XN(w)` has an inverse and
`X(2^k w) = X(w)` projectively, then `D_k(1, y) = y·N_k(1, y)`. -/
theorem ellPhi_rev {k : Nat} {w y e : Cx} (hX : ellXEq (ellD2 k w) w) (hy : Eqv (ellXD w) (y * ellXN w))
    (he : Eqv (ellXN w * e) c1) : Eqv (ellHD k c1 y) (y * ellHN k c1 y) := by
  have hP := ellPhi_hom hX
  obtain ⟨c1', c2'⟩ := ellHND_congr k (elxd_c1 (ellXN w)) (eqv_trans hy (elxd_c _ _))
  obtain ⟨h1, h2⟩ := ellHND_hom k (ellXN w) c1 y
  have v1 := eqv_trans c1' h1
  have v2 := eqv_trans c2' h2
  have hc : Eqv ((ellPw k (ellXN w) * ellXN w) * (ellPw k e * e)) c1 :=
    eqv_trans (elx2_t1 _ _ _ _) (eqv_trans (mul_respects (ellPw_inv k he) he) (one_mul_eqv _))
  refine eqv_symm (elxd_canc ?_ hc)
  exact eqv_trans (elxd_r1 _ _ _ _) (eqv_trans (mul_respects (eqv_symm v1) (eqv_symm hy)) (eqv_trans hP
    (eqv_trans (mul_respects (eqv_refl _) v2) (eqv_symm (elxd_r2 _ _ _)))))

/-- **`X(2^j w)·D_j(x) = N_j(x)`** as values (inverse of `XD(w)` only). -/
theorem ellX_orbit_v {j : Nat} {w x xj d : Cx} (hx : Eqv (ellXN w) (x * ellXD w))
    (hxj : Eqv (ellXN (ellD2 j w)) (xj * ellXD (ellD2 j w))) (hd : Eqv (ellXD w * d) c1) :
    Eqv (xj * ellHD j x c1) (ellHN j x c1) := by
  obtain ⟨rN, rD⟩ := ellX_rec w j
  obtain ⟨v1, v2⟩ := ellHND_val j hx
  refine elxd_canc (c := ellPw j (ellXD w)) (e := ellPw j d) ?_ (ellPw_inv j hd)
  refine eqv_trans (elxd_o1 _ _ _) (eqv_trans (mul_respects (eqv_refl _) (eqv_trans (eqv_symm v2) rD)) ?_)
  refine eqv_trans (elxd_d2 _ _ _) (eqv_trans (mul_respects (eqv_refl _) (eqv_symm hxj)) ?_)
  exact eqv_trans (eqv_symm rN) (eqv_trans v1 (mul_comm _ _))

/-- **DUP as values** (`InvOrbit.step`): if `XN(z) = x·XD(z)`, `XN(2z) = x'·XD(2z)` and `XD(z)` has an
inverse, then `x'·4x(x² − 1) = (x² + 1)²`. -/
theorem ellX_step_v {z x x' d : Cx} (hx : Eqv (ellXN z) (x * ellXD z))
    (hx' : Eqv (ellXN (z + z)) (x' * ellXD (z + z))) (hd : Eqv (ellXD z * d) c1) :
    Eqv (x' * (ofZ 4 * x * (x * x + -c1))) ((x * x + c1) * (x * x + c1)) := by
  have hn : Eqv (ellXN z) (ellXD z * x) := eqv_trans hx (elxd_c _ _)
  have hdd : Eqv (ellXD z) (ellXD z * c1) := elxd_c1 _
  have hF : Eqv (elK * ellXD (z + z)) (((ellXD z * ellXD z) * (ellXD z * ellXD z)) * ellF x c1) :=
    eqv_trans (ellX_dupD z) (eqv_trans (ellF_congr hn hdd) (ellF_hom _ _ _))
  have hG : Eqv (elK * ellXN (z + z)) (((ellXD z * ellXD z) * (ellXD z * ellXD z)) * ellG x c1) :=
    eqv_trans (ellX_dupN z) (eqv_trans (ellG_congr hn hdd) (ellG_hom _ _ _))
  have he : Eqv (((ellXD z * ellXD z) * (ellXD z * ellXD z)) * ((d * d) * (d * d))) c1 :=
    eqv_trans (elxd_pw _ _) (eqv_trans (mul_respects (mul_respects hd hd) (mul_respects hd hd)) elxd_one)
  have key : Eqv (x' * ellF x c1) (ellG x c1) := by
    refine elxd_canc ?_ he
    refine eqv_trans (elxd_d1 _ _ _) (eqv_trans (mul_respects (eqv_refl _) (eqv_symm hF)) ?_)
    refine eqv_trans (elxd_d2 _ _ _) (eqv_trans (mul_respects (eqv_refl _) (eqv_symm hx')) ?_)
    exact eqv_trans hG (mul_comm _ _)
  unfold ellF ellG at key
  exact eqv_trans (mul_respects (eqv_refl _) (eqv_symm (elxd_F1 x))) (eqv_trans key (elxd_G1 x))

/-- **Periodicity as values** (`InvOrbit.per`): if `X(2^k w) = X(w)` projectively, `XN(w) = x₀·XD(w)`,
`XN(2^k w) = x_k·XD(2^k w)` and `XD(2^k w)` has an inverse, then `x_k = x₀`. -/
theorem ellX_per_v {k : Nat} {w x0 xk d : Cx} (hX : ellXEq (ellD2 k w) w) (hx0 : Eqv (ellXN w) (x0 * ellXD w))
    (hxk : Eqv (ellXN (ellD2 k w)) (xk * ellXD (ellD2 k w))) (hd : Eqv (ellXD (ellD2 k w) * d) c1) :
    Eqv xk x0 := by
  obtain ⟨μ, ν, _, hN, hD⟩ := hX
  refine elxd_canc ?_ hd
  exact eqv_trans (eqv_symm hxk) (eqv_trans hN (eqv_trans (mul_respects (eqv_refl _) hx0)
    (eqv_trans (elxd_p1 _ _ _) (mul_respects (eqv_refl _) (eqv_symm hD)))))

end Cx

end TDLean.Constructive

import TDLean.Millennium.YMLatticeSum

/-!
# YM-1: ℤ/2 lattice gauge theory on a finite periodic lattice, choice-free

The formalisable part of the Yang–Mills problem (`YangMills.lean`, README §4) is lattice gauge
theory on a finite lattice. This file builds it for the gauge group `ℤ/2 = {±1}` on
`ℤ/2N × Σ`: periodic Euclidean time of length `T = 2N`, and an arbitrary finite spatial
"2-complex" `Σ` (`SpComplex`: sites, links with endpoints, plaquettes made of four links). The
spatial torus `(ℤ/L)^{d-1}` is one instance (`YMLatticeTransfer.lean` gives `d = 2` and `d = 3`),
so the statements below hold in every dimension and for every lattice size.

Values in `ℤ/2` are `Bool`, `true = -1`, so products of signs are `xor`.

* Geometry. `Link`: spatial links `sp t ℓ` (link `ℓ` of `Σ` at time `t`) and temporal links
  `tm t i` (from `(t, i)` to `(t+1, i)`). A gauge configuration is `U : Link → Bool`.
  Plaquette variables: `plqS` (spatial plaquette `p` of `Σ` at time `t`) and `plqT` (the
  temporal plaquette over link `ℓ` between times `t` and `t + 1`), the product of the four link
  variables.
* **Gauge invariance.** A gauge transformation `g : ℕ → ℕ → Bool` (time, site) acts by
  `U(x → y) ↦ g(x) U(x → y) g(y)`. `plqT_gauge`: temporal plaquettes are invariant;
  `plqS_gauge`: spatial plaquettes are invariant when `Σ` is `Closed` (each plaquette is a
  closed loop); `weight_gauge`: so is the Boltzmann weight.
* **Boltzmann weight, exact.** `weight C N a b U = Π_p (b + a σ_p)` over all plaquettes, an
  integer. With `t = a / b = tanh β` this is `b^{#plaquettes} Π_p (1 + t σ_p)`, the
  high-temperature form of `exp(β Σ_p σ_p)` up to a constant; the constant cancels in every
  expectation `⟨F⟩ = Σ w F / Σ w`. `Z_pos`: the partition function is positive for
  `-b < a ≤ b`.
* Configuration sums. `cfgSum C N F = Σ_U F U` over all `2^{#links}` configurations, through an
  explicit numbering `idx` of the links (`idx_inj`, `idx_surj`: a bijection from the links of
  the lattice onto `[0, #links)`), adapted to the time reflection: the links of the two fixed
  time slices first, then the positive half, then the negative half.
* **Reflection positivity (Osterwalder–Seiler).** `theta N` is the time reflection
  `t ↦ -t (mod 2N)`, through the time slices `0` and `N`. For every observable `F` depending only
  on the links in the half `0 ≤ t ≤ N` (`DependsPos`),
  `reflection_positivity : 0 ≤ Σ_U w(U) F(U) F(θU)`, for all `N ≥ 1`, all complexes `Σ`, and
  all `t = a / b ∈ [-1, 1]`.
  Proof: `weight_factor` splits `w = w₀ · w₊ · (w₊ ∘ θ)` with `w₀ ≥ 0` depending only on the two
  fixed slices and `w₊` only on the positive half; `rp_abstract` (`YMLatticeSum.lean`) does the
  rest.

The other files: `YMLatticeSum.lean` (choice-free configuration sums, abstract reflection
positivity), `YMLatticeTransfer.lean` (the lattices of dimension 2 and 3, the transfer matrix,
exact spectra on small rings), `YMLatticeSlices.lean` (the transfer-matrix formula
`Z = Σ D D P²` for every period), `YMLatticeExact.lean` (exact solution of `ℤ/2N × ℤ/2`,
exponential decay of the Wilson-loop correlation `t^{2N} ≤ ⟨W₀ W_N⟩ ≤ 2 t^{2N}`).

What is **not** here: the continuum limit, non-abelian groups, and any infinite-volume
statement. The continuum limit is the Millennium problem; nothing here touches it.
No `Classical.choice` (`Audit/MillenniumYM1.lean`).
-/

namespace TDLean.Millennium.YangMills.Lattice

/-! ## The spatial complex and the lattice -/

/-- A finite spatial 2-complex: sites `0, …, nS-1`, links `0, …, nL-1` with endpoints `src`,
`tgt`, and plaquettes `0, …, nP-1`, each made of four links `p0, p1, p2, p3`. -/
structure SpComplex where
  nS : ℕ
  nL : ℕ
  src : ℕ → ℕ
  tgt : ℕ → ℕ
  nP : ℕ
  p0 : ℕ → ℕ
  p1 : ℕ → ℕ
  p2 : ℕ → ℕ
  p3 : ℕ → ℕ
  src_lt : ∀ l, l < nL → src l < nS
  tgt_lt : ∀ l, l < nL → tgt l < nS
  p0_lt : ∀ p, p < nP → p0 p < nL
  p1_lt : ∀ p, p < nP → p1 p < nL
  p2_lt : ∀ p, p < nP → p2 p < nL
  p3_lt : ∀ p, p < nP → p3 p < nL

/-- Each plaquette is a closed loop: every site occurs an even number of times among the
endpoints of its four links (stated as: every site function cancels around it). -/
def SpComplex.Closed (C : SpComplex) : Prop :=
  ∀ p, p < C.nP → ∀ g : ℕ → Bool,
    xor (xor (xor (g (C.src (C.p0 p))) (g (C.tgt (C.p0 p))))
             (xor (g (C.src (C.p1 p))) (g (C.tgt (C.p1 p)))))
        (xor (xor (g (C.src (C.p2 p))) (g (C.tgt (C.p2 p))))
             (xor (g (C.src (C.p3 p))) (g (C.tgt (C.p3 p))))) = false

/-- Links of `ℤ/2N × Σ`: spatial `sp t ℓ`, temporal `tm t i` from `(t, i)` to `(t + 1, i)`. -/
inductive Link where
  | sp (t l : ℕ)
  | tm (t i : ℕ)

/-- A ℤ/2 gauge configuration: a sign (`true = -1`) on every link. -/
abbrev Cfg := Link → Bool

/-- The next time slice, periodically: `t + 1 mod 2N`. -/
def tnext (N t : ℕ) : ℕ := (t + 1) % (2 * N)

/-- The links of the lattice. -/
def Valid (C : SpComplex) (N : ℕ) : Link → Prop
  | .sp t l => t < 2 * N ∧ l < C.nL
  | .tm t i => t < 2 * N ∧ i < C.nS

/-- The spatial plaquette `p` at time `t`: the product of its four link variables. -/
def plqS (C : SpComplex) (U : Cfg) (t p : ℕ) : Bool :=
  xor (xor (U (.sp t (C.p0 p))) (U (.sp t (C.p1 p))))
    (xor (U (.sp t (C.p2 p))) (U (.sp t (C.p3 p))))

/-- The temporal plaquette over the spatial link `ℓ = (i → j)` between times `t` and `t + 1`. -/
def plqT (C : SpComplex) (N : ℕ) (U : Cfg) (t l : ℕ) : Bool :=
  xor (xor (U (.sp t l)) (U (.tm t (C.tgt l)))) (xor (U (.sp (tnext N t) l)) (U (.tm t (C.src l))))

/-! ## Gauge invariance -/

/-- The gauge transformation `g` (a sign at every site `(t, i)`):
`U(x → y) ↦ g(x) U(x → y) g(y)`. -/
def gauge (C : SpComplex) (N : ℕ) (g : ℕ → ℕ → Bool) (U : Cfg) : Cfg
  | .sp t l => xor (xor (g t (C.src l)) (U (.sp t l))) (g t (C.tgt l))
  | .tm t i => xor (xor (g t i) (U (.tm t i))) (g (tnext N t) i)

theorem gauge_sp (C : SpComplex) (N : ℕ) (g : ℕ → ℕ → Bool) (U : Cfg) (t l : ℕ) :
    gauge C N g U (.sp t l) = xor (xor (g t (C.src l)) (U (.sp t l))) (g t (C.tgt l)) := rfl

theorem gauge_tm (C : SpComplex) (N : ℕ) (g : ℕ → ℕ → Bool) (U : Cfg) (t i : ℕ) :
    gauge C N g U (.tm t i) = xor (xor (g t i) (U (.tm t i))) (g (tnext N t) i) := rfl

theorem xor_conj (x u y : Bool) : xor (xor x u) y = xor u (xor x y) := by
  revert x u y; decide

theorem xor_four (u0 u1 u2 u3 e0 e1 e2 e3 : Bool) :
    xor (xor (xor u0 e0) (xor u1 e1)) (xor (xor u2 e2) (xor u3 e3))
      = xor (xor (xor u0 u1) (xor u2 u3)) (xor (xor e0 e1) (xor e2 e3)) := by
  revert u0 u1 u2 u3 e0 e1 e2 e3; decide

theorem xor_gauge_four (x0 y0 x1 y1 x2 y2 x3 y3 u0 u1 u2 u3 : Bool)
    (hc : xor (xor (xor x0 y0) (xor x1 y1)) (xor (xor x2 y2) (xor x3 y3)) = false) :
    xor (xor (xor (xor x0 u0) y0) (xor (xor x1 u1) y1))
        (xor (xor (xor x2 u2) y2) (xor (xor x3 u3) y3))
      = xor (xor u0 u1) (xor u2 u3) := by
  revert hc
  revert x0 y0 x1 y1 x2 y2 x3 y3 u0 u1 u2 u3
  decide +kernel

/-- **Temporal plaquettes are gauge invariant.** -/
theorem plqT_gauge (C : SpComplex) (N : ℕ) (g : ℕ → ℕ → Bool) (U : Cfg) (t l : ℕ) :
    plqT C N (gauge C N g U) t l = plqT C N U t l := by
  unfold plqT
  rw [gauge_sp, gauge_tm, gauge_sp, gauge_tm]
  generalize U (.sp t l) = a
  generalize U (.tm t (C.tgt l)) = b
  generalize U (.sp (tnext N t) l) = c
  generalize U (.tm t (C.src l)) = d
  generalize g t (C.src l) = x
  generalize g t (C.tgt l) = y
  generalize g (tnext N t) (C.src l) = x'
  generalize g (tnext N t) (C.tgt l) = y'
  revert a b c d x y x' y'; decide

/-- **Spatial plaquettes are gauge invariant** on a closed complex. -/
theorem plqS_gauge (C : SpComplex) (hC : C.Closed) (N : ℕ) (g : ℕ → ℕ → Bool) (U : Cfg)
    (t p : ℕ) (hp : p < C.nP) : plqS C (gauge C N g U) t p = plqS C U t p := by
  unfold plqS
  rw [gauge_sp, gauge_sp, gauge_sp, gauge_sp]
  have hc := hC p hp (g t)
  generalize g t (C.src (C.p0 p)) = x0 at hc ⊢
  generalize g t (C.tgt (C.p0 p)) = y0 at hc ⊢
  generalize g t (C.src (C.p1 p)) = x1 at hc ⊢
  generalize g t (C.tgt (C.p1 p)) = y1 at hc ⊢
  generalize g t (C.src (C.p2 p)) = x2 at hc ⊢
  generalize g t (C.tgt (C.p2 p)) = y2 at hc ⊢
  generalize g t (C.src (C.p3 p)) = x3 at hc ⊢
  generalize g t (C.tgt (C.p3 p)) = y3 at hc ⊢
  exact xor_gauge_four _ _ _ _ _ _ _ _ _ _ _ _ hc

/-! ## The Boltzmann weight -/

/-- The factor `b + a σ` of one plaquette (`σ = ±1`); `a / b = t = tanh β`. -/
def fac (a b : ℤ) (s : Bool) : ℤ := if s then b - a else b + a

theorem fac_nonneg {a b : ℤ} (h1 : -b ≤ a) (h2 : a ≤ b) (s : Bool) : 0 ≤ fac a b s := by
  cases s
  · change 0 ≤ b + a; omega
  · change 0 ≤ b - a; omega

/-- `Π_{k < n} f k`, by recursion. -/
def prodN (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 1
  | k + 1 => prodN f k * f k

theorem prodN_congr {f g : ℕ → ℤ} {k : ℕ} (h : ∀ t, t < k → f t = g t) :
    prodN f k = prodN g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change prodN f k * f k = prodN g k * g k
    rw [ih (fun t ht => h t (Nat.lt_succ_of_lt ht)), h k (Nat.lt_succ_self k)]

theorem prodN_nonneg {f : ℕ → ℤ} {k : ℕ} (h : ∀ t, t < k → 0 ≤ f t) : 0 ≤ prodN f k := by
  induction k with
  | zero => change (0 : ℤ) ≤ 1; decide
  | succ k ih =>
    exact Int.mul_nonneg (ih fun t ht => h t (Nat.lt_succ_of_lt ht)) (h k (Nat.lt_succ_self k))

theorem prodN_pos {f : ℕ → ℤ} {k : ℕ} (h : ∀ t, t < k → 0 < f t) : 0 < prodN f k := by
  induction k with
  | zero => change (0 : ℤ) < 1; decide
  | succ k ih =>
    exact Int.mul_pos (ih fun t ht => h t (Nat.lt_succ_of_lt ht)) (h k (Nat.lt_succ_self k))

theorem prodN_add (f : ℕ → ℤ) (a b : ℕ) :
    prodN f (a + b) = prodN f a * prodN (fun t => f (a + t)) b := by
  induction b with
  | zero => exact (Int.mul_one _).symm
  | succ b ih =>
    change prodN f (a + b) * f (a + b) = prodN f a * (prodN (fun t => f (a + t)) b * f (a + b))
    rw [ih, Int.mul_assoc]

theorem prodN_mul (f g : ℕ → ℤ) (k : ℕ) :
    prodN (fun t => f t * g t) k = prodN f k * prodN g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change prodN (fun t => f t * g t) k * (f k * g k) = prodN f k * f k * (prodN g k * g k)
    rw [ih]
    ring

theorem prodN_succ' (f : ℕ → ℤ) (k : ℕ) :
    prodN f (k + 1) = f 0 * prodN (fun t => f (t + 1)) k := by
  rw [Nat.add_comm, prodN_add]
  change (1 * f 0) * _ = _
  rw [Int.one_mul]
  exact congrArg _ (prodN_congr fun t _ => by rw [Nat.add_comm])

/-- Reversing the order of a product. -/
theorem prodN_rev (f : ℕ → ℤ) (k : ℕ) : prodN (fun t => f (k - 1 - t)) k = prodN f k := by
  induction k generalizing f with
  | zero => rfl
  | succ k ih =>
    change prodN (fun t => f (k + 1 - 1 - t)) k * f (k + 1 - 1 - k) = prodN f (k + 1)
    rw [prodN_succ', ← ih (fun t => f (t + 1))]
    rw [show k + 1 - 1 - k = 0 by omega, Int.mul_comm]
    exact congrArg _ (prodN_congr fun t ht => by
      congr 1; omega)

/-- The weight of the spatial plaquettes at time `t`. -/
def wS (C : SpComplex) (a b : ℤ) (U : Cfg) (t : ℕ) : ℤ :=
  prodN (fun p => fac a b (plqS C U t p)) C.nP

/-- The weight of the temporal plaquettes between `t` and `t + 1`. -/
def wT (C : SpComplex) (N : ℕ) (a b : ℤ) (U : Cfg) (t : ℕ) : ℤ :=
  prodN (fun l => fac a b (plqT C N U t l)) C.nL

/-- **The Boltzmann weight** `Π_p (b + a σ_p)` over all plaquettes of `ℤ/2N × Σ`. -/
def weight (C : SpComplex) (N : ℕ) (a b : ℤ) (U : Cfg) : ℤ :=
  prodN (fun t => wS C a b U t * wT C N a b U t) (2 * N)

theorem weight_nonneg (C : SpComplex) (N : ℕ) {a b : ℤ} (h1 : -b ≤ a) (h2 : a ≤ b) (U : Cfg) :
    0 ≤ weight C N a b U :=
  prodN_nonneg fun _ _ => Int.mul_nonneg (prodN_nonneg fun _ _ => fac_nonneg h1 h2 _)
    (prodN_nonneg fun _ _ => fac_nonneg h1 h2 _)

/-- **The Boltzmann weight is gauge invariant.** -/
theorem weight_gauge (C : SpComplex) (hC : C.Closed) (N : ℕ) (a b : ℤ) (g : ℕ → ℕ → Bool)
    (U : Cfg) : weight C N a b (gauge C N g U) = weight C N a b U := by
  unfold weight wS wT
  refine prodN_congr fun t _ => ?_
  congr 1
  · exact prodN_congr fun p hp => by rw [plqS_gauge C hC N g U t p hp]
  · exact prodN_congr fun l _ => by rw [plqT_gauge]

/-! ## The time reflection -/

/-- The time reflection `t ↦ -t (mod 2N)` on links; it fixes the slices `t = 0` and `t = N`.
A temporal link `t → t + 1` goes to `-t-1 → -t`. -/
def refl (N : ℕ) : Link → Link
  | .sp t l => .sp ((2 * N - t) % (2 * N)) l
  | .tm t i => .tm (2 * N - 1 - t) i

/-- The reflected configuration `(θU)(ℓ) = U(θℓ)`. -/
def theta (N : ℕ) (U : Cfg) : Cfg := fun l => U (refl N l)

/-- The links of the closed positive half `0 ≤ t ≤ N`. -/
def PosHalf (C : SpComplex) (N : ℕ) : Link → Prop
  | .sp t l => t ≤ N ∧ l < C.nL
  | .tm t i => t < N ∧ i < C.nS

/-- The links of the two fixed slices `t = 0` and `t = N`. -/
def Plane (C : SpComplex) (N : ℕ) : Link → Prop
  | .sp t l => (t = 0 ∨ t = N) ∧ l < C.nL
  | .tm _ _ => False

/-- `F` is an observable of the positive half: it depends only on the links with `0 ≤ t ≤ N`. -/
def DependsPos (C : SpComplex) (N : ℕ) (F : Cfg → ℤ) : Prop :=
  ∀ U V : Cfg, (∀ l, PosHalf C N l → U l = V l) → F U = F V

theorem wS_theta (C : SpComplex) (N : ℕ) (a b : ℤ) (U : Cfg) (s : ℕ) :
    wS C a b (theta N U) s = wS C a b U ((2 * N - s) % (2 * N)) := rfl

theorem plqT_theta (C : SpComplex) (N : ℕ) (U : Cfg) (s l : ℕ) (hs : s < 2 * N) :
    plqT C N (theta N U) s l = plqT C N U (2 * N - 1 - s) l := by
  change xor (xor (U (.sp ((2 * N - s) % (2 * N)) l)) (U (.tm (2 * N - 1 - s) (C.tgt l))))
      (xor (U (.sp ((2 * N - (s + 1) % (2 * N)) % (2 * N)) l)) (U (.tm (2 * N - 1 - s) (C.src l))))
    = xor (xor (U (.sp (2 * N - 1 - s) l)) (U (.tm (2 * N - 1 - s) (C.tgt l))))
      (xor (U (.sp ((2 * N - 1 - s + 1) % (2 * N)) l)) (U (.tm (2 * N - 1 - s) (C.src l))))
  have e1 : (2 * N - s) % (2 * N) = (2 * N - 1 - s + 1) % (2 * N) := by
    rw [show 2 * N - 1 - s + 1 = 2 * N - s by omega]
  have e2 : (2 * N - (s + 1) % (2 * N)) % (2 * N) = 2 * N - 1 - s := by
    by_cases h : s + 1 < 2 * N
    · rw [Nat.mod_eq_of_lt h, Nat.mod_eq_of_lt (by omega)]; omega
    · rw [show s + 1 = 2 * N by omega, Nat.mod_self, Nat.sub_zero, Nat.mod_self]; omega
  rw [e1, e2]
  generalize U (.sp (2 * N - 1 - s) l) = x
  generalize U (.sp ((2 * N - 1 - s + 1) % (2 * N)) l) = y
  generalize U (.tm (2 * N - 1 - s) (C.tgt l)) = z
  generalize U (.tm (2 * N - 1 - s) (C.src l)) = w
  revert x y z w; decide

theorem wT_theta (C : SpComplex) (N : ℕ) (a b : ℤ) (U : Cfg) (s : ℕ) (hs : s < 2 * N) :
    wT C N a b (theta N U) s = wT C N a b U (2 * N - 1 - s) :=
  prodN_congr fun l _ => by rw [plqT_theta C N U s l hs]

/-! ## Factorisation of the weight -/

/-- The weight of the two fixed slices. -/
def planeW (C : SpComplex) (N : ℕ) (a b : ℤ) (U : Cfg) : ℤ := wS C a b U 0 * wS C a b U N

/-- The weight of the open positive half: spatial plaquettes at `0 < t < N`, temporal ones
between `t` and `t + 1` for `0 ≤ t < N`. -/
def posW (C : SpComplex) (N : ℕ) (a b : ℤ) (U : Cfg) : ℤ :=
  prodN (fun t => wS C a b U (t + 1)) (N - 1) * prodN (fun t => wT C N a b U t) N

/-- **`w = w₀ · w₊ · (w₊ ∘ θ)`.** -/
theorem weight_factor (C : SpComplex) (N : ℕ) (hN : 0 < N) (a b : ℤ) (U : Cfg) :
    weight C N a b U = planeW C N a b U * posW C N a b U * posW C N a b (theta N U) := by
  unfold weight planeW posW
  rw [prodN_mul, Nat.two_mul, prodN_add, prodN_add]
  -- spatial part
  have hS1 : prodN (fun t => wS C a b U t) N
      = wS C a b U 0 * prodN (fun t => wS C a b U (t + 1)) (N - 1) := by
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [prodN_succ', Nat.add_sub_cancel]
  have hS2 : prodN (fun t => wS C a b U (N + t)) N
      = wS C a b U N * prodN (fun t => wS C a b (theta N U) (t + 1)) (N - 1) := by
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [prodN_succ', Nat.add_sub_cancel]
    congr 1
    rw [← prodN_rev (fun t => wS C a b (theta (M + 1) U) (t + 1)) M]
    refine prodN_congr fun t ht => ?_
    rw [wS_theta]
    congr 1
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have hT2 : prodN (fun t => wT C N a b U (N + t)) N
      = prodN (fun t => wT C N a b (theta N U) t) N := by
    rw [← prodN_rev (fun t => wT C N a b (theta N U) t) N]
    refine prodN_congr fun t ht => ?_
    rw [wT_theta C N a b U _ (by omega)]
    congr 1
    omega
  rw [hS1, hS2, hT2]
  ring

/-! ## Dependence on the halves -/

theorem posW_congr (C : SpComplex) (N : ℕ) (a b : ℤ) {U V : Cfg}
    (h : ∀ l, PosHalf C N l → U l = V l) : posW C N a b U = posW C N a b V := by
  unfold posW wS wT
  congr 1
  · refine prodN_congr fun t ht => prodN_congr fun p hp => ?_
    unfold plqS
    rw [h (.sp (t + 1) (C.p0 p)) ⟨by omega, C.p0_lt p hp⟩,
      h (.sp (t + 1) (C.p1 p)) ⟨by omega, C.p1_lt p hp⟩,
      h (.sp (t + 1) (C.p2 p)) ⟨by omega, C.p2_lt p hp⟩,
      h (.sp (t + 1) (C.p3 p)) ⟨by omega, C.p3_lt p hp⟩]
  · refine prodN_congr fun t ht => prodN_congr fun l hl => ?_
    unfold plqT
    have hn : tnext N t = t + 1 := by unfold tnext; exact Nat.mod_eq_of_lt (by omega)
    rw [hn, h (.sp t l) ⟨Nat.le_of_lt ht, hl⟩, h (.tm t (C.tgt l)) ⟨ht, C.tgt_lt l hl⟩,
      h (.sp (t + 1) l) ⟨ht, hl⟩, h (.tm t (C.src l)) ⟨ht, C.src_lt l hl⟩]

theorem planeW_congr (C : SpComplex) (N : ℕ) (a b : ℤ) {U V : Cfg}
    (h : ∀ l, Plane C N l → U l = V l) : planeW C N a b U = planeW C N a b V := by
  unfold planeW wS
  congr 1
  · refine prodN_congr fun p hp => ?_
    unfold plqS
    rw [h (.sp 0 (C.p0 p)) ⟨Or.inl rfl, C.p0_lt p hp⟩,
      h (.sp 0 (C.p1 p)) ⟨Or.inl rfl, C.p1_lt p hp⟩,
      h (.sp 0 (C.p2 p)) ⟨Or.inl rfl, C.p2_lt p hp⟩, h (.sp 0 (C.p3 p)) ⟨Or.inl rfl, C.p3_lt p hp⟩]
  · refine prodN_congr fun p hp => ?_
    unfold plqS
    rw [h (.sp N (C.p0 p)) ⟨Or.inr rfl, C.p0_lt p hp⟩,
      h (.sp N (C.p1 p)) ⟨Or.inr rfl, C.p1_lt p hp⟩,
      h (.sp N (C.p2 p)) ⟨Or.inr rfl, C.p2_lt p hp⟩, h (.sp N (C.p3 p)) ⟨Or.inr rfl, C.p3_lt p hp⟩]

theorem planeW_nonneg (C : SpComplex) (N : ℕ) {a b : ℤ} (h1 : -b ≤ a) (h2 : a ≤ b) (U : Cfg) :
    0 ≤ planeW C N a b U :=
  Int.mul_nonneg (prodN_nonneg fun _ _ => fac_nonneg h1 h2 _)
    (prodN_nonneg fun _ _ => fac_nonneg h1 h2 _)

/-! ## Numbering the links -/

/-- The size of each half: `(N - 1)` slices of spatial links and `N` slices of temporal ones. -/
def nH (C : SpComplex) (N : ℕ) : ℕ := (N - 1) * C.nL + N * C.nS

/-- The numbering of the links: the slices `t = 0`, `t = N` on `[0, 2 nL)`, the open positive
half on `[2 nL, 2 nL + H)`, the negative half on `[2 nL + H, 2 nL + 2H)`, the latter in the
reflected order. -/
def idx (C : SpComplex) (N : ℕ) : Link → ℕ
  | .sp t l =>
    if t = 0 then l
    else if t = N then C.nL + l
    else if t < N then 2 * C.nL + ((t - 1) * C.nL + l)
    else 2 * C.nL + nH C N + ((2 * N - t - 1) * C.nL + l)
  | .tm t i =>
    if t < N then 2 * C.nL + ((N - 1) * C.nL + (t * C.nS + i))
    else 2 * C.nL + nH C N + ((N - 1) * C.nL + ((2 * N - 1 - t) * C.nS + i))

theorem idx_sp (C : SpComplex) (N t l : ℕ) : idx C N (.sp t l) =
    if t = 0 then l
    else if t = N then C.nL + l
    else if t < N then 2 * C.nL + ((t - 1) * C.nL + l)
    else 2 * C.nL + nH C N + ((2 * N - t - 1) * C.nL + l) := rfl

theorem idx_tm (C : SpComplex) (N t i : ℕ) : idx C N (.tm t i) =
    if t < N then 2 * C.nL + ((N - 1) * C.nL + (t * C.nS + i))
    else 2 * C.nL + nH C N + ((N - 1) * C.nL + ((2 * N - 1 - t) * C.nS + i)) := rfl

/-- The configuration with link values read off from `u` through `idx`. -/
def cfg (C : SpComplex) (N : ℕ) (u : Bits) : Cfg := fun l => u (idx C N l)

/-- The total number of links `2 nL + 2H = 2N (nL + nS)`. -/
def nLinks (C : SpComplex) (N : ℕ) : ℕ := 2 * C.nL + nH C N + nH C N

/-- **The sum over all gauge configurations** of the lattice. -/
def cfgSum (C : SpComplex) (N : ℕ) (F : Cfg → ℤ) : ℤ :=
  bsum (nLinks C N) (fun u => F (cfg C N u))

theorem mul_add_lt {t N n i : ℕ} (ht : t < N) (hi : i < n) : t * n + i < N * n := by
  have h : (t + 1) * n ≤ N * n := Nat.mul_le_mul_right n ht
  rw [Nat.succ_mul] at h
  omega

theorem nLinks_eq (C : SpComplex) (N : ℕ) (hN : 0 < N) :
    nLinks C N = 2 * N * (C.nL + C.nS) := by
  unfold nLinks nH
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  rw [Nat.add_sub_cancel]
  ring

theorem idx_plane (C : SpComplex) (N : ℕ) (hN : 0 < N) (l : Link) (hl : Plane C N l) :
    idx C N l < 2 * C.nL := by
  cases l with
  | sp t l =>
    obtain ⟨ht | ht, hl⟩ := hl
    · subst ht; rw [idx_sp, if_pos rfl]; omega
    · rw [ht, idx_sp]
      rw [if_neg (show ¬N = 0 by omega), if_pos rfl]; omega
  | tm t i => exact hl.elim

theorem idx_pos (C : SpComplex) (N : ℕ) (l : Link) (hl : PosHalf C N l) :
    idx C N l < 2 * C.nL + nH C N := by
  unfold nH
  cases l with
  | sp t l =>
    obtain ⟨ht, hl⟩ := hl
    change (if t = 0 then l else if t = N then C.nL + l else if t < N then
      2 * C.nL + ((t - 1) * C.nL + l) else _) < _
    by_cases h0 : t = 0
    · rw [if_pos h0]; omega
    · rw [if_neg h0]
      by_cases h1 : t = N
      · rw [if_pos h1]; omega
      · rw [if_neg h1, if_pos (by omega)]
        have := mul_add_lt (t := t - 1) (N := N - 1) (by omega) hl
        omega
  | tm t i =>
    obtain ⟨ht, hi⟩ := hl
    change (if t < N then 2 * C.nL + ((N - 1) * C.nL + (t * C.nS + i)) else _) < _
    rw [if_pos ht]
    have := mul_add_lt ht hi
    omega

theorem sw_mid {P H k : ℕ} (u : Bits) (h1 : P ≤ k) (h2 : k < P + H) :
    sw P H u k = u (k + H) := by
  unfold sw; rw [if_neg (by omega), if_pos h2]

theorem sw_hi {P H k : ℕ} (u : Bits) (h1 : P + H ≤ k) (h2 : k < P + H + H) :
    sw P H u k = u (k - H) := by
  unfold sw; rw [if_neg (by omega), if_neg (by omega), if_pos h2]

theorem sw_lo {P H k : ℕ} (u : Bits) (h1 : k < P) : sw P H u k = u k := by
  unfold sw; rw [if_pos h1]

/-- The block swap `sw` is the time reflection, read through `idx`. -/
theorem cfg_sw (C : SpComplex) (N : ℕ) (hN : 0 < N) (u : Bits) (l : Link) (hl : Valid C N l) :
    cfg C N (sw (2 * C.nL) (nH C N) u) l = theta N (cfg C N u) l := by
  unfold cfg theta
  cases l with
  | sp t l =>
    obtain ⟨ht, hl⟩ := hl
    change sw _ _ u (if t = 0 then l else if t = N then C.nL + l else if t < N then
      2 * C.nL + ((t - 1) * C.nL + l) else 2 * C.nL + nH C N + ((2 * N - t - 1) * C.nL + l))
      = u (if (2 * N - t) % (2 * N) = 0 then l else if (2 * N - t) % (2 * N) = N then C.nL + l
        else if (2 * N - t) % (2 * N) < N then
          2 * C.nL + (((2 * N - t) % (2 * N) - 1) * C.nL + l)
        else 2 * C.nL + nH C N + ((2 * N - (2 * N - t) % (2 * N) - 1) * C.nL + l))
    by_cases h0 : t = 0
    · subst h0
      rw [Nat.sub_zero, Nat.mod_self, if_pos rfl, if_pos rfl, sw_lo u (by omega)]
    · have hm : (2 * N - t) % (2 * N) = 2 * N - t := Nat.mod_eq_of_lt (by omega)
      rw [hm, if_neg h0, if_neg (show ¬(2 * N - t = 0) by omega)]
      by_cases h1 : t = N
      · rw [h1, if_pos rfl, if_pos (show 2 * N - N = N by omega), sw_lo u (by omega)]
      · rw [if_neg h1, if_neg (show ¬(2 * N - t = N) by omega)]
        by_cases h2 : t < N
        · rw [if_pos h2, if_neg (show ¬(2 * N - t < N) by omega)]
          have := mul_add_lt (t := t - 1) (N := N - 1) (by omega) hl
          have hb : 2 * C.nL + ((t - 1) * C.nL + l) < 2 * C.nL + nH C N := by unfold nH; omega
          rw [sw_mid u (by omega) hb, show 2 * N - (2 * N - t) - 1 = t - 1 by omega]
          congr 1
          omega
        · rw [if_neg h2, if_pos (show 2 * N - t < N by omega)]
          have := mul_add_lt (t := 2 * N - t - 1) (N := N - 1) (by omega) hl
          have hb : 2 * C.nL + nH C N + ((2 * N - t - 1) * C.nL + l)
              < 2 * C.nL + nH C N + nH C N := by unfold nH; omega
          rw [sw_hi u (by omega) hb]
          congr 1
          omega
  | tm t i =>
    obtain ⟨ht, hi⟩ := hl
    change sw _ _ u (if t < N then 2 * C.nL + ((N - 1) * C.nL + (t * C.nS + i))
      else 2 * C.nL + nH C N + ((N - 1) * C.nL + ((2 * N - 1 - t) * C.nS + i)))
      = u (if 2 * N - 1 - t < N then 2 * C.nL + ((N - 1) * C.nL + ((2 * N - 1 - t) * C.nS + i))
        else 2 * C.nL + nH C N + ((N - 1) * C.nL + ((2 * N - 1 - (2 * N - 1 - t)) * C.nS + i)))
    by_cases h : t < N
    · rw [if_pos h, if_neg (by omega), show 2 * N - 1 - (2 * N - 1 - t) = t by omega]
      have := mul_add_lt h hi
      have hb : 2 * C.nL + ((N - 1) * C.nL + (t * C.nS + i)) < 2 * C.nL + nH C N := by
        unfold nH; omega
      rw [sw_mid u (by omega) hb]
      congr 1
      omega
    · rw [if_neg h, if_pos (show 2 * N - 1 - t < N by omega)]
      have := mul_add_lt (t := 2 * N - 1 - t) (N := N) (by omega) hi
      have hb : 2 * C.nL + nH C N + ((N - 1) * C.nL + ((2 * N - 1 - t) * C.nS + i))
          < 2 * C.nL + nH C N + nH C N := by unfold nH; omega
      rw [sw_hi u (by omega) hb]
      congr 1
      omega

/-! ## `idx` is a bijection onto `[0, nLinks)` -/

theorem dm_div {a m r : ℕ} (hr : r < m) : (a * m + r) / m = a := by
  rw [Nat.add_comm, Nat.add_mul_div_right r a (by omega), Nat.div_eq_of_lt hr, Nat.zero_add]

theorem dm_mod {a m r : ℕ} (hr : r < m) : (a * m + r) % m = r := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr]

/-- The inverse of `idx`. -/
def decode (C : SpComplex) (N : ℕ) (k : ℕ) : Link :=
  if k < C.nL then .sp 0 k
  else if k < 2 * C.nL then .sp N (k - C.nL)
  else if k - 2 * C.nL < (N - 1) * C.nL then
    .sp ((k - 2 * C.nL) / C.nL + 1) ((k - 2 * C.nL) % C.nL)
  else if k - 2 * C.nL - (N - 1) * C.nL < N * C.nS then
    .tm ((k - 2 * C.nL - (N - 1) * C.nL) / C.nS) ((k - 2 * C.nL - (N - 1) * C.nL) % C.nS)
  else if k - 2 * C.nL - nH C N < (N - 1) * C.nL then
    .sp (2 * N - 1 - (k - 2 * C.nL - nH C N) / C.nL) ((k - 2 * C.nL - nH C N) % C.nL)
  else
    .tm (2 * N - 1 - (k - 2 * C.nL - nH C N - (N - 1) * C.nL) / C.nS)
      ((k - 2 * C.nL - nH C N - (N - 1) * C.nL) % C.nS)

theorem decode_idx (C : SpComplex) (N : ℕ) (hN : 0 < N) (l : Link) (hl : Valid C N l) :
    decode C N (idx C N l) = l := by
  unfold decode
  have hH : nH C N = (N - 1) * C.nL + N * C.nS := rfl
  cases l with
  | sp t l =>
    obtain ⟨ht, hl⟩ := hl
    rw [idx_sp]
    by_cases h0 : t = 0
    · subst h0; rw [if_pos rfl, if_pos hl]
    · rw [if_neg h0]
      by_cases h1 : t = N
      · rw [if_pos h1, if_neg (show ¬(C.nL + l < C.nL) by omega),
          if_pos (show C.nL + l < 2 * C.nL by omega), h1, Nat.add_sub_cancel_left]
      · rw [if_neg h1]
        by_cases h2 : t < N
        · have := mul_add_lt (t := t - 1) (N := N - 1) (by omega) hl
          rw [if_pos h2, if_neg (show ¬(2 * C.nL + ((t - 1) * C.nL + l) < C.nL) by omega),
            if_neg (show ¬(2 * C.nL + ((t - 1) * C.nL + l) < 2 * C.nL) by omega),
            Nat.add_sub_cancel_left, if_pos this, dm_div hl, dm_mod hl,
            Nat.sub_add_cancel (by omega)]
        · have := mul_add_lt (t := 2 * N - t - 1) (N := N - 1) (by omega) hl
          rw [if_neg h2,
            if_neg (show ¬(2 * C.nL + nH C N + ((2 * N - t - 1) * C.nL + l) < C.nL) by omega),
            if_neg (show ¬(2 * C.nL + nH C N + ((2 * N - t - 1) * C.nL + l) < 2 * C.nL) by omega),
            if_neg (show ¬(2 * C.nL + nH C N + ((2 * N - t - 1) * C.nL + l) - 2 * C.nL
              < (N - 1) * C.nL) by omega),
            if_neg (show ¬(2 * C.nL + nH C N + ((2 * N - t - 1) * C.nL + l) - 2 * C.nL
              - (N - 1) * C.nL < N * C.nS) by omega),
            show 2 * C.nL + nH C N + ((2 * N - t - 1) * C.nL + l) - 2 * C.nL - nH C N
              = (2 * N - t - 1) * C.nL + l by omega,
            if_pos this, dm_div hl, dm_mod hl, show 2 * N - 1 - (2 * N - t - 1) = t by omega]
  | tm t i =>
    obtain ⟨ht, hi⟩ := hl
    rw [idx_tm]
    by_cases h : t < N
    · have := mul_add_lt h hi
      rw [if_pos h,
        if_neg (show ¬(2 * C.nL + ((N - 1) * C.nL + (t * C.nS + i)) < C.nL) by omega),
        if_neg (show ¬(2 * C.nL + ((N - 1) * C.nL + (t * C.nS + i)) < 2 * C.nL) by omega),
        if_neg (show ¬(2 * C.nL + ((N - 1) * C.nL + (t * C.nS + i)) - 2 * C.nL
          < (N - 1) * C.nL) by omega),
        show 2 * C.nL + ((N - 1) * C.nL + (t * C.nS + i)) - 2 * C.nL - (N - 1) * C.nL
          = t * C.nS + i by omega,
        if_pos this, dm_div hi, dm_mod hi]
    · have := mul_add_lt (t := 2 * N - 1 - t) (N := N) (by omega) hi
      rw [if_neg h,
        if_neg (show ¬(2 * C.nL + nH C N + ((N - 1) * C.nL + ((2 * N - 1 - t) * C.nS + i))
          < C.nL) by omega),
        if_neg (show ¬(2 * C.nL + nH C N + ((N - 1) * C.nL + ((2 * N - 1 - t) * C.nS + i))
          < 2 * C.nL) by omega),
        if_neg (show ¬(2 * C.nL + nH C N + ((N - 1) * C.nL + ((2 * N - 1 - t) * C.nS + i))
          - 2 * C.nL < (N - 1) * C.nL) by omega),
        if_neg (show ¬(2 * C.nL + nH C N + ((N - 1) * C.nL + ((2 * N - 1 - t) * C.nS + i))
          - 2 * C.nL - (N - 1) * C.nL < N * C.nS) by omega),
        if_neg (show ¬(2 * C.nL + nH C N + ((N - 1) * C.nL + ((2 * N - 1 - t) * C.nS + i))
          - 2 * C.nL - nH C N < (N - 1) * C.nL) by omega),
        show 2 * C.nL + nH C N + ((N - 1) * C.nL + ((2 * N - 1 - t) * C.nS + i))
          - 2 * C.nL - nH C N - (N - 1) * C.nL = (2 * N - 1 - t) * C.nS + i by omega,
        dm_div hi, dm_mod hi, show 2 * N - 1 - (2 * N - 1 - t) = t by omega]

/-- **`idx` is injective on the links of the lattice.** -/
theorem idx_inj (C : SpComplex) (N : ℕ) (hN : 0 < N) {l l' : Link} (hl : Valid C N l)
    (hl' : Valid C N l') (h : idx C N l = idx C N l') : l = l' := by
  rw [← decode_idx C N hN l hl, ← decode_idx C N hN l' hl', h]

theorem div_bound {k m b : ℕ} (h : k < b * m) : k / m < b ∧ k % m < m := by
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h0 | h0
    · rw [h0, Nat.mul_zero] at h; omega
    · exact h0
  exact ⟨(Nat.div_lt_iff_lt_mul hm).2 h, Nat.mod_lt _ hm⟩

/-- **Every number below `nLinks` is the index of a link**: with `idx_inj`, `idx` is a bijection
from the links of `ℤ/2N × Σ` onto `[0, nLinks)`, so `cfgSum` sums over every configuration
exactly once. -/
theorem idx_surj (C : SpComplex) (N : ℕ) (hN : 0 < N) (k : ℕ) (hk : k < nLinks C N) :
    ∃ l, Valid C N l ∧ idx C N l = k := by
  have hH : nH C N = (N - 1) * C.nL + N * C.nS := rfl
  unfold nLinks at hk
  refine ⟨decode C N k, ?_⟩
  unfold decode
  by_cases c1 : k < C.nL
  · rw [if_pos c1, idx_sp, if_pos rfl]; exact ⟨⟨by omega, c1⟩, rfl⟩
  rw [if_neg c1]
  by_cases c2 : k < 2 * C.nL
  · rw [if_pos c2, idx_sp, if_neg (show ¬N = 0 by omega), if_pos rfl]
    exact ⟨⟨by omega, by omega⟩, by omega⟩
  rw [if_neg c2]
  by_cases c3 : k - 2 * C.nL < (N - 1) * C.nL
  · rw [if_pos c3]
    obtain ⟨b1, b2⟩ := div_bound c3
    have e := Nat.div_add_mod' (k - 2 * C.nL) C.nL
    generalize (k - 2 * C.nL) / C.nL = q at b1 e ⊢
    generalize (k - 2 * C.nL) % C.nL = r at b2 e ⊢
    refine ⟨⟨by omega, b2⟩, ?_⟩
    rw [idx_sp, if_neg (show ¬(q + 1 = 0) by omega),
      if_neg (show ¬(q + 1 = N) by omega),
      if_pos (show q + 1 < N by omega), Nat.add_sub_cancel]
    omega
  rw [if_neg c3]
  by_cases c4 : k - 2 * C.nL - (N - 1) * C.nL < N * C.nS
  · rw [if_pos c4]
    obtain ⟨b1, b2⟩ := div_bound c4
    have e := Nat.div_add_mod' (k - 2 * C.nL - (N - 1) * C.nL) C.nS
    generalize (k - 2 * C.nL - (N - 1) * C.nL) / C.nS = q at b1 e ⊢
    generalize (k - 2 * C.nL - (N - 1) * C.nL) % C.nS = r at b2 e ⊢
    refine ⟨⟨by omega, b2⟩, ?_⟩
    rw [idx_tm, if_pos b1]
    omega
  rw [if_neg c4]
  by_cases c5 : k - 2 * C.nL - nH C N < (N - 1) * C.nL
  · rw [if_pos c5]
    obtain ⟨b1, b2⟩ := div_bound c5
    have e := Nat.div_add_mod' (k - 2 * C.nL - nH C N) C.nL
    generalize (k - 2 * C.nL - nH C N) / C.nL = q at b1 e ⊢
    generalize (k - 2 * C.nL - nH C N) % C.nL = r at b2 e ⊢
    refine ⟨⟨by omega, b2⟩, ?_⟩
    rw [idx_sp, if_neg (show ¬(2 * N - 1 - q = 0) by omega),
      if_neg (show ¬(2 * N - 1 - q = N) by omega),
      if_neg (show ¬(2 * N - 1 - q < N) by omega),
      show 2 * N - (2 * N - 1 - q) - 1
        = q by omega]
    omega
  rw [if_neg c5]
  have c6 : k - 2 * C.nL - nH C N - (N - 1) * C.nL < N * C.nS := by omega
  obtain ⟨b1, b2⟩ := div_bound c6
  have e := Nat.div_add_mod' (k - 2 * C.nL - nH C N - (N - 1) * C.nL) C.nS
  generalize (k - 2 * C.nL - nH C N - (N - 1) * C.nL) / C.nS = q at b1 e ⊢
  generalize (k - 2 * C.nL - nH C N - (N - 1) * C.nL) % C.nS = r at b2 e ⊢
  refine ⟨⟨by omega, b2⟩, ?_⟩
  rw [idx_tm,
    if_neg (show ¬(2 * N - 1 - q < N) by omega),
    show 2 * N - 1 - (2 * N - 1 - q) = q by omega]
  omega

theorem idx_lt (C : SpComplex) (N : ℕ) (l : Link) (hl : Valid C N l) :
    idx C N l < nLinks C N := by
  unfold nLinks
  have hH : nH C N = (N - 1) * C.nL + N * C.nS := rfl
  cases l with
  | sp t l =>
    obtain ⟨ht, hl⟩ := hl
    rw [idx_sp]
    by_cases h0 : t = 0
    · rw [if_pos h0]; omega
    rw [if_neg h0]
    by_cases h1 : t = N
    · rw [if_pos h1]; omega
    rw [if_neg h1]
    by_cases h2 : t < N
    · rw [if_pos h2]
      have := mul_add_lt (t := t - 1) (N := N - 1) (by omega) hl
      omega
    · rw [if_neg h2]
      have := mul_add_lt (t := 2 * N - t - 1) (N := N - 1) (by omega) hl
      omega
  | tm t i =>
    obtain ⟨ht, hi⟩ := hl
    rw [idx_tm]
    by_cases h : t < N
    · rw [if_pos h]
      have := mul_add_lt h hi
      omega
    · rw [if_neg h]
      have := mul_add_lt (t := 2 * N - 1 - t) (N := N) (by omega) hi
      omega

/-! ## Reflection positivity -/

/-- **Reflection positivity (Osterwalder–Seiler) for ℤ/2 lattice gauge theory.** On
`ℤ/2N × Σ` (any `N ≥ 1`, any finite spatial complex `Σ`), with the weight `Π_p (b + a σ_p)`,
`t = a / b ∈ [-1, 1]`, and the time reflection `θ` through the slices `t = 0`, `t = N`: for every
observable `F` of the positive half, `Σ_U w(U) F(U) F(θU) ≥ 0`. -/
theorem reflection_positivity (C : SpComplex) (N : ℕ) (hN : 0 < N) (a b : ℤ) (h1 : -b ≤ a)
    (h2 : a ≤ b) (F : Cfg → ℤ) (hF : DependsPos C N F) :
    0 ≤ cfgSum C N (fun U => weight C N a b U * (F U * F (theta N U))) := by
  unfold cfgSum nLinks
  have hval : ∀ l, PosHalf C N l → Valid C N l := by
    intro l hl
    cases l with
    | sp t l => exact ⟨by have := hl.1; omega, hl.2⟩
    | tm t i => exact ⟨by have := hl.1; omega, hl.2⟩
  have hB : ∀ u, posW C N a b (theta N (cfg C N u))
      = posW C N a b (cfg C N (sw (2 * C.nL) (nH C N) u)) := fun u =>
    posW_congr C N a b fun l hl => (cfg_sw C N hN u l (hval l hl)).symm
  have hFs : ∀ u, F (theta N (cfg C N u)) = F (cfg C N (sw (2 * C.nL) (nH C N) u)) := fun u =>
    hF _ _ fun l hl => (cfg_sw C N hN u l (hval l hl)).symm
  rw [bsum_congr (G := fun u => planeW C N a b (cfg C N u) * posW C N a b (cfg C N u)
      * posW C N a b (cfg C N (sw (2 * C.nL) (nH C N) u))
      * (F (cfg C N u) * F (cfg C N (sw (2 * C.nL) (nH C N) u)))) fun u => by
    beta_reduce
    rw [weight_factor C N hN, hB, hFs]]
  apply rp_abstract (2 * C.nL) (nH C N)
  · exact fun u => planeW_nonneg C N h1 h2 _
  · intro u v huv
    exact planeW_congr C N a b fun l hl => huv _ (idx_plane C N hN l hl)
  · intro u v huv
    exact posW_congr C N a b fun l hl => huv _ (idx_pos C N l hl)
  · intro u v huv
    exact hF _ _ fun l hl => huv _ (idx_pos C N l hl)

/-! ## Partition function and expectations -/

/-- The partition function `Z = Σ_U w(U)` (times `b^{#plaquettes}`). -/
def Z (C : SpComplex) (N : ℕ) (a b : ℤ) : ℤ := cfgSum C N (weight C N a b)

/-- The unnormalised expectation `Σ_U w(U) F(U)`; `⟨F⟩ = expNum F / Z`. -/
def expNum (C : SpComplex) (N : ℕ) (a b : ℤ) (F : Cfg → ℤ) : ℤ :=
  cfgSum C N (fun U => weight C N a b U * F U)

/-- **The partition function is positive** for `-1 < t ≤ 1`, so expectations are defined. -/
theorem Z_pos (C : SpComplex) (N : ℕ) {a b : ℤ} (h1 : -b < a) (h2 : a ≤ b) : 0 < Z C N a b := by
  unfold Z cfgSum
  apply bsum_pos (fun u => weight_nonneg C N (Int.le_of_lt h1) h2 _)
  have hf : 0 < b + a := by omega
  exact prodN_pos fun _ _ => Int.mul_pos (prodN_pos fun _ _ => hf) (prodN_pos fun _ _ => hf)

/-- Reflection positivity, as a statement about the expectation `⟨F · θF⟩ ≥ 0`. -/
theorem rp_expectation (C : SpComplex) (N : ℕ) (hN : 0 < N) (a b : ℤ) (h1 : -b ≤ a)
    (h2 : a ≤ b) (F : Cfg → ℤ) (hF : DependsPos C N F) :
    0 ≤ expNum C N a b (fun U => F U * F (theta N U)) :=
  reflection_positivity C N hN a b h1 h2 F hF

end TDLean.Millennium.YangMills.Lattice

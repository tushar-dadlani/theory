/-
  TDLean.Packages.CoqCover3 -- the unnamed results of `packages/DIM/` about content-addressed
  computation and reproducibility: `dim_cas_compute.v`, `dim_reproducibility.v`,
  `dim_arith.v`, `dim_training.v` (phase 2 of the Coq migration).

  The model is `CoqCover2.Sig`; the further `Parameter`s (`InCAS`, `apply_cas`, the
  `encode_*` maps, `compute`, `compute_arith`, `compute_training`, ...) are arguments, and the
  Rocq `Axiom`s each theorem uses are hypotheses.

  FINDINGS.
  * `operation_sign_valid`, `minimal_binding_sufficiency` (Admitted) and
    `op_log_authenticity` (proved from the former) are not derivable: the model
    `CoqCover2.sigModel` satisfies every crypto axiom while a signature `false` verifies
    without being a `Sign` output (`cas_sig_underivable`).
  * The Layer-2/3 bridge axioms force two "different" precisions to agree:
    `arith_to_gpu` sends both `Float32` and `Float64` to `GP_FP32`, so
    `compute_arith_is_training` makes `compute_arith Float32 = compute_arith Float64`
    identically (`float32_eq_float64`). The file's `IEEE 754` divergence story
    (`arith_impl_may_diverge`) therefore cannot be witnessed by that pair.
  * `cpu_deterministic` and `single_gpu_deterministic` are the same definition, so
    ladder levels 0 and 1 coincide (`ladder_levels_0_1_equal`).

  Tier L1 (`propext`, `Classical.choice`, `Quot.sound` or fewer), as `PackagesWave1`.
-/
import TDLean.Packages.CoqCover2

namespace TDLean.Packages.CoqCover3

open TDLean.Packages.CoqCover2

/-! ## `dim_cas_compute.v` -/

section cas
variable {S : Sig} (InCAS : ℕ → Prop) (apply_cas : ℕ → ℕ → ℕ)

/-- `dim_cas_compute.v : cas_receipt_valid`. -/
def casReceiptValid (r : Receipt S) : Prop :=
  receiptValid S r ∧ InCAS r.function ∧ InCAS r.input ∧ apply_cas r.function r.input = r.output

/-- Determinism of a function, the receipt-level reproducibility, and the memo equation.
  ORACLE: packages/DIM/dim_cas_compute.v : function_cas_deterministic cross_operator_reproducibility memo_sound -/
theorem cas_determinism :
    (∀ hf hx hy1 hy2, apply_cas hf hx = hy1 → apply_cas hf hx = hy2 → hy1 = hy2) ∧
    (∀ r1 r2 : Receipt S, casReceiptValid InCAS apply_cas r1 →
      casReceiptValid InCAS apply_cas r2 → r1.function = r2.function → r1.input = r2.input →
      r1.output = r2.output) ∧
    (∀ r : Receipt S, casReceiptValid InCAS apply_cas r →
      apply_cas r.function r.input = r.output) := by
  refine ⟨fun _ _ _ _ h1 h2 => h1.symm.trans h2, fun r1 r2 h1 h2 hf hi => ?_,
    fun r h => h.2.2.2⟩
  rw [← h1.2.2.2, ← h2.2.2.2, hf, hi]

/-- **ATTEST is total** (from `sign_correct`): a key holder can always produce a valid CAS
  receipt (empty chain) for any two CAS-resident hashes.
  ORACLE: packages/DIM/dim_cas_compute.v : attest_produces_valid_receipt -/
theorem attest_produces_valid_receipt
    (sign_correct : ∀ pk sk m, S.KeyPair pk sk → S.Verify pk m (S.Sign sk m) = true)
    (sk : S.PrivateKey) (pk : S.PublicKey) (hf hx : ℕ) (hkp : S.KeyPair pk sk)
    (hF : InCAS hf) (hX : InCAS hx) :
    ∃ r : Receipt S, casReceiptValid InCAS apply_cas r ∧ r.function = hf ∧ r.input = hx ∧
      r.operator = pk :=
  ⟨⟨hx, apply_cas hf hx, hf, pk, [], 0, S.Sign sk (S.hash_receipt hx (apply_cas hf hx) hf [])⟩,
    ⟨⟨sign_correct _ _ _ hkp, trivial, trivial, trivial⟩, hF, hX, rfl⟩, rfl, rfl, rfl⟩

/-- `function_identity_binding` (true for every `H`; Rocq routes it through
  `collision_resistant`, which is not needed).
  ORACLE: packages/DIM/dim_cas_compute.v : function_identity_binding -/
theorem function_identity_binding (f1 f2 x1 x2 : S.Data) (hf : S.H f1 = S.H f2)
    (hx : S.H x1 = S.H x2) : apply_cas (S.H f1) (S.H x1) = apply_cas (S.H f2) (S.H x2) := by
  rw [hf, hx]

/-- A valid CAS receipt has data preimages for function, input and output (from
  `cas_has_preimage` and `function_cas_faithful`, hypotheses here).
  ORACLE: packages/DIM/dim_cas_compute.v : cas_receipt_completeness -/
theorem cas_receipt_completeness
    (faithful : ∀ hf hx hy, InCAS hf → InCAS hx → apply_cas hf hx = hy → InCAS hy)
    (has_preimage : ∀ h, InCAS h → ∃ d : S.Data, S.H d = h)
    (r : Receipt S) (h : casReceiptValid InCAS apply_cas r) :
    ∃ F X Y : S.Data, S.H F = r.function ∧ S.H X = r.input ∧ S.H Y = r.output ∧
      apply_cas r.function r.input = r.output := by
  obtain ⟨_, hF, hX, ha⟩ := h
  obtain ⟨F, eF⟩ := has_preimage _ hF
  obtain ⟨X, eX⟩ := has_preimage _ hX
  obtain ⟨Y, eY⟩ := has_preimage _ (faithful _ _ _ hF hX ha)
  exact ⟨F, X, Y, eF, eX, eY, ha⟩

/-- The memo cost lemmas (`cost_verify = 1`; `exec_cost_positive` a hypothesis).
  ORACLE: packages/DIM/dim_cas_compute.v : memo_cheaper_than_reexec memo_batch_linear memo_no_quadratic_blowup -/
theorem memo_costs (cost : ℕ → ℕ) (pos : ∀ hf, 1 ≤ cost hf) :
    (∀ r : Receipt S, casReceiptValid InCAS apply_cas r → 1 ≤ cost r.function) ∧
    (∀ n, n * 1 = n) ∧ (∀ n hf, n * 1 ≤ n * cost hf) :=
  ⟨fun r _ => pos _, Nat.mul_one, fun n hf => Nat.mul_le_mul_left n (pos hf)⟩

end cas

/-- In `sigModel` (all crypto axioms hold): a verifying signature need not be a `Sign`
  output, so `operation_sign_valid`, `minimal_binding_sufficiency` and
  `op_log_authenticity` fail (take `InCAS ≡ True`, `apply_cas ≡ 0`, a receipt with output `0`
  and signature `false`, a one-entry operation log).
  ORACLE: packages/DIM/dim_cas_compute.v : operation_sign_valid minimal_binding_sufficiency op_log_authenticity -/
theorem cas_sig_underivable :
    CryptoAxioms sigModel ∧
    ¬ (∀ (hash_op : ℕ → ℕ) (op pk sig), sigModel.Verify pk (hash_op op) sig = true →
        ∃ sk, sigModel.KeyPair pk sk ∧ sigModel.Sign sk (hash_op op) = sig) ∧
    ¬ (∀ r : Receipt sigModel, casReceiptValid (fun _ => True) (fun _ _ => 0) r →
        ∃ sk, sigModel.KeyPair r.operator sk ∧ r.sig = sigModel.Sign sk r.hash ∧
          (fun _ _ => (0 : ℕ)) r.function r.input = r.output) ∧
    ¬ (∀ (hash_op : ℕ → ℕ) (log : List (ℕ × sigModel.PublicKey × sigModel.Signature)),
        (∀ sop ∈ log, sigModel.Verify sop.2.1 (hash_op sop.1) sop.2.2 = true) →
        ∀ sop ∈ log, ∃ sk, sigModel.KeyPair sop.2.1 sk ∧ sigModel.Sign sk (hash_op sop.1) = sop.2.2) := by
  refine ⟨sig_lemmas_underivable.1, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · obtain ⟨_, _, h1⟩ := h id 0 () false rfl
    exact Bool.noConfusion (h1 : true = false)
  · obtain ⟨_, _, h1, _⟩ := h (mkR 0 0 false) ⟨mkR_valid _ _ _, trivial, trivial, rfl⟩
    exact Bool.noConfusion (h1 : false = true)
  · obtain ⟨_, _, h1⟩ := h id [(0, (), false)] (fun _ _ => rfl) _ (List.mem_singleton_self _)
    exact Bool.noConfusion (h1 : true = false)

/-! ## `dim_reproducibility.v` -/

section repro
variable {S : Sig}

/-- `dim_reproducibility.v : ProbReceipt`. -/
structure ProbReceipt (S : Sig) where
  input : ℕ
  output : ℕ
  operator : S.PublicKey
  chain : List (Deleg S)
  time : ℕ
  rngLog : List ℕ
  rngHash : ℕ
  sig : S.Signature

variable (encRng : List ℕ → S.Data) (encPR : ℕ → ℕ → List (Deleg S) → ℕ → S.Data)
  (compute : ℕ → List ℕ → ℕ)

/-- `dim_reproducibility.v : prob_receipt_valid` (`hash_rng_log = H ∘ encode_rng_log`). -/
def probReceiptValid (pr : ProbReceipt S) : Prop :=
  S.Verify pr.operator (S.H (encPR pr.input pr.output pr.chain pr.rngHash)) pr.sig = true ∧
  chainSigsValid S pr.chain ∧ chainLinked S pr.chain ∧ chainCapsShrink S pr.chain ∧
  pr.rngHash = S.H (encRng pr.rngLog)

/-- `dim_reproducibility.v : prob_receipt_faithful`. -/
def ProbFaithful (pr : ProbReceipt S) : Prop := pr.output = compute pr.input pr.rngLog

/-- `dim_reproducibility.v : replay`. -/
def replay : ℕ → List (List ℕ) → ℕ
  | init, [] => init
  | init, log :: rest => replay (compute init log) rest

/-- `dim_reproducibility.v : prob_linked`. -/
inductive ProbLinked : ℕ → List (ProbReceipt S) → ℕ → Prop
  | base (x y : ℕ) (pr : ProbReceipt S) : probReceiptValid encRng encPR pr →
      ProbFaithful compute pr → pr.input = x → pr.output = y → ProbLinked x [pr] y
  | step (x y z : ℕ) (pr : ProbReceipt S) prs : probReceiptValid encRng encPR pr →
      ProbFaithful compute pr → pr.input = x → pr.output = y → ProbLinked y prs z →
      ProbLinked x (pr :: prs) z

/-- Hash injectivity of RNG logs and probabilistic receipts, from `collision_resistant` and
  the two `encode_*_injective` axioms (hypotheses).
  ORACLE: packages/DIM/dim_reproducibility.v : hash_rng_log_injective hash_prob_receipt_injective rng_log_integrity -/
theorem repro_injective (cr : ∀ x y, S.H x = S.H y → x = y)
    (eRng : ∀ l1 l2, encRng l1 = encRng l2 → l1 = l2)
    (ePR : ∀ i1 o1 c1 r1 i2 o2 c2 r2, encPR i1 o1 c1 r1 = encPR i2 o2 c2 r2 →
      i1 = i2 ∧ o1 = o2 ∧ c1 = c2 ∧ r1 = r2) :
    (∀ l1 l2, S.H (encRng l1) = S.H (encRng l2) → l1 = l2) ∧
    (∀ i1 o1 c1 r1 i2 o2 c2 r2, S.H (encPR i1 o1 c1 r1) = S.H (encPR i2 o2 c2 r2) →
      i1 = i2 ∧ o1 = o2 ∧ c1 = c2 ∧ r1 = r2) ∧
    (∀ l1 l2, S.H (encRng l1) = S.H (encRng l2) ↔ l1 = l2) :=
  ⟨fun l1 l2 h => eRng _ _ (cr _ _ h), fun _ _ _ _ _ _ _ _ h => ePR _ _ _ _ _ _ _ _ (cr _ _ h),
    fun l1 l2 => ⟨fun h => eRng _ _ (cr _ _ h), fun h => h ▸ rfl⟩⟩

/-- ORACLE: packages/DIM/dim_reproducibility.v : prob_receipt_determinism -/
theorem prob_receipt_determinism (cr : ∀ x y, S.H x = S.H y → x = y)
    (eRng : ∀ l1 l2, encRng l1 = encRng l2 → l1 = l2) (pr1 pr2 : ProbReceipt S)
    (f1 : ProbFaithful compute pr1) (f2 : ProbFaithful compute pr2) (hi : pr1.input = pr2.input)
    (hr : pr1.rngHash = pr2.rngHash) (v1 : probReceiptValid encRng encPR pr1)
    (v2 : probReceiptValid encRng encPR pr2) : pr1.output = pr2.output := by
  have hl : pr1.rngLog = pr2.rngLog := eRng _ _ (cr _ _ (v1.2.2.2.2.symm.trans (hr.trans v2.2.2.2.2)))
  rw [f1, f2, hi, hl]

/-- ORACLE: packages/DIM/dim_reproducibility.v : prob_chain_matches_replay -/
theorem prob_chain_matches_replay {x z : ℕ} {prs : List (ProbReceipt S)}
    (h : ProbLinked encRng encPR compute x prs z) : z = replay compute x (prs.map (·.rngLog)) := by
  induction h with
  | base x y pr _ hf hi ho =>
    subst hi ho
    have hf' : pr.output = compute pr.input pr.rngLog := hf
    simp only [List.map_cons, List.map_nil, replay]; exact hf'
  | step x y z pr prs _ hf hi ho _ ih =>
    subst hi ho
    have hf' : pr.output = compute pr.input pr.rngLog := hf
    simp only [List.map_cons, replay]; rw [← hf']; exact ih

end repro

/-! ## `dim_arith.v` -/

/-- `dim_arith.v : ArithMode`. -/
inductive ArithMode | int8 | posit8 | float32 | float64
  deriving DecidableEq

/-- ORACLE: packages/DIM/dim_arith.v : arith_mode_eq_dec -/
def arithModeEqDec (m1 m2 : ArithMode) : Decidable (m1 = m2) := inferInstance

section arith
variable {S : Sig}

/-- `dim_arith.v : ArithProbReceipt`. -/
structure ArithProbReceipt (S : Sig) where
  input : ℕ
  output : ℕ
  operator : S.PublicKey
  chain : List (Deleg S)
  time : ℕ
  rngLog : List ℕ
  rngHash : ℕ
  mode : ArithMode
  arithHash : ℕ
  sig : S.Signature

variable (encRng : List ℕ → S.Data) (encMode : ArithMode → S.Data)
  (encAPR : ℕ → ℕ → List (Deleg S) → ℕ → ℕ → S.Data)
  (computeArith : ArithMode → ℕ → List ℕ → ℕ)

/-- `dim_arith.v : arith_prob_receipt_valid`. -/
def arithValid (a : ArithProbReceipt S) : Prop :=
  S.Verify a.operator (S.H (encAPR a.input a.output a.chain a.rngHash a.arithHash)) a.sig = true ∧
  chainSigsValid S a.chain ∧ chainLinked S a.chain ∧ chainCapsShrink S a.chain ∧
  a.rngHash = S.H (encRng a.rngLog) ∧ a.arithHash = S.H (encMode a.mode)

/-- `dim_arith.v : arith_replay`. -/
def arithReplay (m : ArithMode) : ℕ → List (List ℕ) → ℕ
  | init, [] => init
  | init, log :: rest => arithReplay m (computeArith m init log) rest

/-- `dim_arith.v : arith_prob_linked`. -/
inductive ArithLinked : ArithMode → ℕ → List (ArithProbReceipt S) → ℕ → Prop
  | base m x y (a : ArithProbReceipt S) : arithValid encRng encMode encAPR a →
      a.output = computeArith a.mode a.input a.rngLog → a.mode = m → a.input = x →
      a.output = y → ArithLinked m x [a] y
  | step m x y z (a : ArithProbReceipt S) rs : arithValid encRng encMode encAPR a →
      a.output = computeArith a.mode a.input a.rngLog → a.mode = m → a.input = x →
      a.output = y → ArithLinked m y rs z → ArithLinked m x (a :: rs) z

/-- ORACLE: packages/DIM/dim_arith.v : hash_arith_mode_injective hash_arith_prob_receipt_injective arith_determinism -/
theorem arith_injective (cr : ∀ x y, S.H x = S.H y → x = y)
    (eM : ∀ m1 m2, encMode m1 = encMode m2 → m1 = m2)
    (eA : ∀ i1 o1 c1 r1 a1 i2 o2 c2 r2 a2, encAPR i1 o1 c1 r1 a1 = encAPR i2 o2 c2 r2 a2 →
      i1 = i2 ∧ o1 = o2 ∧ c1 = c2 ∧ r1 = r2 ∧ a1 = a2) :
    (∀ m1 m2, S.H (encMode m1) = S.H (encMode m2) → m1 = m2) ∧
    (∀ i1 o1 c1 r1 a1 i2 o2 c2 r2 a2,
      S.H (encAPR i1 o1 c1 r1 a1) = S.H (encAPR i2 o2 c2 r2 a2) →
      i1 = i2 ∧ o1 = o2 ∧ c1 = c2 ∧ r1 = r2 ∧ a1 = a2) ∧
    (∀ m h1 h2 l1 l2, h1 = h2 → l1 = l2 → computeArith m h1 l1 = computeArith m h2 l2) :=
  ⟨fun _ _ h => eM _ _ (cr _ _ h), fun _ _ _ _ _ _ _ _ _ _ h => eA _ _ _ _ _ _ _ _ _ _ (cr _ _ h),
    fun _ _ _ _ _ h1 h2 => h1 ▸ h2 ▸ rfl⟩

/-- ORACLE: packages/DIM/dim_arith.v : arith_chain_replay_determinism -/
theorem arith_chain_replay {m : ArithMode} {x z : ℕ} {rs : List (ArithProbReceipt S)}
    (h : ArithLinked encRng encMode encAPR computeArith m x rs z) :
    z = arithReplay computeArith m x (rs.map (·.rngLog)) := by
  induction h with
  | base x y a _ hf hm hi ho =>
    subst hi ho hm; simp only [List.map_cons, List.map_nil, arithReplay]; exact hf
  | step x y z a rs _ hf hm hi ho _ ih =>
    subst hi ho hm; simp only [List.map_cons, arithReplay]; rw [← hf]; exact ih

/-- Layer 1 is Layer 2 at the default mode (`compute_is_default_mode` a hypothesis).
  ORACLE: packages/DIM/dim_arith.v : replay_is_arith_replay layer1_is_fixed_mode -/
theorem layer1_is_fixed_mode (compute : ℕ → List ℕ → ℕ)
    (hdef : ∀ h log, compute h log = computeArith .int8 h log)
    (encPR : ℕ → ℕ → List (Deleg S) → ℕ → S.Data) :
    (∀ init logs, replay compute init logs = arithReplay computeArith .int8 init logs) ∧
    (∀ x z (prs : List (ProbReceipt S)), ProbLinked encRng encPR compute x prs z →
      z = arithReplay computeArith .int8 x (prs.map (·.rngLog))) := by
  have h1 : ∀ init logs, replay compute init logs = arithReplay computeArith .int8 init logs := by
    intro init logs
    induction logs generalizing init with
    | nil => rfl
    | cons l rest ih => simp only [replay, arithReplay, hdef]; exact ih _
  exact ⟨h1, fun x z prs h => (prob_chain_matches_replay encRng encPR compute h).trans (h1 _ _)⟩

end arith

/-! ## `dim_training.v` -/

/-- `dim_training.v : GPUPrecision`. -/
inductive GPUPrecision | fp32 | fp16 | bf16 | tf32 | fp8e4m3 | fp8e5m2 | int8 | int4
  deriving DecidableEq

/-- ORACLE: packages/DIM/dim_training.v : gpu_precision_eq_dec -/
def gpuPrecisionEqDec (p1 p2 : GPUPrecision) : Decidable (p1 = p2) := inferInstance

/-- `dim_training.v : arith_to_gpu`. -/
def arithToGpu : ArithMode → GPUPrecision
  | .int8 => .int8 | .posit8 => .fp8e4m3 | .float32 => .fp32 | .float64 => .fp32

/-- `dim_training.v : TrainingConfig`. -/
structure TrainingConfig where
  dataHash : ℕ
  archHash : ℕ
  hyperHash : ℕ
  precision : GPUPrecision
  parallelismHash : ℕ
  deterministic : Bool
  softwareHash : ℕ
  hardwareHash : ℕ
  prngHash : ℕ
  deriving DecidableEq

/-- `dim_training.v : default_training_config`. -/
def defaultConfig (m : ArithMode) : TrainingConfig := ⟨0, 0, 0, arithToGpu m, 0, true, 0, 0, 0⟩

/-- `dim_training.v : cpu_deterministic`. -/
def CpuDet (c : TrainingConfig) : Prop := c.deterministic = true ∧ c.parallelismHash = 0
/-- `dim_training.v : single_gpu_deterministic` (the same definition). -/
def SingleGpuDet (c : TrainingConfig) : Prop := c.deterministic = true ∧ c.parallelismHash = 0
/-- `dim_training.v : multi_gpu_deterministic`. -/
def MultiGpuDet (c : TrainingConfig) : Prop := c.deterministic = true

section training
variable {S : Sig}

/-- `dim_training.v : TrainingReceipt`. -/
structure TrainingReceipt (S : Sig) where
  input : ℕ
  output : ℕ
  operator : S.PublicKey
  chain : List (Deleg S)
  time : ℕ
  rngLog : List ℕ
  rngHash : ℕ
  config : TrainingConfig
  configHash : ℕ
  sig : S.Signature

variable (encRng : List ℕ → S.Data) (encCfg : TrainingConfig → S.Data)
  (encTR : ℕ → ℕ → List (Deleg S) → ℕ → ℕ → S.Data)
  (computeT : TrainingConfig → ℕ → List ℕ → ℕ)

/-- `dim_training.v : training_receipt_valid`. -/
def trainingValid (t : TrainingReceipt S) : Prop :=
  S.Verify t.operator (S.H (encTR t.input t.output t.chain t.rngHash t.configHash)) t.sig = true ∧
  chainSigsValid S t.chain ∧ chainLinked S t.chain ∧ chainCapsShrink S t.chain ∧
  t.rngHash = S.H (encRng t.rngLog) ∧ t.configHash = S.H (encCfg t.config)

/-- `dim_training.v : training_replay`. -/
def trainingReplay (c : TrainingConfig) : ℕ → List (List ℕ) → ℕ
  | init, [] => init
  | init, log :: rest => trainingReplay c (computeT c init log) rest

/-- `dim_training.v : training_linked`. -/
inductive TrainingLinked : TrainingConfig → ℕ → List (TrainingReceipt S) → ℕ → Prop
  | base c x y (t : TrainingReceipt S) : trainingValid encRng encCfg encTR t →
      t.output = computeT t.config t.input t.rngLog → t.config = c → t.input = x →
      t.output = y → TrainingLinked c x [t] y
  | step c x y z (t : TrainingReceipt S) ts : trainingValid encRng encCfg encTR t →
      t.output = computeT t.config t.input t.rngLog → t.config = c → t.input = x →
      t.output = y → TrainingLinked c y ts z → TrainingLinked c x (t :: ts) z

/-- ORACLE: packages/DIM/dim_training.v : hash_gpu_precision_injective hash_training_config_injective hash_training_receipt_injective training_determinism training_config_is_function_hash -/
theorem training_injective (cr : ∀ x y, S.H x = S.H y → x = y)
    (encP : GPUPrecision → S.Data) (eP : ∀ p1 p2, encP p1 = encP p2 → p1 = p2)
    (eC : ∀ c1 c2, encCfg c1 = encCfg c2 → c1 = c2)
    (eT : ∀ i1 o1 c1 r1 h1 i2 o2 c2 r2 h2, encTR i1 o1 c1 r1 h1 = encTR i2 o2 c2 r2 h2 →
      i1 = i2 ∧ o1 = o2 ∧ c1 = c2 ∧ r1 = r2 ∧ h1 = h2) :
    (∀ p1 p2, S.H (encP p1) = S.H (encP p2) → p1 = p2) ∧
    (∀ c1 c2, S.H (encCfg c1) = S.H (encCfg c2) → c1 = c2) ∧
    (∀ i1 o1 c1 r1 h1 i2 o2 c2 r2 h2,
      S.H (encTR i1 o1 c1 r1 h1) = S.H (encTR i2 o2 c2 r2 h2) →
      i1 = i2 ∧ o1 = o2 ∧ c1 = c2 ∧ r1 = r2 ∧ h1 = h2) ∧
    (∀ c h1 h2 l1 l2, h1 = h2 → l1 = l2 → computeT c h1 l1 = computeT c h2 l2) ∧
    (∀ t : TrainingReceipt S, trainingValid encRng encCfg encTR t →
      t.configHash = S.H (encCfg t.config)) :=
  ⟨fun _ _ h => eP _ _ (cr _ _ h), fun _ _ h => eC _ _ (cr _ _ h),
    fun _ _ _ _ _ _ _ _ _ _ h => eT _ _ _ _ _ _ _ _ _ _ (cr _ _ h),
    fun _ _ _ _ _ h1 h2 => h1 ▸ h2 ▸ rfl, fun _ h => h.2.2.2.2.2⟩

/-- The headline replay theorem (`llm_training_reproducible` is the same statement;
  `single_gpu_deterministic_reproducible` adds an unused hypothesis).
  ORACLE: packages/DIM/dim_training.v : training_chain_replay llm_training_reproducible single_gpu_deterministic_reproducible -/
theorem training_chain_replay {c : TrainingConfig} {x z : ℕ} {ts : List (TrainingReceipt S)}
    (h : TrainingLinked encRng encCfg encTR computeT c x ts z) :
    z = trainingReplay computeT c x (ts.map (·.rngLog)) := by
  induction h with
  | base x y t _ hf hc hi ho =>
    subst hi ho hc; simp only [List.map_cons, List.map_nil, trainingReplay]; exact hf
  | step x y z t ts _ hf hc hi ho _ ih =>
    subst hi ho hc; simp only [List.map_cons, trainingReplay]; rw [← hf]; exact ih

/-- Layer 2 is Layer 3 at the default config (`compute_arith_is_training` a hypothesis).
  ORACLE: packages/DIM/dim_training.v : arith_replay_is_training_replay layer2_is_fixed_training_config -/
theorem layer2_is_fixed_training_config (computeArith : ArithMode → ℕ → List ℕ → ℕ)
    (hbr : ∀ m h log, computeArith m h log = computeT (defaultConfig m) h log)
    (encMode : ArithMode → S.Data) (encAPR : ℕ → ℕ → List (Deleg S) → ℕ → ℕ → S.Data) :
    (∀ m init logs, arithReplay computeArith m init logs =
      trainingReplay computeT (defaultConfig m) init logs) ∧
    (∀ m x z (rs : List (ArithProbReceipt S)),
      ArithLinked encRng encMode encAPR computeArith m x rs z →
      z = trainingReplay computeT (defaultConfig m) x (rs.map (·.rngLog))) := by
  have h1 : ∀ m init logs, arithReplay computeArith m init logs =
      trainingReplay computeT (defaultConfig m) init logs := by
    intro m init logs
    induction logs generalizing init with
    | nil => rfl
    | cons l rest ih => simp only [arithReplay, trainingReplay, hbr]; exact ih _
  exact ⟨h1, fun m x z rs h =>
    (arith_chain_replay encRng encMode encAPR computeArith h).trans (h1 _ _ _)⟩

/-- **The bridge axiom collapses `Float32` and `Float64`** (not stated in Rocq): both map
  to `GP_FP32` under `arith_to_gpu`, so `compute_arith_is_training` forces them to compute
  the same function. -/
theorem float32_eq_float64 (computeArith : ArithMode → ℕ → List ℕ → ℕ)
    (hbr : ∀ m h log, computeArith m h log = computeT (defaultConfig m) h log) :
    computeArith .float32 = computeArith .float64 := by
  funext h log
  exact (hbr _ _ _).trans ((congrArg (fun c => computeT c h log)
    (rfl : defaultConfig .float32 = defaultConfig .float64)).trans (hbr .float64 h log).symm)

/-- CPU cross-hardware reproducibility (`cpu_hardware_independent` a hypothesis), and the
  ladder: levels 0 and 1 are the same predicate, both inside level 2.
  ORACLE: packages/DIM/dim_training.v : cpu_training_cross_hardware complexity_ladder_subsumption -/
theorem cpu_training_cross_hardware
    (indep : ∀ c1 c2 h log, CpuDet c1 → CpuDet c2 → c1.dataHash = c2.dataHash →
      c1.archHash = c2.archHash → c1.hyperHash = c2.hyperHash → c1.precision = c2.precision →
      c1.softwareHash = c2.softwareHash → c1.prngHash = c2.prngHash →
      computeT c1 h log = computeT c2 h log)
    (c1 c2 : TrainingConfig) (h1 : CpuDet c1) (h2 : CpuDet c2) (hd : c1.dataHash = c2.dataHash)
    (ha : c1.archHash = c2.archHash) (hh : c1.hyperHash = c2.hyperHash)
    (hp : c1.precision = c2.precision) (hs : c1.softwareHash = c2.softwareHash)
    (hr : c1.prngHash = c2.prngHash) :
    (∀ init logs, trainingReplay computeT c1 init logs = trainingReplay computeT c2 init logs) ∧
    (∀ c, CpuDet c → MultiGpuDet c) ∧ CpuDet = SingleGpuDet := by
  refine ⟨fun init logs => ?_, fun _ h => h.1, rfl⟩
  induction logs generalizing init with
  | nil => rfl
  | cons l rest ih =>
    simp only [trainingReplay]
    rw [indep c1 c2 init l h1 h2 hd ha hh hp hs hr]; exact ih _

end training

end TDLean.Packages.CoqCover3

/-
  TDLean.Complexity.ConcreteTM -- `PvsNP_Concrete.v`'s "concrete P and NP" collapse: every
  language is in both.

  ORACLE: complexity-sat/PvsNP_Concrete.v (CTM, cin_P, cin_NP, cP_ne_NP,
          concrete_P_ne_NP_from_sha)

  `PvsNP_Concrete.v` replaces the abstract `Parameter`s of `PvsNP.v` by a "concrete Turing machine"
  `CTM` and defines `cin_P`, `cin_NP` and `cP_ne_NP := ∃ L, cin_NP L ∧ ¬ cin_P L`, then posits
  `Axiom concrete_P_ne_NP_from_sha : ¬ sha_is_trivial (sha_of_system concrete_np_cs) → cP_ne_NP`.

  **`cP_ne_NP` is false**, for three independent reasons, each a theorem below:

  * nothing forces `ctm_accept ≠ ctm_reject`: a machine whose start, accept and reject states
    coincide "decides" every language in `0` steps (`cin_P_all`);
  * `cin_NP` has no soundness clause (it never asks the verifier to reject no-instances), so the
    always-accepting verifier puts every language in `cin_NP` (`cin_NP_all`);
  * even with `accept ≠ reject` required, `ctm_step` is an arbitrary Coq function of the head
    position, so a machine that walks over the unary input and reads `L n` off its own transition
    function decides every `L` in `n + 1` steps (`cin_P_all_honest`).

  So the axiom's conclusion is refutable, and (`ObstructionGroup.v : sha_trivial_iff_terminal`
  with `kappa concrete_np_cs = 1`) its premise is refutable too: the axiom is vacuous. The
  faithful statement is `TDLean.Millennium.PvsNP` (mathlib's `FinTM2`: finite alphabet, finite
  states, polynomial time, a sound and complete verifier).
-/
import Mathlib.Data.Nat.Basic
import Mathlib.Order.Basic

namespace TDLean.Complexity.ConcreteTM

/-- ORACLE: PvsNP_Concrete.v : CLanguage. -/
abbrev CLanguage := ℕ → Bool

/-- ORACLE: PvsNP_Concrete.v : CTM, verbatim (`ctm_states` is never used by Rocq). -/
structure CTM where
  states : ℕ
  step : ℕ → ℕ → Bool → ℕ × ℕ × Bool
  start : ℕ
  accept : ℕ
  reject : ℕ

/-- ORACLE: PvsNP_Concrete.v : Tape. -/
abbrev Tape := ℕ → Bool

/-- ORACLE: PvsNP_Concrete.v : encode_input -- `n` in unary. -/
def encodeInput (n : ℕ) : Tape := fun pos => decide (pos < n)

/-- ORACLE: PvsNP_Concrete.v : Config. -/
abbrev Config := ℕ × ℕ × Tape

/-- ORACLE: PvsNP_Concrete.v : init_config. -/
def initConfig (M : CTM) (n : ℕ) : Config := (M.start, 0, encodeInput n)

/-- ORACLE: PvsNP_Concrete.v : step_config. -/
def stepConfig (M : CTM) (c : Config) : Config :=
  let (st, hd, tp) := c
  let (st', hd', sym') := M.step st hd (tp hd)
  (st', hd', fun pos => if pos = hd then sym' else tp pos)

/-- ORACLE: PvsNP_Concrete.v : run. -/
def run (M : CTM) (c : Config) : ℕ → Config
  | 0 => c
  | k + 1 => stepConfig M (run M c k)

/-- ORACLE: PvsNP_Concrete.v : accepts_within. -/
def AcceptsWithin (M : CTM) (n k : ℕ) : Prop := (run M (initConfig M n) k).1 = M.accept

/-- ORACLE: PvsNP_Concrete.v : rejects_within. -/
def RejectsWithin (M : CTM) (n k : ℕ) : Prop := (run M (initConfig M n) k).1 = M.reject

/-- ORACLE: PvsNP_Concrete.v : cdecides. -/
def CDecides (M : CTM) (L : CLanguage) : Prop :=
  ∀ n, (L n = true → ∃ k, AcceptsWithin M n k) ∧ (L n = false → ∃ k, RejectsWithin M n k)

/-- ORACLE: PvsNP_Concrete.v : ctime_bound. -/
def CTimeBound (M : CTM) (p : ℕ → ℕ) : Prop :=
  ∀ n, (run M (initConfig M n) (p n)).1 = M.accept ∨ (run M (initConfig M n) (p n)).1 = M.reject

/-- ORACLE: PvsNP_Concrete.v : eval_poly_aux. -/
def evalPolyAux : List ℕ → ℕ → ℕ → ℕ
  | [], _, _ => 0
  | c :: rest, n, power => c * power + evalPolyAux rest n (power * n)

/-- ORACLE: PvsNP_Concrete.v : eval_poly. -/
def evalPoly (coeffs : List ℕ) (n : ℕ) : ℕ := evalPolyAux coeffs n 1

/-- ORACLE: PvsNP_Concrete.v : cin_P. -/
def CinP (L : CLanguage) : Prop :=
  ∃ (M : CTM) (poly : List ℕ), CDecides M L ∧ CTimeBound M (evalPoly poly)

/-- ORACLE: PvsNP_Concrete.v : cin_NP -- note: no soundness clause. -/
def CinNP (L : CLanguage) : Prop :=
  ∃ (V : CTM) (poly : List ℕ), ∀ n, L n = true →
    ∃ cert k : ℕ, k ≤ evalPoly poly n ∧ AcceptsWithin V (n * cert) k

/-- ORACLE: PvsNP_Concrete.v : cP_ne_NP. -/
def CPneNP : Prop := ∃ L : CLanguage, CinNP L ∧ ¬ CinP L

/-- The degenerate machine: start = accept = reject = 0. -/
def trivialCTM : CTM := ⟨0, fun st hd sym => (st, hd, sym), 0, 0, 0⟩

/-- ORACLE: PvsNP_Concrete.v : cin_P -- **every** language is in `cin_P`: the definition allows
  `accept = reject`. -/
theorem cin_P_all (L : CLanguage) : CinP L :=
  ⟨trivialCTM, [], fun _ => ⟨fun _ => ⟨0, rfl⟩, fun _ => ⟨0, rfl⟩⟩, fun _ => Or.inl rfl⟩

/-- ORACLE: PvsNP_Concrete.v : cin_NP -- **every** language is in `cin_NP`: the definition has no
  soundness clause. -/
theorem cin_NP_all (L : CLanguage) : CinNP L :=
  ⟨trivialCTM, [], fun _ _ => ⟨0, 0, Nat.zero_le _, rfl⟩⟩

/-- ORACLE: PvsNP_Concrete.v : cP_ne_NP, concrete_P_ne_NP_from_sha -- **false**: the "concrete
  P ≠ NP" that the Rocq axiom concludes is refutable from the file's own definitions. -/
theorem cP_ne_NP_false : ¬ CPneNP := fun ⟨L, _, hL⟩ => hL (cin_P_all L)

/-! ## The honest collapse: `accept ≠ reject` does not help

The machine `oracleCTM L` has states `0` (scan), `1` (accept), `2` (reject). In state `0` reading
`1` it moves right; at the first blank (position `n`) it enters `1` or `2` according to `L` at the
**head position**, which the arbitrary Rocq step function may consult. -/

/-- A machine that decides `L` by reading the answer off its transition function. -/
def oracleCTM (L : CLanguage) : CTM where
  states := 3
  step st hd sym :=
    if st = 0 then (if sym then (0, hd + 1, sym) else (if L hd then 1 else 2, hd, sym))
    else (st, hd, sym)
  start := 0
  accept := 1
  reject := 2

theorem oracle_run_scan (L : CLanguage) (n : ℕ) :
    ∀ k, k ≤ n → run (oracleCTM L) (initConfig (oracleCTM L) n) k = (0, k, encodeInput n)
  | 0, _ => rfl
  | k + 1, hk => by
    rw [run, oracle_run_scan L n k (Nat.le_of_succ_le hk)]
    have hlt : k < n := hk
    simp only [stepConfig, oracleCTM, if_pos rfl, encodeInput, decide_eq_true hlt, if_true]
    refine Prod.ext rfl (Prod.ext rfl ?_)
    funext pos
    by_cases h : pos = k
    · subst h; simp [encodeInput, hlt]
    · simp [h, encodeInput]

theorem oracle_run_end (L : CLanguage) (n : ℕ) :
    (run (oracleCTM L) (initConfig (oracleCTM L) n) (n + 1)).1 = if L n then 1 else 2 := by
  rw [run, oracle_run_scan L n n le_rfl]
  simp [stepConfig, oracleCTM, encodeInput]

theorem evalPoly_one_one (n : ℕ) : evalPoly [1, 1] n = n + 1 := by
  simp [evalPoly, evalPolyAux]; omega

/-- **Every language is decided in time `n + 1`** by a machine with `accept ≠ reject`: the
  "concrete TM" is an oracle machine, since `ctm_step` is an arbitrary function. -/
theorem cin_P_all_honest (L : CLanguage) :
    ∃ (M : CTM) (poly : List ℕ), M.accept ≠ M.reject ∧ CDecides M L ∧
      CTimeBound M (evalPoly poly) := by
  refine ⟨oracleCTM L, [1, 1], fun h => Nat.noConfusion (Nat.succ.inj h), fun n =>
    ⟨fun h => ⟨n + 1, ?_⟩, fun h => ⟨n + 1, ?_⟩⟩, fun n => ?_⟩
  · unfold AcceptsWithin; rw [oracle_run_end, h]; rfl
  · unfold RejectsWithin; rw [oracle_run_end, h]; rfl
  · rw [evalPoly_one_one, oracle_run_end]
    cases L n
    · exact Or.inr rfl
    · exact Or.inl rfl

end TDLean.Complexity.ConcreteTM

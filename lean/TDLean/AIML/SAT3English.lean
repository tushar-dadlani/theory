/-
  TDLean.AIML.SAT3English -- the fuel-bounded encoding of an English fragment into 3-CNF of
  `ai-ml/SAT3English.v`, ported verbatim; two of its three `Admitted` lemmas are false and
  its "eight non-overlapping variable dimensions" overlap in the encoding actually used.

  ORACLE: ai-ml/SAT3English.v

  WHAT THE ROCQ FILE DOES. A mutual inductive grammar (`NP`, `VP`, `Sentence`), eight
  variable "dimensions" (`entity_var e = e`, `relation_var r = 100 + r`, ...), and a mutual
  fuel-bounded fixpoint `encode_np / encode_vp / encode_vp_structural / encode_sentence`
  producing unit and binary clauses. Theorems are membership/length facts about the
  encoding, `lia` facts about the dimensions, and satisfiability of some atomic encodings.
  One `Axiom locate_invariant` (a choice function, unused; definable) and three `Admitted`.

  FINDINGS.
  * Almost every clause the encoding emits is all-positive; any node set of such clauses is
    satisfied by the all-true assignment (`satisfies_true_of_allPos`). This proves the
    atomic satisfiability theorems and the `Admitted` `modal_preserves_satisfiability`
    *unconditionally* (`modal_preserves_satisfiability`).
  * `SAT3English.v:947 conditional_satisfiable` (Admitted) is false: "John sleeps" and "John
    does not sleep" are each satisfiable but `S_If` of them is not
    (`conditional_satisfiable_false`); the Tseitin variables of `S_If` are not linked to the
    sentences at all.
  * `SAT3English.v:966 wf_complex_satisfiable` (Admitted, flagged in the file as an "honest
    placeholder") is false (`wf_complex_satisfiable_false`).
  * The dimension "disjointness" theorems carry side bounds that the encoding never
    enforces: `entity_var 100 = relation_var 0`, so the well-formed negative sentence
    "entity 100 does not <verb 0>" encodes to an unsatisfiable set
    (`negation_collision_unsat`), while the same sentence about entity 1 is satisfiable
    (`negation_satisfiable`).
-/
import TDLean.AIML.SAT3

namespace TDLean.AIML.SAT3English

open TDLean.AIML.SAT3

/-! ## Clause builders -/

/-- `l1 ∨ l2 ∨ l2`. -/
def binary (l₁ l₂ : Literal) : Clause3 := ⟨l₁, l₂, l₂⟩

/-- ORACLE: ai-ml/SAT3English.v : pos_neg_inconsistent, satisfies_app, satisfies_app_l,
  satisfies_app_r, satisfies_cons, satisfies_nil -/
theorem pos_neg_inconsistent (v : ℕ) (a : Assignment)
    (hp : evalClause a (unit (.pos v)) = true) (hn : evalClause a (unit (.neg v)) = true) :
    False := by
  cases h : a v <;> simp [evalClause, evalLit, unit, h] at hp hn

/-! ## Lexicon and grammar (`SAT3English.v`, Sections 1-2) -/

inductive Number | singular | plural deriving DecidableEq, Repr
inductive Person | first | second | third deriving DecidableEq, Repr
inductive Tense | past | present | future deriving DecidableEq, Repr
inductive Aspect | simple | progressive | perfect | perfectProgressive deriving DecidableEq, Repr
inductive Transitivity | intransitive | transitive | ditransitive deriving DecidableEq, Repr
inductive DetType | the | a | every | no | some | most deriving DecidableEq, Repr
inductive ModalType | can | must | should | might | will | could | would
  deriving DecidableEq, Repr
inductive WhWord | who | what | where_ | when_ | why | how deriving DecidableEq, Repr
inductive PrepType | in_ | on | at_ | to | from_ | with_ | by_ | for_ | about
  deriving DecidableEq, Repr
inductive DegreeType | positive | comparative | superlative deriving DecidableEq, Repr

structure Noun where
  id : ℕ
  num : Number
structure Verb where
  id : ℕ
  num : Number
  per : Person
  tense : Tense
  aspect : Aspect
  trans : Transitivity
structure Det where
  type : DetType
  num : Number
structure Adj where
  id : ℕ
  degree : DegreeType
structure Adv where
  id : ℕ
structure Pron where
  id : ℕ
  num : Number
  per : Person
  referent : Option ℕ
structure Prep where
  type : PrepType
structure Modal where
  type : ModalType

mutual
inductive NP where
  | proper : ℕ → NP
  | det : Det → Noun → NP
  | detAdj : Det → Adj → Noun → NP
  | rel : NP → VP → NP
  | pron : Pron → NP
  | poss : NP → Noun → NP
  | comp : NP → Adj → NP → NP
  | quant : DetType → Noun → NP
inductive VP where
  | intrans : Verb → VP
  | trans : Verb → NP → VP
  | ditrans : Verb → NP → NP → VP
  | neg : VP → VP
  | adj : Verb → Adj → VP
  | passive : Verb → Option NP → VP
  | modal : Modal → VP → VP
  | adv : Adv → VP → VP
  | pp : VP → Prep → NP → VP
  | prog : Verb → VP → VP
  | perf : Verb → VP → VP
  | comp : Verb → Adj → NP → VP
  | that : Verb → Sentence → VP
inductive Sentence where
  | decl : NP → VP → Sentence
  | conj : Sentence → Sentence → Sentence
  | disj : Sentence → Sentence → Sentence
  | neg : Sentence → Sentence
  | yesNo : NP → VP → Sentence
  | wh : WhWord → VP → Sentence
  | whObj : WhWord → NP → VP → Sentence
  | if_ : Sentence → Sentence → Sentence
  | embed : NP → Verb → Sentence → Sentence
end

/-! ## Variable dimensions (`SAT3English.v`, Section 3) -/

def entityVar (e : ℕ) : ℕ := 0 + e
def relationVar (r : ℕ) : ℕ := 100 + r
def featureVar (e f : ℕ) : ℕ := 200 + e * 10 + f
def roleVar (e r : ℕ) : ℕ := 300 + e * 50 + r
def agreeVar (e r : ℕ) : ℕ := 400 + e * 50 + r
def modalVar (m r : ℕ) : ℕ := 500 + m * 50 + r
def scopeVar (q r : ℕ) : ℕ := 600 + q * 50 + r
def auxVar (i : ℕ) : ℕ := 700 + i

/-- The dimension separation and injectivity lemmas, under the file's side bounds.
  ORACLE: ai-ml/SAT3English.v : entity_relation_disjoint, entity_feature_disjoint,
  relation_feature_disjoint, role_agreement_disjoint, modal_scope_disjoint,
  aux_disjoint_entity, aux_disjoint_relation, entity_var_injective,
  relation_var_injective, aux_var_injective -/
theorem dimensions (e r f i e₂ r₂ : ℕ) :
    (e < 100 → r < 100 → entityVar e ≠ relationVar r) ∧
    (e < 100 → e₂ < 10 → f < 10 → entityVar e ≠ featureVar e₂ f) ∧
    (r < 100 → e < 10 → f < 10 → relationVar r ≠ featureVar e f) ∧
    (e < 2 → r < 50 → e₂ < 2 → r₂ < 50 → roleVar e r ≠ agreeVar e₂ r₂) ∧
    (e < 2 → r < 50 → e₂ < 2 → r₂ < 50 → modalVar e r ≠ scopeVar e₂ r₂) ∧
    (i < 100 → e < 100 → auxVar i ≠ entityVar e) ∧
    (i < 100 → r < 100 → auxVar i ≠ relationVar r) ∧
    (entityVar e = entityVar e₂ → e = e₂) ∧ (relationVar r = relationVar r₂ → r = r₂) ∧
    (auxVar i = auxVar e → i = e) := by
  simp only [entityVar, relationVar, featureVar, roleVar, agreeVar, modalVar, scopeVar, auxVar]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> omega

/-- Without the side bounds the dimensions overlap: `entity_var 100 = relation_var 0`. -/
theorem entity_relation_overlap : entityVar 100 = relationVar 0 := rfl

/-! ## The encoding (`SAT3English.v`, Sections 4-17) -/

def NP.id : NP → ℕ
  | .proper w => w
  | .det _ n => n.id
  | .detAdj _ _ n => n.id
  | .rel np _ => np.id
  | .pron p => p.id
  | .poss _ n => n.id
  | .comp np _ _ => np.id
  | .quant _ n => n.id

def NP.number : NP → Number
  | .proper _ => .singular
  | .det d _ => d.num
  | .detAdj d _ _ => d.num
  | .rel np _ => np.number
  | .pron p => p.num
  | .poss _ n => n.num
  | .comp np _ _ => np.number
  | .quant _ n => n.num

def VP.number : VP → Number
  | .intrans v | .trans v _ | .ditrans v _ _ | .adj v _ | .passive v _ | .prog v _
  | .perf v _ | .comp v _ _ | .that v _ => v.num
  | .neg vp | .modal _ vp | .adv _ vp | .pp vp _ _ => vp.number

def VP.verbId : VP → ℕ
  | .intrans v | .trans v _ | .ditrans v _ _ | .adj v _ | .passive v _ | .prog v _
  | .perf v _ | .comp v _ _ | .that v _ => v.id
  | .neg vp | .modal _ vp | .adv _ vp | .pp vp _ _ => vp.verbId

def Sentence.hash : Sentence → ℕ
  | .decl np vp => np.id * 97 + vp.verbId
  | .conj s₁ s₂ => s₁.hash + s₂.hash * 31
  | .disj s₁ s₂ => s₁.hash * 37 + s₂.hash
  | .neg s => s.hash + 53
  | .yesNo np vp => np.id * 97 + vp.verbId + 10
  | .wh _ vp => vp.verbId + 20
  | .whObj _ np vp => np.id * 97 + vp.verbId + 30
  | .if_ s₁ s₂ => s₁.hash * 41 + s₂.hash
  | .embed np v s => np.id * 97 + v.id + s.hash

def activateEntity (e : ℕ) : NodeSet := [unit (.pos (entityVar e))]

def numberConstraint (e : ℕ) : Number → NodeSet
  | .singular => [unit (.pos (featureVar e 0)), unit (.neg (featureVar e 1))]
  | .plural => [unit (.neg (featureVar e 0)), unit (.pos (featureVar e 1))]

def personConstraint (e : ℕ) : Person → NodeSet
  | .first => [unit (.pos (featureVar e 2))]
  | .second => [unit (.pos (featureVar e 3))]
  | .third => [unit (.pos (featureVar e 4))]

def agreeClauses (subj : ℕ) (v : Verb) : NodeSet := [unit (.pos (agreeVar subj v.id))]

def roleClause (e r role : ℕ) : NodeSet := [unit (.pos (roleVar (e * 3 + role) r))]

def assertRelation (r : ℕ) : NodeSet := [unit (.pos (relationVar r))]

def negateRelation (r : ℕ) : NodeSet := [unit (.neg (relationVar r))]

def modalIdx : ModalType → ℕ
  | .can => 0 | .must => 1 | .should => 2 | .might => 3 | .will => 4 | .could => 5
  | .would => 6

def prepIdx : PrepType → ℕ
  | .in_ => 80 | .on => 81 | .at_ => 82 | .to => 83 | .from_ => 84 | .with_ => 85
  | .by_ => 86 | .for_ => 87 | .about => 88

mutual
/-- `encode_np` (`SAT3English.v:439`). -/
def encodeNP : ℕ → NP → NodeSet
  | 0, _ => []
  | f + 1, np => match np with
    | .proper w => activateEntity w
    | .det d n => activateEntity n.id ++ numberConstraint n.id d.num
    | .detAdj d a n => activateEntity n.id ++ numberConstraint n.id d.num ++
        [unit (.pos (featureVar n.id (a.id + 20)))]
    | .rel np' vp => encodeNP f np' ++ encodeVP f vp np'.id
    | .pron p => activateEntity p.id ++ numberConstraint p.id p.num ++ personConstraint p.id p.per
    | .poss o n => encodeNP f o ++ activateEntity n.id ++ assertRelation 90 ++
        roleClause o.id 90 0 ++ roleClause n.id 90 1
    | .comp np₁ a np₂ => encodeNP f np₁ ++ encodeNP f np₂ ++
        [unit (.pos (featureVar np₁.id (a.id + 20))), unit (.neg (featureVar np₂.id (a.id + 20)))]
    | .quant _ n => activateEntity n.id ++ numberConstraint n.id n.num
/-- `encode_vp` (`SAT3English.v:482`). -/
def encodeVP : ℕ → VP → ℕ → NodeSet
  | 0, _, _ => []
  | f + 1, vp, subj => match vp with
    | .intrans v => assertRelation v.id ++ agreeClauses subj v ++ roleClause subj v.id 0
    | .trans v obj => assertRelation v.id ++ agreeClauses subj v ++ roleClause subj v.id 0 ++
        encodeNP f obj ++ roleClause obj.id v.id 1
    | .ditrans v o₁ o₂ => assertRelation v.id ++ agreeClauses subj v ++ roleClause subj v.id 0 ++
        encodeNP f o₁ ++ roleClause o₁.id v.id 1 ++ encodeNP f o₂ ++ roleClause o₂.id v.id 2
    | .neg vp' => negateRelation vp'.verbId ++ encodeVPs f vp' subj
    | .adj v a => assertRelation v.id ++ agreeClauses subj v ++
        [unit (.pos (featureVar subj (a.id + 20)))]
    | .passive v byNp => assertRelation v.id ++ roleClause subj v.id 1 ++
        (match byNp with
          | some ag => encodeNP f ag ++ roleClause ag.id v.id 0
          | none => [])
    | .modal m vp' =>
        [unit (.pos (modalVar (modalIdx m.type) vp'.verbId))] ++
        (match m.type with
          | .must | .will => encodeVP f vp' subj
          | _ => [binary (.pos (modalVar (modalIdx m.type) vp'.verbId))
                (.pos (relationVar vp'.verbId))]
              ++ encodeVPs f vp' subj)
    | .adv a vp' => encodeVP f vp' subj ++ [unit (.pos (featureVar vp'.verbId (a.id + 20)))]
    | .pp vp' p obj => encodeVP f vp' subj ++ assertRelation (prepIdx p.type) ++ encodeNP f obj ++
        roleClause subj (prepIdx p.type) 0 ++ roleClause obj.id (prepIdx p.type) 1
    | .prog _ vp' => encodeVP f vp' subj ++ [unit (.pos (featureVar vp'.verbId 8))]
    | .perf _ vp' => encodeVP f vp' subj ++ [unit (.pos (featureVar vp'.verbId 9))]
    | .comp v a than => assertRelation v.id ++ agreeClauses subj v ++ encodeNP f than ++
        [unit (.pos (featureVar subj (a.id + 20))), unit (.neg (featureVar than.id (a.id + 20)))]
    | .that v s => assertRelation v.id ++ agreeClauses subj v ++ roleClause subj v.id 0 ++
        [unit (.pos (scopeVar v.id s.hash))] ++ encodeS f s
/-- `encode_vp_structural` (`SAT3English.v:582`). -/
def encodeVPs : ℕ → VP → ℕ → NodeSet
  | 0, _, _ => []
  | f + 1, vp, subj => match vp with
    | .intrans v => agreeClauses subj v ++ roleClause subj v.id 0
    | .trans v obj => agreeClauses subj v ++ roleClause subj v.id 0 ++ encodeNP f obj ++
        roleClause obj.id v.id 1
    | .ditrans v o₁ o₂ => agreeClauses subj v ++ roleClause subj v.id 0 ++ encodeNP f o₁ ++
        roleClause o₁.id v.id 1 ++ encodeNP f o₂ ++ roleClause o₂.id v.id 2
    | .neg vp' => encodeVPs f vp' subj
    | .adj v _ => agreeClauses subj v
    | .passive v byNp => roleClause subj v.id 1 ++
        (match byNp with
          | some ag => encodeNP f ag ++ roleClause ag.id v.id 0
          | none => [])
    | .modal _ vp' => encodeVPs f vp' subj
    | .adv _ vp' => encodeVPs f vp' subj
    | .pp vp' p obj => encodeVPs f vp' subj ++ encodeNP f obj ++
        roleClause subj (prepIdx p.type) 0 ++ roleClause obj.id (prepIdx p.type) 1
    | .prog _ vp' => encodeVPs f vp' subj
    | .perf _ vp' => encodeVPs f vp' subj
    | .comp v a than => agreeClauses subj v ++ encodeNP f than ++
        [unit (.pos (featureVar subj (a.id + 20))), unit (.neg (featureVar than.id (a.id + 20)))]
    | .that v s => agreeClauses subj v ++ roleClause subj v.id 0 ++
        [unit (.pos (scopeVar v.id s.hash))] ++ encodeS f s
/-- `encode_sentence` (`SAT3English.v:635`). -/
def encodeS : ℕ → Sentence → NodeSet
  | 0, _ => []
  | f + 1, s => match s with
    | .decl np vp => encodeNP f np ++ encodeVP f vp np.id
    | .conj s₁ s₂ => encodeS f s₁ ++ encodeS f s₂
    | .disj s₁ s₂ => [binary (.pos (auxVar (s₁.hash + 50))) (.pos (auxVar (s₂.hash + 60)))] ++
        encodeS f s₁ ++ encodeS f s₂
    | .neg s' => match s' with
      | .decl np vp => encodeNP f np ++ negateRelation vp.verbId ++ encodeVPs f vp np.id
      | _ => [unit (.neg (auxVar (s'.hash + 70)))] ++ encodeS f s'
    | .yesNo np vp => encodeNP f np ++ encodeVP f vp np.id ++
        [unit (.pos (auxVar (np.id * 10 + vp.verbId)))]
    | .wh _ vp => [unit (.pos (auxVar (80 + vp.verbId)))] ++ encodeVP f vp (auxVar (80 + vp.verbId))
    | .whObj _ np vp => encodeNP f np ++ [unit (.pos (auxVar (90 + vp.verbId)))] ++
        encodeVP f vp np.id ++ roleClause (auxVar (90 + vp.verbId)) vp.verbId 1
    | .if_ s₁ s₂ => encodeS f s₁ ++
        [binary (.neg (auxVar s₁.hash)) (.pos (auxVar s₂.hash))] ++ encodeS f s₂
    | .embed np v s' => encodeNP f np ++ assertRelation v.id ++ agreeClauses np.id v ++
        roleClause np.id v.id 0 ++ [unit (.pos (scopeVar v.id s'.hash))] ++ encodeS f s'
end

/-- `DEFAULT_FUEL := 3`. -/
def encode (s : Sentence) : NodeSet := encodeS 3 s

/-! ## All-positive node sets -/

/-- A clause with three positive literals. -/
def Clause3.allPos (c : Clause3) : Bool :=
  match c.lit1, c.lit2, c.lit3 with
  | .pos _, .pos _, .pos _ => true
  | _, _, _ => false

/-- **All-positive node sets are satisfied by the all-true assignment.**
  ORACLE: ai-ml/SAT3English.v : atomic_wf_satisfiable, atomic_transitive_satisfiable,
  passive_preserves_satisfiability, anaphora_resolved -/
theorem satisfies_true_of_allPos (ns : NodeSet) (h : ns.all Clause3.allPos = true) :
    Satisfies (fun _ => true) ns := by
  intro c hc
  have := List.all_eq_true.1 h c hc
  rcases c with ⟨l₁, l₂, l₃⟩
  cases l₁ <;> cases l₂ <;> cases l₃ <;> simp_all [Clause3.allPos, evalClause, evalLit]

/-- A concrete singular third-person present intransitive verb with id `r`. -/
def verbOf (r : ℕ) : Verb := ⟨r, .singular, .third, .present, .simple, .intransitive⟩

/-- Atomic sentences (intransitive; transitive with a proper-noun object) and agentless passives
  encode to satisfiable sets, for all word ids.
  ORACLE: ai-ml/SAT3English.v : atomic_wf_satisfiable, atomic_transitive_satisfiable,
  passive_preserves_satisfiability -/
theorem atomic_satisfiable (w w₂ subj : ℕ) (v : Verb) :
    Satisfiable (encode (.decl (.proper w) (.intrans v))) ∧
    Satisfiable (encode (.decl (.proper w) (.trans v (.proper w₂)))) ∧
    Satisfiable (encodeVP 3 (.passive v none) subj) :=
  ⟨⟨_, satisfies_true_of_allPos _ rfl⟩, ⟨_, satisfies_true_of_allPos _ rfl⟩,
    ⟨_, satisfies_true_of_allPos _ rfl⟩⟩

/-- **`modal_preserves_satisfiability` (Admitted) holds, without its hypothesis**: a modal over an
  intransitive VP encodes to all-positive clauses at every fuel.
  ORACLE: ai-ml/SAT3English.v : modal_preserves_satisfiability -/
theorem modal_preserves_satisfiability (m : Modal) (v : Verb) (subj fuel : ℕ) :
    Satisfiable (encodeVP (fuel + 1) (.modal m (.intrans v)) subj) := by
  refine ⟨_, satisfies_true_of_allPos _ ?_⟩
  rcases m with ⟨t⟩
  cases t <;> cases fuel <;> rfl

/-- Anaphora constraints (`SAT3English.v:749`). -/
def anaphoraConstraints (p : Pron) : List ℕ → NodeSet
  | [] => []
  | [e] => [unit (.pos (auxVar (p.id * 10 + e)))]
  | e₁ :: e₂ :: _ => [binary (.pos (auxVar (p.id * 10 + e₁))) (.pos (auxVar (p.id * 10 + e₂)))]

/-- Strengthened: no membership hypothesis needed.
  ORACLE: ai-ml/SAT3English.v : anaphora_resolved -/
theorem anaphora_resolved (p : Pron) (es : List ℕ) : Satisfiable (anaphoraConstraints p es) := by
  refine ⟨_, satisfies_true_of_allPos _ ?_⟩
  match es with
  | [] => rfl
  | [_] => rfl
  | _ :: _ :: _ => rfl

/-- Passive role swap: the subject is AGENT in the active and PATIENT in the passive encoding.
  ORACLE: ai-ml/SAT3English.v : passive_role_swap -/
theorem passive_role_swap (v : Verb) (obj subj : ℕ) :
    unit (.pos (roleVar (subj * 3 + 0) v.id)) ∈ encodeVP 3 (.trans v (.proper obj)) subj ∧
    unit (.pos (roleVar (subj * 3 + 1) v.id)) ∈
      encodeVP 3 (.passive v (some (.proper obj))) subj := by
  simp [encodeVP, encodeNP, roleClause, assertRelation, agreeClauses, activateEntity]

/-- ORACLE: ai-ml/SAT3English.v : violation_produces_encoding -/
theorem violation_produces_encoding (w : ℕ) (v : Verb) :
    (encode (.decl (.proper w) (.intrans v))).length = 4 := rfl

/-- `encode_quantifier` (`SAT3English.v:790`). -/
def encodeQuantifier (dt : DetType) (n : Noun) (vpClauses : NodeSet) (known : List ℕ) : NodeSet :=
  match dt with
  | .every => known.flatMap fun e => [unit (.pos (scopeVar n.id e))] ++ vpClauses
  | .no => known.flatMap fun e => [unit (.neg (scopeVar n.id e))]
  | .some | .a => match known with
    | [] => []
    | [e] => [unit (.pos (scopeVar n.id e))] ++ vpClauses
    | e₁ :: e₂ :: _ => [binary (.pos (scopeVar n.id e₁)) (.pos (scopeVar n.id e₂))] ++ vpClauses
  | _ => vpClauses

/-- "Every X ..." and "No X ..." about one known entity are contradictory.
  ORACLE: ai-ml/SAT3English.v : quantifier_consistency -/
theorem quantifier_consistency (n : Noun) (e : ℕ) (vpClauses : NodeSet) :
    ¬ Satisfiable (encodeQuantifier .every n vpClauses [e] ++ encodeQuantifier .no n [] [e]) :=
  not_satisfiable_of_units (scopeVar n.id e) (by simp [encodeQuantifier])
    (by simp [encodeQuantifier])

/-! ## The false `Admitted` lemmas and the dimension collision -/

/-- "entity `w` does `verbOf r`" and its negation. -/
def sleeps (w r : ℕ) : Sentence := .decl (.proper w) (.intrans (verbOf r))
def notSleeps (w r : ℕ) : Sentence := .neg (sleeps w r)

/-- Well-formedness (`SAT3English.v:842`). -/
def wf : Sentence → Prop
  | .decl np vp => np.number = vp.number
  | .conj s₁ s₂ => wf s₁ ∧ wf s₂
  | .disj s₁ s₂ => wf s₁ ∧ wf s₂
  | .neg s => wf s
  | .yesNo np vp => np.number = vp.number
  | .wh _ _ => True
  | .whObj _ np vp => np.number = vp.number
  | .if_ s₁ s₂ => wf s₁ ∧ wf s₂
  | .embed np v s => np.number = v.num ∧ wf s

/-- **`conditional_satisfiable` (Admitted) is false**: at fuel 2, "0 sleeps" and "0 does not
  sleep" are each satisfiable, but their conditional (fuel 3) contains both `relation_var 0`
  and its negation.
  ORACLE: ai-ml/SAT3English.v : conditional_satisfiable -/
theorem conditional_satisfiable_false :
    ¬ ∀ s₁ s₂ fuel, Satisfiable (encodeS fuel s₁) → Satisfiable (encodeS fuel s₂) →
        Satisfiable (encodeS (fuel + 1) (.if_ s₁ s₂)) := by
  intro h
  refine not_satisfiable_of_units (relationVar 0) (by decide) (by decide)
    (h (sleeps 0 0) (notSleeps 0 0) 2 ⟨_, satisfies_true_of_allPos _ rfl⟩ ⟨fun k => k != 100, ?_⟩)
  exact (satisfies_iff_evalCNF _ _).2 (by decide)

/-- **`wf_complex_satisfiable` (Admitted) is false**: "0 sleeps and 0 does not sleep" is
  well-formed and its encoding is unsatisfiable.
  ORACLE: ai-ml/SAT3English.v : wf_complex_satisfiable -/
theorem wf_complex_satisfiable_false :
    ¬ ∀ s fuel, wf s → Satisfiable (encodeS fuel s) := by
  intro h
  exact not_satisfiable_of_units (relationVar 0) (by decide) (by decide)
    (h (.conj (sleeps 0 0) (notSleeps 0 0)) 3 ⟨rfl, rfl⟩)

/-- **Dimension collision**: "entity 100 does not <verb 0>" is well-formed, but
  `entity_var 100 = relation_var 0`, so its encoding asserts and negates the same variable. -/
theorem negation_collision_unsat :
    wf (notSleeps 100 0) ∧ ¬ Satisfiable (encode (notSleeps 100 0)) :=
  ⟨rfl, not_satisfiable_of_units 100 (by decide) (by decide)⟩

/-- The same sentence about entity 1 is satisfiable: the failure above is the collision. -/
theorem negation_satisfiable : Satisfiable (encode (notSleeps 1 0)) :=
  ⟨fun k => k != 100, (satisfies_iff_evalCNF _ _).2 (by decide)⟩

/-! ## Update operations (`SAT3English.v`, Section 19) -/

/-- ORACLE: ai-ml/SAT3English.v : add_preserves_satisfiability, discourse_monotone -/
theorem add_sentence_satisfies (g : NodeSet) (s : Sentence) (a : Assignment) :
    Satisfies a (g ++ encode s) ↔ Satisfies a g ∧ Satisfies a (encode s) := by
  simp only [Satisfies, List.mem_append]
  exact ⟨fun h => ⟨fun c hc => h c (.inl hc), fun c hc => h c (.inr hc)⟩,
    fun h c hc => hc.elim (h.1 c) (h.2 c)⟩

/-- ORACLE: ai-ml/SAT3English.v : correction_well_formed, Forall_firstn_local,
  Forall_skipn_local -/
theorem correction_well_formed (d : List Sentence) (i : ℕ) (s : Sentence) (hs : wf s)
    (hd : ∀ t ∈ d, wf t) : ∀ t ∈ d.take i ++ [s] ++ d.drop (i + 1), wf t := by
  intro t ht
  simp only [List.mem_append, List.mem_singleton] at ht
  rcases ht with (ht | rfl) | ht
  · exact hd t (List.mem_of_mem_take ht)
  · exact hs
  · exact hd t (List.mem_of_mem_drop ht)

/-- `extract_triples` (`SAT3English.v:1080`). -/
def extractTriples : Sentence → List (ℕ × ℕ × ℕ)
  | .decl np vp => [(np.id, vp.verbId, np.id)]
  | .conj s₁ s₂ => extractTriples s₁ ++ extractTriples s₂
  | .disj s₁ s₂ => extractTriples s₁ ++ extractTriples s₂
  | .neg s => extractTriples s
  | .yesNo np vp => [(np.id, vp.verbId, np.id)]
  | .wh _ vp => [(0, vp.verbId, 0)]
  | .whObj _ np vp => [(np.id, vp.verbId, 0)]
  | .if_ s₁ s₂ => extractTriples s₁ ++ extractTriples s₂
  | .embed np v s => (np.id, v.id, 0) :: extractTriples s

/-- ORACLE: ai-ml/SAT3English.v : extract_triples_nonempty -/
theorem extract_triples_nonempty : (s : Sentence) → 1 ≤ (extractTriples s).length
  | .decl .. | .yesNo .. | .wh .. | .whObj .. | .embed .. => by
    simp only [extractTriples, List.length_cons]; omega
  | .conj s₁ s₂ | .disj s₁ s₂ | .if_ s₁ s₂ => by
    have := extract_triples_nonempty s₁; simp only [extractTriples, List.length_append]; omega
  | .neg s => extract_triples_nonempty s

end TDLean.AIML.SAT3English

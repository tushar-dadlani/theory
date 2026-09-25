# Foundational Notes: Mathematics as Compression of Provenance

## Working thesis

**Mathematics can be viewed as the compression of provenance while preserving observations.**

The goal is not initially to assume numbers, geometry, space, time, or fixed semantics. Instead, begin with events and persistent marks, then ask how composition, interpretation, consensus, and abstraction can emerge.

This is a working foundation, not a claim that these notions have already been reduced to a final minimal axiom system.

## 1. Event

An **event** is a change or occurrence.

A useful structural picture is a triple:

(prior, transformation, posterior)

The dynamic part is the transformation; the prior and posterior provide its provenance.

Events may themselves be composites of prior events. This gives events causal provenance without requiring that every event have a single linear predecessor.

### Desired properties

- Events are composable.
- Composite events preserve their provenance.
- Different causal histories need not collapse merely because they produce the same apparent result.
- Causal structure can exist independently of whether observers agree about its interpretation.

## 2. Mark

**An event leaves a mark.**

A mark is the minimal persistent artifact that says:

> Something occurred.

A mark does not initially need a name, type, meaning, coordinate, or truth value.

This separates two layers:

- **Event:** occurrence or transformation.
- **Mark:** persistent artifact of occurrence.

Marks are prior to symbols in the semantic sense. A symbol can later be constructed from marks and used to refer to patterns in provenance.

## 3. Provenance

**Provenance is the preserved history of events and marks.**

The provenance layer behaves like an append-only log:

- events may be added;
- provenance is not erased;
- later models may reinterpret earlier provenance;
- models and labels may be destroyed without destroying the underlying provenance.

This creates an intentional asymmetry:

> History is preserved; models are disposable.

A log may itself become an artifact inside another log, allowing recursive provenance: logs of logs.

## 4. Distinction

The first meaningful observation is **distinction**.

A distinction separates:

- foreground from background;
- this from that;
- X from Y;
- true from false, once truth semantics have been introduced.

A distinction should not initially require geometry or spatial separation.

An observation can therefore be treated as a distinction imposed upon or extracted from provenance.

A useful mathematical intuition is that a distinction induces a partition: it groups provenance according to what the observation can and cannot distinguish.

## 5. Observation

An **observation** is a distinction made relative to provenance.

Compression should preserve the observations that matter.

This gives a possible criterion for a faithful model:

> A compressed model is faithful relative to a family of observations when answering those observations from the model gives the same result as answering them from the underlying provenance.

Observation is therefore relative rather than universal. Different observers may preserve different distinctions.

## 6. Observer

An **observer** is not necessarily a conscious subject.

Operationally, an observer can be any process capable of:

1. encountering provenance;
2. proposing distinctions;
3. attaching interpretations to marks or compositions;
4. comparing those interpretations with those of other observers.

Observer and observation naturally form a pair.

Different observers can interpret the same provenance differently, indefinitely.

Permanent disagreement is allowed.

## 7. Interpretation and Dynamic Equivalence

Meaning does not live directly in the mark.

Meaning is assigned through **interpretation**.

Two histories, marks, or composites may be treated as equivalent under one interpretation and distinct under another.

Thus equivalence is dynamic and contextual rather than necessarily absolute.

A working idea is:

> Identity at the model layer is stabilized equivalence relative to a history, observer, and interpretive context.

This should be distinguished from literal mathematical identity. “Currently indistinguishable” need not mean “metaphysically identical.”

## 8. Consensus

Consensus is the mechanism by which interpretations become stable enough to reuse.

Consensus is not necessarily majority vote.

The preferred notion here is **eventual convergence**: repeated interaction can stabilize an interpretation, definition, or type.

Different communities may have different convergence criteria and therefore different stable interpretations.

Communities themselves may:

- form;
- fork;
- merge;
- persist in disagreement.

There is no requirement for all observers to converge to one global interpretation.

Even stable disagreement is structure: two observers can agree that their interpretations remain different.

## 9. Definitions and Types

A **definition** is a stabilized compression of provenance.

Definitions introduce rigidity.

Once a pattern is stabilized, it can be treated as a type and reused without replaying its entire provenance every time.

For example, many different histories may be compressed under the definition “ball.” A later distinction such as “red ball” refines that abstraction.

This suggests:

> Types are reusable stabilized interpretations of provenance.

Definitions are therefore not necessarily eternal truths. They are stable interfaces over an open history.

## 10. Composition and Decomposition

Composition is a central primitive candidate.

Atomic marks or events can compose into larger structures. A composite should retain information about how it was constructed.

Therefore:

- ingredients matter;
- construction history matters;
- provenance matters;
- two composites with similar outputs need not be identical if their histories differ.

This resembles factorization, but unique factorization should not simply be assumed.

A major open question is:

> Under what conditions does a composite have a unique decomposition, a canonical decomposition, or several observationally equivalent decompositions?

This is likely where an algebra of events and marks would begin.

## 11. Compression

A model compresses provenance.

Compression is always relative to what must be preserved.

If P is provenance, M is a model, and O is an allowed observation, the guiding condition is informally:

O(P) = O(M)

for the observations the model commits to preserving.

The model may discard other distinctions.

This makes mathematics potentially interpretable as the study of **structure-preserving compression**.

## 12. Reality and Simulation

A useful working distinction is:

- **Provenance layer:** immutable record of occurrence.
- **Model layer:** disposable compression and interpretation of provenance.

Under this framing, simulation is not simply “fake reality.” It is a model that compresses provenance while preserving selected observations.

The boundary between reality and simulation becomes the process by which models are continually reconciled with incoming events.

## 13. Openness and the Outside

The system is **open**.

Closure is not assumed.

There is always the possibility of an event not captured by the current typing or model.

The **outside** is intentionally acknowledged but not internally defined.

Something may be recognized as outside when the current system cannot type or assimilate it under its existing distinctions without extension.

The outside can perturb the system.

A paused system may remain unchanged until an external event arrives.

## 14. Cost

Every act of typing, labeling, distinguishing, interpreting, or stabilizing has a **formal cost**.

Cost is initially abstract. It should not yet be identified with physical energy, computation time, entropy, money, or any particular resource.

The principle is simply:

> No abstraction is free.

Later, particular realizations of the framework may map formal cost onto physical or computational resources.

When the available budget for interpretation is exhausted, the system may pause rather than force a classification.

This preserves openness: not everything must immediately become typed.

## 15. Time

Time need not initially be assumed as an external clock.

Instead, temporal structure may emerge from provenance and causal ordering.

If event e2 depends on provenance containing e1, then one can write informally:

e1 ≺ e2

The relation ≺ may form a partial order rather than a total order, allowing parallel or incomparable events.

“Now” may then be interpreted as a current boundary or eventuality in the available provenance, rather than as a globally privileged instant.

## 16. Infinity

The framework should avoid assuming infinity too early.

A more native notion is **openness** or **inexhaustible refinement**.

Instead of saying that an actually completed infinite collection exists, ask whether:

> Every stabilized model can, in principle, encounter provenance that requires further refinement.

If such inexhaustibility can be derived from the event and refinement rules, infinity becomes a consequence of generativity rather than an imported premise.

## 17. Disagreement

Disagreement is permanent and legitimate.

The aim is not necessarily to eliminate semantic disagreement but to **map it**.

Structural provenance may be verifiable while interpretations differ.

This suggests a future geometry of interpretation:

- observers as interpretive positions;
- stabilized meanings as local structures;
- disagreement as a measurable semantic relation;
- consensus as convergence within some region or community;
- no requirement that semantic distance globally collapse to zero.

## 18. Current Minimal Stack

A tentative stack is:

1. **Event** — occurrence/transformation.
2. **Mark** — persistent artifact that something occurred.
3. **Provenance** — composable, preserved history of events and marks.
4. **Distinction** — primitive observational separation.
5. **Observer/observation** — a process and the distinctions it makes.
6. **Interpretation** — meaning attached to marks and compositions.
7. **Consensus** — eventual stabilization of interpretations within communities.
8. **Definition/type** — reusable stabilized compression.
9. **Model** — compression of provenance preserving selected observations.
10. **Cost** — formal price of distinction, interpretation, and abstraction.
11. **Outside** — acknowledged source of possible perturbation not exhausted by the current model.

Not all of these should necessarily remain primitive. Part of the project is to determine which can be derived from the others.

## 19. Minimalism Checks

Whenever a new concept is introduced, ask:

- Did we derive this, or assume it?
- Does it require space?
- Does it require an external clock?
- Does it require fixed identity?
- Does it require global semantics?
- Does it require global consensus?
- Does it erase provenance?
- Does it assume closure?
- What observation does it preserve?
- What does introducing it cost?

These questions are intended to catch hidden structure being smuggled into the foundation.

## 20. Open Questions

The most important unresolved questions currently appear to be:

### What exactly is an event?

Can the event triple be formalized without presupposing too much structure?

### What is composition?

What laws should composition satisfy: closure, associativity, identity, locality, reversibility, or weaker alternatives?

### What is an atomic event or atomic mark?

Are atoms irreducible by definition, by observation, or relative to a model?

### When are two distinctions the same?

The current direction favors consensus, but the exact convergence mechanism remains open.

### How is semantic disagreement measured?

The goal is to map disagreement without requiring it to disappear.

### What makes a definition stable?

Eventual convergence is the leading idea, but convergence may differ by community.

### What is the formal cost function?

Cost should initially remain substrate-independent.

### What does a faithful compression preserve?

This may be the key mathematical question of the framework.

---

## Compact Formulation

The current idea can be compressed to:

> **Events occur. Events leave marks. Marks preserve provenance. Observers make distinctions over provenance. Interpretations attach meaning to distinctions and compositions of marks. Consensus can stabilize interpretations into definitions and types, while disagreement may persist indefinitely. Models compress provenance while preserving selected observations. Models are disposable; provenance is not. Every abstraction has a formal cost, and the system remains open to events outside its current typing. Mathematics is the study of compositional, observation-preserving compressions of provenance.**

## Next Formalization Target

The most promising next step is to define an event algebra.

Start with a set or class of events E, a composition operation where defined,

e2 ∘ e1

and a provenance-preserving representation of composition.

Then ask which algebraic laws are genuinely required and which should emerge.

The guiding constraint should remain:

> **Do not erase the path merely because two paths arrive at an observationally equivalent state.**

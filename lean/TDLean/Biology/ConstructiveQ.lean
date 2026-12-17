import TDLean.Biology.Drug
import TDLean.NumberTheory.QRatBridge

/-!
# Step 5 (A3 rationals): Biology

`Drug.identifyTarget` compares `ph.confidence` with `(1/2 : ℚ)`, and `1/2` is built with
`Rat.div`, which uses choice; so `runPipeline` and both pipeline theorems do. Over
`TDLean.Core.QRat` (`DiseasePhenotypeQ`, `identifyTargetQ`, `runPipelineQ`, otherwise the same
code) the two theorems are within `[propext, Quot.sound]`. The bridges show
`runPipeline C ph cns = runPipelineQ C (ofPhenotype ph) cns`.
-/

namespace TDLean.Biology.ConstructiveQ

open TDLean.Core TDLean.NumberTheory.QRatBridge
open TDLean.Biology.Drug

/-- `DiseasePhenotype` over `QRat`. -/
structure DiseasePhenotypeQ where
  name : String
  pathway : String
  knownGene : Option String
  confidence : QRat

/-- `identify_target` over `QRat`. -/
def identifyTargetQ (ph : DiseasePhenotypeQ) : TargetIDResult :=
  if (1 / 2 : QRat) ≤ ph.confidence then .found ⟨ph.name, "unknown_pdb", [], []⟩
  else .humanRequired ("Target for " ++ ph.name ++ " is in the Cause zone. " ++
    "A disease biologist is required. " ++ "The pathway is: " ++ ph.pathway)

/-- `run_pipeline` over `QRat`. -/
def runPipelineQ (C : Chem) (ph : DiseasePhenotypeQ) (cns : Bool) : PipelineResult C :=
  match identifyTargetQ ph with
  | .humanRequired msg => .needHuman msg
  | .found protein =>
      match hitDiscovery C protein with
      | none => .needHuman ("Binding site for " ++ protein.name ++ " is disordered.")
      | some cand =>
          let ns := storeBindingSite protein.site
          let opt := C.deriveOptimization (optimizationGap C cand ns) cand
          let admet := checkAdmet C opt cns
          if admet.passes then .candidate opt admet
          else
            let opt2 := C.deriveOptimization (optimizationGap C opt ns) opt
            let admet2 := checkAdmet C opt2 cns
            if admet2.passes then .candidate opt2 admet2
            else .noCandidate ("Candidate for " ++ protein.name ++ " failed ADMET")

theorem pipeline_no_hallucination_constructive (C : Chem) (ph : DiseasePhenotypeQ) (cns : Bool)
    (mol : C.SMILES) (admet : ADMETResult) (h : runPipelineQ C ph cns = .candidate mol admet) :
    admet.passes = true := by
  unfold runPipelineQ at h
  split at h
  · cases h
  · split at h
    · cases h
    · dsimp only at h
      split at h
      · cases h; assumption
      · split at h
        · cases h; assumption
        · cases h

theorem pipeline_honest_routing_constructive (C : Chem) (ph : DiseasePhenotypeQ) (cns : Bool)
    (h : ph.confidence < 1 / 2) : ∃ msg, runPipelineQ C ph cns = .needHuman msg := by
  unfold runPipelineQ identifyTargetQ
  rw [if_neg (QRat.not_le.2 h)]
  exact ⟨_, rfl⟩

/-! ## Bridges -/

/-- A classical phenotype as a `QRat` phenotype. -/
def ofPhenotype (ph : DiseasePhenotype) : DiseasePhenotypeQ :=
  ⟨ph.name, ph.pathway, ph.knownGene, ofRat ph.confidence⟩

theorem identifyTarget_ofQ (ph : DiseasePhenotype) :
    identifyTarget ph = identifyTargetQ (ofPhenotype ph) := by
  unfold identifyTarget identifyTargetQ
  have e : (1 / 2 : QRat) ≤ (ofPhenotype ph).confidence ↔ (1 / 2 : ℚ) ≤ ph.confidence := by
    rw [show (1 / 2 : QRat) = ofRat (1 / 2) by rw [ofRat_div, ofRat_one, ofRat_ofNat]]
    exact ofRat_le
  by_cases h : (1 / 2 : ℚ) ≤ ph.confidence
  · rw [if_pos h, if_pos (e.2 h)]; rfl
  · rw [if_neg h, if_neg (fun h' => h (e.1 h'))]; rfl

theorem runPipeline_ofQ (C : Chem) (ph : DiseasePhenotype) (cns : Bool) :
    runPipeline C ph cns = runPipelineQ C (ofPhenotype ph) cns := by
  unfold runPipeline runPipelineQ
  rw [identifyTarget_ofQ]
  generalize identifyTargetQ (ofPhenotype ph) = t
  cases t <;> rfl

theorem pipeline_no_hallucination_of_constructive (C : Chem) (ph : DiseasePhenotype) (cns : Bool)
    (mol : C.SMILES) (admet : ADMETResult) (h : runPipeline C ph cns = .candidate mol admet) :
    admet.passes = true :=
  pipeline_no_hallucination_constructive C (ofPhenotype ph) cns mol admet
    (by rw [← runPipeline_ofQ]; exact h)

theorem pipeline_honest_routing_of_constructive (C : Chem) (ph : DiseasePhenotype) (cns : Bool)
    (h : ph.confidence < 1 / 2) : ∃ msg, runPipeline C ph cns = .needHuman msg := by
  rw [runPipeline_ofQ]
  exact pipeline_honest_routing_constructive C _ cns (by simpa [ofPhenotype] using ofRat_lt.2 h)

end TDLean.Biology.ConstructiveQ

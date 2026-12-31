import PRAL2BridgeMathlib436.LiteralProofSoundness
import PRAL2BridgeMathlib436.LiteralAxiomBranches

/-! The actual source verifier's internal strong-induction assembly.
This theorem isolates the remaining axiom-schema truth proofs: all
nonaxiom proof rules, arithmetic guards, strict subproof descent,
logical case splitting and the induction derivation are proved here. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge
variable {T : L2.Form→Prop} {Γ : List L2.Form}

theorem childTruthFromPrefix (S i : Nat) (e : Term) (x y : Nat) (hx : x∉e.vars) (xy:x≠y)
    (prefixProof : D T Γ (indPrefix x y ((bodySound S bodyAccepted bodyConclusion).compile (terms2 (.var x) e))))
    (accepted : D T Γ (graph (bodyChildAccepted i) (args2 e (.var y)) (.num 1)))
    (earlier : D T Γ (graph (bodyChildEarlier i) (args2 e (.var y)) (.num 1)))
    (a b c : Term) (dc : D T Γ (graph (childConclusion i) (args2 e (.var y)) c)) :
    D T Γ (satAt S c a b) := by
  let ts:=args2 e (.var y)
  let P:=(bodySound S bodyAccepted bodyConclusion).compile (terms2 (.var x) e)
  apply withGraphValue (bodyArg i) ts _ (boundNums P)
  intro z hz dz
  let Δ:=Γ++[graph (bodyArg i) ts (.var z)]
  have ext : ∀ q∈Γ,q∈Δ:=fun q h=>List.mem_append_left _ h
  have lt:=childEarlierValue i ts (.var z) (weaken earlier ext) dz
  have sound:=bodySoundPrefixElim S bodyAccepted bodyConclusion e x y z hx (weaken prefixProof ext) hz xy lt
  have acc:=childAcceptedValue i e (.var y) (.var z) dz (weaken accepted ext)
  have truth:=bodySoundTruth S bodyAccepted bodyConclusion e (.var z) sound acc
  apply withGraphValue bodyConclusion (terms2 e (.var z)) _ []
  intro u _ du
  let E:=Δ++[graph bodyConclusion (terms2 e (.var z)) (.var u)]
  have ext' : ∀ q∈Δ,q∈E:=fun q h=>List.mem_append_left _ h
  have dchild := childConclusionValue i e (.var y) (.var z) (.var u) (weaken dz ext') du
  have eq := compileFunctional (childConclusion i) E ts (.var u) c dchild (weaken dc (fun q h=>ext' _ (ext _ h)))
  have s := bodyTruthElim S bodyConclusion e (.var z) a b (.var u) (weaken truth ext') du
  exact (satFormulaValueEq S (.var u) c a b eq).mp s

def AxiomTruth (T : L2.Form→Prop) (Γ : List L2.Form) (S : Nat) : Prop :=
  ∀ Δ, (∀ q∈Γ,q∈Δ) → ∀ e n a b c : Term,
    D T Δ (graph axChecked (args2 e n) (.num 1)) →
    D T Δ (graph bodyConclusion (args2 e n) c) →
    D T Δ (satAt S c a b)

def ExtraTruth (T : L2.Form→Prop) (Γ : List L2.Form) (S : Nat) (e : Term) : Prop :=
  ∀ a b : Term,D T Γ (satAt S e a b)

theorem proofSoundStep {R S : Nat} (h : InstanceRules T Γ R S) (axiomTruth : AxiomTruth T Γ S)
    (e : Term) (extra : ExtraTruth T Γ S e) (x y : Nat) (xy:x≠y) (hx:x∉e.vars) :
    D T (Γ++[indPrefix x y ((bodySound S bodyAccepted bodyConclusion).compile (terms2 (.var x) e))])
      ((bodySound S bodyAccepted bodyConclusion).compile (terms2 (.var y) e)) := by
  let P:=indPrefix x y ((bodySound S bodyAccepted bodyConclusion).compile (terms2 (.var x) e))
  let Δ:=Γ++[P]
  let ts:=args2 e (.var y)
  apply bodySoundIntro S bodyAccepted bodyConclusion e (.var y)
  let E:=Δ++[graph bodyAccepted ts (.num 1)]
  let ext : ∀ q∈Γ,q∈E:=fun q h=>List.mem_append_left _ (List.mem_append_left _ h)
  have accepted : D T E (graph bodyAccepted ts (.num 1)):=hyp (by simp [E])
  apply withGraphValue bodyConclusion ts _ []
  intro c _ dc
  let F:=E++[graph bodyConclusion ts (.var c)]
  let extF : ∀ q∈E,q∈F:=fun q h=>List.mem_append_left _ h
  apply bodyTruthIntro S bodyConclusion e (.var y) (.var c) dc
  intro a b
  apply bodyCaseSplit ts (weaken accepted extF) (satAt S (.var c) a b)
  intro t ht
  let G:=F++[graph (bodyTag t) ts (.num 1)]
  let extG : ∀ q∈F,q∈G:=fun q h=>List.mem_append_left _ h
  let ext0 : ∀ q∈Γ,q∈G:=fun q h=>extG _ (extF _ (ext _ h))
  have ap : D T G (graph bodyAccepted ts (.num 1)):=weaken (weaken accepted extF) extG
  have dt : D T G (graph (bodyTag t) ts (.num 1)):=hyp (by simp [G])
  have cc : D T G (graph bodyConclusion ts (.var c)):=weaken dc extG
  have pref : D T G P:=hyp (by simp [G,F,E,Δ])
  have cases:t=0∨t=1∨t=2∨t=3∨t=4:=by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · exact axiomTruth G ext0 e (.var y) a b (.var c) (axCheckedIntro ts ap dt) cc
  · exact rawExtraTruth S e (.var y) a b (.var c) ap dt cc (weaken (extra a b) ext0)
  · apply rawMPTruth (h.weaken ext0) e (.var y) a b (.var c) ap dt cc
    intro J ex i hi z dz
    have facts:=mpFacts ts (weaken ap ex) (weaken dt ex)
    rcases hi with rfl|rfl
    · exact childTruthFromPrefix S 2 e x y hx xy (weaken pref ex) facts.leftAccepted facts.leftEarlier a b z dz
    · exact childTruthFromPrefix S 3 e x y hx xy (weaken pref ex) facts.rightAccepted facts.rightEarlier a b z dz
  · apply rawGenTruth (h.weaken ext0) 3 (Or.inl rfl) e (.var y) a b (.var c) ap dt cc
    intro J ex z dz u v
    have facts:=genFacts 3 (Or.inl rfl) ts (weaken ap ex) (weaken dt ex)
    exact childTruthFromPrefix S 2 e x y hx xy (weaken pref ex) facts.childAccepted facts.childEarlier u v z dz
  · apply rawGenTruth (h.weaken ext0) 4 (Or.inr rfl) e (.var y) a b (.var c) ap dt cc
    intro J ex z dz u v
    have facts:=genFacts 4 (Or.inr rfl) ts (weaken ap ex) (weaken dt ex)
    exact childTruthFromPrefix S 2 e x y hx xy (weaken pref ex) facts.childAccepted facts.childEarlier u v z dz

theorem proofSoundFromAxioms {R S : Nat} (h : InstanceRules T Γ R S) (axiomTruth : AxiomTruth T Γ S)
    (e : Term) (extra : ExtraTruth T Γ S e) :
    D T Γ ((Relation.all (bodySound S bodyAccepted bodyConclusion)).compile (Fin.cases e Fin.elim0)) := by
  apply Relation.compileStrongInduction _ _ []
  intro x y xy _ _ hx _ _ _
  exact proofSoundStep h axiomTruth e extra x y xy (hx 0)

#print axioms childTruthFromPrefix
#print axioms proofSoundFromAxioms
end L2Logic.CodedOmega.Literal.L2Transfer

import ParameterFreeReadersCoding.WitnessOraclePack
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders Aperture.Bridge
open PRSource (graphAtom)
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives hyp theoremIn andIntro andLeft andRight orLeft orRight orElim contradiction)
variable {B : Bank}

theorem instSliceFamily (Q : Formula) (tag x : NTerm) (ρ : Nat→NTerm) :
    inst (slice (packFamily Q) tag) x ρ=sliceIn Q (tag.subst ρ) x ρ := by
  unfold slice inst
  simp only [Formula.subst,graphAtom,List.map_cons,List.map_nil,Formula.subst_comp,renameShiftSub]
  let σ : Nat→NTerm := fun | 0=>x | j+1=>ρ j
  have hTag : (tag.rename Nat.succ).subst σ=tag.subst ρ := by
    rw [NTerm.rename_subst]
    rfl
  have hEnv : (fun n=>(match n with | 0=>NTerm.var 0 | j+1=>env 2 j).subst (subLift σ))=
    (fun | 0=>NTerm.var 0 | j+1=>shiftAssignment ρ j) := by
    funext n; cases n with
    | zero=>rfl
    | succ n=>
      simp only [env,NTerm.subst]
      rw [show 2+n=n+1+1 by omega]
      rfl
  change Formula.ex (.conj (graphAtom pairIndexPR [((tag.rename Nat.succ).subst σ).rename Nat.succ,x.rename Nat.succ] (.var 0))
    ((packFamily Q).subst (fun n=>(match n with | 0=>NTerm.var 0 | j+1=>env 2 j).subst (subLift σ))))=_
  rw [hTag,hEnv]
  change Formula.ex (.conj (graphAtom pairIndexPR [(tag.subst ρ).rename Nat.succ,x.rename Nat.succ] (.var 0))
    (inst (packFamily Q) (.var 0) (shiftAssignment ρ)))=_
  rw [instFamily]
  rfl

theorem columnBodyInst (A K F : Formula) (tag x : NTerm) (ρ : Nat→NTerm) :
    inst2 (columnBody A K F) x tag ρ=
    .disj (.conj (.arith eqSymbol [tag,.num 0] true) (inst A x ρ))
      (.disj (.conj (.arith eqSymbol [tag,.num 1] true) (inst K x ρ))
        (.conj (.arith eqSymbol [tag,.num 2] true) (inst F x ρ))) := by
  unfold columnBody inst2 shiftPred paramSubst
  simp only [Formula.subst,List.map_cons,List.map_nil,Formula.subst_comp]
  let σ : Nat→NTerm := fun | 0=>x | 1=>tag | i+2=>ρ i
  have h : (fun n=>(subLift (fun n=>.var (n+1)) n).subst σ)=
      (fun | 0=>x | i+1=>ρ i) := by
    funext n
    cases n with | zero=>rfl | succ n=>rfl
  change Formula.disj (.conj (.arith eqSymbol [tag,.num 0] true) (A.subst (fun n=>(subLift (fun n=>.var (n+1)) n).subst σ)))
    (.disj (.conj (.arith eqSymbol [tag,.num 1] true) (K.subst (fun n=>(subLift (fun n=>.var (n+1)) n).subst σ)))
      (.conj (.arith eqSymbol [tag,.num 2] true) (F.subst (fun n=>(subLift (fun n=>.var (n+1)) n).subst σ))))=_
  rw [h]
  rfl

def InstEquiv (B : Bank) (truth : Nat→List Nat→Bool) (A C : Formula) : Type :=
  InstImp B truth A C × InstImp B truth C A

def instEquivRefl {truth : Nat→List Nat→Bool} (A : Formula) : InstEquiv B truth A A :=
  ⟨instImpRefl _,instImpRefl _⟩

def instEquivTrans {truth : Nat→List Nat→Bool} {A C E : Formula}
    (d : InstEquiv B truth A C) (e : InstEquiv B truth C E) : InstEquiv B truth A E :=
  ⟨fun v ρ=>impliesTrans (d.1 v ρ) (e.1 v ρ), fun v ρ=>impliesTrans (e.2 v ρ) (d.2 v ρ)⟩

def instEquivParam {truth : Nat→List Nat→Bool} {A C : Formula} (d : InstEquiv B truth A C) (σ : Nat→NTerm) :
    InstEquiv B truth (paramSubst A σ) (paramSubst C σ) := by
  constructor <;> intro v ρ <;> rw [inst_param,inst_param]
  · exact d.1 _ _
  · exact d.2 _ _

/-- A column is recovered from the actual tagged pair encoding.
Both directions are finite source proofs for arbitrary formula fields. -/
def sliceFamilyEquiv (history : PR 2) (p : PR 3) (Q : Formula) (tag : NTerm) :
    InstEquiv B (runtimeTruth history p) (slice (packFamily Q) tag)
      (Q.subst (fun | 0=>.var 0 | 1=>tag.rename Nat.succ | i+2=>.var (i+1))) := by
  have h (x : NTerm) (ρ : Nat→NTerm) :
      inst (Q.subst (fun | 0=>.var 0 | 1=>tag.rename Nat.succ | i+2=>.var (i+1))) x ρ=
      inst2 Q x (tag.subst ρ) ρ := by
    unfold inst inst2
    rw [Formula.subst_comp]
    congr 1
    funext i
    cases i with
    | zero=>rfl
    | succ i=>
      cases i with
      | zero=>rw [NTerm.rename_subst]; rfl
      | succ i=>rfl
  constructor <;> intro x ρ <;> rw [instSliceFamily,h]
  · exact sliceElim history p Q _ _ _
  · exact sliceIntro history p Q _ _ _

theorem instColumnTemplate (A K F : Formula) (tag : Nat) (x : NTerm) (ρ : Nat→NTerm) :
    inst ((columnBody A K F).subst (fun | 0=>.var 0 | 1=>.num tag | i+2=>.var (i+1))) x ρ=
    inst2 (columnBody A K F) x (.num tag) ρ := by
  unfold inst inst2
  rw [Formula.subst_comp]
  congr 1
  funext i
  cases i with
  | zero=>rfl
  | succ i=>cases i <;> rfl

def columnChosen (A K F : Formula) (tag : Nat) : Formula :=
  if tag=0 then A else if tag=1 then K else F

noncomputable def columnEquiv (history : PR 2) (p : PR 3) (A K F : Formula) (tag : Nat) (ht : tag<3) :
    InstEquiv B (runtimeTruth history p) (slice (packColumns A K F) (.num tag))
      (columnChosen A K F tag) := by
  let Q:=columnBody A K F
  apply instEquivTrans (sliceFamilyEquiv history p Q (.num tag))
  have e (x : NTerm) (ρ : Nat→NTerm) :
      inst (Q.subst (fun | 0=>.var 0 | 1=>(NTerm.num tag).rename Nat.succ | i+2=>.var (i+1))) x ρ =
      .disj (.conj (.arith eqSymbol [.num tag,.num 0] true) (inst A x ρ))
        (.disj (.conj (.arith eqSymbol [.num tag,.num 1] true) (inst K x ρ))
          (.conj (.arith eqSymbol [.num tag,.num 2] true) (inst F x ρ))) := by
    change inst ((columnBody A K F).subst (fun | 0=>.var 0 | 1=>.num tag | i+2=>.var (i+1))) x ρ=_
    rw [instColumnTemplate,columnBodyInst]
  have pos (i : Nat) (Γ : Sequent) (he : tag=i) :
      Derives B (runtimeTruth history p) Γ (.arith eqSymbol [.num tag,.num i] true) :=
    theoremIn (.arithmetic eqSymbol [.num tag,.num i] true (fun _=>(truthEq _ _ _ _).mpr he))
  have neg (i : Nat) (Γ : Sequent) (he : tag≠i) :
      Derives B (runtimeTruth history p) Γ (.arith eqSymbol [.num tag,.num i] false) := by
    apply theoremIn
    apply StandardProof.arithmetic
    intro env
    change runtimeTruth history p eqSymbol [tag,i]=false
    cases h : runtimeTruth history p eqSymbol [tag,i] with
    | false=>rfl
    | true=>exact False.elim (he ((truthEq _ _ _ _).mp h))
  constructor
  · intro x ρ
    rw [e]
    apply orElim (hyp List.mem_cons_self)
    · by_cases he : tag=0
      · simp [columnChosen,he]
        exact andRight (hyp List.mem_cons_self)
      · exact contradiction (andLeft (hyp List.mem_cons_self)) (neg 0 _ he)
    · apply orElim (hyp List.mem_cons_self)
      · by_cases he : tag=1
        · simp [columnChosen,he]
          exact andRight (hyp List.mem_cons_self)
        · exact contradiction (andLeft (hyp List.mem_cons_self)) (neg 1 _ he)
      · by_cases he : tag=2
        · simp [columnChosen,he]
          exact andRight (hyp List.mem_cons_self)
        · exact contradiction (andLeft (hyp List.mem_cons_self)) (neg 2 _ he)
  · intro x ρ
    rw [e]
    by_cases he : tag=0
    · simp [columnChosen,he]
      exact orLeft (andIntro (by simpa [he] using pos 0 _ he) (hyp List.mem_cons_self))
    · by_cases he' : tag=1
      · simp [columnChosen,he']
        exact orRight (orLeft (andIntro (by simpa [he'] using pos 1 _ he') (hyp List.mem_cons_self)))
      · have h2 : tag=2 := by omega
        simp [columnChosen,h2]
        exact orRight (orRight (andIntro (by simpa [h2] using pos 2 _ h2) (hyp List.mem_cons_self)))

#print axioms instSliceFamily
#print axioms columnEquiv
end ParameterFreeReaders.Buchholz.ID.Candidates

import OrdinalAnalysisAdaptersBuchholzPi11Proof436.FixedCutTheorem
import ParameterFreeReadersCoding.RNProgramTools

/-! Literal induction on an arbitrary arithmetically specified
restriction of a verified finite cut, using the actual trace. -/
set_option autoImplicit false
namespace ParameterFreeReaders.ObjectID.Named
open L2Logic.L2 L2Logic.ACA0.Context
open ParameterFreeReaders.ObjectID.PRAModel

def NoBank (m : Nat) : Formula→Prop
  | .atom i _ => i<4 ∨ rowSymbol m≤i
  | .bot => True
  | .imp p q => NoBank m p ∧ NoBank m q
  | .all p => NoBank m p

theorem noBankRename (m : Nat) (p : Formula) (r : Nat→Nat) :
    NoBank m p→NoBank m (p.rename r) := by
  induction p generalizing r <;> simp_all [NoBank,Formula.rename]

theorem noBankConj {m : Nat} {p q : Formula} (hp : NoBank m p) (hq : NoBank m q) :
    NoBank m (p.conj q) := by
  exact ⟨⟨hp,⟨hq,True.intro⟩⟩,True.intro⟩

theorem noBankTI {m : Nat} {D P : Formula} (hD : NoBank m D) (hP : NoBank m P) :
    NoBank m (transfinite D orderTemplate P) :=
  ⟨⟨hD,⟨⟨Or.inl (by decide),⟨noBankRename _ _ _ hD,noBankRename _ _ _ hP⟩⟩,hP⟩⟩,hD,hP⟩

theorem Tr.noBankSet {e p P} (h : Tr actualAtoms e p P) (m : Nat)
    (ha : NoBank m p) : ∀ i<m,i+1∉P.freeSetVars := by
  induction h with
  | atom =>
    intro i hi hm
    obtain ⟨j,hj,hX⟩:=atomSetName actualOther _ _ _ hm
    change _ < 4 ∨ rowSymbol m≤_ at ha
    unfold rowSymbol at ha
    omega
  | bot => simp [Form.freeSetVars]
  | imp h k ih jh =>
    intro i hi hmem
    rcases List.mem_append.mp hmem with hmem|hmem
    · exact ih ha.1 i hi hmem
    · exact jh ha.2 i hi hmem
  | all h k l ih => exact ih ha

def restrictedCutProgram (m k : Nat) (hm : 0<m) (S P : Formula) :
    RowProgram m (transfinite ((finiteCutFormula m k).conj S) orderTemplate P) :=
  RowProgram.restrict m ((finiteCutFormula m k).conj S) (finiteCutFormula m k) orderTemplate P
    (RowProgram.conjLeftSub m (finiteCutFormula m k) S)
    (finiteCutTIProgram m k hm (.imp ((finiteCutFormula m k).conj S) P))

theorem restrictedCutReady (m k : Nat) (hm : 0<m) (S P : Formula) :
    readyProgram (restrictedCutProgram m k hm S P) := by
  unfold restrictedCutProgram
  apply readyRestrict
  · exact readyConjLeft _ _ _
  · exact readyFiniteCut _ _ _ _

theorem readyDischarge {m p} (d : ProofTrace m p) (h : readyTrace d) {Q : F}
    (hq : Tr actualAtoms [] p Q) (hh : NoBank m p) : L2Logic.Pi11CA0.Derives Q := by
  apply finiteTraceDischarge d _ hq (hq.noBankSet m hh)
  intro a ha
  apply arithmeticReadyDerives allAtomBridge
  have hn := (List.mem_filter.mp ha).1
  unfold ProofTrace.numericLeaves at hn
  obtain ⟨b,hb,he⟩:=List.mem_filterMap.mp hn
  have hr:=readyTraceLeaves d h b hb
  obtain ⟨p,b⟩:=b
  cases b <;> simp [numericLeaf] at he
  rename_i c
  subst c
  exact hr

theorem finiteCutRestrictedDerives (m k : Nat) (hm : 0<m) (S P : Formula)
    (hs : NoBank m S) (hp : NoBank m P) :
    L2Logic.Pi11CA0.Derives
      (canonical actualAtoms [] [] (transfinite ((finiteCutFormula m k).conj S) orderTemplate P)) := by
  apply readyDischarge (restrictedCutProgram m k hm S P).trace (restrictedCutReady m k hm S P)
  · exact (canonicalSpec _ _ _ _ (by simp)).1
  · apply noBankTI _ hp
    apply noBankConj _ hs
    exact noBankConj (Or.inl (by decide)) (Or.inl (by decide))

/-- A single closed literal second-order sentence asserting TI on every
set restriction of the actual finite cut. No restricted carrier axioms. -/
def finiteCutAllSubsetsFormula (m k : Nat) : F :=
  .all1 (m+1) (.all1 (m+2)
    (canonical actualAtoms [] [] (transfinite
      ((finiteCutFormula m k).conj (rowAtom m (.var 0))) orderTemplate (rowAtom (m+1) (.var 0)))))

theorem finiteCutAllSubsetsDerives (m k : Nat) (hm : 0<m) :
    L2Logic.Pi11CA0.Derives (finiteCutAllSubsetsFormula m k) := by
  apply L2Logic.ACA0.Derives.gen1
  apply L2Logic.ACA0.Derives.gen1
  apply finiteCutRestrictedDerives _ _ hm
  · exact Or.inr (Nat.le_refl _)
  · exact Or.inr (by unfold rowSymbol; omega)

#print axioms finiteCutRestrictedDerives
#print axioms finiteCutAllSubsetsDerives
end ParameterFreeReaders.ObjectID.Named

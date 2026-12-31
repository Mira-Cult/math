import ParameterFreeReadersCoding.RecLoopInduction
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives hyp weaken theoremIn)
open ParameterFreeReaders.Numeric Aperture.Bridge Aperture.KB
open PRSource
variable {B : Bank}

/-- Reusable ordered data roster for actual contextual proofs; no
extraction of a Type witness from a propositional disjunction. -/
inductive DerivationRoster (B : Bank) (truth : Nat→List Nat→Bool) (Γ : Sequent) : Sequent → Type where
  | nil : DerivationRoster B truth Γ []
  | cons {p ps} : Derives B truth Γ p → DerivationRoster B truth Γ ps → DerivationRoster B truth Γ (p::ps)

def DerivationRoster.get {truth : Nat→List Nat→Bool} {Γ ps : Sequent}
    (r : DerivationRoster B truth Γ ps) (q : Formula) (h : q∈ps) : Derives B truth Γ q :=
  match r with
  | .nil => False.elim (List.not_mem_nil h)
  | @DerivationRoster.cons _ _ _ p ps d ds =>
    if he : q=p then he ▸ d else ds.get q ((List.mem_cons.mp h).resolve_left he)

def useRoster {truth : Nat→List Nat→Bool} {Γ ps : Sequent} {q : Formula}
    (d : StandardProof B truth (q::ps.map Formula.neg)) (r : DerivationRoster B truth Γ ps) :
    Derives B truth Γ q := useSequent ps d r.get

def recSGoodCore (history : PR 2) (p : PR 3) (i : Nat) (A : Formula)
    (n z k b : NTerm) (ρ : Nat→NTerm)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) :
    Derives B (runtimeTruth history p)
      [inst A z ρ,inst (good (codedRuntimeSymbols i) A) k ρ,graphAtom recSFrame [n,z,k] b]
      (inst (good (codedRuntimeSymbols i) (stepCandidate (codedRuntimeSymbols i) A)) b ρ) := by
  let s := codedRuntimeSymbols i
  apply goodIntro s (stepCandidate s A) b ρ
  simp only [List.map_cons,List.map_nil,instRename,graphRename]
  let n' := n.rename Nat.succ
  let z' := z.rename Nat.succ
  let k' := k.rename Nat.succ
  let b' := b.rename Nat.succ
  let ρ' := shiftAssignment ρ
  let G := graphAtom recSFrame [n',z',k'] b'
  let Γ := [inst (stepCandidate s A) (.var 0) ρ',inst A z' ρ',inst (good s A) k' ρ',G]
  change Derives B (runtimeTruth history p) Γ (retOK s (.var 0) b')
  have d := loopElim (B:=B) (truth:=runtimeTruth history p) i A (.num 0) n' z' (.var 0) k' ρ' Γ
    (theoremIn (loopAllProof history p i A ρ' hB hi n')) (hyp (by simp [Γ]))
    (hyp (by simp [Γ,s])) (hyp (by simp [Γ,s]))
  apply useBack [G] (recSBack history p i hB hi (.var 0) n' z' k' b') d
  intro g hg
  rcases List.mem_singleton.mp hg with rfl
  exact hyp (by simp [Γ])

def recZGoodCore (history : PR 2) (p : PR 3) (i st : Nat) (A : Formula)
    (n e k r : NTerm) (ρ : Nat→NTerm)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) :
    Derives B (runtimeTruth history p)
      [comp (codedRuntimeSymbols i) (stepCandidate (codedRuntimeSymbols i) A) (.num st) e ρ,
        inst (good (codedRuntimeSymbols i) A) k ρ,graphAtom recZFrame [n,.num st,e,k] r]
      (inst (good (codedRuntimeSymbols i) A) r ρ) := by
  let s := codedRuntimeSymbols i
  apply goodIntro s A r ρ
  simp only [List.map_cons,List.map_nil,instRename,compRename,graphRename]
  let n' := n.rename Nat.succ
  let e' := e.rename Nat.succ
  let k' := k.rename Nat.succ
  let r' := r.rename Nat.succ
  let ρ' := shiftAssignment ρ
  let G := graphAtom recZFrame [n',.num st,e',k'] r'
  let Γ := [inst A (.var 0) ρ',comp s (stepCandidate s A) (.num st) e' ρ',
    inst (good s A) k' ρ',G]
  change Derives B (runtimeTruth history p) Γ (retOK s (.var 0) r')
  apply withGraph (runtimeParity history p) recSFrame [n',.var 0,k'] rfl
  simp only [Γ,List.map_cons,List.map_nil,instRename,compRename,graphRename,graphBody,retOK_rename]
  let n'' := n'.rename Nat.succ
  let e'' := e'.rename Nat.succ
  let k'' := k'.rename Nat.succ
  let r'' := r'.rename Nat.succ
  let ρ'' := shiftAssignment ρ'
  let Gs := graphAtom recSFrame [n'',.var 1,k''] (.var 0)
  let Gz := graphAtom recZFrame [n'',.num st,e'',k''] r''
  let Γ' := [Gs,inst A (.var 1) ρ'',comp s (stepCandidate s A) (.num st) e'' ρ'',
    inst (good s A) k'' ρ'',Gz]
  change Derives B (runtimeTruth history p) Γ' (retOK s (.var 1) r'')
  have g : Derives B (runtimeTruth history p) Γ' (inst (good s (stepCandidate s A)) (.var 0) ρ'') :=
    useRoster (recSGoodCore history p i A n'' (.var 1) k'' (.var 0) ρ'' hB hi)
      (.cons (hyp (by simp [Γ'])) (.cons (hyp (by simp [Γ',s])) (.cons (hyp (by simp [Γ',Gs])) .nil)))
  have d := compElim s (stepCandidate s A) (.num st) e'' (.var 0) ρ'' Γ' (hyp (by simp [Γ'])) g
  apply useBack [Gz,Gs] (recZBack history p i st hB hi (.var 1) n'' e'' k'' r'' (.var 0)) d
  intro q hq
  apply hyp
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl <;> simp [Γ',Gz,Gs]

/-- The arbitrary candidate numeral value has an actual numerical
payload determined by the primitive recursive field extractor. Its
constructor graph follows from numeral shape and that payload graph. -/
def numeralPayload : PR 1 := field 1 (.proj 0)
def numeralPayloadGraph (history : PR 2) (p : PR 3) (v n : NTerm) :
    Derives B (runtimeTruth history p)
      [.arith 1 [v] true,graphAtom numeralPayload [v] n] (graphAtom numeralPR [n] v) := by
  change StandardProof B (runtimeTruth history p) [graphAtom numeralPR [n] v,
    .arith 1 [v] false,(graphAtom numeralPayload [v] n).neg]
  apply StandardProof.arithmeticClause
  · intro a ha
    simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl <;> trivial
  · intro env
    cases hn : runtimeTruth history p 1 [v.eval env]
    · exact ⟨1,[v],false,List.mem_cons_of_mem _ List.mem_cons_self,hn⟩
    · cases hg : runtimeTruth history p (graphSymbol numeralPayload) [n.eval env,v.eval env]
      · exact ⟨graphSymbol numeralPayload,[n,v],false,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),hg⟩
      · have hshape := (truthNumeral history p _).mp hn
        have hnum := (runtimeParity history p numeralPayload _ [_] rfl).mp hg
        change n.eval env=(field 1 (.proj 0 : PR 1)).eval (cons (v.eval env) Fin.elim0) at hnum
        rw [fieldEval] at hnum
        refine ⟨graphSymbol numeralPR,[v,n],true,List.mem_cons_self,?_⟩
        apply (runtimeParity history p numeralPR _ [_] rfl).mpr
        rw [numeralPR,constructorExact 0 1 [n.eval env] rfl]
        rw [hnum]
        exact hshape

def recNGoodCore (history : PR 2) (p : PR 3) (i zz st : Nat) (A : Formula)
    (e k q : NTerm) (ρ : Nat→NTerm)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) :
    Derives B (runtimeTruth history p)
      [comp (codedRuntimeSymbols i) A (.num zz) e ρ,
       comp (codedRuntimeSymbols i) (stepCandidate (codedRuntimeSymbols i) A) (.num st) e ρ,
       inst (good (codedRuntimeSymbols i) A) k ρ,graphAtom recNFrame [.num zz,.num st,e,k] q]
      (inst (good (codedRuntimeSymbols i) (recNumeralPred (codedRuntimeSymbols i))) q ρ) := by
  let s := codedRuntimeSymbols i
  apply goodIntro s (recNumeralPred s) q ρ
  simp only [List.map_cons,List.map_nil,instRename,compRename,graphRename]
  let e' := e.rename Nat.succ
  let k' := k.rename Nat.succ
  let q' := q.rename Nat.succ
  let ρ' := shiftAssignment ρ
  let G := graphAtom recNFrame [.num zz,.num st,e',k'] q'
  let Γ := [.arith 1 [.var 0] true,comp s A (.num zz) e' ρ',
    comp s (stepCandidate s A) (.num st) e' ρ',inst (good s A) k' ρ',G]
  change Derives B (runtimeTruth history p) Γ (retOK s (.var 0) q')
  apply withGraph (runtimeParity history p) numeralPayload [.var 0] rfl
  simp only [Γ,List.map_cons,List.map_nil,compRename,instRename,graphRename,graphBody,retOK_rename]
  let e'' := e'.rename Nat.succ
  let k'' := k'.rename Nat.succ
  let q'' := q'.rename Nat.succ
  let ρ'' := shiftAssignment ρ'
  let Gn := graphAtom numeralPayload [.var 1] (.var 0)
  let Gq := graphAtom recNFrame [.num zz,.num st,e'',k''] q''
  let Γ' := [Gn,.arith 1 [.var 1] true,comp s A (.num zz) e'' ρ'',
    comp s (stepCandidate s A) (.num st) e'' ρ'',inst (good s A) k'' ρ'',Gq]
  change Derives B (runtimeTruth history p) Γ' (retOK s (.var 1) q'')
  apply withGraph (runtimeParity history p) recZFrame [.var 0,.num st,e'',k''] rfl
  simp only [Γ',List.map_cons,List.map_nil,compRename,instRename,graphRename,graphBody,retOK_rename]
  let e''' := e''.rename Nat.succ
  let k''' := k''.rename Nat.succ
  let q''' := q''.rename Nat.succ
  let ρ''' := shiftAssignment ρ''
  let Gr := graphAtom recZFrame [.var 1,.num st,e''',k'''] (.var 0)
  let Gn' := graphAtom numeralPayload [.var 2] (.var 1)
  let Gq' := graphAtom recNFrame [.num zz,.num st,e''',k'''] q'''
  let Γ'' := [Gr,Gn',.arith 1 [.var 2] true,comp s A (.num zz) e''' ρ''',
    comp s (stepCandidate s A) (.num st) e''' ρ''',inst (good s A) k''' ρ''',Gq']
  change Derives B (runtimeTruth history p) Γ'' (retOK s (.var 2) q''')
  let N := graphAtom numeralPR [.var 1] (.var 2)
  have hn : Derives B (runtimeTruth history p) Γ'' N :=
    weaken (by simp [Sequent.Sub,Γ'',Gn']) (numeralPayloadGraph history p (.var 2) (.var 1))
  have g := useRoster (recZGoodCore (B:=B) history p i st A (.var 1) e''' k''' (.var 0) ρ''' hB hi)
    (Γ:=Γ'') (.cons (hyp (by simp [Γ'',s])) (.cons (hyp (by simp [Γ'',s])) (.cons (hyp (by simp [Γ'',Gr])) .nil)))
  have d := compElim s A (.num zz) e''' (.var 0) ρ''' Γ''
    (hyp (by simp [Γ''])) g
  apply useBack [Gq',N,Gr] (recNBack history p i zz st hB hi (.var 2) (.var 1) e''' k''' q''' (.var 0)) d
  intro a ha
  simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
  by_cases he : a=N
  · subst a; exact hn
  · apply hyp
    rcases ha with rfl|rfl|rfl
    · simp [Γ'',Gq']
    · exact False.elim (he rfl)
    · simp [Γ'',Gr]

#print axioms recSGoodCore
#print axioms recZGoodCore
#print axioms numeralPayloadGraph
#print axioms recNGoodCore
end ParameterFreeReaders.Buchholz.ID.Candidates

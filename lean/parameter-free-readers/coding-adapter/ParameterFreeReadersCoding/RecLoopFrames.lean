import ParameterFreeReadersCoding.RecLoopFormula
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives hyp weaken)
open Aperture.Bridge Aperture.KB
open PRSource
variable {B : Bank}

def recNextGoodCore (history : PR 2) (p : PR 3) (i : Nat) (A : Formula)
    (j n f k b : NTerm) (ρ : Nat→NTerm)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) :
    Derives B (runtimeTruth history p)
      [loopAll i A n ρ,inst (stepCandidate (codedRuntimeSymbols i) A) f ρ,
       inst (good (codedRuntimeSymbols i) A) k ρ,graphAtom recNextFrame [j,n,f,k] b]
      (inst (good (codedRuntimeSymbols i) A) b ρ) := by
  let s := codedRuntimeSymbols i
  apply goodIntro s A b ρ
  simp only [List.map_cons,List.map_nil,loopAllRename,instRename,graphRename]
  let j' := j.rename Nat.succ
  let n' := n.rename Nat.succ
  let f' := f.rename Nat.succ
  let k' := k.rename Nat.succ
  let b' := b.rename Nat.succ
  let ρ' := shiftAssignment ρ
  let G := graphAtom recNextFrame [j',n',f',k'] b'
  let Γ := [inst A (.var 0) ρ',loopAll i A n' ρ',inst (stepCandidate s A) f' ρ',
    inst (good s A) k' ρ',G]
  change Derives B (runtimeTruth history p) Γ (retOK s (.var 0) b')
  have d := loopElim (B:=B) (truth:=runtimeTruth history p) i A j'.succ n' (.var 0) f' k' ρ' Γ
    (hyp (by simp [Γ,s,G])) (hyp (by simp [Γ,s,G])) (hyp (by simp [Γ,s,G])) (hyp (by simp [Γ,s,G]))
  apply useBack [G] (recNextBack history p i hB hi (.var 0) j' n' f' k' b') d
  intro g hg
  rcases List.mem_singleton.mp hg with rfl
  exact hyp (by simp [Γ,s,G])

def recNextGood (history : PR 2) (p : PR 3) (i : Nat) (A : Formula)
    (j n f k b : NTerm) (ρ : Nat→NTerm)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) (Γ : Sequent)
    (d : Derives B (runtimeTruth history p) Γ (loopAll i A n ρ))
    (hf : Derives B (runtimeTruth history p) Γ (inst (stepCandidate (codedRuntimeSymbols i) A) f ρ))
    (hk : Derives B (runtimeTruth history p) Γ (inst (good (codedRuntimeSymbols i) A) k ρ))
    (hb : Derives B (runtimeTruth history p) Γ (graphAtom recNextFrame [j,n,f,k] b)) :
    Derives B (runtimeTruth history p) Γ (inst (good (codedRuntimeSymbols i) A) b ρ) := by
  apply useSequent _ (recNextGoodCore history p i A j n f k b ρ hB hi)
  intro g hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  by_cases h₁ : g=loopAll i A n ρ
  · subst g; exact d
  · by_cases h₂ : g=inst (stepCandidate (codedRuntimeSymbols i) A) f ρ
    · subst g; exact hf
    · by_cases h₃ : g=inst (good (codedRuntimeSymbols i) A) k ρ
      · subst g; exact hk
      · have e := ((hg.resolve_left h₁).resolve_left h₂).resolve_left h₃
        subst g; exact hb

def recAtGoodCore (history : PR 2) (p : PR 3) (i : Nat) (A : Formula)
    (j n z f k a : NTerm) (ρ : Nat→NTerm)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) :
    Derives B (runtimeTruth history p)
      [loopAll i A n ρ,inst A z ρ,inst (stepCandidate (codedRuntimeSymbols i) A) f ρ,
       inst (good (codedRuntimeSymbols i) A) k ρ,graphAtom recAtFrame [j,n,z,f,k] a]
      (inst (good (codedRuntimeSymbols i) (arrow (codedRuntimeSymbols i) A A)) a ρ) := by
  let s := codedRuntimeSymbols i
  apply goodIntro s (arrow s A A) a ρ
  simp only [List.map_cons,List.map_nil,loopAllRename,instRename,graphRename]
  let j' := j.rename Nat.succ
  let n' := n.rename Nat.succ
  let z' := z.rename Nat.succ
  let f' := f.rename Nat.succ
  let k' := k.rename Nat.succ
  let a' := a.rename Nat.succ
  let ρ' := shiftAssignment ρ
  let G := graphAtom recAtFrame [j',n',z',f',k'] a'
  let Γ := [inst (arrow s A A) (.var 0) ρ',loopAll i A n' ρ',inst A z' ρ',
    inst (stepCandidate s A) f' ρ',inst (good s A) k' ρ',G]
  change Derives B (runtimeTruth history p) Γ (retOK s (.var 0) a')
  apply withGraph (runtimeParity history p) recNextFrame [j',n',f',k'] rfl
  simp only [Γ,List.map_cons,List.map_nil,loopAllRename,instRename,graphRename,graphBody,retOK_rename]
  let j'' := j'.rename Nat.succ
  let n'' := n'.rename Nat.succ
  let z'' := z'.rename Nat.succ
  let f'' := f'.rename Nat.succ
  let k'' := k'.rename Nat.succ
  let a'' := a'.rename Nat.succ
  let ρ'' := shiftAssignment ρ'
  let Gn := graphAtom recNextFrame [j'',n'',f'',k''] (.var 0)
  let Ga := graphAtom recAtFrame [j'',n'',z'',f'',k''] a''
  let Γ' := [Gn,inst (arrow s A A) (.var 1) ρ'',loopAll i A n'' ρ'',inst A z'' ρ'',
    inst (stepCandidate s A) f'' ρ'',inst (good s A) k'' ρ'',Ga]
  change Derives B (runtimeTruth history p) Γ' (retOK s (.var 1) a'')
  have gb := recNextGood history p i A j'' n'' f'' k'' (.var 0) ρ'' hB hi Γ'
    (hyp (by simp [Γ',s,Gn,Ga])) (hyp (by simp [Γ',s,Gn,Ga])) (hyp (by simp [Γ',s,Gn,Ga])) (hyp (by simp [Γ',s,Gn,Ga]))
  have hc := arrowElim s A A (.var 1) z'' (.var 0) ρ'' Γ'
    (hyp (by simp [Γ',s,Gn,Ga])) (hyp (by simp [Γ',s,Gn,Ga])) gb
  apply useBack [Ga,Gn] (recAtBack history p i hB hi (.var 1) j'' n'' z'' f'' k'' a'' (.var 0)) hc
  intro g hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  apply hyp
  rcases hg with rfl|rfl <;> simp [Γ',Ga,Gn]

def recAtGood (history : PR 2) (p : PR 3) (i : Nat) (A : Formula)
    (j n z f k a : NTerm) (ρ : Nat→NTerm)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) (Γ : Sequent)
    (d : Derives B (runtimeTruth history p) Γ (loopAll i A n ρ))
    (hz : Derives B (runtimeTruth history p) Γ (inst A z ρ))
    (hf : Derives B (runtimeTruth history p) Γ (inst (stepCandidate (codedRuntimeSymbols i) A) f ρ))
    (hk : Derives B (runtimeTruth history p) Γ (inst (good (codedRuntimeSymbols i) A) k ρ))
    (ha : Derives B (runtimeTruth history p) Γ (graphAtom recAtFrame [j,n,z,f,k] a)) :
    Derives B (runtimeTruth history p) Γ (inst (good (codedRuntimeSymbols i) (arrow (codedRuntimeSymbols i) A A)) a ρ) := by
  apply useSequent _ (recAtGoodCore history p i A j n z f k a ρ hB hi)
  intro g hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  by_cases h₁ : g=loopAll i A n ρ
  · subst g; exact d
  · by_cases h₂ : g=inst A z ρ
    · subst g; exact hz
    · by_cases h₃ : g=inst (stepCandidate (codedRuntimeSymbols i) A) f ρ
      · subst g; exact hf
      · by_cases h₄ : g=inst (good (codedRuntimeSymbols i) A) k ρ
        · subst g; exact hk
        · have e := (((hg.resolve_left h₁).resolve_left h₂).resolve_left h₃).resolve_left h₄
          subst g; exact ha

def numeralGraphCandidate (history : PR 2) (p : PR 3) (i : Nat) (j v : NTerm) (ρ : Nat→NTerm) :
    Derives B (runtimeTruth history p) [graphAtom numeralPR [j] v]
      (inst (recNumeralPred (codedRuntimeSymbols i)) v ρ) := by
  change StandardProof B (runtimeTruth history p)
    [.arith 1 [v] true,(graphAtom numeralPR [j] v).neg]
  apply StandardProof.arithmeticClause
  · intro a ha; simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl <;> trivial
  · intro env
    cases he : runtimeTruth history p (graphSymbol numeralPR) [v.eval env,j.eval env]
    · exact ⟨graphSymbol numeralPR,[v,j],false,by simp [graphAtom,Formula.neg],he⟩
    · refine ⟨1,[v],true,by simp,?_⟩
      apply (truthNumeral history p _).mpr
      have hv := (runtimeParity history p numeralPR (v.eval env) [j.eval env] rfl).mp he
      rw [numeralPR,constructorExact 0 1 [j.eval env] rfl] at hv
      simp [hv,unpack_pack]

def loopPointZero (history : PR 2) (p : PR 3) (i : Nat) (A : Formula)
    (j z f k : NTerm) (ρ : Nat→NTerm)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) :
    Derives B (runtimeTruth history p)
      [inst A z ρ,inst (stepCandidate (codedRuntimeSymbols i) A) f ρ,
        inst (good (codedRuntimeSymbols i) A) k ρ] (loopOK i j (.num 0) z f k) := by
  let s := codedRuntimeSymbols i
  let Γ := [inst A z ρ,inst (stepCandidate s A) f ρ,inst (good s A) k ρ]
  have d := goodElim (B:=B) (truth:=runtimeTruth history p) s A k z ρ Γ
    (hyp (by simp [Γ,s])) (hyp (by simp [Γ,s]))
  exact useBack [] (loopZeroBack history p i hB hi j z f k) d (by intro g h; contradiction)

def loopPointSucc (history : PR 2) (p : PR 3) (i : Nat) (A : Formula)
    (j n z f k : NTerm) (ρ : Nat→NTerm)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) :
    Derives B (runtimeTruth history p)
      [loopAll i A n ρ,inst A z ρ,inst (stepCandidate (codedRuntimeSymbols i) A) f ρ,
        inst (good (codedRuntimeSymbols i) A) k ρ] (loopOK i j n.succ z f k) := by
  let s := codedRuntimeSymbols i
  let Γ := [loopAll i A n ρ,inst A z ρ,inst (stepCandidate s A) f ρ,inst (good s A) k ρ]
  change Derives B (runtimeTruth history p) Γ (loopOK i j n.succ z f k)
  apply withGraph (runtimeParity history p) numeralPR [j] rfl
  simp only [Γ,List.map_cons,List.map_nil,loopAllRename,instRename,graphBody,loopOKRename]
  let j' := j.rename Nat.succ
  let n' := n.rename Nat.succ
  let z' := z.rename Nat.succ
  let f' := f.rename Nat.succ
  let k' := k.rename Nat.succ
  let ρ' := shiftAssignment ρ
  let G := graphAtom numeralPR [j'] (.var 0)
  let Γ' := [G,loopAll i A n' ρ',inst A z' ρ',inst (stepCandidate s A) f' ρ',inst (good s A) k' ρ']
  have hs : n.succ.rename Nat.succ=n'.succ := by cases n <;> rfl
  rw [hs]
  change Derives B (runtimeTruth history p) Γ' (loopOK i j' n'.succ z' f' k')
  apply withGraph (runtimeParity history p) recAtFrame [j',n',z',f',k'] rfl
  simp only [Γ',List.map_cons,List.map_nil,loopAllRename,instRename,graphBody,graphRename,loopOKRename]
  let j'' := j'.rename Nat.succ
  let n'' := n'.rename Nat.succ
  let z'' := z'.rename Nat.succ
  let f'' := f'.rename Nat.succ
  let k'' := k'.rename Nat.succ
  let ρ'' := shiftAssignment ρ'
  let Ga := graphAtom recAtFrame [j'',n'',z'',f'',k''] (.var 0)
  let Gv := graphAtom numeralPR [j''] (.var 1)
  let Γ'' := [Ga,Gv,loopAll i A n'' ρ'',inst A z'' ρ'',inst (stepCandidate s A) f'' ρ'',inst (good s A) k'' ρ'']
  have hs' : n'.succ.rename Nat.succ=n''.succ := by
    have H (u : NTerm) : u.succ.rename Nat.succ=(u.rename Nat.succ).succ := by cases u <;> rfl
    exact H n'
  rw [hs']
  change Derives B (runtimeTruth history p) Γ'' (loopOK i j'' n''.succ z'' f'' k'')
  have hv := weaken (B:=B) (truth:=runtimeTruth history p) (Δ:=Γ'')
    (by simp [Sequent.Sub,Γ'',Gv]) (numeralGraphCandidate history p i j'' (.var 1) ρ'')
  have ha := recAtGood history p i A j'' n'' z'' f'' k'' (.var 0) ρ'' hB hi Γ''
    (hyp (by simp [Γ'',s,Ga,Gv])) (hyp (by simp [Γ'',s,Ga,Gv])) (hyp (by simp [Γ'',s,Ga,Gv])) (hyp (by simp [Γ'',s,Ga,Gv])) (hyp (by simp [Γ'',s,Ga,Gv]))
  have d := arrowElim s (recNumeralPred s) (arrow s A A) f'' (.var 1) (.var 0) ρ'' Γ''
    (hyp (by simp [Γ'',stepCandidate])) hv ha
  apply useBack [Gv,Ga] (loopSuccBack history p i hB hi j'' n'' z'' f'' k'' (.var 1) (.var 0)) d
  intro g hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  apply hyp
  rcases hg with rfl|rfl <;> simp [Γ'',Ga,Gv]

#print axioms recNextGoodCore
#print axioms recAtGoodCore
#print axioms loopPointZero
#print axioms loopPointSucc
end ParameterFreeReaders.Buchholz.ID.Candidates

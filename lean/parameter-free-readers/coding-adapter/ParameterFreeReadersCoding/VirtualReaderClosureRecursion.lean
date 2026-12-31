import ParameterFreeReadersCoding.VirtualReaderClosureFunctions
import ParameterFreeReadersCoding.RecSourceTransitions
import ParameterFreeReadersCoding.RecLoopFrames
import ParameterFreeReadersCoding.RecLoopInduction
import ParameterFreeReadersCoding.RecEvalFrames
import ParameterFreeReadersCoding.RecCandidateRule
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.Candidates.Closure
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates

section
open ParameterFreeReaders.Numeric Aperture.Bridge Aperture.KB
open PRSource (graphAtom graphSymbol)
variable {B : Bank}
def recEvalBack (history : PR 2) (p : PR 3) (i n z s : Nat)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length) (e k q : NTerm) :
    StandardProof B (runtimeTruth history p)
      [(evalOK (codedRuntimeSymbols i) (.num n) e q).neg,
        evalOK (codedRuntimeSymbols i) (.num (pack [7,n,z,s])) e k,
        (graphAtom recNFrame [.num z,.num s,e,k] q).neg] := by
  change StandardProof B (runtimeTruth history p)
    ((graphOK i 11 [.num n,e,q]).neg::graphOK i 11 [.num (pack [7,n,z,s]),e,k]::
      [graphGuard recNFrame [.num z,.num s,e,k] q].map Guard.falseLit)
  apply backwardGraphGuarded i stepSymbol 11 11 _ _ _ hB hi
  intro env c d l hg h1 h2
  have hq := (constructorGuardExact history p 4 4 [.num z,.num s,e,k] rfl q env).mp (hg _ List.mem_cons_self)
  change q.eval env=pack [4,z,s,e.eval env,k.eval env] at hq
  change runtimeTruth history p 11 [pack [7,n,z,s],e.eval env,k.eval env,c]=true at h1
  change runtimeTruth history p 11 [n,e.eval env,q.eval env,d]=true
  rw [truthEval] at h1
  rw [truthStep,h1,recEvalRaw] at h2
  apply (truthEval _ _ _ _ _ _).mpr
  rw [hq]
  split at h2 <;> omega
def recNBack (history : PR 2) (p : PR 3) (i z s : Nat)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length)
    (v n e k q r : NTerm) :
    StandardProof B (runtimeTruth history p)
      [(evalOK (codedRuntimeSymbols i) (.num z) e r).neg,retOK (codedRuntimeSymbols i) v q,
        (graphAtom recNFrame [.num z,.num s,e,k] q).neg,
        (graphAtom numeralPR [n] v).neg,(graphAtom recZFrame [n,.num s,e,k] r).neg] := by
  change StandardProof B (runtimeTruth history p)
    ((graphOK i 11 [.num z,e,r]).neg::graphOK i 7 [v,q]::
      [graphGuard recNFrame [.num z,.num s,e,k] q,graphGuard numeralPR [n] v,
        graphGuard recZFrame [n,.num s,e,k] r].map Guard.falseLit)
  apply backwardGraphGuarded i stepSymbol 7 11 _ _ _ hB hi
  intro env c d l hg h1 h2
  have hq := (constructorGuardExact history p 4 4 [.num z,.num s,e,k] rfl q env).mp (hg _ List.mem_cons_self)
  have hv := (constructorGuardExact history p 0 1 [n] rfl v env).mp (hg _ (List.mem_cons_of_mem _ List.mem_cons_self))
  have hr := (constructorGuardExact history p 5 4 [n,.num s,e,k] rfl r env).mp (hg _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  change q.eval env=pack [4,z,s,e.eval env,k.eval env] at hq
  change v.eval env=pack [0,n.eval env] at hv
  change r.eval env=pack [5,n.eval env,s,e.eval env,k.eval env] at hr
  change runtimeTruth history p 7 [v.eval env,q.eval env,c]=true at h1
  change runtimeTruth history p 11 [z,e.eval env,r.eval env,d]=true
  rw [truthRet,hq,hv] at h1
  rw [truthStep,h1,recNRaw] at h2
  apply (truthEval _ _ _ _ _ _).mpr
  rw [hr]
  split at h2 <;> omega
def recZBack (history : PR 2) (p : PR 3) (i s : Nat)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length)
    (v n e k r b : NTerm) :
    StandardProof B (runtimeTruth history p)
      [(evalOK (codedRuntimeSymbols i) (.num s) e b).neg,retOK (codedRuntimeSymbols i) v r,
       (graphAtom recZFrame [n,.num s,e,k] r).neg,(graphAtom recSFrame [n,v,k] b).neg] := by
  change StandardProof B (runtimeTruth history p)
    ((graphOK i 11 [.num s,e,b]).neg::graphOK i 7 [v,r]::
      [graphGuard recZFrame [n,.num s,e,k] r,graphGuard recSFrame [n,v,k] b].map Guard.falseLit)
  apply backwardGraphGuarded i stepSymbol 7 11 _ _ _ hB hi
  intro env c d l hg h1 h2
  have hr := (constructorGuardExact history p 5 4 [n,.num s,e,k] rfl r env).mp (hg _ List.mem_cons_self)
  have hb := (constructorGuardExact history p 6 3 [n,v,k] rfl b env).mp (hg _ (List.mem_cons_of_mem _ List.mem_cons_self))
  change r.eval env=pack [5,n.eval env,s,e.eval env,k.eval env] at hr
  change b.eval env=pack [6,n.eval env,v.eval env,k.eval env] at hb
  change runtimeTruth history p 7 [v.eval env,r.eval env,c]=true at h1
  change runtimeTruth history p 11 [s,e.eval env,b.eval env,d]=true
  rw [truthRet,hr] at h1
  rw [truthStep,h1,recZRaw] at h2
  apply (truthEval _ _ _ _ _ _).mpr
  rw [hb]
  split at h2 <;> omega
def recSBack (history : PR 2) (p : PR 3) (i : Nat)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length)
    (f n z k b : NTerm) :
    StandardProof B (runtimeTruth history p)
      [(loopOK i (.num 0) n z f k).neg,retOK (codedRuntimeSymbols i) f b,
        (graphAtom recSFrame [n,z,k] b).neg] := by
  change StandardProof B (runtimeTruth history p)
    ((graphOK i 23 [.num 0,n,z,f,k]).neg::graphOK i 7 [f,b]::[graphGuard recSFrame [n,z,k] b].map Guard.falseLit)
  apply backwardGraphGuarded i stepSymbol 7 23 _ _ _ hB hi
  intro env c d l hg h1 h2
  have hb := (constructorGuardExact history p 6 3 [n,z,k] rfl b env).mp (hg _ List.mem_cons_self)
  change b.eval env=pack [6,n.eval env,z.eval env,k.eval env] at hb
  change runtimeTruth history p 7 [f.eval env,b.eval env,c]=true at h1
  change runtimeTruth history p 23 [0,n.eval env,z.eval env,f.eval env,k.eval env,d]=true
  rw [truthRet,hb] at h1
  rw [truthStep,h1,recSRaw] at h2
  apply (truthLoop _ _ _ _ _ _ _ _).mpr
  split at h2 <;> omega
def loopZeroBack (history : PR 2) (p : PR 3) (i : Nat)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length)
    (j z f k : NTerm) :
    StandardProof B (runtimeTruth history p)
      [(retOK (codedRuntimeSymbols i) z k).neg,loopOK i j (.num 0) z f k] := by
  change StandardProof B (runtimeTruth history p)
    [(graphOK i 7 [z,k]).neg, graphOK i 23 [j,.num 0,z,f,k]]
  apply backwardGraph i stepSymbol 23 7 _ _ hB hi
  intro env c d l h1 h2
  change runtimeTruth history p 23 [j.eval env,0,z.eval env,f.eval env,k.eval env,c]=true at h1
  change runtimeTruth history p 7 [z.eval env,k.eval env,d]=true
  rw [truthLoop] at h1
  rw [truthStep,h1,loopZeroRaw] at h2
  apply (truthRet _ _ _ _ _).mpr
  split at h2 <;> omega
def loopSuccBack (history : PR 2) (p : PR 3) (i : Nat)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length)
    (j n z f k v a : NTerm) :
    StandardProof B (runtimeTruth history p)
      [(callOK (codedRuntimeSymbols i) f v a).neg,loopOK i j n.succ z f k,
        (graphAtom numeralPR [j] v).neg,(graphAtom recAtFrame [j,n,z,f,k] a).neg] := by
  change StandardProof B (runtimeTruth history p)
    ((graphOK i 9 [f,v,a]).neg::graphOK i 23 [j,n.succ,z,f,k]::
      [graphGuard numeralPR [j] v,graphGuard recAtFrame [j,n,z,f,k] a].map Guard.falseLit)
  apply backwardGraphGuarded i stepSymbol 23 9 _ _ _ hB hi
  intro env c d l hg h1 h2
  have hv := (constructorGuardExact history p 0 1 [j] rfl v env).mp (hg _ List.mem_cons_self)
  have ha := (constructorGuardExact history p 7 5 [j,n,z,f,k] rfl a env).mp (hg _ (List.mem_cons_of_mem _ List.mem_cons_self))
  change v.eval env=pack [0,j.eval env] at hv
  change a.eval env=pack [7,j.eval env,n.eval env,z.eval env,f.eval env,k.eval env] at ha
  change runtimeTruth history p 23 [j.eval env,n.succ.eval env,z.eval env,f.eval env,k.eval env,c]=true at h1
  change runtimeTruth history p 9 [f.eval env,v.eval env,a.eval env,d]=true
  rw [truthLoop,NTerm.succ,NTerm.eval_add] at h1
  rw [truthStep,h1,loopSuccRaw] at h2
  apply (truthCall _ _ _ _ _ _).mpr
  rw [hv,ha]
  split at h2 <;> omega
def recAtBack (history : PR 2) (p : PR 3) (i : Nat)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length)
    (g j n z f k a b : NTerm) :
    StandardProof B (runtimeTruth history p)
      [(callOK (codedRuntimeSymbols i) g z b).neg,retOK (codedRuntimeSymbols i) g a,
       (graphAtom recAtFrame [j,n,z,f,k] a).neg,(graphAtom recNextFrame [j,n,f,k] b).neg] := by
  change StandardProof B (runtimeTruth history p)
    ((graphOK i 9 [g,z,b]).neg::graphOK i 7 [g,a]::
      [graphGuard recAtFrame [j,n,z,f,k] a,graphGuard recNextFrame [j,n,f,k] b].map Guard.falseLit)
  apply backwardGraphGuarded i stepSymbol 7 9 _ _ _ hB hi
  intro env c d l hg h1 h2
  have ha := (constructorGuardExact history p 7 5 [j,n,z,f,k] rfl a env).mp (hg _ List.mem_cons_self)
  have hb := (constructorGuardExact history p 8 4 [j,n,f,k] rfl b env).mp (hg _ (List.mem_cons_of_mem _ List.mem_cons_self))
  change a.eval env=pack [7,j.eval env,n.eval env,z.eval env,f.eval env,k.eval env] at ha
  change b.eval env=pack [8,j.eval env,n.eval env,f.eval env,k.eval env] at hb
  change runtimeTruth history p 7 [g.eval env,a.eval env,c]=true at h1
  change runtimeTruth history p 9 [g.eval env,z.eval env,b.eval env,d]=true
  rw [truthRet,ha] at h1
  rw [truthStep,h1,recAtRaw] at h2
  apply (truthCall _ _ _ _ _ _).mpr
  rw [hb]
  split at h2 <;> omega
def recNextBack (history : PR 2) (p : PR 3) (i : Nat)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length)
    (z j n f k b : NTerm) :
    StandardProof B (runtimeTruth history p)
      [(loopOK i j.succ n z f k).neg,retOK (codedRuntimeSymbols i) z b,
        (graphAtom recNextFrame [j,n,f,k] b).neg] := by
  change StandardProof B (runtimeTruth history p)
    ((graphOK i 23 [j.succ,n,z,f,k]).neg::graphOK i 7 [z,b]::[graphGuard recNextFrame [j,n,f,k] b].map Guard.falseLit)
  apply backwardGraphGuarded i stepSymbol 7 23 _ _ _ hB hi
  intro env c d l hg h1 h2
  have hb := (constructorGuardExact history p 8 4 [j,n,f,k] rfl b env).mp (hg _ List.mem_cons_self)
  change b.eval env=pack [8,j.eval env,n.eval env,f.eval env,k.eval env] at hb
  change runtimeTruth history p 7 [z.eval env,b.eval env,c]=true at h1
  change runtimeTruth history p 23 [j.succ.eval env,n.eval env,z.eval env,f.eval env,k.eval env,d]=true
  rw [truthRet,hb] at h1
  rw [truthStep,h1,recNextRaw] at h2
  apply (truthLoop _ _ _ _ _ _ _ _).mpr
  rw [NTerm.succ,NTerm.eval_add]
  split at h2 <;> omega
end


section
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives hyp weaken)
open Aperture.Bridge Aperture.KB
open PRSource
variable {B : Bank}
def recNextGoodCore (history : PR 2) (p : PR 3) (i : Nat) (A : Formula)
    (j n f k b : NTerm) (ρ : Nat→NTerm)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length) :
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
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length) (Γ : Sequent)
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
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length) :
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
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length) (Γ : Sequent)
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
def loopPointZero (history : PR 2) (p : PR 3) (i : Nat) (A : Formula)
    (j z f k : NTerm) (ρ : Nat→NTerm)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length) :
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
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length) :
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
end


section
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives hyp weaken)
open Aperture.Bridge Aperture.KB
open PRSource
variable {B : Bank}
def loopBase (history : PR 2) (p : PR 3) (i : Nat) (A : Formula) (ρ : Nat→NTerm)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length) :
    Derives B (runtimeTruth history p) [] (loopAll i A (.num 0) ρ) := by
  apply loopIntro
  let ρ' := shiftAssignment (shiftAssignment (shiftAssignment (shiftAssignment ρ)))
  exact weaken (by simp [Sequent.Sub,ρ']) (loopPointZero history p i A (.var 3) (.var 2) (.var 1) (.var 0) ρ' hB hi)
def loopStep (history : PR 2) (p : PR 3) (i : Nat) (A : Formula) (ρ : Nat→NTerm)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length) :
    Derives B (runtimeTruth history p) [loopAll i A (.var 0) ρ]
      (loopAll i A (NTerm.var 0).succ ρ) := by
  apply loopIntro
  simp only [List.map_cons,List.map_nil,loopAllRename]
  let ρ' := shiftAssignment (shiftAssignment (shiftAssignment (shiftAssignment ρ)))
  change Derives B (runtimeTruth history p)
    [inst (good (codedRuntimeSymbols i) A) (.var 0) ρ',inst (stepCandidate (codedRuntimeSymbols i) A) (.var 1) ρ',
      inst A (.var 2) ρ',loopAll i A (.var 4) ρ']
    (loopOK i (.var 3) (NTerm.var 4).succ (.var 2) (.var 1) (.var 0))
  exact weaken (by simp [Sequent.Sub]) (loopPointSucc history p i A (.var 3) (.var 4) (.var 2) (.var 1) (.var 0) ρ' hB hi)
def loopAllProof (history : PR 2) (p : PR 3) (i : Nat) (A : Formula) (ρ : Nat→NTerm)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length) (n : NTerm) :
    StandardProof B (runtimeTruth history p) [loopAll i A n ρ] := by
  rw [←loopTemplateAt i A ρ n]
  apply inductionTotal
  · rw [loopTemplateAt]
    exact loopBase history p i A ρ hB hi
  · rw [loopTemplateSucc]
    have d := loopStep history p i A (shiftAssignment ρ) hB hi
    exact .weaken (by simp [Sequent.Sub,loopTemplate]) d
end


section
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives hyp weaken theoremIn)
open ParameterFreeReaders.Numeric Aperture.Bridge Aperture.KB
open PRSource
variable {B : Bank}
def recSGoodCore (history : PR 2) (p : PR 3) (i : Nat) (A : Formula)
    (n z k b : NTerm) (ρ : Nat→NTerm)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length) :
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
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length) :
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
def recNGoodCore (history : PR 2) (p : PR 3) (i zz st : Nat) (A : Formula)
    (e k q : NTerm) (ρ : Nat→NTerm)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length) :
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
end


section
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives hyp weaken)
open Aperture.Bridge Aperture.KB
open PRSource
variable {B : Bank}
def recFundamentalCore (history : PR 2) (p : PR 3) (i n z st : Nat) (A : Formula)
    (e : NTerm) (ρ : Nat→NTerm)
    (hB : ConfigClosureRule B (runtimeTruth history p) i stepSymbol) (hi : i<B.operators.length) :
    Derives B (runtimeTruth history p)
      [comp (codedRuntimeSymbols i) (recNumeralPred (codedRuntimeSymbols i)) (.num n) e ρ,
       comp (codedRuntimeSymbols i) A (.num z) e ρ,
       comp (codedRuntimeSymbols i) (stepCandidate (codedRuntimeSymbols i) A) (.num st) e ρ]
      (comp (codedRuntimeSymbols i) A (.num (pack [7,n,z,st])) e ρ) := by
  let s := codedRuntimeSymbols i
  apply compIntro s A (.num (pack [7,n,z,st])) e ρ
  simp only [List.map_cons,List.map_nil,compRename]
  let e' := e.rename Nat.succ
  let ρ' := shiftAssignment ρ
  let Γ := [inst (good s A) (.var 0) ρ',
    comp s (recNumeralPred s) (.num n) e' ρ',comp s A (.num z) e' ρ',
    comp s (stepCandidate s A) (.num st) e' ρ']
  change Derives B (runtimeTruth history p) Γ (evalOK s (.num (pack [7,n,z,st])) e' (.var 0))
  apply withGraph (runtimeParity history p) recNFrame [.num z,.num st,e',.var 0] rfl
  simp only [Γ,List.map_cons,List.map_nil,instRename,compRename,graphBody,evalOK_rename]
  let e'' := e'.rename Nat.succ
  let ρ'' := shiftAssignment ρ'
  let G := graphAtom recNFrame [.num z,.num st,e'',.var 1] (.var 0)
  let Γ' := [G,inst (good s A) (.var 1) ρ'',comp s (recNumeralPred s) (.num n) e'' ρ'',
    comp s A (.num z) e'' ρ'',comp s (stepCandidate s A) (.num st) e'' ρ'']
  change Derives B (runtimeTruth history p) Γ' (evalOK s (.num (pack [7,n,z,st])) e'' (.var 1))
  have g : Derives B (runtimeTruth history p) Γ' (inst (good s (recNumeralPred s)) (.var 0) ρ'') :=
    useRoster (recNGoodCore (B:=B) history p i z st A e'' (.var 1) (.var 0) ρ'' hB hi)
      (.cons (hyp (by simp [Γ',s])) (.cons (hyp (by simp [Γ',s]))
        (.cons (hyp (by simp [Γ',s])) (.cons (hyp (by simp [Γ',G])) .nil))))
  have d := compElim s (recNumeralPred s) (.num n) e'' (.var 0) ρ'' Γ' (hyp (by simp [Γ'])) g
  apply useBack [G] (recEvalBack history p i n z st hB hi e'' (.var 1) (.var 0)) d
  intro a ha
  rcases List.mem_singleton.mp ha with rfl
  exact hyp (by simp [Γ'])
end

end ParameterFreeReaders.Buchholz.ID.Candidates.Closure

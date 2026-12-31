import ParameterFreeReadersCoding.CandidateRuleComposition
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives hyp weaken)
open Aperture.Bridge Aperture.KB
open PRSource
variable {B : Bank} {truth : Nat→List Nat→Bool}

/-- Apply a literal backward transition proof in an arbitrary source
context, consuming the target accessibility proof and graph guards. -/
def useBack {Γ : Sequent} {q r : Formula} (gs : Sequent)
    (d : StandardProof B truth (r.neg::q::gs.map Formula.neg))
    (hr : Derives B truth Γ r) (hg : ∀ a∈gs,Derives B truth Γ a) : Derives B truth Γ q :=
  useSequent (r::gs) (.weaken (by simp only [Sequent.Sub,List.mem_cons,List.map_cons]; grind) d)
    (by
      intro a ha
      by_cases he : a=r
      · subst a; exact hr
      · exact hg a ((List.mem_cons.mp ha).resolve_left he))

/-- First CEK continuation lemma: if v has the local arrow candidate
and k accepts its results, the actual fn frame accepts every argument.
Its graph guard is a genuine PR-function graph assumption. -/
def fnFrameGoodCore (history : PR 2) (p : PR 3) (i : Nat) (A C : Formula) (v k b : NTerm) (ρ : Nat→NTerm)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) :
    Derives B (runtimeTruth history p)
      [inst (arrow (codedRuntimeSymbols i) A C) v ρ,inst (good (codedRuntimeSymbols i) C) k ρ,graphAtom fnFramePR [v,k] b]
      (inst (good (codedRuntimeSymbols i) A) b ρ) := by
  let s := codedRuntimeSymbols i
  apply goodIntro s A b ρ
  simp only [List.map_cons,List.map_nil,instRename,graphRename]
  let Γ : Sequent := [inst A (.var 0) (shiftAssignment ρ),
    inst (arrow s A C) (v.rename Nat.succ) (shiftAssignment ρ),
    inst (good s C) (k.rename Nat.succ) (shiftAssignment ρ),
    graphAtom fnFramePR [v.rename Nat.succ,k.rename Nat.succ] (b.rename Nat.succ)]
  change Derives B (runtimeTruth history p) Γ (retOK s (.var 0) (b.rename Nat.succ))
  have hfn : Derives B (runtimeTruth history p) Γ (inst (arrow s A C) (v.rename Nat.succ) (shiftAssignment ρ)) := hyp (by simp [Γ])
  have ha : Derives B (runtimeTruth history p) Γ (inst A (.var 0) (shiftAssignment ρ)) := hyp (by simp [Γ])
  have hk : Derives B (runtimeTruth history p) Γ (inst (good s C) (k.rename Nat.succ) (shiftAssignment ρ)) := hyp (by simp [Γ])
  let hc := arrowElim s A C (v.rename Nat.succ) (.var 0) (k.rename Nat.succ) (shiftAssignment ρ) Γ hfn ha hk
  apply useBack [graphAtom fnFramePR [v.rename Nat.succ,k.rename Nat.succ] (b.rename Nat.succ)]
    (appFnBack history p i hB hi (v.rename Nat.succ) (.var 0) (k.rename Nat.succ) (b.rename Nat.succ)) hc
  intro g hg
  rcases List.mem_singleton.mp hg with rfl
  exact hyp (by simp [Γ])

/-- The same lemma with derived premises in a pre-existing context. -/
def fnFrameGood (history : PR 2) (p : PR 3) (i : Nat) (A C : Formula) (v k b : NTerm) (ρ : Nat→NTerm)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) (Γ : Sequent)
    (hv : Derives B (runtimeTruth history p) Γ (inst (arrow (codedRuntimeSymbols i) A C) v ρ))
    (hk : Derives B (runtimeTruth history p) Γ (inst (good (codedRuntimeSymbols i) C) k ρ))
    (hb : Derives B (runtimeTruth history p) Γ (graphAtom fnFramePR [v,k] b)) :
    Derives B (runtimeTruth history p) Γ (inst (good (codedRuntimeSymbols i) A) b ρ) := by
  apply useSequent _ (fnFrameGoodCore history p i A C v k b ρ hB hi)
  intro g hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  by_cases he : g=inst (arrow (codedRuntimeSymbols i) A C) v ρ
  · subst g; exact hv
  · have h := hg.resolve_left he
    by_cases he' : g=inst (good (codedRuntimeSymbols i) C) k ρ
    · subst g; exact hk
    · have e:=h.resolve_left he'
      subst g; exact hb

/-- Second CEK continuation lemma: evaluating the argument at its
literal argument frame is good for the local function candidate. -/
def argFrameGoodCore (history : PR 2) (p : PR 3) (i x : Nat) (A C : Formula) (e k q : NTerm) (ρ : Nat→NTerm)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) :
    Derives B (runtimeTruth history p)
      [comp (codedRuntimeSymbols i) A (.num x) e ρ,inst (good (codedRuntimeSymbols i) C) k ρ,
       graphAtom argFramePR [.num x,e,k] q]
      (inst (good (codedRuntimeSymbols i) (arrow (codedRuntimeSymbols i) A C)) q ρ) := by
  let s := codedRuntimeSymbols i
  apply goodIntro s (arrow s A C) q ρ
  simp only [List.map_cons,List.map_nil,instRename,compRename,graphRename]
  let Γ : Sequent := [inst (arrow s A C) (.var 0) (shiftAssignment ρ),
    comp s A (.num x) (e.rename Nat.succ) (shiftAssignment ρ),
    inst (good s C) (k.rename Nat.succ) (shiftAssignment ρ),
    graphAtom argFramePR [.num x,e.rename Nat.succ,k.rename Nat.succ] (q.rename Nat.succ)]
  change Derives B (runtimeTruth history p) Γ (retOK s (.var 0) (q.rename Nat.succ))
  apply withGraph (runtimeParity history p) fnFramePR [.var 0,k.rename Nat.succ] rfl
  simp only [Γ,List.map_cons,List.map_nil,instRename,compRename,graphRename,graphBody,retOK_rename]
  let e' := (e.rename Nat.succ).rename Nat.succ
  let k' := (k.rename Nat.succ).rename Nat.succ
  let q' := (q.rename Nat.succ).rename Nat.succ
  let ρ' := shiftAssignment (shiftAssignment ρ)
  let Gf := graphAtom fnFramePR [.var 1,k'] (.var 0)
  let Ga := graphAtom argFramePR [.num x,e',k'] q'
  let Γ' : Sequent := [Gf,inst (arrow s A C) (.var 1) ρ',comp s A (.num x) e' ρ',inst (good s C) k' ρ',Ga]
  change Derives B (runtimeTruth history p) Γ' (retOK s (.var 1) q')
  have hv : Derives B (runtimeTruth history p) Γ' (inst (arrow s A C) (.var 1) ρ') := hyp (by simp [Γ'])
  have hx : Derives B (runtimeTruth history p) Γ' (comp s A (.num x) e' ρ') := hyp (by simp [Γ'])
  have hk : Derives B (runtimeTruth history p) Γ' (inst (good s C) k' ρ') := hyp (by simp [Γ'])
  have hb : Derives B (runtimeTruth history p) Γ' Gf := hyp (by simp [Γ'])
  have hq : Derives B (runtimeTruth history p) Γ' Ga := hyp (by simp [Γ'])
  have hg := fnFrameGood history p i A C (.var 1) k' (.var 0) ρ' hB hi Γ' hv hk hb
  have hEval := compElim s A (.num x) e' (.var 0) ρ' Γ' hx hg
  apply useBack [Ga,Gf] (appArgBack history p i x hB hi (.var 1) e' k' q' (.var 0)) hEval
  intro g hg'
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg'
  by_cases heq : g=Ga
  · subst g; exact hq
  · have heq' := hg'.resolve_left heq
    subst g; exact hb

def argFrameGood (history : PR 2) (p : PR 3) (i x : Nat) (A C : Formula) (e k q : NTerm) (ρ : Nat→NTerm)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) (Γ : Sequent)
    (hx : Derives B (runtimeTruth history p) Γ (comp (codedRuntimeSymbols i) A (.num x) e ρ))
    (hk : Derives B (runtimeTruth history p) Γ (inst (good (codedRuntimeSymbols i) C) k ρ))
    (hq : Derives B (runtimeTruth history p) Γ (graphAtom argFramePR [.num x,e,k] q)) :
    Derives B (runtimeTruth history p) Γ (inst (good (codedRuntimeSymbols i) (arrow (codedRuntimeSymbols i) A C)) q ρ) := by
  apply useSequent _ (argFrameGoodCore history p i x A C e k q ρ hB hi)
  intro g hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  by_cases he : g=comp (codedRuntimeSymbols i) A (.num x) e ρ
  · subst g; exact hx
  · have h:=hg.resolve_left he
    by_cases he' : g=inst (good (codedRuntimeSymbols i) C) k ρ
    · subst g; exact hk
    · have heq:=h.resolve_left he'
      subst g; exact hq

theorem evalOK_rename (s : RuntimeSymbols) (t e k : NTerm) (ρ : Nat→Nat) :
    (evalOK s t e k).rename ρ=evalOK s (t.rename ρ) (e.rename ρ) (k.rename ρ) := by
  rw [Formula.rename_as_subst,evalOK_subst,NTerm.rename_as_subst,NTerm.rename_as_subst,NTerm.rename_as_subst]

/-- Full local application fundamental lemma, for arbitrary literal
arithmetic candidate formulas, source environments and stacks.  The
only premises are the actual source derivations of its two subterms. -/
def appFundamentalCore (history : PR 2) (p : PR 3) (i f x : Nat) (A C : Formula) (e : NTerm) (ρ : Nat→NTerm)
    (hB : B.operator i=configOperator i stepSymbol) (hi : i<B.operators.length) :
    Derives B (runtimeTruth history p)
      [comp (codedRuntimeSymbols i) (arrow (codedRuntimeSymbols i) A C) (.num f) e ρ,
       comp (codedRuntimeSymbols i) A (.num x) e ρ]
      (comp (codedRuntimeSymbols i) C (.num (pack [3,f,x])) e ρ) := by
  let s := codedRuntimeSymbols i
  apply compIntro s C (.num (pack [3,f,x])) e ρ
  simp only [List.map_cons,List.map_nil,compRename]
  let Γ : Sequent := [inst (good s C) (.var 0) (shiftAssignment ρ),
    comp s (arrow s A C) (.num f) (e.rename Nat.succ) (shiftAssignment ρ),
    comp s A (.num x) (e.rename Nat.succ) (shiftAssignment ρ)]
  change Derives B (runtimeTruth history p) Γ (evalOK s (.num (pack [3,f,x])) (e.rename Nat.succ) (.var 0))
  apply withGraph (runtimeParity history p) argFramePR [.num x,e.rename Nat.succ,.var 0] rfl
  simp only [Γ,List.map_cons,List.map_nil,instRename,compRename,graphBody,evalOK_rename]
  let e' := (e.rename Nat.succ).rename Nat.succ
  let ρ' := shiftAssignment (shiftAssignment ρ)
  let G := graphAtom argFramePR [.num x,e',.var 1] (.var 0)
  let Γ' : Sequent := [G,inst (good s C) (.var 1) ρ',
    comp s (arrow s A C) (.num f) e' ρ',comp s A (.num x) e' ρ']
  change Derives B (runtimeTruth history p) Γ' (evalOK s (.num (pack [3,f,x])) e' (.var 1))
  have hq : Derives B (runtimeTruth history p) Γ' G := hyp (by simp [Γ'])
  have hk : Derives B (runtimeTruth history p) Γ' (inst (good s C) (.var 1) ρ') := hyp (by simp [Γ'])
  have hf : Derives B (runtimeTruth history p) Γ' (comp s (arrow s A C) (.num f) e' ρ') := hyp (by simp [Γ'])
  have hx : Derives B (runtimeTruth history p) Γ' (comp s A (.num x) e' ρ') := hyp (by simp [Γ'])
  have hg := argFrameGood history p i x A C e' (.var 1) (.var 0) ρ' hB hi Γ' hx hk hq
  have hEval := compElim s (arrow s A C) (.num f) e' (.var 0) ρ' Γ' hf hg
  apply useBack [G] (appEvalBack history p i f x hB hi e' (.var 1) (.var 0)) hEval
  intro a ha
  have e:=List.mem_singleton.mp ha
  subst a; exact hq

#print axioms argFrameGood
#print axioms appFundamentalCore
#print axioms fnFrameGood
end ParameterFreeReaders.Buchholz.ID.Candidates

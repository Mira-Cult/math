import OrdinalAnalysisAdaptersBuchholzPi11Proof436.PathWordModel
import ParameterFreeReadersCoding.RelativePathArithmetic
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.PRA.ParameterFreePathModel
open scoped Aperture.PRA.Packed
open _root_.ParameterFreeReaders.Buchholz.ID.PRSource
open _root_.ParameterFreeReaders.Buchholz.ID.ND (pathLookupPR pathSingletonPR pathExtendPR)
open ParameterFreeReaders.PackedWords (lengthPR)
attribute [local instance] Classical.propDecidable
theorem arithmeticImpModel (history : PR 2) (op : PR 3) (g : Formula) (gs : List Formula)
    (hg : g.arithmeticLiteral) (hs : ∀ a∈gs,a.arithmeticLiteral)
    (law : ∀ (M : Type) [Ops M] [Model M] (ν : Nat→M),
      (∀ a∈gs,(praLiteral history op a).holds ν)→(praLiteral history op g).holds ν) :
    ClauseProof history op (g::gs.map Formula.neg) := by
  apply clauseProofOfModel
  · intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact hg
    · obtain ⟨b,hb,rfl⟩:=List.mem_map.mp ha
      have h:=hs b hb
      cases b <;> exact h
  · intro M _ _ ν
    by_cases h:∀ a∈gs,(praLiteral history op a).holds ν
    · exact ⟨g,List.mem_cons_self,law M ν h⟩
    · have hh : ∃ a∈gs,¬(praLiteral history op a).holds ν := by
        apply Classical.byContradiction; intro hn
        apply h
        intro a ha
        exact Classical.byContradiction (fun hf=>hn ⟨a,ha,hf⟩)
      obtain ⟨a,ha,hn⟩:=hh
      refine ⟨a.neg,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨a,ha,rfl⟩),?_⟩
      have ht:=hs a ha
      cases a <;> try contradiction
      rename_i s args b
      cases b
      · exact Classical.byContradiction hn
      · exact hn

theorem pathLengthM (history : PR 2) (op : PR 3) {M : Type} [Ops M] [Model M] (u n : NTerm) (ν : Nat→M) :
    (praLiteral history op (graphAtom lengthPR [u] n)).holds ν ↔
      (praNTerm n).val ν=width ((praNTerm u).val ν) := by
  rw [graphAtomModel history op lengthPR [u] rfl n ν]
  rw [modelValuationCons]
  have e : modelValuation [] ν 0 = (fun i=>Fin.elim0 i) := by funext i; exact i.elim0
  rw [e]
  change _ = at1 lengthPR ((praNTerm u).val ν) ↔ _
  rw [lengthM]

theorem pathExtendGraphM (history : PR 2) (op : PR 3) {M : Type} [Ops M] [Model M] (u x v : NTerm) (ν : Nat→M) :
    (praLiteral history op (graphAtom pathExtendPR [u,x] v)).holds ν ↔
      (praNTerm v).val ν=appendM ((praNTerm u).val ν) (consN ((praNTerm x).val ν) Aperture.PRA.Z) := by
  rw [graphAtomModel history op pathExtendPR [u,x] rfl v ν]
  have e : modelValuation [u,x] ν 2 = push ((praNTerm u).val ν) (push ((praNTerm x).val ν) (fun i=>Fin.elim0 i)) := by
    rw [modelValuationCons,modelValuationCons]
    congr 2
    funext i; exact i.elim0
  rw [e]
  change _ = at2 pathExtendPR _ _ ↔ _
  rw [pathExtendM]

theorem pathLookupGraphM (history : PR 2) (op : PR 3) {M : Type} [Ops M] [Model M] (u j y : NTerm) (ν : Nat→M) :
    (praLiteral history op (graphAtom pathLookupPR [u,j] y)).holds ν ↔
      (praNTerm y).val ν=slot ((praNTerm j).val ν) ((praNTerm u).val ν) := by
  rw [graphAtomModel history op pathLookupPR [u,j] rfl y ν]
  have e : modelValuation [u,j] ν 2 = push ((praNTerm u).val ν) (push ((praNTerm j).val ν) (fun i=>Fin.elim0 i)) := by
    rw [modelValuationCons,modelValuationCons]
    congr 2
    funext i; exact i.elim0
  rw [e]
  change _ = at2 pathLookupPR _ _ ↔ _
  rw [pathLookupM]

theorem pathLengthStepPRA (history : PR 2) (op : PR 3) (u x v n : NTerm) :
    ClauseProof history op [graphAtom lengthPR [v] n.succ,(graphAtom lengthPR [u] n).neg,
      (graphAtom pathExtendPR [u,x] v).neg] := by
  apply arithmeticImpModel history op _ [graphAtom lengthPR [u] n,graphAtom pathExtendPR [u,x] v] (by trivial) (by simp [graphAtom,Formula.arithmeticLiteral])
  intro M _ _ ν h
  have hn:=(pathLengthM history op u n ν).mp (h _ List.mem_cons_self)
  have hv:=(pathExtendGraphM history op u x v ν).mp (h _ (by simp))
  apply (pathLengthM history op v n.succ ν).mpr
  rw [modelNTermSucc,hv,appendWidthM,widthCons,widthNil,addS,addZ,←hn]

theorem pathLookupOldPRA (history : PR 2) (op : PR 3) (u x v n j y : NTerm) :
    ClauseProof history op [graphAtom pathLookupPR [u,j] y,(graphAtom lengthPR [u] n).neg,
      (graphAtom pathExtendPR [u,x] v).neg,(graphAtom pathLookupPR [v,j] y).neg,.arith ltSymbol [j,n] false] := by
  apply arithmeticImpModel history op _ [graphAtom lengthPR [u] n,graphAtom pathExtendPR [u,x] v,
    graphAtom pathLookupPR [v,j] y,.arith ltSymbol [j,n] true] (by trivial) (by simp [graphAtom,Formula.arithmeticLiteral])
  intro M _ _ ν h
  have hn:=(pathLengthM history op u n ν).mp (h _ List.mem_cons_self)
  have hv:=(pathExtendGraphM history op u x v ν).mp (h _ (by simp))
  have hy:=(pathLookupGraphM history op v j y ν).mp (h _ (by simp))
  have hj:=(ltAtomModel history op j n ν).mp (h _ (by simp))
  apply (pathLookupGraphM history op u j y ν).mpr
  rw [hy,hv,appendSlotL (by rwa [←hn])]

theorem pathLookupLastPRA (history : PR 2) (op : PR 3) (u x v n y : NTerm) :
    ClauseProof history op [.arith eqSymbol [y,x] true,(graphAtom lengthPR [u] n).neg,
      (graphAtom pathExtendPR [u,x] v).neg,(graphAtom pathLookupPR [v,n] y).neg] := by
  apply arithmeticImpModel history op _ [graphAtom lengthPR [u] n,graphAtom pathExtendPR [u,x] v,
    graphAtom pathLookupPR [v,n] y] (by trivial) (by simp [graphAtom,Formula.arithmeticLiteral])
  intro M _ _ ν h
  have hn:=(pathLengthM history op u n ν).mp (h _ List.mem_cons_self)
  have hv:=(pathExtendGraphM history op u x v ν).mp (h _ (by simp))
  have hy:=(pathLookupGraphM history op v n y ν).mp (h _ (by simp))
  apply (eqAtomModel history op y x ν).mpr
  rw [hy,hv,hn,appendSlotR (leR _),subSelf,slotZ]

theorem pathSingletonGraphM (history : PR 2) (op : PR 3) {M : Type} [Ops M] [Model M] (r s : NTerm) (ν : Nat→M) :
    (praLiteral history op (graphAtom pathSingletonPR [r] s)).holds ν ↔
      (praNTerm s).val ν=consN ((praNTerm r).val ν) Aperture.PRA.Z := by
  rw [graphAtomModel history op pathSingletonPR [r] rfl s ν]
  rw [modelValuationCons]
  have e : modelValuation [] ν 0 = (fun i=>Fin.elim0 i) := by funext i; exact i.elim0
  rw [e]
  change _ = at1 pathSingletonPR _ ↔ _
  rw [pathSingletonM]

theorem pathSingletonLengthPRA (history : PR 2) (op : PR 3) (r s : NTerm) :
    ClauseProof history op [graphAtom lengthPR [s] (.num 1),(graphAtom pathSingletonPR [r] s).neg] := by
  apply arithmeticImpModel history op _ [graphAtom pathSingletonPR [r] s] (by trivial) (by simp [graphAtom,Formula.arithmeticLiteral])
  intro M _ _ ν h
  have hs:=(pathSingletonGraphM history op r s ν).mp (h _ List.mem_cons_self)
  apply (pathLengthM history op s (.num 1) ν).mpr
  rw [hs,widthCons,widthNil]
  exact (modelNTermSucc ν (.num 0)).trans (congrArg S (modelNTermZero ν))

theorem pathSingletonLookupPRA (history : PR 2) (op : PR 3) (r s : NTerm) :
    ClauseProof history op [graphAtom pathLookupPR [s,.num 0] r,(graphAtom pathSingletonPR [r] s).neg] := by
  apply arithmeticImpModel history op _ [graphAtom pathSingletonPR [r] s] (by trivial) (by simp [graphAtom,Formula.arithmeticLiteral])
  intro M _ _ ν h
  have hs:=(pathSingletonGraphM history op r s ν).mp (h _ List.mem_cons_self)
  apply (pathLookupGraphM history op s (.num 0) r ν).mpr
  rw [hs,modelNTermZero,slotZ]

namespace PRAReady
open _root_.ParameterFreeReaders.Buchholz.ID.ND
variable {B : Bank} {truth : Nat→List Nat→Bool} {history : PR 2} {op : PR 3}

theorem pathLengthStep (parity : GraphParity truth) (u x v n : NTerm) :
    PRAReady history op (ND.pathLengthStep (B:=B) parity u x v n) := by
  intro a ha
  have he : a=[graphAtom lengthPR [v] n.succ,(graphAtom lengthPR [u] n).neg,
      (graphAtom pathExtendPR [u,x] v).neg] := by simpa [ND.pathLengthStep,ND.guardedArithmetic,StandardProof.atomicRoster] using ha
  subst a
  exact pathLengthStepPRA history op u x v n

theorem pathLookupStepOld (parity : GraphParity truth) (hLt : ∀ x y,truth ltSymbol [x,y]=true ↔ x<y)
    (u x v n j y : NTerm) :
    PRAReady history op (ND.pathLookupStepOld (B:=B) parity ltSymbol hLt u x v n j y) := by
  intro a ha
  have he : a=[graphAtom pathLookupPR [u,j] y,(graphAtom lengthPR [u] n).neg,
      (graphAtom pathExtendPR [u,x] v).neg,(graphAtom pathLookupPR [v,j] y).neg,.arith ltSymbol [j,n] false] := by
    simpa [ND.pathLookupStepOld,ND.guardedArithmetic,StandardProof.atomicRoster] using ha
  subst a
  exact pathLookupOldPRA history op u x v n j y

theorem pathLookupStepLast (parity : GraphParity truth) (hEq : ∀ x y,truth eqSymbol [x,y]=true ↔ x=y)
    (u x v n y : NTerm) :
    PRAReady history op (ND.pathLookupStepLast (B:=B) parity eqSymbol hEq u x v n y) := by
  intro a ha
  have he : a=[.arith eqSymbol [y,x] true,(graphAtom lengthPR [u] n).neg,
      (graphAtom pathExtendPR [u,x] v).neg,(graphAtom pathLookupPR [v,n] y).neg] := by
    simpa [ND.pathLookupStepLast,ND.guardedArithmetic,StandardProof.atomicRoster] using ha
  subst a
  exact pathLookupLastPRA history op u x v n y

theorem pathSingletonLength (parity : GraphParity truth) (r s : NTerm) :
    PRAReady history op (ND.pathSingletonLength (B:=B) parity r s) := by
  intro a ha
  have he : a=[graphAtom lengthPR [s] (.num 1),(graphAtom pathSingletonPR [r] s).neg] := by
    simpa [ND.pathSingletonLength,ND.guardedArithmetic,StandardProof.atomicRoster] using ha
  subst a
  exact pathSingletonLengthPRA history op r s

theorem pathSingletonLookup (parity : GraphParity truth) (r s : NTerm) :
    PRAReady history op (ND.pathSingletonLookup (B:=B) parity r s) := by
  intro a ha
  have he : a=[graphAtom pathLookupPR [s,.num 0] r,(graphAtom pathSingletonPR [r] s).neg] := by
    simpa [ND.pathSingletonLookup,ND.guardedArithmetic,StandardProof.atomicRoster] using ha
  subst a
  exact pathSingletonLookupPRA history op r s

#print axioms pathLookupStepLast
end PRAReady

#print axioms pathLookupOldPRA
#print axioms pathLookupLastPRA
#print axioms pathSingletonLengthPRA
#print axioms pathSingletonLookupPRA
#print axioms pathLengthStepPRA
end ParameterFreeReaders.Buchholz.ID.Candidates

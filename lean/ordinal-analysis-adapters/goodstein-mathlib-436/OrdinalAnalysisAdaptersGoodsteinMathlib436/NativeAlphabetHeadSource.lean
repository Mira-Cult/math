import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetBadLowerSource

set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.L2 L2Logic.Arithmetized L2Logic.Arithmetized.Relation L2Logic.ACA0.Context
open PALogic.Spec.PA PALogic.PRRepresentation Aperture.Bridge Aperture.Code
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open BeeperPA.Ordinal.Coding BeeperPA.Ordinal.Coding.Model
open OrdinalProperties.Goodstein.Model
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}

theorem classDomainHeadGraph (a p k e f j:Term)
    (ac:D T Γ (graph classProgram (args5 a p k e j) (.num 1)))
    (live:D T Γ (graph liveProgram (v2 k a) (.num 1)))
    (hd:D T Γ (graph slotProgram (v2 k a) f)):
    D T Γ (graph domainCode (v2 j f) (.num 1)):=by
  let A:=projected (n:=6) classProgram (args5 0 1 2 3 5)
  let L:=projected (n:=6) liveProgram (v2 2 0)
  let H:=projected (n:=6) (graphValueCheck slotProgram) (args3 4 2 0)
  let G:=projected (n:=6) domainCode (v2 5 4)
  let ts:=args6 a p k e f j
  have out:D T Γ (G.formula ts):=projectedRoster [A,L,H] G
    (by
      intro M _ _ xs h
      have ha:=h A (by simp);have hl:=h L (by simp);have hh:=h H (by simp)
      have aa:classFlag (xs 0) (xs 1) (xs 2) (xs 3) (xs 5)=O:=by
        dsimp [A] at ha;rw [projected5Value,args5Push] at ha;exact ha
      have ll:at2 liveProgram (xs 2) (xs 0)=O:=by
        dsimp [L] at hl;rw [projected2Value] at hl;exact hl
      have eq:slot (xs 2) (xs 0)=xs 4:=by
        have q:(eval (graphValueCheck slotProgram) (args3 (xs 4) (xs 2) (xs 0)))=O:=by
          dsimp [H] at hh;rw [projected3Value] at hh;exact hh
        have q':= (graphValueCheckIff slotProgram _).mp q
        have inp:(fun i : Fin 2 => args3 (xs 4) (xs 2) (xs 0) i.succ)=v2 (xs 2) (xs 0):=by
          funext i; exact Fin.cases rfl (fun j=>Fin.cases rfl (fun z=>Fin.elim0 z) j) i
        rw [inp,args2Push] at q'
        change at2 slotProgram (xs 2) (xs 0)=xs 4 at q'
        rw [slotProgramEq] at q';exact q'
      have r:domainM (xs 5) (xs 4)=O:=eq ▸ domainSlot _ _ _ ((classProgramIff _ _ _ _ _).mp aa).1
        ((liveProgramIff _ _).mp ll)
      dsimp [G];rw [projected2Value];exact r) ts
    (by
      intro z hz;simp at hz;rcases hz with rfl|rfl|rfl
      · dsimp [A];rw [projected5Formula];exact ac
      · dsimp [L];rw [projected2Formula];exact live
      · dsimp [H];rw [projected3Formula];exact (graphValueCheckRead slotProgram (v2 k a) f).mp hd)
  dsimp [G] at out;rw [projected2Formula] at out;exact out

theorem badClassDomainHead (X:Nat)(a p k e f j:Term)
    (bad:D T Γ (badFormula X p k e j))(mem:D T Γ (classFormula X a p k e j))
    (head:D T Γ (graph slotProgram (v2 k a) f)):
    D T Γ (graph domainCode (v2 j f) (.num 1)):=
  classDomainHeadGraph a p k e f j ((classRead X a p k e j).mp mem).2
    (badClassLiveSource X a p k e j bad mem) head

#print axioms classDomainHeadGraph
#print axioms badClassDomainHead
end OrdinalProperties.Goodstein.Coded

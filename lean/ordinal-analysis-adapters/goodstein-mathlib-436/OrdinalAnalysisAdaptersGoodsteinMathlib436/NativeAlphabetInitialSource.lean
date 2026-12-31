import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetInitialModel
import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetBadBoundSource
import PRAL2Bridge.PRProjectedValues

set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.L2 L2Logic.ACA0.Context PALogic.Spec.PA PALogic.PRRepresentation
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open BeeperPA.Ordinal.Coding BeeperPA.Ordinal.Coding.Model
open OrdinalProperties.Goodstein.Model
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}

theorem classIsDomainGraph (a p k e j:Term)
    (ac:D T Γ (graph classProgram (args5 a p k e j) (.num 1))):
    D T Γ (graph domainCode (v2 (.succ j) a) (.num 1)):=by
  let A:=projected (n:=6) classProgram (args5 0 1 2 3 4)
  let Sg:=projectedValueCheck (n:=6) (.succ : PR 1) (fun _=>4) 5
  let G:=projected (n:=6) domainCode (v2 5 0)
  let ts:=args6 a p k e j (.succ j)
  have out:D T Γ (G.formula ts):=projectedRoster [A,Sg] G
    (by
      intro M _ _ xs h
      have ha:=h A (by simp)
      have eq: S (xs 4)=xs 5:=by
        have q:=(projectedValueCheckIff (.succ : PR 1) (fun _=>4) 5 xs).mp (h Sg (by simp))
        have inp:(fun _ : Fin 1=>xs 4)=push (xs 4) Fin.elim0:=by
          funext i;exact Fin.cases rfl (fun j=>Fin.elim0 j) i
        rw [inp] at q;exact q
      have aa:classFlag (xs 0) (xs 1) (xs 2) (xs 3) (xs 4)=O:=by
        dsimp [A] at ha;rw [projected5Value,args5Push] at ha;exact ha
      have r:domainM (xs 5) (xs 0)=O:=eq ▸ ((classProgramIff _ _ _ _ _).mp aa).1
      dsimp [G];rw [projected2Value];exact r) ts
    (by
      intro z hz;simp at hz;rcases hz with rfl|rfl
      · dsimp [A];rw [projected5Formula];exact ac
      · exact (projectedValueCheckRead (.succ : PR 1) (fun _=>4) 5 ts).mpr (eqRefl _))
  dsimp [G] at out;rw [projected2Formula] at out;exact out

theorem initialClassGraph (a e j:Term)
    (ad:D T Γ (graph domainCode (v2 (.succ j) a) (.num 1)))
    (hd:D T Γ (graph slotProgram (v2 .zero a) e)):
    D T Γ (graph classProgram (args5 a .zero .zero e j) (.num 1)):=by
  let A:=projected (n:=5) domainCode (v2 4 0)
  let H:=projectedValueCheck (n:=5) slotProgram (v2 3 0) 1
  let Zg:=projectedValueCheck (n:=5) (.zero : PR 1) (fun _=>3) 3
  let Sg:=projectedValueCheck (n:=5) (.succ : PR 1) (fun _=>2) 4
  let G:=projected (n:=5) classProgram (args5 0 3 3 1 2)
  let ts:=args5 a e j .zero (.succ j)
  have out:D T Γ (G.formula ts):=projectedRoster [A,H,Zg,Sg] G
    (by
      intro M _ _ xs h
      have ha:=h A (by simp)
      have aa:domainM (xs 4) (xs 0)=O:=by dsimp [A] at ha;rw [projected2Value] at ha;exact ha
      have zero:Z=xs 3:=by
        have q:=(projectedValueCheckIff (.zero : PR 1) (fun _=>3) 3 xs).mp (h Zg (by simp))
        rw [Equations.zero] at q;exact q
      have succ:S (xs 2)=xs 4:=by
        have q:=(projectedValueCheckIff (.succ : PR 1) (fun _=>2) 4 xs).mp (h Sg (by simp))
        have inp:(fun _ : Fin 1=>xs 2)=push (xs 2) Fin.elim0:=by
          funext i;exact Fin.cases rfl (fun j=>Fin.elim0 j) i
        rw [inp] at q;exact q
      have head:slot (xs 3) (xs 0)=xs 1:=by
        have q:=(projectedValueCheckIff slotProgram (v2 3 0) 1 xs).mp (h H (by simp))
        rw [mapArgs2,args2Push] at q
        change at2 slotProgram (xs 3) (xs 0)=xs 1 at q
        rwa [slotProgramEq] at q
      have r:classFlag (xs 0) (xs 3) (xs 3) (xs 1) (xs 2)=O:=by
        apply (classProgramIff _ _ _ _ _).mpr
        rw [←zero]
        exact initialClass _ _ _ (succ.symm ▸ aa) (zero.symm ▸ head)
      dsimp [G];rw [projected5Value,args5Push];exact r) ts
    (by
      intro z hz;simp at hz;rcases hz with rfl|rfl|rfl|rfl
      · dsimp [A];rw [projected2Formula];exact ad
      · apply (projectedValueCheckRead slotProgram (v2 (3:Fin 5) 0) 1 ts).mpr
        rw [mapArgs2];exact hd
      · exact (projectedValueCheckRead (.zero : PR 1) (fun _=>3) 3 ts).mpr (eqRefl _)
      · exact (projectedValueCheckRead (.succ : PR 1) (fun _=>2) 4 ts).mpr (eqRefl _))
  dsimp [G] at out;rw [projected5Formula] at out;exact out

#print axioms classIsDomainGraph
#print axioms initialClassGraph
end OrdinalProperties.Goodstein.Coded

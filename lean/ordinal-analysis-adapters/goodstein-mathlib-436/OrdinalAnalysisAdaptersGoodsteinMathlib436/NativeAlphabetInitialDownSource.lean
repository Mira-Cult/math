import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetInitialSource

set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.L2 L2Logic.ACA0.Context PALogic.Spec.PA PALogic.PRRepresentation
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open BeeperPA.Ordinal.Coding BeeperPA.Ordinal.Coding.Model
open OrdinalProperties.Goodstein.Model
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}

theorem initialClassDownGraph (a b e j:Term)
    (ad:D T Γ (graph domainCode (v2 (.succ j) a) (.num 1)))
    (bc:D T Γ (graph classProgram (args5 b .zero .zero e j) (.num 1)))
    (lt:D T Γ (graph rawLess (v2 a b) (.num 1))):
    D T Γ (graph classProgram (args5 a .zero .zero e j) (.num 1)):=by
  let A:=projected (n:=6) domainCode (v2 5 0)
  let B:=projected (n:=6) classProgram (args5 1 4 4 3 2)
  let L:=projected (n:=6) rawLess (v2 0 1)
  let Zg:=projectedValueCheck (n:=6) (.zero : PR 1) (fun _=>4) 4
  let Sg:=projectedValueCheck (n:=6) (.succ : PR 1) (fun _=>2) 5
  let G:=projected (n:=6) classProgram (args5 0 4 4 3 2)
  let ts:=args6 a b j e .zero (.succ j)
  have out:D T Γ (G.formula ts):=projectedRoster [A,B,L,Zg,Sg] G
    (by
      intro M _ _ xs h
      have ha:=h A (by simp);have hb:=h B (by simp);have hl:=h L (by simp)
      have ad:domainM (xs 5) (xs 0)=O:=by dsimp [A] at ha;rw [projected2Value] at ha;exact ha
      have bc:classFlag (xs 1) (xs 4) (xs 4) (xs 3) (xs 2)=O:=by dsimp [B] at hb;rw [projected5Value,args5Push] at hb;exact hb
      have lt:lessM (xs 0) (xs 1)=O:=by dsimp [L] at hl;rw [projected2Value] at hl;exact hl
      have zero:Z=xs 4:=by
        have q:=(projectedValueCheckIff (.zero : PR 1) (fun _=>4) 4 xs).mp (h Zg (by simp))
        rw [Equations.zero] at q;exact q
      have succ:S (xs 2)=xs 5:=by
        have q:=(projectedValueCheckIff (.succ : PR 1) (fun _=>2) 5 xs).mp (h Sg (by simp))
        have inp:(fun _ : Fin 1=>xs 2)=push (xs 2) Fin.elim0:=by
          funext i;exact Fin.cases rfl (fun j=>Fin.elim0 j) i
        rw [inp] at q;exact q
      have r:classFlag (xs 0) (xs 4) (xs 4) (xs 3) (xs 2)=O:=by
        apply (classProgramIff _ _ _ _ _).mpr
        rw [←zero]
        exact initialClassDown _ _ _ _ (succ.symm ▸ ad) (zero.symm ▸ ((classProgramIff _ _ _ _ _).mp bc)) lt
      dsimp [G];rw [projected5Value,args5Push];exact r) ts
    (by
      intro z hz;simp at hz;rcases hz with rfl|rfl|rfl|rfl|rfl
      · dsimp [A];rw [projected2Formula];exact ad
      · dsimp [B];rw [projected5Formula];exact bc
      · dsimp [L];rw [projected2Formula];exact lt
      · exact (projectedValueCheckRead (.zero : PR 1) (fun _=>4) 4 ts).mpr (eqRefl _)
      · exact (projectedValueCheckRead (.succ : PR 1) (fun _=>2) 5 ts).mpr (eqRefl _))
  dsimp [G] at out;rw [projected5Formula] at out;exact out

#print axioms initialClassDownGraph
end OrdinalProperties.Goodstein.Coded

import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetClassSource
import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeCompareZero
import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetMinimumModel

set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.L2 L2Logic.ACA0.Context PALogic.Spec.PA PALogic.PRRepresentation
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open BeeperPA.Ordinal.Coding BeeperPA.Ordinal.Coding.Model
open OrdinalProperties.Goodstein.Model
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}

theorem classSelfBoundGraph (a p k e j f:Term)
    (ac:D T Γ (graph classProgram (args5 a p k e j) (.num 1)))
    (hd:D T Γ (graph slotProgram (v2 k a) f)):
    D T Γ (graph classProgram (args5 a p k f j) (.num 1)):=by
  let A:=projected (n:=6) classProgram (args5 0 1 2 3 4)
  let H:=projected (n:=6) (graphValueCheck slotProgram) (args3 5 2 0)
  let G:=projected (n:=6) classProgram (args5 0 1 2 5 4)
  let ts:=args6 a p k e j f
  have out:D T Γ (G.formula ts):=projectedRoster [A,H] G
    (by
      intro M _ _ xs h
      have ha:=h A (by simp);have hh:=h H (by simp)
      have aa:classFlag (xs 0) (xs 1) (xs 2) (xs 3) (xs 4)=O:=by
        dsimp [A] at ha;rw [projected5Value,args5Push] at ha;exact ha
      have eq:head (drop (xs 2) (xs 0))=xs 5:=by
        have q:(eval (graphValueCheck slotProgram) (args3 (xs 5) (xs 2) (xs 0)))=O:=by
          dsimp [H] at hh;rw [projected3Value] at hh;exact hh
        have q':= (graphValueCheckIff slotProgram _).mp q
        have inp:(fun i : Fin 2 => args3 (xs 5) (xs 2) (xs 0) i.succ)=v2 (xs 2) (xs 0):=by
          funext i; exact Fin.cases rfl (fun j=>Fin.cases rfl (fun z=>Fin.elim0 z) j) i
        rw [inp,args2Push] at q'
        change at2 slotProgram (xs 2) (xs 0)=xs 5 at q' 
        rw [slotProgramEq] at q';exact q'
      have r:classFlag (xs 0) (xs 1) (xs 2) (xs 5) (xs 4)=O:=
        (classProgramIff _ _ _ _ _).mpr (classCutNonempty _ _ _ _ _ _ ((classProgramIff _ _ _ _ _).mp aa)
          (Or.inr (by rw [eq,lessIrreflexive])))
      dsimp [G];rw [projected5Value,args5Push];exact r) ts
    (by
      intro z hz;simp at hz;rcases hz with rfl|rfl
      · dsimp [A];rw [projected5Formula];exact ac
      · dsimp [H];rw [projected3Formula];exact (graphValueCheckRead slotProgram (v2 k a) f).mp hd)
  dsimp [G] at out;rw [projected5Formula] at out;exact out

theorem classLowerSubsetGraph (a p k e f j:Term)
    (ac:D T Γ (graph classProgram (args5 a p k f j) (.num 1)))
    (le:D T Γ (graph rawLess (v2 e f) .zero)):
    D T Γ (graph classProgram (args5 a p k e j) (.num 1)):=by
  let A:=projected (n:=6) classProgram (args5 0 1 2 4 5)
  let H:=projected (n:=6) notLessProgram (v2 3 4)
  let G:=projected (n:=6) classProgram (args5 0 1 2 3 5)
  let ts:=args6 a p k e f j
  have out:D T Γ (G.formula ts):=projectedRoster [A,H] G
    (by
      intro M _ _ xs h
      have ha:=h A (by simp);have hh:=h H (by simp)
      have aa:classFlag (xs 0) (xs 1) (xs 2) (xs 4) (xs 5)=O:=by
        dsimp [A] at ha;rw [projected5Value,args5Push] at ha;exact ha
      have bb:at2 notLessProgram (xs 3) (xs 4)=O:=by
        dsimp [H] at hh;rw [projected2Value] at hh;exact hh
      have r:classFlag (xs 0) (xs 1) (xs 2) (xs 3) (xs 5)=O:=
        (classProgramIff _ _ _ _ _).mpr (classLowerSubset _ _ _ _ _ _ ((classProgramIff _ _ _ _ _).mp aa)
          ((notLessProgramIff _ _).mp bb))
      dsimp [G];rw [projected5Value,args5Push];exact r) ts
    (by
      intro z hz;simp at hz;rcases hz with rfl|rfl
      · dsimp [A];rw [projected5Formula];exact ac
      · dsimp [H];rw [projected2Formula];exact (notLessGraph e f).mpr le)
  dsimp [G] at out;rw [projected5Formula] at out;exact out

theorem classLiveGraph (a b p k e j:Term)
    (ac:D T Γ (graph classProgram (args5 a p k e j) (.num 1)))
    (bc:D T Γ (graph classProgram (args5 b p k e j) (.num 1)))
    (lt:D T Γ (graph rawLess (v2 b a) (.num 1))):
    D T Γ (graph liveProgram (v2 k a) (.num 1)):=by
  let A:=projected (n:=6) classProgram (args5 0 2 3 4 5)
  let B:=projected (n:=6) classProgram (args5 1 2 3 4 5)
  let L:=projected (n:=6) rawLess (v2 1 0)
  let G:=projected (n:=6) liveProgram (v2 3 0)
  let ts:=args6 a b p k e j
  have out:D T Γ (G.formula ts):=projectedRoster [A,B,L] G
    (by
      intro M _ _ xs h
      have ha:=h A (by simp);have hb:=h B (by simp);have hl:=h L (by simp)
      have aa:classFlag (xs 0) (xs 2) (xs 3) (xs 4) (xs 5)=O:=by
        dsimp [A] at ha;rw [projected5Value,args5Push] at ha;exact ha
      have bb:classFlag (xs 1) (xs 2) (xs 3) (xs 4) (xs 5)=O:=by
        dsimp [B] at hb;rw [projected5Value,args5Push] at hb;exact hb
      have ll:lessM (xs 1) (xs 0)=O:=by
        dsimp [L] at hl;rw [projected2Value] at hl;exact hl
      have r:at2 liveProgram (xs 3) (xs 0)=O:=by
        apply (liveProgramIff _ _).mpr
        intro z
        have bad:=classEmptySuffixMinimal _ _ _ _ _ _ ((classProgramIff _ _ _ _ _).mp aa) ((classProgramIff _ _ _ _ _).mp bb) z
        rw [bad] at ll;exact Equations.nz _ ll.symm
      dsimp [G];rw [projected2Value];exact r) ts
    (by
      intro z hz;simp at hz;rcases hz with rfl|rfl|rfl
      · dsimp [A];rw [projected5Formula];exact ac
      · dsimp [B];rw [projected5Formula];exact bc
      · dsimp [L];rw [projected2Formula];exact lt)
  dsimp [G] at out;rw [projected2Formula] at out;exact out

theorem classHeadWeakGraph (a p k e f j:Term)
    (ac:D T Γ (graph classProgram (args5 a p k e j) (.num 1)))
    (live:D T Γ (graph liveProgram (v2 k a) (.num 1)))
    (hd:D T Γ (graph slotProgram (v2 k a) f)):
    D T Γ (graph rawLess (v2 e f) .zero):=by
  let A:=projected (n:=6) classProgram (args5 0 1 2 3 5)
  let L:=projected (n:=6) liveProgram (v2 2 0)
  let H:=projected (n:=6) (graphValueCheck slotProgram) (args3 4 2 0)
  let G:=projected (n:=6) notLessProgram (v2 3 4)
  let ts:=args6 a p k e f j
  have out:D T Γ (G.formula ts):=projectedRoster [A,L,H] G
    (by
      intro M _ _ xs h
      have ha:=h A (by simp);have hl:=h L (by simp);have hh:=h H (by simp)
      have aa:classFlag (xs 0) (xs 1) (xs 2) (xs 3) (xs 5)=O:=by
        dsimp [A] at ha;rw [projected5Value,args5Push] at ha;exact ha
      have ll:at2 liveProgram (xs 2) (xs 0)=O:=by
        dsimp [L] at hl;rw [projected2Value] at hl;exact hl
      have eq:head (drop (xs 2) (xs 0))=xs 4:=by
        have q:(eval (graphValueCheck slotProgram) (args3 (xs 4) (xs 2) (xs 0)))=O:=by
          dsimp [H] at hh;rw [projected3Value] at hh;exact hh
        have q':= (graphValueCheckIff slotProgram _).mp q
        have inp:(fun i : Fin 2 => args3 (xs 4) (xs 2) (xs 0) i.succ)=v2 (xs 2) (xs 0):=by
          funext i; exact Fin.cases rfl (fun j=>Fin.cases rfl (fun z=>Fin.elim0 z) j) i
        rw [inp,args2Push] at q'
        change at2 slotProgram (xs 2) (xs 0)=xs 4 at q' 
        rw [slotProgramEq] at q';exact q'
      have r:at2 notLessProgram (xs 3) (xs 4)=O:=by
        apply (notLessProgramIff _ _).mpr
        rw [←eq]
        exact ((classProgramIff _ _ _ _ _).mp aa).2.2.resolve_left ((liveProgramIff _ _).mp ll)
      dsimp [G];rw [projected2Value];exact r) ts
    (by
      intro z hz;simp at hz;rcases hz with rfl|rfl|rfl
      · dsimp [A];rw [projected5Formula];exact ac
      · dsimp [L];rw [projected2Formula];exact live
      · dsimp [H];rw [projected3Formula];exact (graphValueCheckRead slotProgram (v2 k a) f).mp hd)
  exact (notLessGraph e f).mp (by dsimp [G] at out;rw [projected2Formula] at out;exact out)

#print axioms classSelfBoundGraph
#print axioms classLowerSubsetGraph
#print axioms classLiveGraph
#print axioms classHeadWeakGraph
end OrdinalProperties.Goodstein.Coded

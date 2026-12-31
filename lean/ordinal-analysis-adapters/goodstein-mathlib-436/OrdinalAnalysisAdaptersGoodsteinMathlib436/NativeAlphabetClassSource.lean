import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetMinRelations
import PRAL2Bridge.PRProjectionRoster

set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Coded
open L2Logic.L2 L2Logic.ACA0.Context PALogic.Spec.PA PALogic.PRRepresentation
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open BeeperPA.Ordinal.Coding BeeperPA.Ordinal.Coding.Model
open OrdinalProperties.Goodstein.Model
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2Logic.L2.Form}

def args3 {A:Type}(a b c:A):Fin 3→A:=Fin.cases a (v2 b c)
def args7 {A:Type}(a b c d e f g:A):Fin 7→A:=Fin.cases a (args6 b c d e f g)
def args8 {A:Type}(a b c d e f g h:A):Fin 8→A:=Fin.cases a (args7 b c d e f g h)
def args9 {A:Type}(a b c d e f g h i:A):Fin 9→A:=Fin.cases a (args8 b c d e f g h i)

theorem mapArgs2 {A B:Type}(f:A→B)(a b:A):(fun i=>f (v2 a b i))=v2 (f a) (f b):=by
  funext i;exact Fin.cases rfl (fun j2=>Fin.cases rfl (fun j1=>Fin.elim0 j1) j2) i
theorem mapArgs3 {A B:Type}(f:A→B)(a b c:A):(fun i=>f (args3 a b c i))=args3 (f a) (f b) (f c):=by
  funext i;exact Fin.cases rfl (fun j3=>Fin.cases rfl (fun j2=>Fin.cases rfl (fun j1=>Fin.elim0 j1) j2) j3) i
theorem mapArgs5 {A B:Type}(f:A→B)(a b c d e:A):(fun i=>f (args5 a b c d e i))=args5 (f a) (f b) (f c) (f d) (f e):=by
  funext i;exact Fin.cases rfl (fun j5=>Fin.cases rfl (fun j4=>Fin.cases rfl (fun j3=>Fin.cases rfl (fun j2=>Fin.cases rfl (fun j1=>Fin.elim0 j1) j2) j3) j4) j5) i

theorem args2Push {A:Type}(a b:A):v2 a b=push a (push b Fin.elim0):=by
  funext i;exact Fin.cases rfl (fun j=>Fin.cases rfl (fun z=>Fin.elim0 z) j) i
theorem args5Push {A:Type}(a b c d e:A):args5 a b c d e=push a (push b (push c (push d (push e Fin.elim0)))):=by
  funext i;exact Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>Fin.cases rfl (fun l=>Fin.cases rfl (fun m=>Fin.cases rfl (fun z=>Fin.elim0 z) m) l) k) j) i
theorem projected2Value {n:Nat}{M:Type}[Ops M](p:PR 2)(xs:Fin n→M)(a b:Fin n):
    (projected p (v2 a b)).value xs=at2 p (xs a) (xs b):=by
  unfold ProjectedCheck.value projected
  rw [mapArgs2,args2Push (xs a) (xs b)];rfl
theorem projected3Value {n:Nat}{M:Type}[Ops M](p:PR 3)(xs:Fin n→M)(a b c:Fin n):
    (projected p (args3 a b c)).value xs=eval p (args3 (xs a) (xs b) (xs c)):=by
  unfold ProjectedCheck.value projected;rw [mapArgs3]
theorem projected5Value {n:Nat}{M:Type}[Ops M](p:PR 5)(xs:Fin n→M)(a b c d e:Fin n):
    (projected p (args5 a b c d e)).value xs=eval p (args5 (xs a) (xs b) (xs c) (xs d) (xs e)):=by
  unfold ProjectedCheck.value projected;rw [mapArgs5]
theorem projected2Formula {n:Nat}(p:PR 2)(ts:Fin n→Term)(a b:Fin n):
    (projected p (v2 a b)).formula ts=graph p (v2 (ts a) (ts b)) (.num 1):=by
  unfold ProjectedCheck.formula projected;rw [mapArgs2]
theorem projected3Formula {n:Nat}(p:PR 3)(ts:Fin n→Term)(a b c:Fin n):
    (projected p (args3 a b c)).formula ts=graph p (args3 (ts a) (ts b) (ts c)) (.num 1):=by
  unfold ProjectedCheck.formula projected;rw [mapArgs3]
theorem projected5Formula {n:Nat}(p:PR 5)(ts:Fin n→Term)(a b c d e:Fin n):
    (projected p (args5 a b c d e)).formula ts=graph p (args5 (ts a) (ts b) (ts c) (ts d) (ts e)) (.num 1):=by
  unfold ProjectedCheck.formula projected;rw [mapArgs5]

theorem classCutGraph (a b p k e f j:Term)
    (ac:D T Γ (graph classProgram (args5 a p k e j) (.num 1)))
    (bc:D T Γ (graph classProgram (args5 b p k f j) (.num 1)))
    (lt:D T Γ (graph rawLess (v2 a b) (.num 1))):
    D T Γ (graph classProgram (args5 a p k f j) (.num 1)):=by
  let A:=projected (n:=7) classProgram (args5 0 2 3 4 6)
  let B:=projected (n:=7) classProgram (args5 1 2 3 5 6)
  let L:=projected (n:=7) rawLess (v2 0 1)
  let G:=projected (n:=7) classProgram (args5 0 2 3 5 6)
  let ts:=args7 a b p k e f j
  have out:D T Γ (G.formula ts):=projectedRoster [A,B,L] G
    (by
      intro M _ _ xs h
      have ha:=h A (by simp)
      have hb:=h B (by simp)
      have hl:=h L (by simp)
      have aa:classFlag (xs 0) (xs 2) (xs 3) (xs 4) (xs 6)=O:=by
        dsimp [A] at ha;rw [projected5Value,args5Push] at ha;exact ha
      have bb:classFlag (xs 1) (xs 2) (xs 3) (xs 5) (xs 6)=O:=by
        dsimp [B] at hb;rw [projected5Value,args5Push] at hb;exact hb
      have ll:lessM (xs 0) (xs 1)=O:=by
        dsimp [L] at hl;rw [projected2Value] at hl;exact hl
      have r:classFlag (xs 0) (xs 2) (xs 3) (xs 5) (xs 6)=O:=
        (classProgramIff _ _ _ _ _).mpr (classCut _ _ _ _ _ _ _ ((classProgramIff _ _ _ _ _).mp aa) ((classProgramIff _ _ _ _ _).mp bb) ll)
      dsimp [G];rw [projected5Value,args5Push];exact r) ts
    (by
      intro z hz
      simp at hz
      rcases hz with rfl|rfl|rfl
      · dsimp [A];rw [projected5Formula];exact ac
      · dsimp [B];rw [projected5Formula];exact bc
      · dsimp [L];rw [projected2Formula];exact lt)
  dsimp [G] at out;rw [projected5Formula] at out;exact out

#print axioms classCutGraph
end OrdinalProperties.Goodstein.Coded

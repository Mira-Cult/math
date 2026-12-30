import OriginalSeedRecoder.Transport.PrinterBuilders

/-! Arithmetized stencil printer. Extraneous heights on malformed
    wire inputs do not affect termination of the bounded traversal. -/
namespace Aperture.PRA.Finite.Printer
open Bridge Code
open Graded.PrimitiveDescent
open Graded.PrimitiveDescent.Walk
variable {M : Type} [Ops M] [Model M]

open Exec (eqv eqvE eqvHit eqvMiss less lessE small large ltLit leOrLt litInjective)


def wireProfile : Profile where
  arity :=
    let t := left (right arg)
    ltIf t (constant 2) .zero (eqIf t (constant 2) (constant 2) (constant 1))
  left :=
    let v := right (right arg)
    eqIf (left (right arg)) (constant 2) (left v) v
  right :=
    eqIf (left (right arg)) (constant 2) (right (right (right arg))) .zero

theorem wireArity (x : M) : wireProfile.mode x =
    less (F (G x)) (lit 2) Z (eqv (F (G x)) (lit 2) (lit 2) O) := by
  simp only [Profile.mode,wireProfile,at1,lessE,eqvE,pra_eval];rfl
theorem wireLeft (x : M) : wireProfile.L x =
    eqv (F (G x)) (lit 2) (F (G (G x))) (G (G x)) := by
  simp only [Profile.L,wireProfile,at1,eqvE,pra_eval]
theorem wireRight (x : M) : wireProfile.R x =
    eqv (F (G x)) (lit 2) (G (G (G x))) Z := by
  simp only [Profile.R,wireProfile,at1,eqvE,pra_eval]

theorem wireSafe : wireProfile.Safe M := by
  intro x e
  rw [wireArity] at e
  rcases leOrLt (lit 2) (F (G x)) with h|h
  · apply leTrans _ (fieldR _)
    apply leTrans _ (strictData (leTrans (leLiteral (show 1 ≤ 2 by decide)) h))
    rw [wireLeft,wireRight]
    by_cases a : F (G x) = lit 2
    · rw [eqvHit _ _ a,eqvHit _ _ a];exact leSucc (pairedSum _)
    · rw [eqvMiss _ _ a,eqvMiss _ _ a,addZ];exact leR _
  · rw [small h] at e;exact (e rfl).elim

def wires : Schema := ⟨printWire,right arg,wireProfile⟩
def cardN (d x : M) := result printWire (quadruple x) (pairN d x)
@[pra_eval] theorem cardE (d x : E) (s : Fin 1 → M) :
    eval (writeWire d x) s = cardN (eval d s) (eval x s) := by
  simp only [writeWire,cardN,pra_eval]
theorem syntaxW (i : M) : wires.syntaxN i = G i := by
  simp only [Schema.syntaxN,wires,at1,pra_eval]

theorem startW (i : M) :
    let t := F (G (G i))
    let v := G (G (G i))
    let d := F i
    at1 wires.w.enter i =
      less t (lit 2) (ret (pairN d (G (G i))))
        (eqv t (lit 2) (req (pairN (P d) (F v)) (pairN O (pairN d (G v))))
          (req (pairN (P d) v) (pairN Z d))) := by
  simp only [wires,printWire,at1,lessE,eqvE,pra_eval];rfl

theorem boxW (d v : M) :
    at1 wires.w.back (pairN (pairN Z d) v) = ret (pairN d (pairN (lit 3) v)) := by
  simp only [wires,printWire,at1,pra_eval]

theorem nextW (d u v : M) :
    at1 wires.w.back (pairN (pairN O (pairN d u)) v) =
      req (pairN (P d) u) (pairN (lit 2) (pairN d v)) := by
  simp only [wires,printWire,at1,pra_eval,eqvE,O,lit,eqvHit _ _ rfl];rfl

theorem finalW (d u v : M) :
    at1 wires.w.back (pairN (pairN (lit 2) (pairN d u)) v) =
      ret (pairN d (pairN (lit 2) (pairN u v))) := by
  simp (config := { decide := true }) only [wires,printWire,at1,pra_eval,eqvE,Exec.eqvLit,condNZ twoPositive,ite_false]

theorem validW : wires.Valid M := by
  refine ⟨wireSafe,?_⟩
  intro i
  simp only [Schema.Local,syntaxW,show wires.geometry = wireProfile from rfl,
    wireArity,wireLeft,wireRight,startW]
  rcases leOrLt (lit 2) (F (G (G i))) with h|h
  · by_cases e : F (G (G i)) = lit 2
    · simp only [large h,eqvHit _ _ e]
      exact .inr ⟨twoPositive,_,_,rfl,sndPair ..,.inr ⟨twoNotOne,fun v =>
        ⟨_,_,nextW ..,sndPair ..,fun u => ⟨_,finalW ..⟩⟩⟩⟩
    · simp only [large h,eqvMiss _ _ e]
      exact .inr ⟨Equations.nz _,_,_,rfl,sndPair ..,.inl ⟨True.intro,fun v => ⟨_,boxW ..⟩⟩⟩
  · rw [small h,small h]
    exact .inl ⟨rfl,_,rfl⟩

#print axioms validW
end Aperture.PRA.Finite.Printer
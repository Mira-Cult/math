import OriginalSeedRecoder.Transport.SourceProfiles

/-! Exact source-side packets for the numeral compiler, induction and PA. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]

open Graded.PrimitiveDescent Graded.PrimitiveDescent.Walk
open Exec (less lessE eqvE)

def hitWN (v s : M) := hitN (less (P s) v (P s) v)
def natWireN (v : M) :=
  let m := hitWN v O
  arrN (arrN m m) (arrN m m)
def prodWireN (v : M) :=
  let m := hitWN v O
  arrN (arrN blankN (arrN blankN m)) m

def zeroN : M := bindN (bindN ident)
def riseN (n : M) :=
  feedN (bindN (bindN (bindN (bindN
      (feedN (varN O) (feedN (feedN (replayN (varN (lit 2))) (varN O)) (varN Z))))))) n
def plusN (v m n : M) :=
  feedN (feedN (sealN n (natWireN v)) (bindN (riseN (varN Z)))) m
def timesN (v m n : M) :=
  feedN (bindN (feedN (feedN (sealN n (natWireN v))
    (bindN (plusN v (varN Z) (varN O)))) zeroN)) m

def packetN (x y : M) := feedN (bindN (feedN
    (bindN (bindN (bindN (feedN (feedN (varN Z) (varN (lit 2))) (varN O))))) y)) x
def indN (v : M) :=
  let step := bindN (feedN (sealN (varN Z) (prodWireN v))
    (bindN (bindN (packetN (riseN (varN O)) (feedN (feedN (varN (lit 5)) (varN (lit 2))) (varN O))))))
  let iter := feedN (feedN (sealN (varN Z) (natWireN v)) step) (packetN zeroN (varN (lit 3)))
  bindN (bindN (bindN (feedN (sealN iter (prodWireN v)) (bindN ident))))

def outerN (l : M) := bindN (feedN (varN Z) (useN (S l) Z))
def reflN (s l : M) :=
  cond s (outerN l) (bindN (bindN (feedN (feedN (varN Z) ident) ident)))
def extN : M := bindN (bindN ident)
def injN : M := bindN (bindN (bindN (bindN (feedN (varN O) (bindN (feedN (varN O) (varN Z)))))))
def arithN (l x : M) :=
  let a := bindN (outerN (S l))
  let b := bindN (bindN (outerN (S (S l))))
  cond x (bindN stabR) (eqv x O injN
    (eqv x (lit 2) a (eqv x (lit 4) a b)))

variable (v n m l x y s : E) (r : Fin 1 → M)

@[pra_eval] theorem evhitW :
    eval (Walk.hitW v s) r = hitWN (eval v r) (eval s r) := by
  simp only [Walk.hitW,hitWN,lessE,pra_eval] <;> rfl
@[pra_eval] theorem evnatWire :
    eval (Walk.natWire v) r = natWireN (eval v r) := by
  simp only [Walk.natWire,natWireN,pra_eval] <;> rfl
@[pra_eval] theorem evprodWire :
    eval (Walk.prodWire v) r = prodWireN (eval v r) := by
  simp only [Walk.prodWire,prodWireN,pra_eval] <;> rfl
@[pra_eval] theorem evzeroP :
    eval (Walk.zeroP ) r = zeroN  := by
  simp only [Walk.zeroP,zeroN,pra_eval] <;> rfl
@[pra_eval] theorem evriseP :
    eval (Walk.riseP n) r = riseN (eval n r) := by
  simp only [Walk.riseP,riseN,pra_eval] <;> rfl
@[pra_eval] theorem evplusP :
    eval (Walk.plusP v m n) r = plusN (eval v r) (eval m r) (eval n r) := by
  simp only [Walk.plusP,plusN,pra_eval] <;> rfl
@[pra_eval] theorem evtimesP :
    eval (Walk.timesP v m n) r = timesN (eval v r) (eval m r) (eval n r) := by
  simp only [Walk.timesP,timesN,pra_eval] <;> rfl
@[pra_eval] theorem evpacketP :
    eval (Walk.packetP x y) r = packetN (eval x r) (eval y r) := by
  simp only [Walk.packetP,packetN,pra_eval] <;> rfl
@[pra_eval] theorem evindP :
    eval (Walk.indP v) r = indN (eval v r) := by
  simp only [Walk.indP,indN,pra_eval] <;> rfl
@[pra_eval] theorem evouter :
    eval (Walk.outer l) r = outerN (eval l r) := by
  simp only [Walk.outer,outerN,pra_eval] <;> rfl
@[pra_eval] theorem evreflP :
    eval (Walk.reflP s l) r = reflN (eval s r) (eval l r) := by
  simp only [Walk.reflP,reflN,pra_eval] <;> rfl
@[pra_eval] theorem evextP :
    eval (Walk.extP ) r = extN  := by
  simp only [Walk.extP,extN,pra_eval] <;> rfl
@[pra_eval] theorem evinjP :
    eval (Walk.injP ) r = injN  := by
  simp only [Walk.injP,injN,pra_eval] <;> rfl
@[pra_eval] theorem evarithP :
    eval (Walk.arithP l x) r = arithN (eval l r) (eval x r) := by
  simp only [Walk.arithP,arithN,eqvE,pra_eval] <;> rfl
#print axioms evindP
#print axioms evarithP
end Aperture.PRA.Finite.Expr.Plain

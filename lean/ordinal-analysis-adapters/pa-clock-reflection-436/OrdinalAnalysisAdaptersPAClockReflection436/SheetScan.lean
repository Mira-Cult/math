import OrdinalAnalysisAdaptersPAClockReflection436.SheetCoherence
set_option autoImplicit false
set_option warningAsError true
namespace PALogic.Spec.PA.Signed.Preproof
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
variable {M:Type}[Ops M][Model M]

/-- The arbitrary literal local check sees the actual selected cell,
zero cell, and one cell of the same admitted finite sheet. -/
def sheetPoint (L:CoreLeafOps) (test:PR 5):PR 2 :=
  let j : PR 2 := .proj 0
  let q := one first (.proj 1)
  let N := one second (.proj 1)
  compose5 test q j (sheetCell L N q j) (sheetCell L N q .zero)
    (sheetCell L N q (constant 1))

def sheetEvery (L:CoreLeafOps) (test:PR 5):PR 2 :=
  two (every (sheetPoint L test)) (inc (.proj 1)) (pair (.proj 0) (.proj 1))

theorem sheetPointExact (L:CoreLeafOps) (test:PR 5) (q N j:M)
    (hn:O≤ₚN)(hj:j≤ₚN):
    at2 (sheetPoint L test) j (pairN q N)=
      eval test (push q (push j (push (fixedCell L N q j)
        (push (fixedCell L N q Z) (push (fixedCell L N q O) Fin.elim0))))) := by
  let v:=push j (push (pairN q N) Fin.elim0)
  let qP:PR 2:=one first (.proj 1)
  let nP:PR 2:=one second (.proj 1)
  have eqQ:eval qP v=q:=by unfold qP;simp only [oneE,Equations.proj];change F (pairN q N)=q;rw [fstPair]
  have eqN:eval nP v=N:=by unfold nP;simp only [oneE,Equations.proj];change G (pairN q N)=N;rw [sndPair]
  have eqJ:eval (.proj (0:Fin 2)) v=j:=by rw [Equations.proj];rfl
  have eqZ:eval (.zero:PR 2) v=Z:=Equations.zero _
  have eqO:eval (constant 1:PR 2) v=O:=by rw [constE];rfl
  change eval (compose5 test qP (.proj 0) (sheetCell L nP qP (.proj 0))
    (sheetCell L nP qP .zero) (sheetCell L nP qP (constant 1))) v=_
  rw [compose5E,sheetCellExact L nP qP (.proj 0) v (by rw [eqJ,eqN];exact hj),
    sheetCellExact L nP qP .zero v (by rw [eqZ,eqN];exact leZ _),
    sheetCellExact L nP qP (constant 1) v (by rw [eqO,eqN];exact hn),
    eqQ,eqJ,eqN,eqZ,eqO]

theorem sheetEveryExact (L:CoreLeafOps)(test:PR 5)(q N:M)(hn:O≤ₚN):
    at2 (sheetEvery L test) q N=O ↔ ∀ j, j≤ₚN →
      eval test (push q (push j (push (fixedCell L N q j)
        (push (fixedCell L N q Z) (push (fixedCell L N q O) Fin.elim0)))))=O := by
  unfold sheetEvery at2
  rw [twoE,incE,Equations.proj,pairE,Equations.proj,Equations.proj]
  change at2 (every (sheetPoint L test)) (S N) (pairN q N)=O↔_
  rw [everyIff]
  constructor
  · intro h j hj
    rw [←sheetPointExact L test q N j hn hj]
    exact h j (leSucc hj)
  · intro h j hj
    rw [sheetPointExact L test q N j hn (lePred hj)]
    exact h j (lePred hj)


def sheetCompose6 {k:Nat} (f:PR 6)(a b c d e g:PR k):PR k :=
  .comp f (Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d (Fin.cases e (Fin.cases g Fin.elim0))))))

theorem sheetCompose6E {k:Nat}(f:PR 6)(a b c d e g:PR k)(v:Fin k→M):
    eval (sheetCompose6 f a b c d e g) v =
      eval f (push (eval a v) (push (eval b v) (push (eval c v)
        (push (eval d v) (push (eval e v) (push (eval g v) Fin.elim0)))))) := by
  unfold sheetCompose6
  rw [Equations.comp]
  congr 1
  funext i
  exact Fin.cases rfl (fun i=>Fin.cases rfl (fun i=>Fin.cases rfl (fun i=>Fin.cases rfl
    (fun i=>Fin.cases rfl (fun i=>Fin.cases rfl (fun z=>z.elim0) i) i) i) i) i) i

/-- Version with an independent numerical threshold. It is not the
sheet width; the same resource cap can be retained when code grows. -/
def sheetPointParam (L:CoreLeafOps) (test:PR 6):PR 2 :=
  let j : PR 2 := .proj 0
  let q := one first (.proj 1)
  let N := one first (one second (.proj 1))
  let C := one second (one second (.proj 1))
  sheetCompose6 test q j (sheetCell L N q j) (sheetCell L N q .zero)
    (sheetCell L N q (constant 1)) C

def sheetEveryParam (L:CoreLeafOps) (test:PR 6):PR 3 :=
  two (every (sheetPointParam L test)) (inc (.proj 1)) (pair (.proj 0) (pair (.proj 1) (.proj 2)))

theorem sheetPointParamExact (L:CoreLeafOps) (test:PR 6) (q N C j:M)
    (hn:O≤ₚN)(hj:j≤ₚN):
    at2 (sheetPointParam L test) j (pairN q (pairN N C))=
      eval test (push q (push j (push (fixedCell L N q j)
        (push (fixedCell L N q Z) (push (fixedCell L N q O) (push C Fin.elim0)))))) := by
  let v:=push j (push (pairN q (pairN N C)) Fin.elim0)
  let qP:PR 2:=one first (.proj 1)
  let nP:PR 2:=one first (one second (.proj 1))
  let cP:PR 2:=one second (one second (.proj 1))
  have eqQ:eval qP v=q:=by unfold qP;simp only [oneE,Equations.proj];change F (pairN q (pairN N C))=q;rw [fstPair]
  have eqN:eval nP v=N:=by unfold nP;simp only [oneE,Equations.proj,gE];change F (G (pairN q (pairN N C)))=N;rw [sndPair,fstPair]
  have eqC:eval cP v=C:=by unfold cP;simp only [oneE,Equations.proj,gE];change G (G (pairN q (pairN N C)))=C;rw [sndPair,sndPair]
  have eqJ:eval (.proj (0:Fin 2)) v=j:=by rw [Equations.proj];rfl
  have eqZ:eval (.zero:PR 2) v=Z:=Equations.zero _
  have eqO:eval (constant 1:PR 2) v=O:=by rw [constE];rfl
  change eval (sheetCompose6 test qP (.proj 0) (sheetCell L nP qP (.proj 0))
    (sheetCell L nP qP .zero) (sheetCell L nP qP (constant 1)) cP) v=_
  rw [sheetCompose6E,sheetCellExact L nP qP (.proj 0) v (by rw [eqJ,eqN];exact hj),
    sheetCellExact L nP qP .zero v (by rw [eqZ,eqN];exact leZ _),
    sheetCellExact L nP qP (constant 1) v (by rw [eqO,eqN];exact hn),
    eqQ,eqJ,eqN,eqZ,eqO,eqC]

theorem sheetEveryParamExact (L:CoreLeafOps)(test:PR 6)(q N C:M)(hn:O≤ₚN):
    at3 (sheetEveryParam L test) q N C=O ↔ ∀ j, j≤ₚN →
      eval test (push q (push j (push (fixedCell L N q j)
        (push (fixedCell L N q Z) (push (fixedCell L N q O) (push C Fin.elim0))))))=O := by
  unfold sheetEveryParam at3
  rw [twoE,incE,Equations.proj,pairE,pairE,Equations.proj,Equations.proj,Equations.proj]
  change at2 (every (sheetPointParam L test)) (S N) (pairN q (pairN N C))=O↔_
  rw [everyIff]
  constructor
  · intro h j hj
    rw [←sheetPointParamExact L test q N C j hn hj]
    exact h j (leSucc hj)
  · intro h j hj
    rw [sheetPointParamExact L test q N C j hn (lePred hj)]
    exact h j (lePred hj)

#print axioms sheetEveryParamExact

#print axioms sheetEveryExact
end PALogic.Spec.PA.Signed.Preproof

import OrdinalAnalysisAdaptersBuchholzPi11Proof436.LiteralNNFReplace
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Bridge
open L2Logic.Arithmetized L2Logic.L2 L2Logic.ACA0.Context LogicCommon.Hilbert
open L2Logic.Pi11CA0.Accessibility

def edgePredRel (p : PR 2) (op : PR 3) (R : Formula) (j : Nat) : Relation 1 :=
  .all (.imp (nnfRelation p op R 2) (.mem j (.proj 0)))

def edgeProgressRel (p : PR 2) (op : PR 3) (R : Formula) (j : Nat) : Relation 0 :=
  .all (.imp (edgePredRel p op R j) (.mem j (.proj 0)))

theorem guardDrop {T : L2Form→Prop} (a : PATerm) (Q : L2Form) :
    FormEquiv T (.imp (.eq a a) Q) Q := by
  constructor
  · exact introImp (mp (hyp (by simp)) (eqRefl a))
  · exact introImp (introImp (hyp (by simp)))

theorem projMemEquiv {T : L2Form→Prop} {n : Nat} (ts : Fin n→PATerm) (j : Nat) (i : Fin n) :
    FormEquiv T ((Relation.mem j (.proj i)).compile ts) (.mem (ts i) j) :=
  FormEquiv.ofDerives (fun _=>Relation.memCompileValue (.proj i) ts j (ts i) (eqRefl _))

theorem rowPredEquiv {T : L2Form→Prop} (p : PR 2) (op : PR 3) (i : Nat) (R : Formula)
    (hR : R.lower i) (j : Nat) :
    FormEquiv T (pred (runtimeRowData p op i R hR) j)
      ((edgePredRel p op R j).compile (fun _=>.var 1)) := by
  let ts : Fin 1→PATerm:=fun _=>.var 1
  let us : Fin 2→PATerm:=Fin.cases (.var 0) ts
  let B := Relation.imp (nnfRelation p op R 2) (.mem j (.proj 0))
  have memEq : FormEquiv T (.mem (.var 0) j) ((Relation.mem j (.proj 0)).compile us) :=
    (projMemEquiv us j 0).symm
  have body : FormEquiv T (.imp (edgeFormula p op R) (.imp (.eq (.var 0) (.var 0)) (.mem (.var 0) j)))
      (B.compile us) :=
    (FormEquiv.refl _).imp ((guardDrop _ _).trans memEq)
  have quant : FormEquiv T (.all0 0 (B.compile us)) ((Relation.all B).compile ts) :=
    FormEquiv.ofDerives (fun _=>Relation.compileAllRename B ts 0 (by intro k; decide))
  exact (body.all0 0).trans quant

theorem rowProgressEquiv {T : L2Form→Prop} (p : PR 2) (op : PR 3) (i : Nat) (R : Formula)
    (hR : R.lower i) (j : Nat) :
    FormEquiv T (prog (runtimeRowData p op i R hR) j)
      ((edgeProgressRel p op R j).compile Fin.elim0) := by
  let ts : Fin 1→PATerm:=fun _=>.var 1
  let d:=runtimeRowData p op i R hR
  let B := Relation.imp (edgePredRel p op R j) (.mem j (.proj 0))
  have w : FormEquiv T (.mem (.var 1) j) ((Relation.mem j (.proj 0)).compile ts) :=
    (projMemEquiv ts j 0).symm
  have body : FormEquiv T (.imp (.eq (.var 1) (.var 1)) (.imp (pred d j) (.mem (.var 1) j)))
      (B.compile ts) :=
    (guardDrop _ _).trans ((rowPredEquiv p op i R hR j).imp w)
  have te : ts=Fin.cases (.var 1) Fin.elim0 := by
    funext k
    exact Fin.cases rfl (fun j=>Fin.elim0 j) k
  have quant : FormEquiv T (.all0 1 (B.compile ts)) ((Relation.all B).compile Fin.elim0) := by
    rw [te]
    exact FormEquiv.ofDerives (fun _=>Relation.compileAllRename B Fin.elim0 1 (by intro k; exact Fin.elim0 k))
  exact (body.all0 1).trans quant

#print axioms rowPredEquiv
#print axioms rowProgressEquiv
end ParameterFreeReaders.Buchholz.ID.Candidates

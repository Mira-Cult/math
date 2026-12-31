import PRAL2BridgeMathlib436.LiteralProofValueTransport
import L2LogicMathlib436.ModelObjectQuantifier
import L2Logic.RelationInduction

/-! The internal induction predicate for soundness of the actual
raw proof interpreter; quantifies over both coded model assignments. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge Aperture.Code
open LogicCommon.Hilbert
variable {T : L2.Form→Prop} {Γ : List L2.Form}

def terms2 (a b : Term) : Fin 2→Term := Fin.cases a (Fin.cases b Fin.elim0)
def flipBody (p : PR 2) : PR 2 := composeInputs p (Fin.cases (.proj 1) (Fin.cases (.proj 0) Fin.elim0))
def assignmentBody (concl : PR 2) : PR 4 := composeInputs concl (Fin.cases (.proj 3) (Fin.cases (.proj 2) Fin.elim0))
def bodyTruth (S : Nat) (concl : PR 2) : Relation 2 := .all (.all (satCode S (assignmentBody concl) (.proj 1) (.proj 0)))
def bodySound (S : Nat) (ok concl : PR 2) : Relation 2 := .imp (.check (flipBody ok)) (bodyTruth S concl)

theorem flipBodyValue (p : PR 2) (e n c : Term) :
    D T Γ (graph (flipBody p) (terms2 n e) c) ↔ D T Γ (graph p (terms2 e n) c) := by
  unfold flipBody
  apply graphComposeInputs
  intro i
  refine Fin.cases (eqRefl _) (fun j=>Fin.cases (eqRefl _) (fun z=>Fin.elim0 z) j) i

theorem assignmentBodyValue (concl : PR 2) (e n a b c : Term) (d : D T Γ (graph concl (terms2 e n) c)) :
    D T Γ (graph (assignmentBody concl) (Fin.cases b (Fin.cases a (terms2 n e))) c) := by
  apply (graphComposeInputs concl (Fin.cases (.proj 3) (Fin.cases (.proj 2) Fin.elim0))
    (Fin.cases b (Fin.cases a (terms2 n e))) (terms2 e n) c ?_).mpr d
  intro i
  refine Fin.cases (eqRefl _) (fun j=>Fin.cases (eqRefl _) (fun z=>Fin.elim0 z) j) i

theorem allTwoElim {m : Nat} (r : Relation (m+1+1)) (ts : Fin m→Term) (a b : Term)
    (d : D T Γ ((Relation.all (.all r)).compile ts)) :
    D T Γ (r.compile (Fin.cases b (Fin.cases a ts))) :=
  Relation.allCompileElim r (Fin.cases a ts) b (Relation.allCompileElim (.all r) ts a d)

theorem bodyTruthElimRaw (S : Nat) (concl : PR 2) (e n a b : Term)
    (d : D T Γ ((bodyTruth S concl).compile (terms2 n e))) :
    D T Γ ((satCode S (assignmentBody concl) (.proj 1) (.proj 0)).compile
      (Fin.cases b (Fin.cases a (terms2 n e)))) := by
  exact allTwoElim (T:=T) (Γ:=Γ) (m:=2) (satCode S (assignmentBody concl) (.proj 1) (.proj 0)) (terms2 n e) a b d

theorem bodyTruthReadValue (S : Nat) (concl : PR 2) (e n a b c : Term)
    (val : D T Γ (graph concl (terms2 e n) c)) :
    D T Γ ((satCode S (assignmentBody concl) (.proj 1) (.proj 0)).compile
      (Fin.cases b (Fin.cases a (terms2 n e)))) ↔ D T Γ (satAt S c a b) := by
  let ts : Fin 4→Term := Fin.cases b (Fin.cases a (terms2 n e))
  have vp : D T Γ (graph (assignmentBody concl) ts c) := assignmentBodyValue concl e n a b c val
  have va : D T Γ (graph (.proj 1 : PR 4) ts a):=eqRefl _
  have vb : D T Γ (graph (.proj 0 : PR 4) ts b):=eqRefl _
  have out := satValue S (assignmentBody concl) (.proj 1) (.proj 0) ts c a b vp va vb
  exact out

theorem bodyTruthElim (S : Nat) (concl : PR 2) (e n a b c : Term)
    (d : D T Γ ((bodyTruth S concl).compile (terms2 n e)))
    (val : D T Γ (graph concl (terms2 e n) c)) :
    D T Γ (satAt S c a b) :=
  (bodyTruthReadValue S concl e n a b c val).mp (bodyTruthElimRaw S concl e n a b d)

theorem bodyTruthIntro (S : Nat) (concl : PR 2) (e n c : Term) (val:D T Γ (graph concl (terms2 e n) c))
    (d : ∀ a b : Term,D T Γ (satAt S c a b)) :
    D T Γ ((bodyTruth S concl).compile (terms2 n e)) := by
  apply Relation.allCompileIntroFresh (.all (satCode S (assignmentBody concl) (.proj 1) (.proj 0))) (terms2 n e) []
  intro a _ _ _
  apply Relation.allCompileIntroFresh (satCode S (assignmentBody concl) (.proj 1) (.proj 0)) (Fin.cases (.var a) (terms2 n e)) []
  intro b _ _ _
  exact (satValue (T:=T) (Γ:=Γ) (n:=4) S (assignmentBody concl) (.proj 1) (.proj 0) (Fin.cases (.var b) (Fin.cases (.var a) (terms2 n e)))
    c (.var a) (.var b) (assignmentBodyValue concl e n (.var a) (.var b) c val) (eqRefl _) (eqRefl _)).mpr (d _ _)

theorem bodySoundTruth (S : Nat) (accepted concl : PR 2) (e n : Term) (d : D T Γ ((bodySound S accepted concl).compile (terms2 n e)))
    (ok:D T Γ (graph accepted (terms2 e n) (.num 1))) : D T Γ ((bodyTruth S concl).compile (terms2 n e)) :=
  mp d ((flipBodyValue accepted e n (.num 1)).mpr ok)

theorem bodySoundIntro (S : Nat) (accepted concl : PR 2) (e n : Term)
    (h : D T (Γ++[graph accepted (terms2 e n) (.num 1)]) ((bodyTruth S concl).compile (terms2 n e))) :
    D T Γ ((bodySound S accepted concl).compile (terms2 n e)) := by
  change D T Γ (.imp (graph (flipBody accepted) (terms2 n e) (.num 1)) ((bodyTruth S concl).compile (terms2 n e)))
  apply introImp
  let Δ:=Γ++[graph (flipBody accepted) (terms2 n e) (.num 1)]
  have d:D T Δ (graph accepted (terms2 e n) (.num 1)):=
    (flipBodyValue accepted e n (.num 1)).mp (hyp (by simp [Δ]))
  exact mp (weaken (introImp h) (fun q hq=>List.mem_append_left _ hq)) d

theorem bodySoundPrefixElim (S : Nat) (accepted concl : PR 2) (e : Term) (x y z : Nat) (hx : x∉e.vars)
    (p : D T Γ (indPrefix x y ((bodySound S accepted concl).compile (terms2 (.var x) e))))
    (hz : z∉boundNums ((bodySound S accepted concl).compile (terms2 (.var x) e)))
    (xy:x≠y) (lt : D T Γ (.lt (.var z) (.var y))) :
    D T Γ ((bodySound S accepted concl).compile (terms2 (.var z) e)) := by
  let P:=(bodySound S accepted concl).compile (terms2 (.var x) e)
  have safe : SafeSubst0 x (.var z) P:=safeVarOfNoBind x z P hz
  have h := all0Elim p (.var z) (show SafeSubst0 x (.var z) (.imp (.lt (.var x) (.var y)) P) from ⟨trivial,safe⟩)
  have h' : D T Γ (.imp (.lt (.var z) (.var y)) (P.subst0 x (.var z))) := by
    simpa only [L2.Form.subst0,Term.subst,ite_true,Ne.symm xy,ite_false] using h
  have eq : (fun i=>(terms2 (.var x) e i).subst x (.var z))=terms2 (.var z) e := by
    funext i
    refine Fin.cases (by simp [terms2,Term.subst]) (fun j=>Fin.cases ?_ (fun l=>Fin.elim0 l) j) i
    exact term_subst_of_not_mem _ _ _ hx
  have k := (Relation.compileSubstDerives (bodySound S accepted concl) (terms2 (.var x) e) x (.var z) safe).mp (mp h' lt)
  rwa [eq] at k

#print axioms bodyTruthIntro
#print axioms bodySoundPrefixElim
end L2Logic.CodedOmega.Literal.L2Transfer

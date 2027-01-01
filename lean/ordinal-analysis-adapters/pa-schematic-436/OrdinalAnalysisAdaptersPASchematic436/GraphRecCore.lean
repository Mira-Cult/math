import OrdinalAnalysisAdaptersPASchematic436.GraphValueCode
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
namespace PALogic.Schematic.Numeric
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open PALogic.Spec.PA.Certificate.NumericalCheck
open PALogic.PRRepresentation
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M]

/-- Actual proof programs in the ordinary PR recursor. The parameters
are the common alpha offset and the original recursion parameters. -/
def recBaseArgs {m:Nat}:Fin m→PR (m+1) := fun i=>.proj i.succ
def recStepArgs {m:Nat}:Fin m→PR (m+3) := fun i=>.proj i.succ.succ.succ

def recPrevValue {m:Nat}(b:PR m)(s:PR (m+2)):PR (m+3) :=
  .comp (.recN b s) (Fin.cases (.proj 1) recStepArgs)

def recStepInputs {m:Nat}(b:PR m)(s:PR (m+2)):Fin (m+2)→PR (m+3) :=
  Fin.cases (recPrevValue b s) (Fin.cases (.proj 1) recStepArgs)

def recBaseCode {m:Nat}(b:PR m)(s:PR (m+2))(cert:Nat)(child:PR (m+1)):PR (m+1) :=
  zeroGraphProof b s cert (.proj 0) recBaseArgs (.comp b recBaseArgs) child

def recStepCode {m:Nat}(b:PR m)(s:PR (m+2))(cert:Nat)(child:PR (m+3)):PR (m+3) :=
  succGraphProof b s cert (.proj 2) recStepArgs (.proj 1) (recPrevValue b s)
    (.comp s (recStepInputs b s)) (.proj 0) child

def recGraphCourse {m:Nat}(b:PR m)(s:PR (m+2))(cb cs:Nat)(baseChild:PR (m+1))(stepChild:PR (m+3)):PR (m+2) :=
  .recN (recBaseCode b s cb baseChild) (recStepCode b s cs stepChild)

theorem recGraphCourseValid {m:Nat}(b:PR m)(s:PR (m+2))(cb cs:Nat)
    (baseChild:PR (m+1))(stepChild:PR (m+3))(o:M)(rs:Fin m→M)(n:M)
    (hb:test checkedPR cb (encodeFormula (graphZeroLaw b s))=1)
    (hs:test checkedPR cs (encodeFormula (graphSuccLaw b s))=1)
    (boundb:lit (formCode (graphZeroLaw b s))<ₚ o)
    (bounds:lit (formCode (graphSuccLaw b s))<ₚ o)
    (hbase:VProof (eval baseChild (push o rs)) (graphModelFormula b o rs))
    (hstep:∀ i prev:M, VProof (eval stepChild (push prev (push i (push o rs))))
      (graphModelFormula s o (push (eval (.recN b s) (push i rs)) (push i rs)))) :
    VProof (eval (recGraphCourse b s cb cs baseChild stepChild) (push n (push o rs)))
      (graphModelFormula (.recN b s) o (push n rs)) := by
  have all:∀ j:M,VProof (eval (recGraphCourse b s cb cs baseChild stepChild) (push j (push o rs)))
      (graphModelFormula (.recN b s) o (push j rs)) := by
    apply Aperture.PRA.Model.induction
      (fun j=>VProof (eval (recGraphCourse b s cb cs baseChild stepChild) (push j (push o rs)))
      (graphModelFormula (.recN b s) o (push j rs)))
      (by
        unfold VProof at2
        apply QF.eq
        · apply Term.call checkedPR
          intro j
          refine Fin.cases ?_ (fun l=>Fin.cases ?_ (fun q=>q.elim0) l) j
          · change Term (fun i=>eval (recGraphCourse b s cb cs baseChild stepChild) (push i (push o rs)))
            apply Term.call
            intro l
            refine Fin.cases Term.arg (fun q=>Term.par ((push o rs) q)) l
          · change Term (fun i=>graphModelFormula (.recN b s) o (push i rs))
            unfold graphModelFormula
            apply Term.call
            intro l
            refine Fin.cases (Term.par o) (fun q=>Fin.cases Term.arg (fun r=>Term.par (rs r)) q) l
        · exact Term.par (S Z))
    · let v:=push o rs
      have hchild:VProof (eval baseChild v) (eval (graphNumeral b (.proj 0) recBaseArgs (.comp b recBaseArgs)) v):=by
        change VProof (eval baseChild v) (eval (graphValueCode b (.proj 0) recBaseArgs) v)
        rw [graphValueRead,Equations.proj]
        change VProof _ (graphModelFormula b o _)
        have er:(fun i=>eval (recBaseArgs i) v)=rs:=by funext i;unfold recBaseArgs;rw [Equations.proj];rfl
        rw [er];exact hbase
      have h:=zeroGraphProofValid b s cb (.proj 0) recBaseArgs (.comp b recBaseArgs) baseChild v hb
        (by rw [Equations.proj];exact boundb) hchild
      unfold recGraphCourse
      rw [Equations.recZ]
      change VProof (eval (zeroGraphProof b s cb (.proj 0) recBaseArgs (.comp b recBaseArgs) baseChild) v) _
      have he:eval (graphNumeral (.recN b s) (.proj 0) (Fin.cases .zero recBaseArgs) (.comp b recBaseArgs)) v=
          graphModelFormula (.recN b s) o (push Z rs):=by
        unfold graphModelFormula graphValueCode
        apply graphNumeralCross
        · intro i
          refine Fin.cases ?_ (fun j=>?_) i
          · rw [Fin.cases_zero,Equations.zero,Equations.proj];rfl
          · rw [Fin.cases_succ,Equations.proj];unfold recBaseArgs;rw [Equations.proj];rfl
        · rw [Equations.comp,Equations.comp]
          have er:(fun i=>eval (recBaseArgs i) v)=rs:=by funext i;unfold recBaseArgs;rw [Equations.proj];rfl
          rw [er]
          have e:(fun i=>eval (.proj i.succ) (push o (push Z rs)))=push Z rs:=by funext i;rw [Equations.proj];rfl
          rw [e,Equations.recZ]
        · rw [Equations.proj,Equations.proj];rfl
      rw [he] at h;exact h
    · intro j ih
      let prev:=eval (recGraphCourse b s cb cs baseChild stepChild) (push j (push o rs))
      let v:=push prev (push j (push o rs))
      have ers:(fun i=>eval (recStepArgs i) v)=rs:=by funext i;unfold recStepArgs;rw [Equations.proj];rfl
      have ep:eval (recPrevValue b s) v=eval (.recN b s) (push j rs):=by
        unfold recPrevValue
        rw [Equations.comp]
        congr 1
        funext i
        refine Fin.cases ?_ (fun l=>?_) i
        · change eval (.proj (1:Fin (m+3))) v=j;rw [Equations.proj];rfl
        · exact congrFun ers _
      have ei:(fun i=>eval (recStepInputs b s i) v)=push (eval (.recN b s) (push j rs)) (push j rs):=by
        funext i
        refine Fin.cases ?_ (fun l=>Fin.cases ?_ (fun q=>?_) l) i
        · exact ep
        · change eval (.proj (1:Fin (m+3))) v=j;rw [Equations.proj];rfl
        · exact congrFun ers _
      have hp:VProof (eval (.proj (0:Fin (m+3))) v)
        (eval (graphNumeral (.recN b s) (.proj 2) (Fin.cases (.proj 1) recStepArgs) (recPrevValue b s)) v):=by
        rw [Equations.proj]
        change VProof prev _
        have e:eval (graphNumeral (.recN b s) (.proj 2) (Fin.cases (.proj 1) recStepArgs) (recPrevValue b s)) v=
          graphModelFormula (.recN b s) o (push j rs):=by
          unfold graphModelFormula graphValueCode
          apply graphNumeralCross
          · intro i;refine Fin.cases ?_ (fun q=>?_) i
            · rw [Fin.cases_zero,Equations.proj,Equations.proj];rfl
            · rw [Fin.cases_succ,Equations.proj];exact congrFun ers q
          · rw [ep,Equations.comp]
            congr 1
            funext i;rw [Equations.proj];rfl
          · rw [Equations.proj,Equations.proj];rfl
        rw [e];exact ih
      have hchild:VProof (eval stepChild v) (eval (graphNumeral s (.proj 2) (recStepInputs b s) (.comp s (recStepInputs b s))) v):=by
        change VProof (eval stepChild v) (eval (graphValueCode s (.proj 2) (recStepInputs b s)) v)
        rw [graphValueRead,Equations.proj,ei]
        exact hstep j prev
      have h:=succGraphProofValid b s cs (.proj 2) recStepArgs (.proj 1) (recPrevValue b s)
        (.comp s (recStepInputs b s)) (.proj 0) stepChild v hs
        (by rw [Equations.proj];exact bounds) hp hchild
      have he:eval (graphNumeral (.recN b s) (.proj 2) (Fin.cases (inc (.proj 1)) recStepArgs) (.comp s (recStepInputs b s))) v=
          graphModelFormula (.recN b s) o (push (S j) rs):=by
        unfold graphModelFormula graphValueCode
        apply graphNumeralCross
        · intro i;refine Fin.cases ?_ (fun q=>?_) i
          · rw [Fin.cases_zero,incE,Equations.proj,Equations.proj];rfl
          · rw [Fin.cases_succ,Equations.proj];exact congrFun ers q
        · rw [Equations.comp,Equations.comp,ei]
          have e:(fun i=>eval (.proj i.succ) (push o (push (S j) rs)))=push (S j) rs:=by funext i;rw [Equations.proj];rfl
          rw [e,Equations.recS]
        · rw [Equations.proj,Equations.proj];rfl
      unfold recGraphCourse
      rw [Equations.recS]
      rw [he] at h
      exact h
  exact all n
#print axioms recGraphCourseValid
end PALogic.Schematic.Numeric

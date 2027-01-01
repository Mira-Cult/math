import OrdinalAnalysisAdaptersPAClockReflection436.K2K3Ingress
import OrdinalAnalysisAdaptersPAClockReflection436.QuantifierIngress
import OrdinalAnalysisAdaptersPAClockReflection436.IdentityExecution
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.MacroPrefix
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open Aperture.PRA.Packed.Parametric
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.Identity
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M] {k:Nat}
attribute [local instance] Classical.propDecidable
attribute [local irreducible] principalPR logicalSizePR
/-- The finite scripted axiom prefix stores stage, fixed source argument
triple, original retained source sequent, and the saved numerical reply.
No universal PR evaluator or proof search is used. -/
def stageP :PR 1:=first
def argsP :PR 1:=one first second
def aP :PR 1:=one first argsP
def bP :PR 1:=one first (one second argsP)
def cP :PR 1:=one second (one second argsP)
def baseP :PR 1:=one first (one second second)
def saveP :PR 1:=one second (one second second)
def macroNode (s a b c w n:PR k):PR k:=pair s (pair (pair a (pair b c)) (pair w n))
def macroNodeM (s a b c w n:M):M:=pairN s (pairN (pairN a (pairN b c)) (pairN w n))
def stage (p:M):M:=at1 stageP p
def argA (p:M):M:=at1 aP p
def argB (p:M):M:=at1 bP p
def argC (p:M):M:=at1 cP p
def base (p:M):M:=at1 baseP p
def saved (p:M):M:=at1 saveP p
private theorem atOne (f g:PR 1)(x:M):at1 (one f g) x=at1 f (at1 g x):=by unfold at1;rw [oneE];rfl

theorem macroFields (s a b c w n:M):let p:=macroNodeM s a b c w n
    stage p=s∧argA p=a∧argB p=b∧argC p=c∧base p=w∧saved p=n:=by
  simp only [stage,argA,argB,argC,base,saved,stageP,aP,bP,cP,baseP,saveP,argsP,macroNodeM,atOne,fE,gE,fstPair,sndPair,true_and,and_true]

theorem macroNodeRead (s a b c w n:PR k)(v:Fin k→M):eval (macroNode s a b c w n) v=macroNodeM (eval s v) (eval a v) (eval b v) (eval c v) (eval w v) (eval n v):=by unfold macroNode macroNodeM;simp only [pairE]

/-- Static finite dispatch on original numerical stage. -/
def chooseStage (s:PR k):List (Nat×PR k)→PR k→PR k
  | [],other=>other
  | (i,p)::ps,other=>eqIf s (constant i) p (chooseStage s ps other)

theorem chooseStageEval (s:PR k)(ls:List (Nat×PR k))(other:PR k)(v:Fin k→M):
    eval (chooseStage s ls other) v=(if let some p:=ls.find? (fun z=>eval s v=lit z.1) then eval p.2 v else eval other v):=by
  induction ls with
  | nil=>rfl
  | cons q qs ih=>
    rw [chooseStage,eqIfE',constE]
    unfold List.find?
    by_cases H:eval s v=lit q.1
    · rw [ite_eq_left H];simp [H]
    · rw [ite_eq_right H,ih];simp [H]

/-- Exact original raw signed principal expansion. The macro local
Rule view is the existing common ABI except internal tag 8 denotes
both original positive-disjunction children in one step. -/
def macroRuleView (principal witness i:PR k):PR k:=
  let r:=two principalPR principal witness
  let tag:=one first r
  let l:=lhsView r;let b:=rhsView r
  pair (eqIf tag (constant 2) (constant 8) tag) (pair principal (pair witness (eqIf tag (constant 1) (chooseZero i l b) l)))
noncomputable def macroRuleViewM (principal witness i:M):M:=
  let r:=principalM principal witness
  pairN (if F r=lit 2 then lit 8 else F r) (pairN principal (pairN witness (if F r=O then if i=Z then F (G r) else G (G r) else F (G r))))

theorem macroRuleViewRead (a n i:PR k)(v:Fin k→M):eval (macroRuleView a n i) v=macroRuleViewM (eval a v) (eval n v) (eval i v):=by
  unfold macroRuleView macroRuleViewM
  simp only [pairE,eqIfE',oneE,twoE,chooseE,fE,gE,lhsView,rhsView,constE]
  rw [show (lit 1:M)=O from rfl]
  have condIf (x y z:M):cond x y z=if x=Z then y else z:=by by_cases h:x=Z;rw [h,condZ,ite_eq_left rfl];rw [condNZ h,ite_eq_right h]
  simp only [condIf];rfl

def macroExpand (principal witness i w:PR k):PR k:=
  let r:=two principalPR principal witness
  let tag:=one first r
  let l:=lhsView r;let b:=rhsView r
  eqIf tag (constant 2) (prepend l (prepend b w))
    (prepend (eqIf tag (constant 1) (chooseZero i l b) l) w)
noncomputable def macroExpandM (principal witness i w:M):M:=
  let r:=principalM principal witness
  if F r=lit 2 then consN (F (G r)) (consN (G (G r)) w)
  else consN (if F r=O then if i=Z then F (G r) else G (G r) else F (G r)) w

theorem macroExpandRead (a n i w:PR k)(v:Fin k→M):eval (macroExpand a n i w) v=macroExpandM (eval a v) (eval n v) (eval i v) (eval w v):=by
  unfold macroExpand macroExpandM
  simp only [eqIfE',oneE,twoE,chooseE,fE,gE,lhsView,rhsView,constE,prepend,incE,pairE]
  rw [show (lit 1:M)=O from rfl]
  have condIf (x y z:M):cond x y z=if x=Z then y else z:=by by_cases h:x=Z;rw [h,condZ,ite_eq_left rfl];rw [condNZ h,ite_eq_right h]
  simp only [condIf];rfl

/-- Continue (tag0) keeps exactly the fixed source frame; exit (tag1)
uses the existing raw ordinary identity code. -/
def continueMacro (p s n:PR k):PR k:=pair .zero (macroNode s (one aP p) (one bP p) (one cP p) (one baseP p) n)
def exitIdentity (a w:PR k):PR k:=pair (constant 1) (node .zero a w .zero)

theorem continueRead (p s n:PR k)(v:Fin k→M):eval (continueMacro p s n) v=pairN Z (macroNodeM (eval s v) (argA (eval p v)) (argB (eval p v)) (argC (eval p v)) (base (eval p v)) (eval n v)):=by unfold continueMacro;rw [pairE,Equations.zero,macroNodeRead];simp only [oneE];rfl
theorem exitRead (a w:PR k)(v:Fin k→M):eval (exitIdentity a w) v=pairN O (nodeM Z (eval a v) (eval w v) Z):=by unfold exitIdentity;rw [pairE,constE,nodeExact,Equations.zero];rfl

/-- Shared finite count for prefix stages; after stage ≤5 it retains
one more tick than the maximum identity counter based on the root
logical size. -/
def macroCountCode (root s:PR k):PR k:=
  let n:=one logicalSizePR root
  add (inc (add n n)) (sub (constant 6) s)
def macroCountM (root s:M):M:=S (at1 logicalSizePR root⊕ₚat1 logicalSizePR root)⊕ₚ(lit 6⊖ₚs)

theorem macroCountRead (root s:PR k)(v:Fin k→M):eval (macroCountCode root s) v=macroCountM (eval root v) (eval s v):=by unfold macroCountCode macroCountM;simp only [addE,incE,oneE,subE,constE]
#print axioms macroFields
#print axioms macroRuleViewRead
#print axioms macroExpandRead
end PALogic.Spec.PA.Signed.MacroPrefix

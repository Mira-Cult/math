import OrdinalAnalysisAdaptersPAClockReflection436.GraphFalseBeta
import OrdinalAnalysisAdaptersPAClockReflection436.PowerThree
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.FalsePlan
open PALogic.Spec.PA PALogic.Spec.PA.NumericSyntax
open PALogic.Spec.PA.Signed.Preproof (power3 power3Zero power3Succ power3Growth power3Mono)
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open L2Logic.CodedOmega.Literal.L2Transfer.ArithLaws
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable

/-- Fixed syntactic weight, not the evaluated size of a PR computation.
The only selected universal indices in graph falsification are bounded
by actual terms (e.g. the recursion count), and all their variable
values are tracked separately by the numerical resource invariant. -/
def termWeight : Term→Nat
  | .var _=>1
  | .zero=>1
  | .succ t=>termWeight t+1
  | .add t u=>termWeight t+termWeight u+1
  | .mul t u=>termWeight t+termWeight u+1

theorem pow3Mul (a b:M):power3 (a⊕ₚb)=timesM (power3 a) (power3 b):=by
  apply Model.induction (fun b=>power3 (a⊕ₚb)=timesM (power3 a) (power3 b)) (by unfold power3 timesM;pra_matrix)
  · rw [addZ,power3Zero,mulMOneRight]
  · intro i ih
    rw [addS,power3Succ,ih,power3Succ,mulMAddRight,mulMAddRight]
theorem power3OneLe (a:M):O≤ₚpower3 a:=leTrans (leSucc (leZ _)) (power3Growth _)
theorem nextPowBound (a:M):S (power3 a)≤ₚpower3 (S a):=by
  rw [power3Succ]
  have h:=leAddLeft (power3 a) (power3OneLe a)
  change power3 a⊕ₚS Z≤ₚpower3 a⊕ₚpower3 a at h
  rw [addS,addZ] at h
  exact leTrans h (leParts _ _)
theorem doublePowBound (a b:M):power3 a⊕ₚpower3 b≤ₚpower3 (S (a⊕ₚb)):=by
  rw [power3Succ,pow3Mul]
  have x:power3 a≤ₚtimesM (power3 a) (power3 b):=by
    rw [mulMComm]
    have h:=mulMLe O (power3 b) (power3 a) (power3OneLe b)
    rw [mulMOneLeft] at h;exact h
  have y:power3 b≤ₚtimesM (power3 a) (power3 b):=by
    have h:=mulMLe O (power3 a) (power3 b) (power3OneLe a)
    rw [mulMOneLeft] at h;exact h
  exact leTrans (leTrans (leAddRight x _) (leAddLeft _ y)) (leParts _ _)
private theorem litAddLocal (a b:Nat):(lit (a+b):M)=lit a⊕ₚlit b := by
  induction b with
  |zero=>rw [Nat.add_zero];change lit a=lit a⊕ₚZ;rw [addZ]
  |succ b ih=>change S (lit (a+b))=lit a⊕ₚS (lit b);rw [addS,ih]
private theorem weightSuccExp (a:Nat)(k:M):timesM (lit (a+1)) (S k)=timesM (lit a) (S k)⊕ₚS k:=by
  change timesM (S (lit a)) (S k)=_;rw [timesMSucc]
private theorem weightBinExp (a b:Nat)(k:M):
    timesM (lit (a+b+1)) (S k)=(timesM (lit a) (S k)⊕ₚtimesM (lit b) (S k))⊕ₚS k:=by
  rw [weightSuccExp,litAddLocal,mulMAddLeft]
theorem termPowerBound (t:Term)(e k:M)(env:∀i∈t.vars,val (.var i) e≤ₚk):
    val t e≤ₚpower3 (timesM (lit (termWeight t)) (S k)) := by
  induction t with
  |var i=>
    change val (.var i) e≤ₚpower3 (timesM (O:M) (S k))
    rw [mulMOneLeft]
    exact leTrans (env i (by simp [Term.vars])) (leTrans (leStep _) (leTrans (leStep _) (power3Growth (S k))))
  |zero=>rw [valZero];exact leZ _
  |succ t ih=>
    have h:=ih (by simpa [Term.vars] using env)
    change val (.succ t) e≤ₚpower3 (timesM (lit (termWeight t+1)) (S k))
    rw [valSucc,weightSuccExp]
    have le:S (timesM (lit (termWeight t)) (S k))≤ₚtimesM (lit (termWeight t)) (S k)⊕ₚS k:=by rw [addS];exact leSucc (leParts _ _)
    exact leTrans (leSucc h) (leTrans (nextPowBound _) (power3Mono _ _ le))
  |add t u ih jh=>
    have h:=ih (fun i hi=>env i (by simp [Term.vars,hi]))
    have j:=jh (fun i hi=>env i (by simp [Term.vars,hi]))
    change val (.add t u) e≤ₚpower3 (timesM (lit (termWeight t+termWeight u+1)) (S k))
    rw [valAdd,weightBinExp]
    have le:S (timesM (lit (termWeight t)) (S k)⊕ₚtimesM (lit (termWeight u)) (S k))≤ₚ
      (timesM (lit (termWeight t)) (S k)⊕ₚtimesM (lit (termWeight u)) (S k))⊕ₚS k:=by rw [addS];exact leSucc (leParts _ _)
    exact leTrans (leTrans (leAddRight h _) (leAddLeft _ j)) (leTrans (doublePowBound _ _) (power3Mono _ _ le))
  |mul t u ih jh=>
    have h:=ih (fun i hi=>env i (by simp [Term.vars,hi]))
    have j:=jh (fun i hi=>env i (by simp [Term.vars,hi]))
    change val (.mul t u) e≤ₚpower3 (timesM (lit (termWeight t+termWeight u+1)) (S k))
    rw [valMul,weightBinExp]
    have m:timesM (val t e) (val u e)≤ₚtimesM
      (power3 (timesM (lit (termWeight t)) (S k))) (power3 (timesM (lit (termWeight u)) (S k))) := by
      apply leTrans (mulMLe _ _ _ h)
      rw [mulMComm _ (val u e),mulMComm _ (power3 (timesM (lit (termWeight u)) (S k)))]
      exact mulMLe _ _ _ j
    rw [←pow3Mul] at m
    exact leTrans m (power3Mono _ _ (leParts _ _))
def markerReserve (B k:M):M:=power3 (S (power3 (timesM B (S k))⊕ₚB))
theorem selectedTermReadiness (t:Term)(e k B c i:M)
    (env:∀j∈t.vars,val (.var j) e≤ₚk)(weight:lit (termWeight t)≤ₚB)
    (ready:markerReserve B k≤ₚc)(chosen:i<ₚval t e):
    i≤ₚc∧power3 (S i)≤ₚc∧S (timesM (lit 3) (i⊕ₚB))≤ₚc := by
  let d:=power3 (timesM B (S k))
  let x:=d⊕ₚB
  have upper:val t e≤ₚd:=leTrans (termPowerBound _ _ _ env) (power3Mono _ _ (mulMLe _ _ _ weight))
  have hi:S i≤ₚd:=leTrans chosen upper
  have xLe:S i≤ₚS x:=leTrans hi (leTrans (leParts d B) (leStep _))
  have bound:power3 (S i)≤ₚc:=leTrans (power3Mono _ _ xLe) ready
  have iz:i≤ₚc:=leTrans (leTrans (leStep _) (leTrans (leStep _) (power3Growth (S i)))) bound
  have le:i⊕ₚB≤ₚx:=leAddRight (leTrans (leStep _) hi) _
  have mul:timesM (lit 3) (i⊕ₚB)≤ₚtimesM (lit 3) x:=by
    rw [mulMComm (lit 3),mulMComm (lit 3) x];exact mulMLe _ _ _ le
  have p:S (timesM (lit 3) x)≤ₚpower3 (S x):=by
    have z:timesM (lit 3) (S x)≤ₚtimesM (lit 3) (power3 x):=by rw [mulMComm (lit 3),mulMComm (lit 3) (power3 x)];exact mulMLe _ _ _ (power3Growth _)
    rw [timesMSuccRight] at z
    have h:S (timesM (lit 3) x)≤ₚtimesM (lit 3) x⊕ₚlit 3:=by
      have q:=leAddLeft (timesM (lit 3) x) (show (O:M)≤ₚlit 3 from leSucc (leZ _))
      change timesM (lit 3) x⊕ₚS Z≤ₚtimesM (lit 3) x⊕ₚlit 3 at q
      rw [addS,addZ] at q;exact q
    have eq:timesM (lit 3) (power3 x)=power3 (S x):=by
      rw [power3Succ]
      change at2 PALogic.Spec.PA.NumericSyntax.mulPR (lit 3) (power3 x)=_
      exact PALogic.Spec.PA.Signed.Preproof.tripleMul _
    exact leTrans h (eq ▸ z)
  exact ⟨iz,bound,leTrans (leSucc mul) (leTrans p ready)⟩
#print axioms termPowerBound
#print axioms selectedTermReadiness
end PALogic.Spec.PA.Signed.FalsePlan

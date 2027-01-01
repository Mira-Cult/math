import OrdinalAnalysisAdaptersPAClockReflection436.SourceTermHeadroom
import OrdinalAnalysisAdaptersPAClockReflection436.ProperLocalLaws
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace PALogic.Spec.PA.Signed.FalsePlan
open PALogic.Spec.PA.Signed.Preproof (power3 power3PR power3Growth power3Mono power3Succ power3Zero GrowLaw)
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open L2Logic.CodedOmega.Literal.L2Transfer.ArithLaws
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]

/-- Uniform conservative source cap growth for actual original term
evaluation at a non-universal step; the universal step itself installs
its supplied numeral and uses capAfter without applying this grow. -/
def quadraticGrowPR : PR 1:=one power3PR (two PALogic.Spec.PA.NumericSyntax.mulPR (inc (inc (.proj 0))) (inc (inc (.proj 0))))
theorem quadraticGrowExact (k:M):at1 quadraticGrowPR k=power3 (timesM (S (S k)) (S (S k))):=by
  unfold quadraticGrowPR at1;simp only [oneE,twoE,incE,Equations.proj];rfl
theorem squareMono (a b:M)(h:a≤ₚb):timesM a a≤ₚtimesM b b:=by
  apply leTrans (mulMLe _ _ _ h)
  rw [mulMComm b a]
  exact mulMLe _ _ _ h
theorem quadraticGrowLaw : GrowLaw (M:=M) quadraticGrowPR :=by
  constructor
  · intro a
    rw [quadraticGrowExact]
    have h:S (S a)≤ₚtimesM (S (S a)) (S (S a)):=by
      have p:=mulMLe O (S (S a)) (S (S a)) (leSucc (leZ _))
      rw [mulMOneLeft] at p;exact p
    exact leTrans (leStep _) (leTrans (leStep _) (leTrans h (leTrans (leStep _) (power3Growth _))))
  · intro a b h
    rw [quadraticGrowExact,quadraticGrowExact]
    exact power3Mono _ _ (squareMono _ _ (leSucc (leSucc h)))
theorem quadraticGrowPayment (k B c:M)(_hk:lit 4≤ₚk)(hB:lit 4≤ₚB)
    (ready:markerReserve B k≤ₚc):at1 quadraticGrowPR k≤ₚc:=by
  rw [quadraticGrowExact]
  let v:=S (S k)
  have x2:lit 2≤ₚv:=leSucc (leSucc (leZ _))
  have sq:timesM v v≤ₚtimesM v (S v):=by
    rw [mulMComm v (S v)]
    exact mulMLe _ _ _ (leStep _)
  have exp:timesM v v≤ₚpower3 v:=leTrans sq (squareLinearPower _ x2)
  have B2:lit 2≤ₚB:=leTrans (show (lit 2:M)≤ₚlit 4 from leTrans (leStep _) (leStep _)) hB
  have p:v≤ₚtimesM B (S k):=by
    have m:=mulMLe (lit 2) B (S k) B2
    have s:S (S k)≤ₚS k⊕ₚS k:=by
      have r:=leAddLeft (S k) (leSucc (leZ k))
      change S k⊕ₚS Z≤ₚS k⊕ₚS k at r
      rwa [addS,addZ] at r
    have e:timesM (lit 2) (S k)=S k⊕ₚS k:=by
      change timesM (S O) (S k)=_
      rw [timesMSucc,mulMOneLeft]
    exact leTrans s (e ▸ m)
  have d:power3 v≤ₚpower3 (timesM B (S k)):=power3Mono _ _ p
  exact leTrans (power3Mono _ _ (leTrans exp d))
    (leTrans (power3Mono _ _ (leTrans (leParts _ B) (leStep _))) ready)
theorem quadraticGrowPaysTerm (D k value:M)(hD:D≤ₚk)
    (h:value≤ₚpower3 (timesM (S D) (S k))):
    value≤ₚat1 quadraticGrowPR k:=by
  rw [quadraticGrowExact]
  exact leTrans h (power3Mono _ _ (leTrans (mulMLe _ _ _ (leSucc hD)) (squareMono _ _ (leStep _))))
theorem quadraticGrowTermMargin (k v:M)(h:v≤ₚpower3 (timesM (S k) (S k))):
    v⊕ₚlit 6≤ₚat1 quadraticGrowPR k:=by
  let a:=timesM (S k) (S k)
  have a1:O≤ₚa:=by
    have p:=mulMLe O (S k) (S k) (leSucc (leZ _))
    rw [mulMOneLeft] at p
    exact leTrans (leSucc (leZ _)) p
  have pow3a:lit 3≤ₚpower3 a:=by
    have q:=power3Mono O a a1
    have eq:power3 (O:M)=lit 3:=by change power3 (S Z)=_;rw [power3Succ,power3Zero];simp [O,addS,addZ];rfl
    rwa [eq] at q
  have margin:power3 a⊕ₚlit 6≤ₚpower3 (S a):=by
    rw [power3Succ]
    have h6:lit 6≤ₚpower3 a⊕ₚpower3 a:=by
      have e:(lit 3:M)⊕ₚlit 3=lit 6:=by simp [lit,addS,addZ]
      rw [←e]
      exact leTrans (leAddRight pow3a _) (leAddLeft _ pow3a)
    have le:=leAddLeft (power3 a) h6
    rwa [←addAssoc] at le
  have exp:S a≤ₚtimesM (S (S k)) (S (S k)):=by
    rw [timesMSucc]
    have h:=squareMono (S k) (S (S k)) (leStep _)
    have h':a≤ₚtimesM (S k) (S (S k)):=by
      rw [mulMComm (S k) (S (S k))]
      exact mulMLe _ _ _ (leStep _)
    have z:=leAddLeft (timesM (S k) (S (S k))) (leSucc (leZ (S k)))
    change timesM (S k) (S (S k))⊕ₚS Z≤ₚtimesM (S k) (S (S k))⊕ₚS (S k) at z
    rw [addS,addZ] at z
    exact leTrans (leSucc h') z
  rw [quadraticGrowExact]
  exact leTrans (leAddRight h _) (leTrans margin (power3Mono _ _ exp))
theorem quadraticGrowCapMargin (k v:M)(h:v≤ₚk):v⊕ₚlit 6≤ₚat1 quadraticGrowPR k:=by
  have a:S k≤ₚtimesM (S k) (S k):=by
    have p:=mulMLe O (S k) (S k) (leSucc (leZ _))
    rw [mulMOneLeft] at p;exact p
  exact quadraticGrowTermMargin _ _ (leTrans h (leTrans (leStep _) (leTrans a (leTrans (leStep _) (power3Growth _)))))
#print axioms quadraticGrowCapMargin
#print axioms quadraticGrowTermMargin
#print axioms quadraticGrowLaw
#print axioms quadraticGrowPayment
#print axioms quadraticGrowPaysTerm
end PALogic.Spec.PA.Signed.FalsePlan

import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedNumeralTransport
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.SelectedRecordFields
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.DecoratedRepresentation
import OrdinalAnalysisAdaptersOrbitPositionsTyped436.TagDescriptor
set_option autoImplicit false
namespace NativeLongAsk.IterativeCollapseTerms
open NativeLazyReceipt NativeQuery.NativeSelectedSemantics
open OrderPotential OrderFormation OrderGradedTyping IterativeCollapseTypes
open NativeLongAsk.ParametricPR.Typed
variable {g : Nat}

def Decorated.tag : Decorated→Nat
  | .leaf a|.succ a _|.limit a _ _=>a
def Decorated.kindCode : Decorated→Nat
  | .leaf _=>0 | .succ _ _=>1 | .limit _ _ _=>2
def Decorated.prevCode : Decorated→Nat
  | .succ _ d=>d.tag | _=>0
def Decorated.childCode : Decorated→Nat→Nat
  | .limit _ _ ds=>fun n=>(ds n).tag | _=>fun _=>0
def Decorated.coverCode : Decorated→Nat→Nat
  | .limit _ f _=>f | _=>fun _=>0

def descTagRaw (t : Term) : Term := rawProject DescFields CN 4 t
def descKindRaw (t : Term) : Term := rawProject DescFields CN 3 t
def descPrevRaw (t : Term) : Term := rawProject DescFields CN 2 t
def descChildrenRaw (t : Term) : Term := rawProject DescFields (.arr CN CN) 1 t
def descCoverRaw (t : Term) : Term := rawProject DescFields (.arr CN CN) 0 t

def DescValue (d : Decorated) (t : Term) : Prop :=
  NumRep d.tag (descTagRaw t) ∧ NumRep d.kindCode (descKindRaw t) ∧ NumRep d.prevCode (descPrevRaw t) ∧
    MaskRep d.childCode (descChildrenRaw t) ∧ MaskRep d.coverCode (descCoverRaw t)

def DescRep (d : Decorated) (t : Term) : Prop :=
  ∃ v,Silent t v ∧ Value v ∧ DescValue d v

theorem DescRep.prefix {d : Decorated} {t u : Term} (h : Silent t u) (r : DescRep d u) : DescRep d t := by
  obtain ⟨v,he,hv,hr⟩:=r
  exact ⟨v,silentTrans h he,hv,hr⟩

theorem rawProjectPrefix (l : List Ty) (A : Ty) (j : Nat) {t u : Term} (h : Silent t u) :
    Silent (rawProject l A j t) (rawProject l A j u) :=
  silentAppL (silentSpec h A) _

theorem DescRep.fields {d : Decorated} {t : Term} (r : DescRep d t) : DescValue d t := by
  obtain ⟨v,hv,_,hr⟩:=r
  exact ⟨numRepPrefix (rawProjectPrefix _ _ _ hv) hr.1,
    numRepPrefix (rawProjectPrefix _ _ _ hv) hr.2.1,
    numRepPrefix (rawProjectPrefix _ _ _ hv) hr.2.2.1,
    maskRepPrefix (rawProjectPrefix _ _ _ hv) hr.2.2.2.1,
    maskRepPrefix (rawProjectPrefix _ _ _ hv) hr.2.2.2.2⟩

def rawDescMk (tag k prev child cover : Term) : Term := rawRecord DescFields [tag,k,prev,child,cover]

theorem rawDescMkRep (d : Decorated) (tag k prev child cover : Term)
    (htag : NumRep d.tag tag) (hk : NumRep d.kindCode k) (hp : NumRep d.prevCode prev)
    (hc : MaskRep d.childCode child) (hv : MaskRep d.coverCode cover) :
    DescRep d (rawDescMk tag k prev child cover) := by
  obtain ⟨a,ea,ra⟩:=htag
  obtain ⟨b,eb,rb⟩:=hk
  obtain ⟨c,ec,rc⟩:=hp
  obtain ⟨f,ef,vf,rf⟩:=maskRepValue hc
  obtain ⟨v,ev,vv,rv⟩:=maskRepValue hv
  let xs:List Term:=[tag,k,prev,child,cover]
  let ys:List Term:=[a,b,c,f,v]
  have he : EvalFields xs ys := .cons ea ra.1 (.cons eb rb.1 (.cons ec rc.1 (.cons ef vf (.cons ev vv .nil))))
  have hpj (A : Ty) (j : Nat) := rawProjectEval DescFields A j xs ys rfl (by simp [DescFields]) he
  refine ⟨_,.refl _,.gen _ _,?_,?_,?_,?_,?_⟩
  · exact numRepPrefix (hpj CN 4) ⟨a,.refl _,ra⟩
  · exact numRepPrefix (hpj CN 3) ⟨b,.refl _,rb⟩
  · exact numRepPrefix (hpj CN 2) ⟨c,.refl _,rc⟩
  · exact maskRepPrefix (hpj (.arr CN CN) 1) rf
  · exact maskRepPrefix (hpj (.arr CN CN) 0) rv

theorem rawRecordSub (l : List Ty) (xs : List Term) (f : Nat→Term) :
    (rawRecord l xs).sub f=rawRecord l (xs.map (Term.sub f)) := by
  simp only [rawRecord,Term.sub,appsSub,List.map_map,Function.comp_def,termSubLift]
  congr 3
  apply congrArg (fun k : Term→Term => xs.map k)
  funext x
  rw [←termTyRenSub]

theorem rawDescMkSub (tag k prev child cover : Term) (f : Nat→Term) :
    (rawDescMk tag k prev child cover).sub f=
    rawDescMk (tag.sub f) (k.sub f) (prev.sub f) (child.sub f) (cover.sub f) := by
  unfold rawDescMk
  rw [rawRecordSub]
  rfl

theorem liftEnvBound (n i : Nat) (f : Nat→Term) (h : i<n) : liftEnv n f i=.var i := by
  induction n generalizing i with
  | zero=>omega
  | succ n ih=>
    cases i with
    | zero=>rfl
    | succ i=>simp only [liftEnv,Term.upSub,ih i (by omega),Term.ren]

theorem rawProjectSub (l : List Ty) (A : Ty) (j : Nat) (t : Term) (f : Nat→Term)
    (h : j<l.length) : (rawProject l A j t).sub f=rawProject l A j (t.sub f) := by
  simp only [rawProject,Term.sub,lamsSub]
  congr 2
  exact liftEnvBound _ _ _ h

#print axioms rawDescMkRep
#print axioms rawDescMkSub
end NativeLongAsk.IterativeCollapseTerms

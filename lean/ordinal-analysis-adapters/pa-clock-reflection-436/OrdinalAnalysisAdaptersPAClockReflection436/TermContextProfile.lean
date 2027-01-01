import OrdinalAnalysisAdaptersPAClockReflection436.MaskedAgreement
import OrdinalAnalysisAdaptersPAClockReflection436.TermGoalRead
import PRALogic.ModelAutomation.BoundedGuard
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.BoundedGuard Aperture.Bridge Aperture.Code
open PALogic.Schematic.Numeric
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M] {k:Nat}

/-- The same term proof compiler uses either its original full
environment agreement or any literal computable source support mask.
The full profile preserves the previous source ABI definitionally. -/
inductive TermContextProfile where
  | full
  | filtered (mask:PR 2)

def TermContextProfile.source (p:TermContextProfile)(a:PR k):PR k:=
  match p with | .full=>a | .filtered _=>one first a
def TermContextProfile.data (p:TermContextProfile)(a:PR k):PR k:=
  match p with | .full=>.zero | .filtered _=>one second a
def TermContextProfile.maskPR (p:TermContextProfile):PR 2:=
  match p with | .full=>constant 1 | .filtered m=>m
def TermContextProfile.context (p:TermContextProfile)(o e n f:PR k):PR k:=
  match p with | .full=>agreementContext o e n | .filtered m=>maskedContext m o e n f
def TermContextProfile.project (p:TermContextProfile)(o e n f i:PR k):PR k:=
  match p with | .full=>agreementProjection o e n i | .filtered m=>maskedProjection m o e n f i
def TermContextProfile.pack (p:TermContextProfile)(o e n f:PR k):PR k:=
  match p with | .full=>sourceParameter o e n | .filtered _=>Aperture.Code.pair (sourceParameter o e n) f
def TermContextProfile.packM (p:TermContextProfile)(o e n f:M):M:=
  match p with | .full=>pairN o (pairN e n) | .filtered _=>pairN (pairN o (pairN e n)) f
def TermContextProfile.liveData (p:TermContextProfile)(f:M):M:=
  match p with | .full=>Z | .filtered _=>f

theorem profilePackRead (p:TermContextProfile)(o e n f:PR k)(v:Fin k→M):
    eval (p.pack o e n f) v=p.packM (eval o v) (eval e v) (eval n v) (eval f v):=by
  cases p <;> simp [TermContextProfile.pack,TermContextProfile.packM,sourceParameter,pairE]

theorem profileFields (p:TermContextProfile)(a:PR k)(v:Fin k→M)(o e n f:M)(ha:eval a v=p.packM o e n f):
    eval (sourceO (p.source a)) v=o ∧ eval (sourceE (p.source a)) v=e ∧
    eval (sourceN (p.source a)) v=n ∧ eval (p.data a) v=p.liveData f := by
  cases p <;> simp [TermContextProfile.source,TermContextProfile.data,TermContextProfile.packM,TermContextProfile.liveData,
    sourceO,sourceE,sourceN,oneE,ha,fE,gE,fstPair,sndPair,Equations.zero]

theorem profileContextValid (p:TermContextProfile)(o e n f:PR k)(v:Fin k→M)(he:VTerm (eval e v)):
    VForm (eval (p.context o e n f) v):=by
  cases p
  · exact agreementContextValid _ _ _ _ he
  · exact maskedContextValid _ _ _ _ _ _ he

theorem profileProjectionValid (p:TermContextProfile)(o e n f i:PR k)(v:Fin k→M)
    (he:VTerm (eval e v))(hi:eval i v<ₚeval n v)(hm:at2 p.maskPR (eval i v) (eval f v)≠Z):
    VProof (eval (p.project o e n f i) v)
      (eval (mkImp (p.context o e n f) (lookupGraph o i e (mkVar i))) v):=by
  cases p
  · exact agreementProjectionValid _ _ _ _ _ he hi
  · exact maskedProjectionValid _ _ _ _ _ _ _ he hi hm

theorem profileContextCross (p:TermContextProfile){l:Nat}(o e n f:PR k)(o' e' n' f':PR l)(v:Fin k→M)(w:Fin l→M)
    (ho:eval o v=eval o' w)(he:eval e v=eval e' w)(hn:eval n v=eval n' w)(hf:eval f v=eval f' w):
    eval (p.context o e n f) v=eval (p.context o' e' n' f') w := by
  cases p <;> simp [TermContextProfile.context,agreementContext,maskedContext,maskParam,twoE,pairE,ho,he,hn,hf]

/-- A bounded, primitive-recursive support inclusion guard. The argument
pair carries the raw term code and the mask parameter. -/
def supportRow (mask:PR 2):PR 2:=
  let i:PR 2:=.proj 0
  let pair:PR 2:=.proj 1
  chooseZero (two varPR (one first pair) i) (constant 1)
    (chooseZero (two mask i (one second pair)) .zero (constant 1))
def supportCheck (mask:PR 2):PR 3:=
  two (everyPR (supportRow mask)) (.proj 0) (Aperture.Code.pair (.proj 1) (.proj 2))
abbrev SupportOk (mask:PR 2)(n t f:M):Prop:=at3 (supportCheck mask) n t f=O

theorem supportRowExact (mask:PR 2)(i t f:M):
    at2 (supportRow mask) i (pairN t f)=O↔
      (at2 varPR t i≠Z→at2 mask i f≠Z):=by
  unfold supportRow at2
  rw [chooseE,twoE,oneE,Equations.proj,fE,Equations.proj,constE,chooseE,twoE,Equations.proj,oneE,Equations.proj,gE,Equations.zero,constE]
  change cond (at2 varPR (F (pairN t f)) i) O (cond (at2 mask i (G (pairN t f))) Z O)=O ↔ _
  rw [fstPair,sndPair]
  change cond (at2 varPR t i) O (cond (at2 mask i f) Z O)=O ↔ (at2 varPR t i≠Z→at2 mask i f≠Z)
  by_cases h:at2 varPR t i=Z
  · rw [h,condZ]
    exact ⟨fun _ e=>False.elim (e rfl),fun _=>rfl⟩
  · rw [condNZ h]
    by_cases h':at2 mask i f=Z
    · rw [h',condZ]
      exact ⟨fun e=>False.elim (Equations.nz _ e.symm),fun e=>False.elim (e h rfl)⟩
    · rw [condNZ h']
      exact ⟨fun _ _=>h',fun _=>rfl⟩

theorem supportCheckExact (mask:PR 2)(n t f:M):
    SupportOk mask n t f ↔ ∀i:M,i<ₚn→at2 varPR t i≠Z→at2 mask i f≠Z := by
  unfold SupportOk supportCheck at3
  rw [twoE,Equations.proj,pairE,Equations.proj,Equations.proj,everyExactModel]
  apply forall_congr'
  intro i
  apply imp_congr_right
  intro _
  exact supportRowExact _ _ _ _

theorem supportFull (n t f:M):SupportOk (TermContextProfile.full.maskPR) n t f := by
  apply (supportCheckExact _ _ _ _).mpr
  intro i hi ht
  unfold TermContextProfile.maskPR at2
  rw [constE]
  exact Equations.nz _
#print axioms supportCheckExact
end PALogic.Spec.PA.NumericSyntax.SigmaReceipt.Model

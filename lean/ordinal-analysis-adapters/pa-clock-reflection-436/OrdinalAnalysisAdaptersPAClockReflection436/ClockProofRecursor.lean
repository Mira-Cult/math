import OrdinalAnalysisAdaptersPAClockReflection436.ClockProofPrinters
import PRALogic.ModelAutomation.PackedInduction

/-! Assemble the uniform finite-cut proof series from actual proof-code
templates. Alpha equations are individually isolated as a separate
syntactic parity interface; they are not assumed by the final intended
reflection theorem. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxRecDepth 4096
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 10000000
namespace OrdinalAnalysis.PAReflection.Source
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.Code Aperture.Bridge
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck PALogic.Spec.PA.Certificate.NumericalCheck.Model
open scoped Aperture.PRA.Packed
attribute [local instance] Classical.propDecidable
variable {M:Type} [Ops M] [Model M] {k:Nat}

def impLeft (f:PR k) := canonF (one first (raw (raw f)))

-- Right is the second component of the implication payload.
def impRight' (f:PR k) := canonF (raw (raw (raw f)))

theorem impLeftEval (f:PR k)(v:Fin k→M):eval (impLeft f) v=canonFN (F (G (G (eval f v)))) := by
  rw [impLeft,canonFE,oneE,rawModel,rawModel,fE]
theorem impRightEval (f:PR k)(v:Fin k→M):eval (impRight' f) v=canonFN (G (G (G (eval f v)))) := by
  rw [impRight',canonFE,rawModel,rawModel,rawModel]

theorem implicationParts (f:PR k)(v:Fin k→M)(hv:VForm (eval f v))
    (ht:F (G (eval f v))=lit 3):
    VForm (eval (impLeft f) v) ∧ VForm (eval (impRight' f) v) ∧
      eval (mkImp (impLeft f) (impRight' f)) v=eval f v := by
  let u:=G (eval f v)
  have hu:u=pairN (lit 3) (pairN (F (G u)) (G (G u))) := by
    conv => lhs;rw [←decodePair u,show F u=lit 3 from ht,←decodePair (G u)]
  have hh:=((vFormIff _).mp hv).2
  change at1 formHeightPR u≠Z at hh
  rw [hu,formImp] at hh
  have hp : at1 formHeightPR (F (G u))≠Z ∧ at1 formHeightPR (G (G u))≠Z := by
    unfold bHM at hh
    split at hh
    · contradiction
    · split at hh
      · contradiction
      · rename_i a0 b0;exact ⟨a0,b0⟩
  refine ⟨?_,?_,?_⟩
  · rw [impLeftEval,canonFValid];exact hp.1
  · rw [impRightEval,canonFValid];exact hp.2
  · rw [mkImp,canonFE,imp,binModel,rawModel,rawModel,impLeftEval,impRightEval,sndPair,sndPair]
    change canonFN (pairN (lit 3) (pairN (F (G u)) (G (G u))))=_
    rw [←hu]
    change pairN (at1 formHeightPR (G (eval f v))) (G (eval f v))=_
    rw [←((vFormIff _).mp hv).1,decodePair]

def avoidNonzero : PR 2 := chooseZero (.proj 0) (constant 1) (chooseZero (two freePR (.proj 1) (.proj 0)) (constant 1) .zero)
def OnlyZero (a:M) : Prop :=
  VForm a ∧ at2 (every avoidNonzero) (S (G a)) (G a)=O ∧
    at2 safePR (G a) (pairN (S (G a)) (pairN Z Z))=O

theorem avoidNonzeroExact (i f:M): at2 avoidNonzero i f=O ↔ i≠Z→at2 freePR f i=Z := by
  unfold avoidNonzero at2
  simp only [chooseE,twoE,Equations.proj,constE,Equations.zero]
  change cond i O (cond (at2 freePR f i) O Z)=O ↔ _
  by_cases h:i=Z
  · rw [h,condZ];simp
  · rw [condNZ h]
    by_cases e:at2 freePR f i=Z
    · rw [e,condZ];exact ⟨fun _ _=>e,fun _=>rfl⟩
    · rw [condNZ e];exact ⟨fun eq=>False.elim (Equations.nz Z eq.symm),fun hh=>False.elim (e (hh h))⟩

theorem onlyZeroFree (a:M)(ha:OnlyZero a)(y:M)(hy:y≠Z) : at2 freePR (G a) y=Z := by
  rcases leOrLt y (G a) with h|h
  · exact (avoidNonzeroExact ..).mp ((everyIff.mp ha.2.1) _ (leSucc h)) hy
  · exact formFreeAbove _ _ h ((vFormIff _).mp ha.1).2

def jumpPR : PR 2 := jumpGoal (.proj 0) (.proj 1)
def predIter : PR 3 := .recN (.proj 1)
  (two jumpPR (sub (.proj 2) (.proj 1)) (.proj 0))
abbrev predM (i n a:M) := at3 predIter i n a

theorem predZero (n a:M):predM Z n a=a := by
  unfold predM at3 predIter;rw [Equations.recZ,Equations.proj];rfl
theorem predSucc (i n a:M):predM (S i) n a=at2 jumpPR (n⊖ₚi) (predM i n a) := by
  unfold predM at3 predIter
  rw [Equations.recS,twoE,subE,Equations.proj,Equations.proj,Equations.proj]
  rfl

def predicateAt (i n a:M) := predM (n⊖ₚi) n a

theorem predicateTop (n a:M):predicateAt n n a=a := by rw [predicateAt,subSelf,predZero]
theorem predicatePrev (i n a:M)(hi:i<ₚn):
    predicateAt i n a=at2 jumpPR (S i) (predicateAt (S i) n a) := by
  unfold predicateAt
  rw [ltDiff hi,predSucc]
  -- subtracting the complement at a bounded index gives the index back.
  have ee:=invSub _ _ hi
  rw [addComm] at ee
  have eq : n⊖ₚ(n⊖ₚS i)=S i := (congrArg (fun x=>x⊖ₚ(n⊖ₚS i)) ee).symm.trans (cancelLeft _ _)
  rw [eq]

def goalPR : PR 2 := goal (.proj 0) (.proj 1)
def jumpRawPR : PR 2 := jumpRaw (.proj 0) (.proj 1)

theorem threeEval {m:Nat}(f:PR 3)(a b c:PR m)(v:Fin m→M):
    eval (three f a b c) v=at3 f (eval a v) (eval b v) (eval c v) := by
  unfold three at3;rw [Equations.comp];congr 1;funext i
  exact Fin.cases rfl (fun j=>Fin.cases rfl (fun h=>Fin.cases rfl (fun z=>z.elim0) h) j) i

def baseFormPR : PR 1 := baseForm (.proj 0)
def baseProofPR (d:Templates) : PR 1 := baseProofCode d (.proj 0)
def stepFormPR : PR 2 := stepForm (.proj 0) (.proj 1)
def stepLeftPR : PR 2 := impLeft stepFormPR
def stepRightPR : PR 2 := impRight' stepFormPR
def stepProofPR (d:Templates) : PR 2 := stepProofCode d (.proj 0) (.proj 1)
def mpPR : PR 4 := mpProof (.proj 0) (.proj 1) (.proj 2) (.proj 3)
def four {m:Nat}(f:PR 4)(a b c d:PR m): PR m :=
  .comp f (Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d Fin.elim0))))
theorem fourE {m:Nat}(f:PR 4)(a b c d:PR m)(v:Fin m→M):
    eval (four f a b c d) v=eval f (push (eval a v) (push (eval b v) (push (eval c v) (push (eval d v) Fin.elim0)))) := by
  unfold four;rw [Equations.comp]
  congr 1;funext i;exact Fin.cases rfl (fun j=>Fin.cases rfl (fun h=>Fin.cases rfl (fun z=>Fin.cases rfl (fun w=>w.elim0) z) h) j) i
abbrev at4 (p:PR 4)(a b c d:M) := eval p (push a (push b (push c (push d Fin.elim0))))

def atPredicatePR : PR 3 := three predIter (sub (.proj 1) (.proj 0)) (.proj 1) (.proj 2)
theorem atPredicateExact (i n a:M):at3 atPredicatePR i n a=predicateAt i n a := by
  unfold atPredicatePR at3 predicateAt
  simp only [threeEval,subE,Equations.proj]
  rfl

end OrdinalAnalysis.PAReflection.Source

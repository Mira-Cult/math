import OrdinalAnalysisAdaptersPASchematic436.GraphLawInstances
import OrdinalAnalysisAdaptersPASchematic436.GraphBaseProof
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 5000000
namespace PALogic.Schematic.Numeric
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open PALogic.Spec.PA.Certificate.NumericalCheck
open PALogic.PRRepresentation
open L2Logic.L2 L2Logic.ACA0.Context
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M]

/-- The exact finite real source-proof certificate roster for a fixed
primitive-recursive description. Every composition/recursion node
stores only the corresponding literal PA graph-law proof code(s).
The runtime printer never chooses proof data. -/
inductive GraphProofData : {m:Nat}→PR m→Type
  | zero {m:Nat}:GraphProofData (.zero:PR m)
  | succ:GraphProofData PR.succ
  | proj {m:Nat}(i:Fin m):GraphProofData (.proj i)
  | comp {m n:Nat}(f:PR n)(gs:Fin n→PR m)
      (df:GraphProofData f)(dgs:∀ i,GraphProofData (gs i))(cert:Nat):GraphProofData (.comp f gs)
  | recN {m:Nat}(b:PR m)(s:PR (m+2))
      (db:GraphProofData b)(ds:GraphProofData s)(base step:Nat):GraphProofData (.recN b s)

def GraphProofData.Valid : {m:Nat}→{p:PR m}→GraphProofData p→Prop
  | _,_,.zero | _,_,.succ | _,_,.proj _=>True
  | _,_,.comp f gs df dgs c=>df.Valid ∧ (∀ i,(dgs i).Valid) ∧ test checkedPR c (encodeFormula (graphCompLaw f gs))=1
  | _,_,.recN b s db ds c d=>db.Valid ∧ ds.Valid ∧ test checkedPR c (encodeFormula (graphZeroLaw b s))=1 ∧ test checkedPR d (encodeFormula (graphSuccLaw b s))=1

/-- Standard proof existence is confined to the finite static library
interface. It is not a computational selection of those proofs. -/
theorem fixedLawCertificateExists (p:PALogic.Spec.PA.Form)(h:PALogic.Spec.PA.Derives p):
    ∃ c:Nat,test checkedPR c (encodeFormula p)=1 := by
  obtain ⟨d,hv,hs⟩:=PALogic.Spec.PA.Certificate.complete h
  exact ⟨d.encode,(checkedExactRaw _ _).mpr ⟨d,p,rfl,rfl,hv,hs⟩⟩

theorem graphProofDataExists {m:Nat}(p:PR m):∃ d:GraphProofData p,d.Valid := by
  induction p with
  | zero=>exact ⟨.zero,trivial⟩
  | succ=>exact ⟨.succ,trivial⟩
  | proj i=>exact ⟨.proj i,trivial⟩
  | comp f gs ih jh=>
    obtain ⟨df,hf⟩:=ih
    classical
    let dgs:=fun i=>Classical.choose (jh i)
    have hgs:∀ i,(dgs i).Valid:=fun i=>Classical.choose_spec (jh i)
    obtain ⟨c,hc⟩:=fixedLawCertificateExists _ (graphCompLawDerives f gs)
    exact ⟨.comp f gs df dgs c,hf,hgs,hc⟩
  | recN b s ih jh=>
    obtain ⟨db,hb⟩:=ih
    obtain ⟨ds,hs⟩:=jh
    obtain ⟨c,hc⟩:=fixedLawCertificateExists _ (graphZeroLawDerives b s)
    obtain ⟨d,hd⟩:=fixedLawCertificateExists _ (graphSuccLawDerives b s)
    exact ⟨.recN b s db ds c d,hb,hs,hc,hd⟩

/-- Formula codes that must lie below the common fresh alpha namespace.
These depend only on the finite static program description. -/
def GraphProofData.laws : {m:Nat}→{p:PR m}→GraphProofData p→List Nat
  | _,_,.zero | _,_,.succ | _,_,.proj _=>[]
  | _,_,.comp f gs df dgs _=>formCode (graphCompLaw f gs)::(df.laws++(List.ofFn fun i=>(dgs i).laws).flatten)
  | _,_,.recN b s db ds _ _=>formCode (graphZeroLaw b s)::formCode (graphSuccLaw b s)::(db.laws++ds.laws)

def GraphProofData.Bounded {m:Nat}{p:PR m}(d:GraphProofData p)(o:M):Prop :=
  ∀ i∈d.laws,(lit i:M)<ₚ o

def GraphProofData.offset {m:Nat}{p:PR m}(d:GraphProofData p):Nat :=
  1+(d.laws.foldl max 0)

theorem litLeModel (a b:Nat)(h:a≤b):(lit a:M)≤ₚ lit b := by
  induction b generalizing a with
  | zero=>
    have e:a=0:=by omega
    rw [e];exact leR _
  | succ b ih=>
    cases a with
    | zero=>exact leZ _
    | succ a=>exact leSucc (ih a (by omega))

theorem litLtModel (a b:Nat)(h:a<b):(lit a:M)<ₚ lit b :=
  litLeModel (a+1) b h

theorem foldMaxLe (xs:List Nat)(v i:Nat)(h:i∈xs):i≤xs.foldl max v := by
  have mono : ∀ xs:List Nat,∀ v:Nat,v≤xs.foldl max v := by
    intro l;induction l with
    | nil=>intro v;exact Nat.le_refl _
    | cons x xs ih=>intro v;exact Nat.le_trans (Nat.le_max_left _ _) (ih _)
  induction xs generalizing v with
  | nil=>contradiction
  | cons x xs ih=>
    simp only [List.mem_cons] at h
    rcases h with rfl|h
    · exact Nat.le_trans (Nat.le_max_right _ _) (mono _ _)
    · exact ih _ h

theorem graphOffsetBounded {m:Nat}{p:PR m}(d:GraphProofData p):d.Bounded (lit d.offset:M) := by
  intro i hi
  apply litLtModel
  unfold GraphProofData.offset
  have h:=foldMaxLe d.laws 0 i hi
  omega
#print axioms graphProofDataExists
#print axioms graphOffsetBounded
end PALogic.Schematic.Numeric

import OrdinalAnalysisAdaptersAggregate436.AddressCodes
import ArithmeticCodingMathlib.LiteralPRSound
import ArithmeticCoding.PrimitiveOps
import Mathlib.Computability.PartrecCode
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic
open Aperture.Code Aperture.Bridge
open Aperture.Batch (encode decode)
open Nat.Partrec

/-- A genuine numerical realizer of an embedding of actual structural
address orders. Evaluation is Mathlib's independent partial-recursive
code semantics, with totality only on the admitted domain. -/
structure EffectiveAddressEmbedding (a b : Value) (c : Nat.Partrec.Code) : Prop where
  total : ∀ x : Address,Admits a x→∃ y : Address,Admits b y ∧ y.code ∈ c.eval x.code
  exact : ∀ x x' y y' : Address,Admits a x→Admits a x'→
    Admits b y→Admits b y'→y.code ∈ c.eval x.code→y'.code ∈ c.eval x'.code→
      Address.before x x'=Address.before y y'
  injective : ∀ x x' y y' : Address,Admits a x→Admits a x'→
    Admits b y→Admits b y'→y.code ∈ c.eval x.code→y'.code ∈ c.eval x'.code→y=y'→x=x'

theorem EffectiveAddressEmbedding.identity (a : Value) :
    EffectiveAddressEmbedding a a Nat.Partrec.Code.id := by
  constructor
  · intro x hx;exact ⟨x,hx,by simp⟩
  · intro x x' y y' hx hx' hy hy' h h'
    simp at h h'
    rw [Address.codeInjective h,Address.codeInjective h']
  · intro x x' y y' hx hx' hy hy' h h' e
    simp at h h'
    exact (Address.codeInjective h).symm.trans (e.trans (Address.codeInjective h'))

theorem EffectiveAddressEmbedding.comp {a b c : Value} {f g : Nat.Partrec.Code}
    (hf : EffectiveAddressEmbedding a b f) (hg : EffectiveAddressEmbedding b c g) :
    EffectiveAddressEmbedding a c (.comp g f) := by
  constructor
  · intro x hx
    obtain ⟨y,hy,hyr⟩ := hf.total x hx
    obtain ⟨z,hz,hzr⟩ := hg.total y hy
    exact ⟨z,hz,Part.mem_bind hyr hzr⟩
  · intro x x' z z' hx hx' hz hz' h h'
    obtain ⟨y,hy,hyf⟩ := hf.total x hx
    obtain ⟨y',hy',hyf'⟩ := hf.total x' hx'
    obtain ⟨u,hu,hug⟩ := Part.mem_bind_iff.mp h
    obtain ⟨u',hu',hug'⟩ := Part.mem_bind_iff.mp h'
    rw [Part.mem_unique hu hyf] at hug
    rw [Part.mem_unique hu' hyf'] at hug'
    exact (hf.exact _ _ _ _ hx hx' hy hy' hyf hyf').trans (hg.exact _ _ _ _ hy hy' hz hz' hug hug')
  · intro x x' z z' hx hx' hz hz' h h' e
    obtain ⟨y,hy,hyf⟩ := hf.total x hx
    obtain ⟨y',hy',hyf'⟩ := hf.total x' hx'
    obtain ⟨u,hu,hug⟩ := Part.mem_bind_iff.mp h
    obtain ⟨u',hu',hug'⟩ := Part.mem_bind_iff.mp h'
    rw [Part.mem_unique hu hyf] at hug
    rw [Part.mem_unique hu' hyf'] at hug'
    exact hf.injective _ _ _ _ hx hx' hy hy' hyf hyf'
      (hg.injective _ _ _ _ hy hy' hz hz' hug hug' e)

/-- Existing literal arithmetic syntax compiled into an independently
checked partial-recursive code. This is a proof of evaluation
equality, not an assumption of a universal evaluator. -/
theorem literalUnaryCode (p : PR 1) : ∃ c : Nat.Partrec.Code, ∀ n,c.eval n=Part.some (unary p n) := by
  have hp : Primrec (unary p) := (Aperture.ComputabilityBridge.unaryPrim p).of_eq (fun n=>by
    unfold unary
    congr 1
    funext i
    exact Fin.cases rfl (fun j=>j.elim0) i)
  have hc : Partrec (fun n=>Part.some (unary p n)) := hp.to_comp
  obtain ⟨c,e⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hc)
  exact ⟨c,congrFun e⟩

def addressLeftPR : PR 1 := inc (pair .zero (.proj 0))
def addressRightPR : PR 1 := inc (pair (inc .zero) (.proj 0))

theorem addressLeftPRExact (x : Address) : unary addressLeftPR x.code=(Address.left x).code := by
  unfold unary addressLeftPR
  simp only [runInc,runPair,PR.eval,cons,Fin.cases_zero,Address.code]
theorem addressRightPRExact (x : Address) : unary addressRightPR x.code=(Address.right x).code := by
  unfold unary addressRightPR
  simp only [runInc,runPair,PR.eval,cons,Fin.cases_zero,Address.code]

theorem addressLeftCode : ∃ c : Nat.Partrec.Code, ∀ x : Address,c.eval x.code=Part.some (Address.left x).code := by
  obtain ⟨c,h⟩ := literalUnaryCode addressLeftPR
  exact ⟨c,fun x=>by rw [h,addressLeftPRExact]⟩

theorem addressRightCode : ∃ c : Nat.Partrec.Code, ∀ x : Address,c.eval x.code=Part.some (Address.right x).code := by
  obtain ⟨c,h⟩ := literalUnaryCode addressRightPR
  exact ⟨c,fun x=>by rw [h,addressRightPRExact]⟩

theorem effectiveAddressLeft (a b : Value) :
    ∃ c : Nat.Partrec.Code, EffectiveAddressEmbedding a (.add a b) c := by
  obtain ⟨c,hc⟩ := addressLeftCode
  refine ⟨c,?_,?_,?_⟩
  · intro x hx
    exact ⟨.left x,.left hx,by rw [hc];exact Part.mem_some _⟩
  · intro x x' y y' hx hx' hy hy' h h'
    rw [hc] at h h'
    obtain rfl := Address.codeInjective (Part.mem_some_iff.mp h)
    obtain rfl := Address.codeInjective (Part.mem_some_iff.mp h')
    simp [Address.before]
  · intro x x' y y' hx hx' hy hy' h h' e
    rw [hc] at h h'
    obtain rfl := Address.codeInjective (Part.mem_some_iff.mp h)
    obtain rfl := Address.codeInjective (Part.mem_some_iff.mp h')
    simpa using e

theorem effectiveAddressRight (a b : Value) :
    ∃ c : Nat.Partrec.Code, EffectiveAddressEmbedding b (.add a b) c := by
  obtain ⟨c,hc⟩ := addressRightCode
  refine ⟨c,?_,?_,?_⟩
  · intro x hx
    exact ⟨.right x,.right hx,by rw [hc];exact Part.mem_some _⟩
  · intro x x' y y' hx hx' hy hy' h h'
    rw [hc] at h h'
    obtain rfl := Address.codeInjective (Part.mem_some_iff.mp h)
    obtain rfl := Address.codeInjective (Part.mem_some_iff.mp h')
    simp [Address.before]
  · intro x x' y y' hx hx' hy hy' h h' e
    rw [hc] at h h'
    obtain rfl := Address.codeInjective (Part.mem_some_iff.mp h)
    obtain rfl := Address.codeInjective (Part.mem_some_iff.mp h')
    simpa using e

#print axioms EffectiveAddressEmbedding.comp
#print axioms effectiveAddressLeft
#print axioms effectiveAddressRight
end NativeLongAsk.OrderSemantic
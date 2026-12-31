import AddressModelOrderCore
import OrdinalAnalysisAdaptersAggregate436.ExponentWordPR
import FiniteOrderAnalysis.HenkinOrderConstructors

set_option autoImplicit false
set_option maxHeartbeats 400000
open scoped Classical
namespace NativeLongAsk.OrderSemantic.ModelAddress
open Aperture.Bridge Aperture.Code Aperture.PRA
open FiniteTrace.PRCourse NativeLongAsk.FinitePlan.Numeric
variable {M : Type} [Ops M] [Model M]

def expWord (a : M) := at1 expWordPR a
def expLookup (t s : M) := Aperture.PRA.Rows.slot (P t ⊖ₚ child1 t) s

theorem lookupAtTail (t s : M) :
    at2 (lookupPrev (.proj 1) (.proj 0) (addrChild₁ (.proj 0))) t s=expLookup t s := by
  unfold expLookup lookupPrev addrChild₁ addrPayload child1 payload at2
  simp only [headE,twoE,subE,oneE,predE,Equations.proj,Equations.proj,iterE,gE]
  rfl

theorem evalLookupAtTail (t s : M) :
    eval (lookupPrev (.proj 1) (.proj 0) (addrChild₁ (.proj 0))) (push t (push s Fin.elim0))=expLookup t s :=
  lookupAtTail t s

theorem expStepModel (t s : M) :
    at2 expWordStep t s=
      if t=Z then Z else
      if tag t=lit 3 then if payload t=Z then O else Z
      else if tag t=lit 4 then if expLookup t s=Z then Z else S (S (pairN (child0 t) (P (expLookup t s)))) else Z := by
  unfold expWordStep at2
  simp only [chooseModel,eqIfModel,constantModel,Equations.zero,Equations.proj,oneE,predE,fE,gE,
    Aperture.PRA.push,Fin.cases_zero,incE,pairE,tag,payload,child0]
  have e := evalLookupAtTail t s
  unfold addrChild₁ addrPayload at e
  rw [e]
  rfl

theorem expWordLocal (a : M) :
    expWord a=
      if a=Z then Z else
      if tag a=lit 3 then if payload a=Z then O else Z
      else if tag a=lit 4 then if expWord (child1 a)=Z then Z else S (S (pairN (child0 a) (P (expWord (child1 a))))) else Z := by
  have e : expWord a=courseM expWordStep a := rfl
  rw [e,courseEqM,expStepModel]
  by_cases h : a=Z
  · simp [h]
  have lt := (childBounds h).2.2
  have neq : a≠Z := h
  have eq : P a ⊖ₚ child1 a = a ⊖ₚ S (child1 a) := by rw [←pos neq,subSS,predS]
  have hlook : expLookup a (tableM expWordStep a)=expWord (child1 a) := by
    unfold expLookup
    rw [eq]
    change Packed.Rows.slot (a⊖ₚ S (child1 a)) (tableM expWordStep a)=courseM expWordStep (child1 a)
    rw [tableSlotM expWordStep a _ (Packed.Rows.reflectLt lt),Packed.Rows.reflectTwice lt]
  rw [hlook]

#print axioms expWordLocal
end NativeLongAsk.OrderSemantic.ModelAddress

set_option autoImplicit false
set_option maxHeartbeats 400000
open scoped Classical
namespace NativeLongAsk.OrderSemantic.ModelAddress
open Aperture.Bridge Aperture.Code Aperture.PRA
open FiniteTrace.PRCourse NativeLongAsk.FinitePlan.Numeric
variable {M : Type} [Ops M] [Model M]

def expNil : M := S (pairN (lit 3) Z)
def expCons (a t : M) : M := S (pairN (lit 4) (pairN a t))

def expCodeStep : PR 2 :=
  let n : PR 2 := .proj 0
  let r := lookupPrev (.proj 1) n (tl n)
  chooseZero n (inc (pair (constant 3) .zero))
      (inc (pair (constant 4) (pair (hd n) r)))
def expCodePR : PR 1 := coursePR expCodeStep
def expCode (w : M) := at1 expCodePR w

theorem expCodeStepModel (w s : M) :
    at2 expCodeStep w s =
      if w=Z then expNil else expCons (Aperture.PRA.head w)
        (Aperture.PRA.Rows.slot (P w⊖ₚ Aperture.PRA.tail w) s) := by
  unfold expCodeStep expNil expCons at2 lookupPrev
  simp only [chooseModel,constantModel,pairE,incE,Equations.zero,Equations.proj,
    Aperture.PRA.push,Fin.cases_zero,headE,twoE,subE,oneE,predE,iterE,tailE]
  rfl

theorem expCodeZero : expCode (Z:M)=expNil := by
  change courseM expCodeStep Z=expNil
  rw [courseEqM,expCodeStepModel,ite_eq_left rfl]

theorem expCodeCons (a w : M) :
    expCode (Aperture.PRA.consN a w)=expCons a (expCode w) := by
  let t := Aperture.PRA.consN a w
  have neq : t≠Z := Equations.nz _
  change courseM expCodeStep t=expCons a (courseM expCodeStep w)
  rw [courseEqM,expCodeStepModel,ite_eq_right neq]
  have h : P t⊖ₚ w=t⊖ₚ S w := by rw [←pos neq,subSS,predS]
  change expCons (Aperture.PRA.head t)
    (Aperture.PRA.Rows.slot (P t⊖ₚ Aperture.PRA.tail t) (tableM expCodeStep t)) = _
  have e1 : Aperture.PRA.head t=a := Aperture.PRA.headCons _ _
  have e2 : Aperture.PRA.tail t=w := Aperture.PRA.tailCons _ _
  rw [e1,e2,h]
  have lt : w <ₚ t := leSucc (sndSmall _ _)
  change expCons a (Packed.Rows.slot (t⊖ₚ S w) (tableM expCodeStep t))=_
  rw [tableSlotM expCodeStep t _ (Packed.Rows.reflectLt lt),Packed.Rows.reflectTwice lt]

theorem expNilTag : tag (expNil:M)=lit 3 := by rw [expNil,tag,predS,fstPair]
theorem expNilPayload : payload (expNil:M)=Z := by rw [expNil,payload,predS,sndPair]
theorem expConsTag (a t : M) : tag (expCons a t)=lit 4 := by rw [expCons,tag,predS,fstPair]
theorem expConsHead (a t : M) : child0 (expCons a t)=a := by rw [child0,expCons,payload,predS,sndPair,fstPair]
theorem expConsTail (a t : M) : child1 (expCons a t)=t := by rw [child1,expCons,payload,predS,sndPair,sndPair]
theorem expNilNZ : (expNil:M)≠Z := Equations.nz _
theorem expConsNZ (a t : M) : expCons a t≠Z := Equations.nz _

theorem expWordNil : expWord (expNil:M)=O := by
  rw [expWordLocal,ite_eq_right expNilNZ,expNilTag,ite_eq_left rfl,expNilPayload,ite_eq_left rfl]
theorem expWordCons (a t : M) (h : expWord t≠Z) :
    expWord (expCons a t)=S (Aperture.PRA.consN a (P (expWord t))) := by
  rw [expWordLocal,ite_eq_right (expConsNZ _ _),expConsTag,ite_eq_right (by intro e; have := litInj e; contradiction)]
  rw [ite_eq_left rfl,expConsHead,expConsTail,ite_eq_right h]
  rfl

theorem expNilNoLess {a : M} (h : Less a expNil) : False := by
  have r := lessCases h
  cases r <;> simp_all [expNilTag,litEq]

theorem expConsLess {a b c d : M} (h : Less (expCons a b) (expCons c d)) :
    Less a c ∨ (a=c ∧ Less b d) := by
  have q := lessCases h
  cases q <;> simp_all [expConsTag,Lex,expConsHead,expConsTail,litEq]

#print axioms expCodeZero
#print axioms expCodeCons
#print axioms expWordNil
#print axioms expWordCons
#print axioms expConsLess
end NativeLongAsk.OrderSemantic.ModelAddress

/-! Exact local well-foundedness transfer for a parent exponent constructor
on its independent nested address encoding. No parent well-foundedness
or rank bound enters the certificate. -/
set_option autoImplicit false
set_option maxHeartbeats 800000
open scoped Classical
namespace NativeLongAsk.OrderSemantic.ModelAddress
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Code Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinOrderProduct
open FiniteOrderAnalysis.HenkinNumericRecursion FiniteOrderAnalysis.HenkinExponentOrder
open FiniteOrderAnalysis.HenkinOrderConstructors
open NativeLongAsk.FinitePlan.Numeric
noncomputable section
variable {B : Base}
attribute [local irreducible] before Less

theorem pairCodeBridge (a b : Q B) : Aperture.PRA.pairN a b=encode a b := by
  have e : Aperture.PRA.at2 (pair (.proj 0) (.proj 1)) a b=Aperture.PRA.pairN a b := by
    unfold Aperture.PRA.at2
    rw [Aperture.PRA.pairE,Aperture.PRA.Equations.proj,Aperture.PRA.Equations.proj]
    rfl
  rw [←e]
  change eval B (pair (.proj 0) (.proj 1)) (Aperture.PRA.push a (Aperture.PRA.push b Fin.elim0))=_
  rw [evPair,evProj,evProj]
  rfl

theorem pushBridge (a b : Q B) : Aperture.PRA.consN a b=Numerics.push a b := by
  unfold Aperture.PRA.consN Numerics.push
  rw [pairCodeBridge,praSucc]

theorem expCodePush (a b : Q B) : expCode (Numerics.push a b)=expCons a (expCode b) := by
  rw [←pushBridge,expCodeCons]

theorem expCodeEmpty : expCode (0:Q B)=expNil := by rw [←praZero,expCodeZero]

theorem expNilNotCons (a b : Q B) : expNil≠expCons a b := by
  intro e
  have h := congrArg tag e
  rw [expNilTag,expConsTag,litEq] at h
  contradiction

theorem expConsInject {a b c d : Q B} (h : expCons a b=expCons c d) : a=c ∧ b=d := by
  have h0 := congrArg child0 h
  have h1 := congrArg child1 h
  simpa only [expConsHead,expConsTail] using And.intro h0 h1

structure ExponentFamily (B : Base) where
  valid : Q B → Prop
  validSeen : UnaryVisible B valid
  headValid : Q B → Prop
  headSeen : UnaryVisible B headValid
  shape : ∀ a, valid a → a=expNil ∨
    ∃ i t, a=expCons i t ∧ headValid i ∧ valid t ∧
      (t=expNil ∨ ∃ j u, t=expCons j u ∧ headValid j ∧ (j=i ∨ Less j i))

def ExponentFamily.headOrder (E : ExponentFamily B) (a b : Q B) :=
  E.headValid a ∧ E.headValid b ∧ Less a b
def ExponentFamily.order (E : ExponentFamily B) (a b : Q B) :=
  E.valid a ∧ E.valid b ∧ Less a b

theorem ExponentFamily.headOrderSeen (E : ExponentFamily B) : BinaryVisible B E.headOrder :=
  fun h ta tb=>Form.conj (E.headSeen h ta) (Form.conj (E.headSeen h tb) (lessSeen h ta tb))

theorem ExponentFamily.validCons (E : ExponentFamily B) {i t : Q B} (h : E.valid (expCons i t)) :
    E.headValid i ∧ E.valid t ∧
      (t=expNil ∨ ∃ j u, t=expCons j u ∧ E.headValid j ∧ (j=i ∨ Less j i)) := by
  rcases E.shape _ h with e|⟨j,u,e,hj,hu,hr⟩
  · exact (expNilNotCons i t e.symm).elim
  obtain ⟨rfl,rfl⟩ := expConsInject e
  exact ⟨hj,hu,hr⟩

theorem expCodeVisible : VisibleMap B (expCode (M:=Q B)) :=
  fun _ tx=>termPRA1 expCodePR tx

theorem mapExpWordVisible : VisibleMap B (fun a=>Aperture.PRA.P (expWord (M:=Q B) a)) :=
  fun _ tx=>termPRA1 Aperture.Code.pred (termPRA1 expWordPR tx)

def ExponentFamily.word (E : ExponentFamily B) : WordSpec B E.headOrder where
  good w := E.valid (expCode w)
  before y x := E.valid (expCode y) ∧ E.valid (expCode x) ∧ Less (expCode y) (expCode x)
  goodSeen h tx := E.validSeen h (expCodeVisible h tx)
  beforeSeen h ty tx := Form.conj (E.validSeen h (expCodeVisible h ty))
    (Form.conj (E.validSeen h (expCodeVisible h tx))
      (lessSeen h (expCodeVisible h ty) (expCodeVisible h tx)))
  empty y h := expNilNoLess (by rw [expCodeEmpty] at h; exact h.2.2)
  cons i y j x h := by
    rw [expCodePush,expCodePush] at h
    obtain ⟨hi,hy,_⟩ := E.validCons h.1
    obtain ⟨hj,hx,_⟩ := E.validCons h.2.1
    rcases expConsLess h.2.2 with lt|⟨eq,lt⟩
    · exact Or.inl ⟨hi,hj,lt⟩
    · exact Or.inr ⟨eq,hy,hx,lt⟩
  nonincreasing i w h := by
    rw [expCodePush] at h
    obtain ⟨hi,ht,hr⟩ := E.validCons h
    refine ⟨ht,?_⟩
    intro hn
    rcases Numerics.word w with rfl|⟨j,u,rfl⟩
    · exact (hn rfl).elim
    rw [expCodePush] at hr
    rw [head_push]
    rcases hr with e|⟨j',u',e,hj,h⟩
    · exact (expNilNotCons j (expCode u) e.symm).elim
    obtain ⟨rfl,_⟩ := expConsInject e
    exact h.imp id (fun lt=>⟨hj,hi,lt⟩)

theorem ExponentFamily.reconstruct (E : ExponentFamily B) (a : Q B) (h : E.valid a) :
    expWord a≠Aperture.PRA.Z ∧ expCode (Aperture.PRA.P (expWord a))=a := by
  have vis : Predicate B (fun a=>E.valid a → expWord a≠Aperture.PRA.Z ∧
      expCode (Aperture.PRA.P (expWord a))=a) := by
    let hr := root.next .nat
    let x := Term.here B base
    exact Form.arr (E.validSeen hr x)
      (Form.conj (same (termPRA1 expWordPR x) (Term.fixed hr Aperture.PRA.Z)).neg
        (same (expCodeVisible hr (mapExpWordVisible hr x)) x))
  revert h
  apply strongQ vis
  intro a ih ha
  rcases E.shape a ha with rfl|⟨i,t,rfl,hi,ht,_⟩
  · rw [expWordNil]
    constructor
    · exact Aperture.PRA.Equations.nz _
    · rw [show Aperture.PRA.P (Aperture.PRA.O:Q B)=Aperture.PRA.Z from Aperture.PRA.predS _,praZero,expCodeEmpty]
  · have hlt : t < expCons i t := by
      apply (praLtBridge _ _).mp
      simpa only [expConsTail] using (childBounds (expConsNZ i t)).2.2
    obtain ⟨nz,e⟩ := ih t hlt ht
    rw [expWordCons _ _ nz,Aperture.PRA.predS,pushBridge,expCodePush,e]
    exact ⟨Aperture.PRA.Equations.nz _,rfl⟩

theorem ExponentFamily.noBad (E : ExponentFamily B) (h : NoBad B E.headOrder) : NoBad B E.order := by
  have trans (a b c : Q B) (h : E.headOrder a b) (k : E.headOrder b c) : E.headOrder a c :=
    ⟨h.1,k.2.1,lessTrans h.2.2 k.2.2⟩
  have asym (a b : Q B) (h : E.headOrder a b) (k : E.headOrder b a) : False := lessAsymm h.2.2 k.2.2
  have wf := exponentNoBad E.word E.headOrderSeen h trans asym
  apply noBadPullback (f:=fun a : Q B=>Aperture.PRA.P (expWord a)) mapExpWordVisible wf
  intro y x e
  have ey := (E.reconstruct y e.1).2
  have ex := (E.reconstruct x e.2.1).2
  exact ⟨by simpa only [ExponentFamily.word,ey] using e.1,
    by simpa only [ExponentFamily.word,ex] using e.2.1,trivial,trivial,
    by simpa only [ExponentFamily.word,ey,ex,ExponentFamily.order] using e⟩

#print axioms ExponentFamily.reconstruct
#print axioms ExponentFamily.noBad
end
end NativeLongAsk.OrderSemantic.ModelAddress

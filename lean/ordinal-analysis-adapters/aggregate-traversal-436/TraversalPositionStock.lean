import TraversalPositionReceipt
import ExponentModelClosureCore
import StageTraversalStock

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 1000000
open scoped Classical
namespace NativeLongAsk.OrderSemantic.TraversalPosition
open NativeLongAsk.OrderSemantic.TraversalPath NativeLongAsk.OrderSemantic.ModelAddress
open Aperture.Bridge Aperture.Code
open Z3Source Z3Source.Diagram
open Aperture.Formula Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open NativeLongAsk.FinitePlan.Numeric
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinNumericRecursion
open FiniteOrderAnalysis.HenkinOrderConstructors
noncomputable section
variable {B : Base}
local notation "Z" => (Aperture.PRA.Z : Q B)
local notation "O" => (Aperture.PRA.O : Q B)
local notation "L" => Aperture.PRA.lit
attribute [local irreducible] before Less validReceipt localOK canonicalTag canonicalChild childAccept tagAccept

def ChildWF (q : Q B) : Prop :=
  ∀ arity i p, Child q arity i p → NoBad B (Family (childTarget q p))

def Fiber (q arity i a b : Q B) : Prop :=
  ∃ p, Child q arity i p ∧ Family (childTarget q p) a b

theorem fiberNoBad {q : Q B} (h : ChildWF q) (arity i : Q B) : NoBad B (Fiber q arity i) := by
  by_cases ex : ∃ p, Child q arity i p
  · obtain ⟨p,hp⟩ := ex
    apply NoBad.mono (h _ _ _ hp)
    rintro a b ⟨r,hr,hv⟩
    rw [childUnique hr hp] at hv
    exact hv
  · rintro ⟨A,⟨x,hx⟩,steps⟩
    obtain ⟨_,_,p,hp,_⟩ := steps x hx
    exact ex ⟨p,hp⟩

theorem fiberFrom {q arity i a b : Q B} (ha : ChildAt q arity i a) (hb : ChildAt q arity i b)
    (h : Less a b) : Fiber q arity i a b := by
  obtain ⟨p,hp,va⟩ := ha
  obtain ⟨r,hr,vb⟩ := hb
  rw [childUnique hr hp] at vb
  exact ⟨p,hp,va,vb,h⟩

theorem tagAt (x : Q B) : Aperture.PRA.at1 (addrTag (.proj 0)) x=tag x := by
  unfold Aperture.PRA.at1
  rw [addrTagEval,Aperture.PRA.Equations.proj]
  rfl
theorem payloadAt (x : Q B) : Aperture.PRA.at1 (addrPayload (.proj 0)) x=payload x := by
  unfold Aperture.PRA.at1
  rw [addrPayloadEval,Aperture.PRA.Equations.proj]
  rfl
theorem child0At (x : Q B) : Aperture.PRA.at1 (addrChild₀ (.proj 0)) x=child0 x := by
  unfold Aperture.PRA.at1
  rw [child0Eval,Aperture.PRA.Equations.proj]
  rfl
theorem child1At (x : Q B) : Aperture.PRA.at1 (addrChild₁ (.proj 0)) x=child1 x := by
  unfold Aperture.PRA.at1
  rw [child1Eval,Aperture.PRA.Equations.proj]
  rfl

theorem tagVisible : VisibleMap B (tag (M:=Q B)) := by
  intro Y a f hr tf
  have h : (fun y=>Aperture.PRA.at1 (addrTag (.proj 0)) (f y))=fun y=>tag (f y) := funext fun y=>tagAt _
  rw [←h]
  exact termPRA1 (addrTag (.proj 0)) tf
theorem payloadVisible : VisibleMap B (payload (M:=Q B)) := by
  intro Y a f hr tf
  have h : (fun y=>Aperture.PRA.at1 (addrPayload (.proj 0)) (f y))=fun y=>payload (f y) := funext fun y=>payloadAt _
  rw [←h]
  exact termPRA1 (addrPayload (.proj 0)) tf
theorem child0Visible : VisibleMap B (child0 (M:=Q B)) := by
  intro Y a f hr tf
  have h : (fun y=>Aperture.PRA.at1 (addrChild₀ (.proj 0)) (f y))=fun y=>child0 (f y) := funext fun y=>child0At _
  rw [←h]
  exact termPRA1 (addrChild₀ (.proj 0)) tf
theorem child1Visible : VisibleMap B (child1 (M:=Q B)) := by
  intro Y a f hr tf
  have h : (fun y=>Aperture.PRA.at1 (addrChild₁ (.proj 0)) (f y))=fun y=>child1 (f y) := funext fun y=>child1At _
  rw [←h]
  exact termPRA1 (addrChild₁ (.proj 0)) tf

theorem sumComparison {a b : Q B} (h : Less a b)
    (ha : tag a=Z ∨ tag a=O) (hb : tag b=Z ∨ tag b=O) :
    tag a<tag b ∨ (tag a=tag b ∧ Less (payload a) (payload b)) := by
  have c := lessCases h
  have z : Z=L 0 := rfl
  have o : O=L 1 := rfl
  rw [z,o] at ha hb
  cases c
  case left ta tb h => exact Or.inr ⟨ta.trans tb.symm,h⟩
  case right ta tb h => exact Or.inr ⟨ta.trans tb.symm,h⟩
  case cross ta tb =>
    rw [ta,tb,←z,←o,praZero,show O=Numerics.S 0 from by rw [Aperture.PRA.O,praSucc,praZero]]
    exact Or.inl (le_refl _)
  all_goals simp_all [litEq]

theorem sumNoBad {q o : Q B} (T : Tag q o) (e : Aperture.PRA.F o=L 2) (h : ChildWF q) :
    NoBad B (Family q) := by
  apply NoBad.mono (dependentLexMapNoBad (u:=tag) (v:=payload) tagVisible payloadVisible
    (natNoBad B) (fiberNoBad h (L 2)))
  intro a b hab
  obtain ⟨ha,hsa,hca⟩ := sumView (positionViewAt hab.1 T) e
  obtain ⟨hb,hsb,hcb⟩ := sumView (positionViewAt hab.2.1 T) e
  rcases sumComparison hab.2.2 hsa hsb with lt|⟨eq,lt⟩
  · exact Or.inl lt
  · exact Or.inr ⟨eq,fiberFrom (eq ▸ hca) hcb lt⟩

theorem productComparison {a b : Q B} (h : Less a b)
    (ha : tag a=L 2) (hb : tag b=L 2) : Lex a b := by
  have c := lessCases h
  cases c <;> simp_all [litEq]

theorem productNoBad {q o : Q B} (T : Tag q o) (e : Aperture.PRA.F o=L 3) (h : ChildWF q) :
    NoBad B (Family q) := by
  apply NoBad.mono (dependentLexMapNoBad (u:=child0) (v:=child1) child0Visible child1Visible
    (fiberNoBad h (L 2) O) (fun _=>fiberNoBad h (L 2) Z))
  intro a b hab
  obtain ⟨_,ta,ha,h'a⟩ := productView (positionViewAt hab.1 T) e
  obtain ⟨_,tb,hb,h'b⟩ := productView (positionViewAt hab.2.1 T) e
  rcases productComparison hab.2.2 ta tb with lt|⟨eq,lt⟩
  · exact Or.inl (fiberFrom ha hb lt)
  · exact Or.inr ⟨eq,fiberFrom h'a h'b lt⟩

theorem indexedComparison {a b : Q B} (h : Less a b)
    (ha : tag a=L 5) (hb : tag b=L 5) :
    child0 a<child0 b ∨ (child0 a=child0 b ∧ Less (child1 a) (child1 b)) := by
  have c := lessCases h
  cases c <;> try simp_all [litEq]
  case indexed ta tb h => simpa only [praLeBridge,not_le] using h

theorem indexedNoBad {q o : Q B} (T : Tag q o) (e : Aperture.PRA.F o=L 5) (h : ChildWF q) :
    NoBad B (Family q) := by
  apply NoBad.mono (dependentLexMapNoBad (u:=child0) (v:=child1) child0Visible child1Visible
    (natNoBad B) (fiberNoBad h (L 2)))
  intro a b hab
  obtain ⟨_,ta,ha⟩ := indexedView (positionViewAt hab.1 T) e
  obtain ⟨_,tb,hb⟩ := indexedView (positionViewAt hab.2.1 T) e
  rcases indexedComparison hab.2.2 ta tb with lt|⟨eq,lt⟩
  · exact Or.inl lt
  · exact Or.inr ⟨eq,fiberFrom (eq ▸ ha) hb lt⟩

theorem unitNoBad {q o : Q B} (T : Tag q o) (e : Aperture.PRA.F o=L 1) :
    NoBad B (Family q) := by
  rintro ⟨A,⟨x,hx⟩,steps⟩
  obtain ⟨y,hy,hyx⟩ := steps x hx
  have a := unitView (positionViewAt hyx.1 T) e
  have b := unitView (positionViewAt hyx.2.1 T) e
  exact lessIrrefl _ (by simpa only [a,b] using hyx.2.2)

#print axioms sumNoBad
#print axioms productNoBad
#print axioms indexedNoBad
end
end NativeLongAsk.OrderSemantic.TraversalPosition

set_option autoImplicit false
set_option linter.unusedVariables false
set_option maxHeartbeats 250000
open scoped Classical
namespace NativeLongAsk.OrderSemantic.TraversalPosition
open NativeLongAsk.OrderSemantic.TraversalPath NativeLongAsk.OrderSemantic.ModelAddress
open Aperture.Bridge Aperture.Code
open Z3Source Z3Source.Diagram
open Aperture.Formula Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open NativeLongAsk.FinitePlan.Numeric
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinNumericRecursion
open FiniteOrderAnalysis.HenkinOrderConstructors
noncomputable section
variable {B : Base}
local notation "Z" => (Aperture.PRA.Z : Q B)
local notation "O" => (Aperture.PRA.O : Q B)
local notation "L" => Aperture.PRA.lit
attribute [local irreducible] before Less validReceipt localOK canonicalTag canonicalChild childAccept tagAccept

theorem expDecode {a : Q B} (nz : a≠Z) (ta : tag a=L 4) :
    a=expCons (child0 a) (child1 a) := by
  unfold expCons
  rw [show Aperture.PRA.pairN (child0 a) (child1 a)=payload a from Aperture.PRA.Packed.decodePair _,
    ←ta]
  unfold ModelAddress.tag payload
  rw [show Aperture.PRA.pairN (Aperture.PRA.F (Aperture.PRA.P a)) (Aperture.PRA.G (Aperture.PRA.P a))=
    Aperture.PRA.P a from Aperture.PRA.Packed.decodePair _]
  exact (Aperture.PRA.pos nz).symm

theorem expNoBad {q o : Q B} (T : Tag q o) (e : Aperture.PRA.F o=L 4) (h : ChildWF q) :
    NoBad B (Family q) := by
  by_cases ex : ∃ p, Child q O Z p
  · obtain ⟨p,hp⟩ := ex
    let E : ExponentFamily B :=
      { valid := Valid q
        validSeen := fun hr tx=>validSeen hr (Term.fixed hr q) tx
        headValid := Valid (childTarget q p)
        headSeen := fun hr tx=>validSeen hr (Term.fixed hr (childTarget q p)) tx
        shape := by
          intro a ha
          rcases expView (positionViewAt ha T) e with base|⟨nz,t,hc,ht,hd⟩
          · exact Or.inl base
          obtain ⟨r,hr,hv⟩ := hc
          rw [childUnique hr hp] at hv
          refine Or.inr ⟨child0 a,child1 a,expDecode nz t,hv,ht,?_⟩
          rcases hd with ht0|⟨nt,tt,order⟩
          · exact Or.inl ht0
          rcases expView (positionViewAt ht T) e with tailNil|⟨_,_,next,_,_⟩
          · have bad := tt
            rw [tailNil,expNilTag,litEq] at bad
            contradiction
          obtain ⟨s,hs,sv⟩ := next
          rw [childUnique hs hp] at sv
          exact Or.inr ⟨child0 (child1 a),child1 (child1 a),expDecode nt tt,sv,order⟩ }
    change NoBad B E.order
    exact E.noBad (h _ _ _ hp)
  · rintro ⟨A,⟨x,hx⟩,steps⟩
    obtain ⟨y,hy,hyx⟩ := steps x hx
    rcases expView (positionViewAt hyx.2.1 T) e with xnil|⟨_,_,⟨p,hp,_⟩,_,_⟩
    · exact expNilNoLess (xnil ▸ hyx.2.2)
    · exact ex ⟨p,hp⟩

#print axioms expNoBad

theorem viewRange {q a k : Q B} (v : PositionView q a k) :
    k=L 1 ∨ k=L 2 ∨ k=L 3 ∨ k=L 4 ∨ k=L 5 := by
  cases v with
  | unit=>exact Or.inl rfl
  | sumLeft=>exact Or.inr (Or.inl rfl)
  | sumRight=>exact Or.inr (Or.inl rfl)
  | product=>exact Or.inr (Or.inr (Or.inl rfl))
  | expNil=>exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | expCons=>exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
  | indexed=>exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))

theorem localNoBad (q : Q B) (h : ChildWF q) : NoBad B (Family q) := by
  by_cases ex : ∃ a, Valid q a
  · obtain ⟨a,ha⟩ := ex
    obtain ⟨o,T,V⟩ := positionView ha
    rcases viewRange V with e|e|e|e|e
    · exact unitNoBad T e
    · exact sumNoBad T e h
    · exact productNoBad T e h
    · exact expNoBad T e h
    · exact indexedNoBad T e h
  · rintro ⟨A,⟨x,hx⟩,steps⟩
    obtain ⟨y,hy,hyx⟩ := steps x hx
    exact ex ⟨x,hyx.2.1⟩

#print axioms localNoBad
end
end NativeLongAsk.OrderSemantic.TraversalPosition

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
open scoped Classical
namespace NativeLongAsk.OrderSemantic.TraversalPosition
open NativeLongAsk.OrderSemantic.TraversalPath NativeLongAsk.OrderSemantic.ModelAddress
open NativeQuery.DependencyWellFounded NativeLongAsk.FinitePlan.Numeric
open Aperture.Bridge Aperture.Code
open Aperture.PRA (oneE twoE)
open Z3Source Z3Source.Diagram
open Aperture.Formula Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinNumericRecursion
open FiniteOrderAnalysis.HenkinOrderConstructors FiniteOrderAnalysis.HenkinOrderProduct
noncomputable section
variable {B : Base}

def Dependency (q t : Q B) : Prop := ∃ arity n p, Child q arity n p ∧ t=childTarget q p

theorem badChild (q : Q B) (h : Bad B (Family q)) :
    ∃ t, Dependency q t ∧ Bad B (Family t) := by
  apply Classical.byContradiction
  intro no
  apply localNoBad q _ h
  intro arity n p hp hb
  exact no ⟨childTarget q p,⟨arity,n,p,hp,rfl⟩,hb⟩

def positionTransport (B : Base) : Transport B where
  order := Family
  orderSeen := familySeen
  child := Dependency
  state q t := q=t
  stateSeen _ a b := same a b
  badChild := badChild
  childRun := by
    intro q m t e h
    rcases h with ⟨arity,n,p,hp,rfl⟩
    subst t
    exact ⟨childTarget q p,rfl,NativeLongAsk.OrderSemantic.TraversalPath.childRun hp⟩

def accepted (source : Nat) (r : Q B) : Prop :=
    Aperture.PRA.at1 (validPosition source) r=Aperture.PRA.O
def addressPR : PR 1 := ra (receiptRow (.proj 0))
def address (r : Q B) := Aperture.PRA.at1 addressPR r

theorem acceptedVisible (source : Nat) : UnaryVisible B (accepted source) :=
  fun hr tr=>same (termPRA1 (validPosition source) tr) (Term.fixed hr Aperture.PRA.O)

theorem addressVisible : VisibleMap B (address (B:=B)) := fun _ tr=>termPRA1 addressPR tr

theorem acceptedValid {source : Nat} {r : Q B} (h : accepted source r) :
    Valid (Aperture.PRA.lit source) (address r) := by
  unfold accepted validPosition Aperture.PRA.at1 at h
  rw [Aperture.PRA.twoE,Aperture.PRA.Equations.proj,Aperture.PRA.pairE,constantModel] at h
  change Aperture.PRA.at2 leastPosition r
    (Aperture.PRA.pairN (Aperture.PRA.lit source) (address r))=Aperture.PRA.O at h
  exact ⟨r,((leastModel _ _ _).mp h).1⟩

def relation (source : Nat) (a b : Q B) :=
  accepted source a ∧ accepted source b ∧ Less (address a) (address b)

theorem comparison (source : Nat) (a b : Q B)
    (h : below (paddedPositionBefore source) a b) :
    Padded (accepted source) (relation source) a b := by
  unfold FiniteOrderAnalysis.HenkinOrderProduct.below at h
  have e : Aperture.PRA.at2 (paddedPositionBefore source) a b=Aperture.PRA.O := by
    rw [Aperture.PRA.O,praSucc,praZero]
    unfold Numerics.two at h
    exact h
  unfold paddedPositionBefore Aperture.PRA.at2 at e
  rw [eqIfModel,constantModel] at e
  simp only [oneE,proj0Eval,proj1Eval] at e
  split at e
  next ha =>
    have ha' : accepted source a := ha
    rw [eqIfModel,constantModel] at e
    simp only [oneE,proj0Eval,proj1Eval] at e
    split at e
    next hb =>
      have hb' : accepted source b := hb
      have e' : before (address a) (address b)=Aperture.PRA.O := by
        unfold less at e
        rw [twoE] at e
        exact e
      exact Or.inr ⟨ha',hb',ha',hb',fun hz=>Aperture.PRA.Equations.nz _ (e' ▸ hz)⟩
    next hb =>
      rw [Aperture.PRA.Equations.zero] at e
      exact False.elim (Aperture.PRA.Equations.nz _ e.symm)
  next ha =>
    have ha' : ¬ accepted source a := ha
    rw [eqIfModel,constantModel] at e
    simp only [oneE,proj0Eval,proj1Eval] at e
    split at e
    next hb =>
      have hb' : accepted source b := hb
      exact Or.inl ⟨ha',Or.inl hb'⟩
    next hb =>
      have hb' : ¬ accepted source b := hb
      have lt := (ltBitEval _ _ _).mp e
      simp only [proj0Eval,proj1Eval] at lt
      exact Or.inl ⟨ha',Or.inr ⟨hb',lt⟩⟩

theorem numericalNoBad (source : Nat) (h : NoBad B (Family (Aperture.PRA.lit source))) :
    NoBad B (below (paddedPositionBefore source)) := by
  have wf : NoBad B (relation source) := noBadPullback addressVisible h fun a b e=>
    ⟨acceptedValid e.1,acceptedValid e.2.1,e.2.2⟩
  exact NoBad.mono (paddedNoBad (acceptedVisible source) wf) (comparison source)

/-- Literal object Z_(g+2) well-foundedness of the independent
structural-address comparator with finite canonical traversal receipts. -/
theorem fixedStageStock {g b : Nat} {t : NativeLongAsk.Term}
    (h : NativeLongAsk.OrderSemantic.ordinarySemanticStage g b=some t) :
    ∃ p : Pf, infer (Ctx.empty (g+2)) p=some ⟨[],[WO (formula
      (paddedPositionBefore (tmCode (NativeLongAsk.OrderTraversal.traversal t))))]⟩ := by
  apply noBadStock (by omega)
  intro M
  let B := NativeQuery.GradeTypingBridge.modelBase M
  obtain ⟨c,hc⟩ := NativeLongAsk.OrderSemantic.stageTraversalComp h M
  exact numericalNoBad _ ((positionTransport B).noBadAt c hc rfl)

#print axioms numericalNoBad
#print axioms fixedStageStock
end
end NativeLongAsk.OrderSemantic.TraversalPosition

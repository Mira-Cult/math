import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinDecoratedNumericSupport
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinDecoratedWords
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinPRAModel
open FiniteOrderAnalysis.HenkinOrderClosure FiniteOrderAnalysis.HenkinWordOrder
open FiniteOrderAnalysis.HenkinRelativeWordOrder
open ClassicalBuchholz.FullObject.Compare
open ClassicalBuchholz.FullObject.Words (packedPush)
open ClassicalBuchholz.DecoratedWordNumeric
open Aperture.PRA (at2 at3)
noncomputable section
variable {B : Base}

private theorem zeroNeOne : (Aperture.PRA.Z : Q B)≠Aperture.PRA.O := by
  rw [Aperture.PRA.O,succExact,zeroExact]
  exact (S_ne_zero _).symm

theorem increasingZeroSource (H : Nat) : increasing (B:=B) H 0 := by
  intro p a b t e
  rcases word p with z|⟨h,u,rfl⟩
  · subst p
    rw [cat_zero] at e
    exact (push_ne _ _ e.symm).elim
  · rw [cat_push] at e
    exact (push_ne _ _ e.symm).elim

theorem increasingPushSource (H : Nat) (a t : Q B) :
    increasing H (push a t) ↔ increasing H t ∧ (t≠0→BaseRel H a (head t)) := by
  constructor
  · intro v
    refine ⟨?_,?_⟩
    · intro p h b u e
      exact v (push a p) h b u (by rw [cat_push,e])
    · intro nz
      rcases word t with z|⟨b,u,rfl⟩
      · exact (nz z).elim
      · rw [head_push]
        exact v 0 a b u (by rw [cat_zero])
  · rintro ⟨ht,ha⟩ p h b u e
    rcases word p with z|⟨i,v,rfl⟩
    · subst p
      rw [cat_zero] at e
      obtain ⟨eh,et⟩:=push_inj e
      subst h
      rw [et] at ha
      exact (by simpa only [head_push] using ha (push_ne b u))
    · rw [cat_push] at e
      exact ht v h b u (push_inj e).2

theorem increasingExactPR (r : PR 3) (H : Nat) (p : Q B)
    (hb : ∀ a b,BaseRel (B:=B) H a b↔at3 r p a b=Aperture.PRA.O) :
    ∀ w,increasing H w↔ModelSyntax.increasing r p w=Aperture.PRA.O := by
  apply strongInduction (P:=fun w=>increasing H w↔ModelSyntax.increasing r p w=Aperture.PRA.O)
  · let h:=root.next .nat
    let w:=Term.here B base
    let c:=same (Term.two (increasingPR r) (Term.fixed h p) w) (Term.fixed h (Aperture.PRA.O : Q B))
    let v:=increasingSeen h (h .real H) w
    exact (Form.conj (Form.arr v c) (Form.arr c v)).iffOf (fun _=>⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩)
  · intro w ih
    rcases word w with e|⟨h,t,rfl⟩
    · subst w
      constructor
      · intro _
        rw [←zeroExact B,ModelSyntax.increasingZero]
      · intro _
        exact increasingZeroSource H
    · rw [←packedPush,ModelSyntax.increasingCons,packedPush,increasingPushSource,ih t (tail_lt _ _)]
      rcases word t with e|⟨b,u,rfl⟩
      · subst t
        rw [←zeroExact B,ite_eq_left rfl,ModelSyntax.increasingZero]
        simp
      · have hp:(push b u : Q B)≠Aperture.PRA.Z := by rw [zeroExact];exact push_ne _ _
        rw [ite_eq_right hp,head_push,←packedPush,Aperture.PRA.Packed.headCons,packedPush,hb]
        by_cases hr:at3 r p h b=Aperture.PRA.O <;> simp [hr,zeroNeOne]

theorem allIncreasingExactPR (M : Membership B) (r : PR 3) (H : Nat) (p : Q B)
    (hb : ∀ a b,BaseRel (B:=B) H a b↔at3 r p a b=Aperture.PRA.O) :
    ∀ w,(∀ a,M.has w a→increasing H a) ↔ ModelSyntax.allIncreasing r p w=Aperture.PRA.O := by
  apply strongInduction (P:=fun w=>(∀ a,M.has w a→increasing H a)↔ModelSyntax.allIncreasing r p w=Aperture.PRA.O)
  · let h:=root.next .nat
    let w:=Term.here B base
    let c:=same (Term.two (allIncreasingPR r) (Term.fixed h p) w) (Term.fixed h (Aperture.PRA.O : Q B))
    let v : Predicate B (fun w=>∀ a,M.has w a→increasing H a) := by
      apply allQ
      let hr:=h.next .nat
      let a:=Term.here B (ext .nat base)
      exact Form.arr (M.visible hr w.old a) (increasingSeen hr (hr .real H) a)
    exact (Form.conj (Form.arr v c) (Form.arr c v)).iffOf (fun _=>⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩)
  · intro w ih
    rcases word w with e|⟨h,t,rfl⟩
    · subst w
      constructor
      · intro _
        rw [←zeroExact B,ModelSyntax.allIncreasingZero]
      · intro _ a ha
        exact (M.zero a ha).elim
    · have eq : (∀ a,M.has (push h t) a→increasing H a)↔increasing H h∧∀ a,M.has t a→increasing H a := by
        constructor
        · intro h'
          exact ⟨h' h ((M.cons _ _ _).mpr (.inl rfl)),fun a ha=>h' a ((M.cons _ _ _).mpr (.inr ha))⟩
        · rintro ⟨hh,ht⟩ a ha
          rcases (M.cons _ _ _).mp ha with e|ha
          · exact e ▸ hh
          · exact ht a ha
      rw [←packedPush,ModelSyntax.allIncreasingCons,packedPush,eq,increasingExactPR r H p hb,ih t (tail_lt _ _)]
      by_cases e:ModelSyntax.increasing r p h=Aperture.PRA.O <;> simp [e,zeroNeOne]

/-- Actual clock acceptance composed with the numeric digit-map and
universal adjacency checker. -/
def validPR (g d : Nat) (r : PR 3) : PR 2 :=
  Aperture.Code.eqIf (allIncreasingPR r) (yes : PR 2)
    (Aperture.Code.one (Aperture.Graded.Code.legalCode g d)
      (Aperture.Code.two digitPR .zero (.proj 1))) .zero

theorem validExactPR (M : Membership B) (D : DigitMap B) (g d : Nat) (bound : g+2≤B.level)
    (r : PR 3) (H : Nat) (p : Q B)
    (hb : ∀ a b,BaseRel (B:=B) H a b↔at3 r p a b=Aperture.PRA.O) (w : Q B) :
    History.valid M D (fixedPolicy g d bound) H w↔at2 (validPR g d r) p w=Aperture.PRA.O := by
  have hD:=digitExact D w
  have e : (∃ a,D.val w a∧(fixedPolicy g d bound).accepted a)↔
    (fixedPolicy g d bound).accepted (ModelSyntax.digit w) := by
    constructor
    · rintro ⟨a,ha,h⟩
      exact (D.unique w a _ ha hD) ▸ h
    · intro h
      exact ⟨_,hD,h⟩
  unfold History.valid
  rw [allIncreasingExactPR M r H p hb,e]
  unfold validPR at2
  rw [Aperture.PRA.Packed.eqIfE']
  simp only [Aperture.PRA.incE,Aperture.PRA.Equations.zero,yes,Aperture.PRA.oneE,Aperture.PRA.twoE,
    Aperture.PRA.Equations.proj,Aperture.PRA.push,Fin.cases_zero,Fin.cases_succ,
    show (1:Fin 2)=Fin.succ 0 by rfl]
  change (ModelSyntax.allIncreasing r p w=Aperture.PRA.O∧
      one (Aperture.Graded.Code.legalCode g d) (ModelSyntax.digit w)=S 0)↔
      (if ModelSyntax.allIncreasing r p w=Aperture.PRA.O then
        one (Aperture.Graded.Code.legalCode g d) (ModelSyntax.digit w) else Aperture.PRA.Z)=Aperture.PRA.O
  have eOne:(Aperture.PRA.O:Q B)=S 0 := by rw [Aperture.PRA.O,succExact,zeroExact]
  by_cases h:ModelSyntax.allIncreasing r p w=Aperture.PRA.O
  · rw [ite_eq_left h]
    simp [h,eOne]
  · simp [h,zeroNeOne]

def historyNumeric (M : Membership B) (D : DigitMap B) (g d : Nat) (bound : g+2≤B.level) :
    NumericInterpretation (History.parameter M D (fixedPolicy g d bound)) where
  supportCode:=supportPR
  validCode:=validPR g d
  beforeCode:=historyPR
  supportExact:=fun a t=>supportExactPR M t a
  supportBound:=supportBoundPR M
  validExact:=fun r H p _ hb t=>validExactPR M D g d bound r H p hb t
  beforeExact:=fun r H p l hb a b=>historyExact r H p l hb a b

def fixedNumeric (g d : Nat) (bound : g+2≤B.level) :
    NumericInterpretation (fixedParameter (B:=B) g d bound) :=
  historyNumeric _ _ g d bound

theorem fixedNumeric_supportCode (g d : Nat) (bound : g+2≤B.level) :
    (fixedNumeric (B:=B) g d bound).supportCode=supportPR := rfl

theorem fixedNumeric_validCode (g d : Nat) (bound : g+2≤B.level) :
    (fixedNumeric (B:=B) g d bound).validCode=validPR g d := rfl

theorem fixedNumeric_beforeCode (g d : Nat) (bound : g+2≤B.level) :
    (fixedNumeric (B:=B) g d bound).beforeCode=historyPR := rfl

#print axioms increasingPushSource
#print axioms increasingExactPR
#print axioms allIncreasingExactPR
#print axioms validExactPR
#print axioms fixedNumeric
end
end FiniteOrderAnalysis.HenkinDecoratedWords

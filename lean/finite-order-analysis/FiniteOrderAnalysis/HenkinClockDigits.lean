import FiniteOrderAnalysis.HenkinDefinableOrders
import FiniteOrderAnalysis.Internal.ApertureDiagramAdvance
import GradedClocks.Internal.ApertureGradedRecognizer
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinDefinableOrders
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinOrderClosure FiniteOrderAnalysis.HenkinNumericRecursion
open FiniteOrderAnalysis.HenkinOrderProduct
noncomputable section
variable {B : Base}

theorem terminatesNoBad (p : PR 2) (h : Terminates B.table p) : NoBad B (below p) := by
  rintro ⟨A,⟨z,hz⟩,bad⟩
  let R (x y : Q B) := Mem B A x ∧ Mem B A y ∧ below p y x
  have rv : BinaryVisible B R := fun hr x y=>Form.conj (memVisible A hr x)
    (Form.conj (memVisible A hr y) (same (Term.two p y x) (Term.fixed hr (S 0))))
  let step (x y : Q B) := (R x y ∧ ∀ v,v<y → ¬R x v) ∨ (¬Mem B A x ∧ y=x)
  have sv : BinaryVisible B step := by
    intro Y a x y hr tx ty
    apply Form.disj
    · apply Form.conj (rv hr tx ty)
      apply allQ
      exact Form.arr (seenLt (Term.here B a) ty.old)
        (rv (hr.next .nat) tx.old (Term.here B a)).neg
    · exact Form.conj (memVisible A hr tx).neg (same ty tx)
  have total (x : Q B) : ∃ y,step x y := by
    by_cases hx : Mem B A x
    · obtain ⟨y,hy⟩:=bad x hx
      have pv : UnaryVisible B (R x) := fun hr t=>rv hr (Term.fixed hr x) t
      obtain ⟨v,hv,hm⟩:=leastQ (unaryPredicate pv) ⟨y,hx,hy⟩
      exact ⟨v,.inl ⟨hv,hm⟩⟩
    · exact ⟨x,.inr ⟨hx,rfl⟩⟩
  have det (x y v : Q B) (hy : step x y) (hv : step x v) : y=v := by
    rcases hy with ⟨hy,hm⟩|⟨hx,he⟩ <;> rcases hv with ⟨hv,hn⟩|⟨hx',he'⟩
    · rcases Numerics.trichotomy y v with l|e|r
      · exact (hn _ l hy).elim
      · exact e
      · exact (hm _ r hv).elim
    · exact (hx' hy.1).elim
    · exact (hx hv.1).elim
    · exact he.trans he'.symm
  obtain ⟨G,sg,gz,gs⟩:=numericalRecursion sv z total det
  have inv (i : Q B) : ∀ x,VGraph B G i x → Mem B A x := by
    apply inductionQ (P:=fun i=>∀ x,VGraph B G i x → Mem B A x) (by
      apply allQ
      exact Form.arr (graphSeen (((root.next .nat).next .nat) .real G)
        (Term.here B base).old (Term.here B _)) (memVisible A ((root.next .nat).next .nat) (Term.here B _)))
    · intro x hx
      exact (sg.2 _ _ _ hx gz).symm ▸ hz
    · intro i ih y hy
      obtain ⟨x,hx⟩:=sg.1 i
      rcases gs i x y hx hy with hstep|⟨hn,_⟩
      · exact hstep.1.2.1
      · exact (hn (ih _ hx)).elim
  have neg : ¬ Terminates B.table p := by
    apply chain.mpr
    refine ⟨G,(singleV_iff G).mp sg,?_⟩
    intro i x y hx hy
    have gi:=(graphLit G i x).mpr hx
    have gj:=(graphLit G i.succ y).mpr hy
    rw [lit_next] at gj
    rcases gs (lit B i) (lit B x) (lit B y) gi gj with s|⟨hn,_⟩
    · exact (relation_iff B _ _ _).mpr s.1.2.2
    · exact (hn (inv _ _ gi)).elim
  exact neg h
#print axioms terminatesNoBad
end
end FiniteOrderAnalysis.HenkinDefinableOrders

set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinClockDigits
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
noncomputable section
variable {B : Base}
open Aperture.Graded.Code

def liveFinish (g d : Nat) (w : Q B) :=
  finish (transitionCode g d) w (S (numeral B initial))

theorem legalValue (g d : Nat) (w : Q B) : one (legalCode g d) w =
    if liveFinish g d w=0 then 0 else S 0 := by
  rw [one,legalCode,evOne,live,evTwo,evPair,evConst,evProj,slot0]
  rfl

theorem legalIff (g d : Nat) (w : Q B) :
    one (legalCode g d) w=S 0 ↔ liveFinish g d w≠0 := by
  rw [legalValue]
  by_cases h:liveFinish g d w=0 <;> simp [h,Ne.symm (S_ne_zero (0:Q B))]

theorem prefixLive (g d : Nat) (u w : Q B) (h : liveFinish g d (cat u w)≠0) :
    liveFinish g d u≠0 := by
  intro e
  apply h
  unfold liveFinish at *
  rw [finish_cat,e,finish_failed]

theorem programLive (g d : Nat) (y x : Q B)
    (hy : liveFinish g d y≠0) (hx : liveFinish g d x≠0) :
    two (program g d) y x=two Aperture.Code.compareWords y x := by
  unfold two program
  simp only [choose,evOne,evProj,slot0,slot1,legalValue,hy,hx,ite_false,S_ne_zero]

theorem childLower (g d : Nat) (u a t : Q B)
    (h : one (legalCode g d) (cat u (push a t))=S 0) :
    two (program g d) (cat u (push a 0)) u=S 0 := by
  have hv:=(legalIff g d _).mp h
  have h1:=prefixLive g d u _ hv
  have h2:liveFinish g d (cat u (push a 0))≠0 := by
    apply prefixLive g d _ t
    simpa [cat_assoc] using hv
  rw [programLive g d _ _ h2 h1]
  have e:= (lex_cat u (push a 0) 0).mpr (lex_push_zero a 0)
  simpa only [cat_nil,lex] using e

#print axioms childLower
end
end FiniteOrderAnalysis.HenkinClockDigits


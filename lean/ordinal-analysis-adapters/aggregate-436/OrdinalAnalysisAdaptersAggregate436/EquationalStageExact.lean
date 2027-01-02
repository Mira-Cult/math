import OrdinalAnalysisAdaptersAggregate436.EquationalLegacyReverse
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.EquationalOrders
open NativeLongAsk OrderSemantic OrderFormation OrderSemantic.OpenAggregate OrdinalAnalysis

def lamN : Nat→Ty→Ty
  | 0,t=>t
  | n+1,t=>.lam .star (lamN n t)

theorem appListEq {a b:Ty}(h:TyEq a b)(xs:List Ty):
    TyEq (xs.foldl Ty.app a) (xs.foldl Ty.app b):=by
  induction xs generalizing a b with
  | nil=>exact h
  | cons x xs ih=>exact ih (eqAppL h x)

theorem multiBeta (xs:List Ty)(t:Ty)(σ:Nat→Ty):
    TyEq (xs.foldl Ty.app ((lamN xs.length t).sub σ))
      (t.sub (xs.foldl (fun q a=>consSub a q) σ)):=by
  induction xs generalizing σ with
  | nil=>exact .refl _
  | cons a xs ih=>
    have h:TyEq (.app ((lamN (xs.length+1) t).sub σ) a) ((lamN xs.length t).sub (consSub a σ)):=by
      rw [←betaSub]
      exact .edge (.beta _ _ _)
    exact .trans (appListEq h xs) (ih (consSub a σ))

def wrapArgs : List Ty :=
  [binaryPrim 2,param 0,(erase sumPotential).sub parameterSub,
    unaryPrim 4,binaryPrim 3,binaryPrim 2,one,zero]
def openPotentialSub : Nat→Ty:=wrapArgs.foldl (fun q a=>consSub a q) parameterSub

theorem ordinaryOpenEquation (t:Term):
    TyEq ((erase (ordinaryWrapOpen t)).sub parameterSub) ((erase t).sub openPotentialSub):=
  multiBeta wrapArgs (erase t) parameterSub

theorem ordinaryQuoteEnv : QuoteEnv primitiveEnv parameterSub:=by
  intro i v h
  have hi:(i:Nat)<6:= (List.getElem?_eq_some_iff.mp h).choose
  have e:i=0∨i=1∨i=2∨i=3∨i=4∨i=5:=by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp [primitiveEnv] at h;subst v
  · exact .zero
  · exact .one
  · exact .plus
  · exact .times
  · exact .power
  · exact .sum

theorem sumPotentialQuote : Quote rootSumPotential ((erase sumPotential).sub parameterSub):=
  .closure _ ordinaryQuoteEnv

theorem parameterQuoteEnv : QuoteEnv parameterEnv openPotentialSub:=by
  intro i v h
  have hi:i<14:=(List.getElem?_eq_some_iff.mp h).choose
  have e:i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6∨i=7∨
      i=8∨i=9∨i=10∨i=11∨i=12∨i=13:=by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp [parameterEnv,rootPotentialEnv,primitiveEnv] at h; subst v
  · exact .zero
  · exact .one
  · exact .plus
  · exact .times
  · exact .power
  · exact sumPotentialQuote
  · exact .atom
  · exact .plus
  · exact .zero
  · exact .one
  · exact .plus
  · exact .times
  · exact .power
  · exact .sum

/-- Existing actual open stage, with precisely the same finite input
address grammar, is extensionally the independent equational order.
This is a comparison only; stageGood did not use this theorem. -/
theorem stageAddressExact {g b:Nat}{t:Term}(ht:openStageTerm g b=some t)(k:Nat):
    ∃ v,Eval t parameterEnv v∧ShapeMeaning v (stageShape g b)∧
      ∀ x,OpenAdmits k v x↔∃ p,Valid (finiteBase k) numRel (stageExpr g b) p∧legacy p=x:=by
  obtain ⟨v,ev,shape⟩:=stageShapeExact ht
  obtain ⟨q,qr,eq⟩:=Run.quote ev _ (.eval parameterQuoteEnv)
  have e:TyEq (stageExpr g b) q:=by
    simp only [stageExpr,ht]
    exact .trans (ordinaryOpenEquation t) eq
  have gen:Generated q:=.eq e (stageGenerated g b)
  refine ⟨v,ev,shape,fun x=>?_⟩
  rw [legacyAdmitsIff shape k qr gen]
  constructor
  · rintro ⟨p,h,hp⟩;exact ⟨p,(validEq e).mpr h,hp⟩
  · rintro ⟨p,h,hp⟩;exact ⟨p,(validEq e).mp h,hp⟩

/-- At every finite input size the old trace alphabet is exactly the
image of the new finite equational addresses. The same bare codes
are compared by the old primitive-recursive comparator. -/
theorem finiteStageAlphabet {g b:Nat}{t:Term}(ht:openStageTerm g b=some t)(k:Nat):
    ∃ v,Eval t parameterEnv v∧
      Nonempty (OpenRep k v (stageShape g b |>.order (RelationalOrder.finite k)))∧
      ∀ x,OpenAdmits k v x↔∃ p,Valid (finiteBase k) numRel (stageExpr g b) p∧legacy p=x:=by
  obtain ⟨v,ev,shape,e⟩:=stageAddressExact ht k
  exact ⟨v,ev,shape.openRepExists k,e⟩

#print axioms stageAddressExact
#print axioms finiteStageAlphabet
end NativeLongAsk.EquationalOrders

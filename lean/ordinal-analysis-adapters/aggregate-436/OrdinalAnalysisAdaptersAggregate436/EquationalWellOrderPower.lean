import OrdinalAnalysisAdaptersAggregate436.EquationalWellOrderFinite
set_option autoImplicit false
set_option warningAsError true
namespace NativeLongAsk.EquationalOrders
open NativeLongAsk OrdinalAnalysis
variable {P:Nat→Nat→Prop}{R:Nat→Nat→Nat→Prop}{a:Ty}

theorem mapValLex (xs ys:List (Domain P R a)):
    List.Lex (Before R) (xs.map Subtype.val) (ys.map Subtype.val)↔
      List.Lex (domainLT P R a) xs ys:=by
  induction xs generalizing ys with
  | nil=>cases ys <;> simp
  | cons x xs ih=>
    cases ys with
    | nil=>simp
    | cons y ys=>
      simp only [List.map_cons,List.cons_lex_cons_iff,ih,domainLT]
      constructor
      · rintro (h|⟨h,k⟩)
        · exact .inl h
        · exact .inr ⟨Subtype.ext h,k⟩
      · rintro (h|⟨rfl,k⟩)
        · exact .inl h
        · exact .inr ⟨rfl,k⟩

theorem mapValInj {xs ys:List (Domain P R a)}(h:xs.map Subtype.val=ys.map Subtype.val):xs=ys:=by
  induction xs generalizing ys with
  | nil=>cases ys <;> simp_all
  | cons x xs ih=>
    cases ys with
    | nil=>simp at h
    | cons y ys=>
      simp only [List.map_cons,List.cons.injEq] at h
      rw [Subtype.ext h.1,ih h.2]

def liftList (xs:List Position)(h:∀ x∈xs,Valid P R a x):List (Domain P R a):=
  match xs with
  | []=>[]
  | x::xs=>⟨x,h x (by simp)⟩::liftList xs (fun y hy=>h y (by simp [hy]))

theorem liftListVal (xs:List Position)(h:∀ x∈xs,Valid P R a x):
    (liftList xs h).map Subtype.val=xs:=by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp [liftList,ih]

def powerCopy (h:Good P R a):Copy h.order.exponentWords P R (power a) where
  map xs:=⟨.word (xs.val.map Subtype.val),.word (.refl _)
    (fun y hy=>by obtain ⟨z,_,rfl⟩:=List.mem_map.mp hy;exact z.property)
    (List.pairwise_map.mpr xs.property)⟩
  injective xs ys eq:=by
    have hword:Position.word (xs.val.map Subtype.val)=Position.word (ys.val.map Subtype.val):=
      congrArg (fun z:Domain P R (power a)=>z.val) eq
    exact Subtype.ext (mapValInj (Position.word.inj hword))
  onto x:=by
    obtain ⟨xs,e,hv,hs⟩:=validPower.mp x.property
    let ys:=liftList xs hv
    have ey:ys.map Subtype.val=xs:=liftListVal xs hv
    have hy:ys.Pairwise (fun u v=>¬h.order.lt u v):=by
      have hz:(ys.map Subtype.val).Pairwise (fun x y=>¬Before R x y):=by rw [ey];exact hs
      exact List.pairwise_map.mp hz
    exact ⟨⟨ys,hy⟩,Subtype.ext (by change Position.word (ys.map Subtype.val)=x.val;rw [ey,e])⟩
  exact:=by
    intro xs ys
    constructor
    · intro hlt
      cases hlt with | word hlt=>exact (mapValLex _ _).mp hlt
    · intro hlt
      exact .word ((mapValLex _ _).mpr hlt)

theorem goodPower (h:Good P R a):Good P R (power a):=
  (powerCopy h).good (RelationalOrder.exponentWords_wf h.wf)

theorem generatedGood (base:BaseOrders P R){e:Ty}(h:Generated e):Good P R e:=by
  induction h with
  | zero=>exact goodZero
  | one=>exact goodOne
  | param i=>exact goodParam base i
  | plus _ _ ha hb=>exact goodPlus ha hb
  | product _ _ ha hb=>exact goodProduct ha hb
  | power _ ha=>exact goodPower ha
  | indexed _ ih=>exact goodIndexed ih
  | eq e _ ih=>exact goodEq ih e

/-- Actual fixed typed pure formation yields a well-ordered domain
of finite equational positions. This theorem's conclusion has no reader
or execution predicate, and its proof never imports a normalization
or rank theorem. -/
theorem purePositionWF (base:BaseOrders P R){g:Nat}{t:Term}
    (h:OrderGradedTyping.GTyped g [.star] primitiveContext t I)(hp:OrderFormation.Pure t):
    Good P R ((erase t).sub primitive):=
  generatedGood base (pureGenerated h hp)

#print axioms goodPower
#print axioms generatedGood
#print axioms purePositionWF
end NativeLongAsk.EquationalOrders

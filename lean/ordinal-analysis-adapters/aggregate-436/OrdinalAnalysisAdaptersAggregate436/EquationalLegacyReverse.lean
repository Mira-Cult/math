import OrdinalAnalysisAdaptersAggregate436.EquationalLegacyLower
set_option autoImplicit false
set_option warningAsError true
namespace NativeLongAsk.EquationalOrders
open NativeLongAsk OrderSemantic OrderSemantic.OpenAggregate

theorem legacyAdmitsReverse {v:OrderSemantic.Value}{s:Shape}(h:ShapeMeaning v s)(k:Nat):
    ∀ e,Quote v e→Generated e→∀ p,Valid (finiteBase k) numRel e p→OpenAdmits k v (legacy p):=by
  induction h with
  | atom=>
    intro e qe ge p hp
    cases qe with
    | atom=>
      obtain ⟨n,rfl,h⟩:=validParam.mp hp
      rw [legacy]
      exact .atom n h.2
    | add ha hb=>
      cases ha
      exact False.elim (noGeneratedLam _ _ (generatedPlus ge).1)
  | zero=>
    intro e qe _ p hp
    cases qe
    exact False.elim (noZero hp)
  | one=>
    intro e qe _ p hp
    cases qe
    rw [validOne.mp hp,legacy]
    exact .one
  | add ha hb ia ib=>
    intro e qe ge p hp
    cases qe with
    | atom=>cases ha
    | add qa qb=>
      rcases validPlus.mp hp with ⟨x,rfl,h⟩|⟨y,rfl,h⟩
      · rw [legacy];exact .left (ia _ qa (generatedPlus ge).1 _ h)
      · rw [legacy];exact .right (ib _ qb (generatedPlus ge).2 _ h)
  | product ha hb ia ib=>
    intro e qe ge p hp
    cases qe with | product qa qb=>
      obtain ⟨x,y,rfl,hx,hy⟩:=validProduct.mp hp
      rw [legacy]
      exact .product (ib _ qb (generatedProduct ge).2 _ hy) (ia _ qa (generatedProduct ge).1 _ hx)
  | exp ha ia=>
    intro e qe ge p hp
    cases qe with | exp qa=>
      obtain ⟨xs,rfl,hx,hs⟩:=validPower.mp hp
      have ga:=generatedPower ge
      rw [legacy,legacyWordExact]
      apply OpenAdmits.exponent
      · intro x hm
        obtain ⟨y,hy,rfl⟩:=List.mem_map.mp hm
        exact ia _ qa ga _ (hx y hy)
      · apply List.pairwise_map.mpr
        rw [List.pairwise_iff_getElem] at hs ⊢
        intro i j hi hj hij
        have q:¬Before numRel xs[i] xs[j]:=hs i j hi hj hij
        have eq:Address.before (legacy xs[i]) (legacy xs[j])=true↔Before numRel xs[i] xs[j]:=
          (faithfulGenerated ga _ _ (hx _ (List.getElem_mem hi)) (hx _ (List.getElem_mem hj))).2
        cases h:Address.before (legacy xs[i]) (legacy xs[j])
        · rfl
        · exact False.elim (q (eq.mp h))
  | indexed hf hs ih=>
    intro e qe ge p hp
    cases qe with | indexed qf=>
      obtain ⟨n,x,rfl,hx⟩:=validIndexed.mp hp
      obtain ⟨z,qz,eq⟩:=Run.quote (hf n) _ (.app qf (quoteNumeral n))
      rw [legacy]
      exact .indexed (hf n) (ih n z qz (.eq eq (generatedIndexed ge n)) _ ((validEq eq).mp hx))

theorem legacyAdmitsIff {v:OrderSemantic.Value}{s:Shape}(h:ShapeMeaning v s)(k:Nat)
    {e:Ty}(qe:Quote v e)(ge:Generated e)(x:Address):
    OpenAdmits k v x↔∃ p,Valid (finiteBase k) numRel e p∧legacy p=x:=by
  constructor
  · intro hx;exact legacyAdmitsLower hx e qe ge
  · rintro ⟨p,hp,rfl⟩;exact legacyAdmitsReverse h k e qe ge p hp

#print axioms legacyAdmitsReverse
#print axioms legacyAdmitsIff
end NativeLongAsk.EquationalOrders

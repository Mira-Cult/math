import OrdinalAnalysisAdaptersAggregate436.EquationalQuote
import OrdinalAnalysisAdaptersAggregate436.EquationalLegacyAddress
import OrdinalAnalysisAdaptersAggregate436.EquationalGeneratedReadback
import OrdinalAnalysisAdaptersAggregate436.EquationalAddressReceipts
set_option autoImplicit false
set_option warningAsError true
namespace NativeLongAsk.EquationalOrders
open NativeLongAsk OrderSemantic OrderSemantic.OpenAggregate

def finiteBase (k:Nat)(i n:Nat):Prop:=i=0∧n<k

theorem mapListComplete {P:Nat→Nat→Prop}{e:Ty}(xs:List Address)
    (h:∀ x∈xs,∃ p,Valid P numRel e p∧legacy p=x):
    ∃ ps:List Position,ps.map legacy=xs∧∀p∈ps,Valid P numRel e p:=by
  induction xs with
  | nil=>exact ⟨[],rfl,by simp⟩
  | cons x xs ih=>
    obtain ⟨p,hp,he⟩:=h x (by simp)
    obtain ⟨ps,eq,hps⟩:=ih (fun y hy=>h y (by simp [hy]))
    refine ⟨p::ps,by simp [he,eq],?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact hp
    · exact hps _ hy

/-- Every actual legacy numeric finite-input position has the same
bare address in the independent equational notation. The fresh old
marker cannot be manufactured by a generated ground expression as an
addition of two primitive functions. -/
theorem legacyAdmitsLower {k:Nat}{v:OrderSemantic.Value}{x:Address}
    (h:OpenAdmits k v x):
    ∀ e,Quote v e→Generated e→∃ p,Valid (finiteBase k) numRel e p∧legacy p=x:=by
  induction h with
  | atom i hi=>
    intro e qe ge
    cases qe with
    | atom=>exact ⟨.base 0 i,.base (.refl _) ⟨rfl,hi⟩,by rw [legacy]⟩
    | add hA hB=>
      cases hA
      exact False.elim (noGeneratedLam _ _ (generatedPlus ge).1)
  | one=>
    intro e qe _
    cases qe;exact ⟨.unit,.unit (.refl _),by rw [legacy]⟩
  | left h ih=>
    intro e qe ge
    cases qe with
    | atom=>cases h
    | add ha hb=>
      obtain ⟨p,hp,he⟩:=ih _ ha (generatedPlus ge).1
      exact ⟨.left p,.left (.refl _) hp,by rw [legacy,he]⟩
  | right h ih=>
    intro e qe ge
    cases qe with
    | atom=>cases h
    | add ha hb=>
      obtain ⟨p,hp,he⟩:=ih _ hb (generatedPlus ge).2
      exact ⟨.right p,.right (.refl _) hp,by rw [legacy,he]⟩
  | product hb ha ib ia=>
    intro e qe ge
    cases qe with | product qa qb=>
      obtain ⟨u,hu,eu⟩:=ia _ qa (generatedProduct ge).1
      obtain ⟨v,hv,ev⟩:=ib _ qb (generatedProduct ge).2
      exact ⟨.pair u v,.pair (.refl _) hu hv,by rw [legacy,eu,ev]⟩
  | exponent h hs ih=>
    intro e qe ge
    cases qe with | exp qa=>
      have ga:=generatedPower ge
      obtain ⟨ps,eq,valid⟩:=mapListComplete _ (fun x hx=>ih x hx _ qa ga)
      have sorted:ps.Pairwise (fun u v=>¬Before numRel u v):=by
        have m:(ps.map legacy).Pairwise (fun u v=>Address.before u v=false):=by rw [eq];exact hs
        have s:=List.pairwise_map.mp m
        -- use the local validity of each position, not global comparison totality.
        rw [List.pairwise_iff_getElem]
        intro i j hi hj hij
        have qi:=valid _ (List.getElem_mem hi)
        have qj:=valid _ (List.getElem_mem hj)
        have hfalse:Address.before (legacy ps[i]) (legacy ps[j])=false:=
          (List.pairwise_iff_getElem.mp s) i j hi hj hij
        intro lt
        have ht:Address.before (legacy ps[i]) (legacy ps[j])=true:=
          ((faithfulGenerated ga _ _ qi qj).2).mpr lt
        rw [ht] at hfalse;contradiction
      exact ⟨.word ps,.word (.refl _) valid sorted,by rw [legacy,legacyWordExact,eq]⟩
  | indexed hf h ih=>
    intro e qe ge
    cases qe with | indexed qf=>
      obtain ⟨z,qz,eq⟩:=Run.quote hf _ (.app qf (quoteNumeral _))
      have gz:Generated z:=.eq eq (generatedIndexed ge _)
      obtain ⟨p,hp,he⟩:=ih z qz gz
      exact ⟨.index _ p,.index (.refl _) ((validEq eq).mpr hp),by rw [legacy,he]⟩

#print axioms legacyAdmitsLower
end NativeLongAsk.EquationalOrders

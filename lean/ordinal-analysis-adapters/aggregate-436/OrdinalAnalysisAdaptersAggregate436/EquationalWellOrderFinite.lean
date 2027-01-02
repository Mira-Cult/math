import OrdinalAnalysisAdaptersAggregate436.EquationalWellOrderBase
set_option autoImplicit false
set_option warningAsError true
namespace NativeLongAsk.EquationalOrders
open NativeLongAsk OrdinalAnalysis
variable {P:Nat→Nat→Prop}{R:Nat→Nat→Nat→Prop}

def plusMap {a b:Ty}(ha:Good P R a)(hb:Good P R b):
    (ha.order.addition hb.order).Carrier→Domain P R (plus a b)
  | ⟨⟨false⟩,x⟩=>⟨.left x.val,.left (.refl _) x.property⟩
  | ⟨⟨true⟩,x⟩=>⟨.right x.val,.right (.refl _) x.property⟩

def plusCopy {a b:Ty}(ha:Good P R a)(hb:Good P R b):
    Copy (ha.order.addition hb.order) P R (plus a b) where
  map:=plusMap ha hb
  injective:=by
    rintro ⟨⟨i⟩,x⟩ ⟨⟨j⟩,y⟩ h
    have ev:=congrArg (fun z:Domain P R (plus a b)=>z.val) h
    cases i <;> cases j <;> cases x <;> cases y <;> cases ev <;> rfl
  onto x:=by
    rcases validPlus.mp x.property with ⟨y,e,h⟩|⟨y,e,h⟩
    · exact ⟨⟨⟨false⟩,⟨y,h⟩⟩,Subtype.ext e.symm⟩
    · exact ⟨⟨⟨true⟩,⟨y,h⟩⟩,Subtype.ext e.symm⟩
  exact:=by
    rintro ⟨⟨i⟩,x⟩ ⟨⟨j⟩,y⟩
    cases i <;> cases j
    · constructor
      · intro h;cases h with | left h=>exact .right _ h
      · intro h;cases h with
        | left _ _ h=>exact False.elim (Bool.noConfusion h.2)
        | right _ h=>exact .left h
    · constructor
      · intro _;exact .left _ _ ⟨rfl,rfl⟩
      · intro _;exact .across
    · constructor
      · intro h;cases h
      · intro h;cases h with | left _ _ h=>exact False.elim (Bool.noConfusion h.1)
    · constructor
      · intro h;cases h with | right h=>exact .right _ h
      · intro h;cases h with
        | left _ _ h=>exact False.elim (Bool.noConfusion h.1)
        | right _ h=>exact .right h

theorem goodPlus {a b:Ty}(ha:Good P R a)(hb:Good P R b):Good P R (plus a b):=
  (plusCopy ha hb).good (RelationalOrder.addition_wf ha.wf hb.wf)

def productCopy {a b:Ty}(ha:Good P R a)(hb:Good P R b):
    Copy (ha.order.multiplication hb.order) P R (product a b) where
  map x:=⟨.pair x.2.val x.1.val,.pair (.refl _) x.2.property x.1.property⟩
  injective:=by
    rintro ⟨x,y⟩ ⟨u,v⟩ h
    have eq:Position.pair y.val x.val=Position.pair v.val u.val:=congrArg Subtype.val h
    obtain ⟨ey,ex⟩:=Position.pair.inj eq
    exact Prod.ext (Subtype.ext ex) (Subtype.ext ey)
  onto x:=by
    obtain ⟨u,v,e,hu,hv⟩:=validProduct.mp x.property
    exact ⟨(⟨v,hv⟩,⟨u,hu⟩),Subtype.ext e.symm⟩
  exact:=by
    rintro ⟨⟨x,hx⟩,⟨y,hy⟩⟩ ⟨⟨u,hu⟩,⟨v,hv⟩⟩
    constructor
    · intro h
      change Before R (.pair y x) (.pair v u) at h
      cases h with
      | pairR h=>exact .left _ _ h
      | pairL h=>exact .right _ h
    · intro h
      cases h with
      | left _ _ h=>exact .pairR h
      | right _ h=>exact .pairL h

theorem goodProduct {a b:Ty}(ha:Good P R a)(hb:Good P R b):Good P R (product a b):=
  (productCopy ha hb).good (RelationalOrder.multiplication_wf ha.wf hb.wf)

def indexCopy {f:Ty}(h:∀ n,Good P R (.app f (num n))):
    Copy (RelationalOrder.indexedSum RelationalOrder.natural (fun i=>(h i.down).order)) P R (indexedSum f) where
  map x:=⟨.index x.1.down x.2.val,.index (.refl _) x.2.property⟩
  injective:=by
    rintro ⟨⟨n⟩,x⟩ ⟨⟨m⟩,y⟩ eq
    have e:Position.index n x.val=Position.index m y.val:=congrArg Subtype.val eq
    obtain ⟨en,ex⟩:=Position.index.inj e
    subst m
    have hxy:x=y:=Subtype.ext ex
    subst y;rfl
  onto x:=by
    obtain ⟨n,y,e,hy⟩:=validIndexed.mp x.property
    exact ⟨⟨⟨n⟩,⟨y,hy⟩⟩,Subtype.ext e.symm⟩
  exact:=by
    rintro ⟨⟨n⟩,x⟩ ⟨⟨m⟩,y⟩
    constructor
    · intro h
      cases h with
      | indexN h=>exact .left _ _ h
      | indexP h=>exact .right _ h
    · intro h
      cases h with
      | left _ _ h=>exact .indexN h
      | right _ h=>exact .indexP h

theorem goodIndexed {f:Ty}(h:∀ n,Good P R (.app f (num n))):Good P R (indexedSum f):=
  (indexCopy h).good (RelationalOrder.indexedSum_wf RelationalOrder.natural_wf (fun n=>(h n.down).wf))

#print axioms goodPlus
#print axioms goodProduct
#print axioms goodIndexed
end NativeLongAsk.EquationalOrders

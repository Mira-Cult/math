import OrdinalAnalysisAdaptersAggregate436.EquationalPositionReadback
set_option autoImplicit false
set_option warningAsError true
namespace NativeLongAsk.EquationalOrders
open NativeLongAsk OrdinalAnalysis
variable {P:Nat→Nat→Prop}{R:Nat→Nat→Nat→Prop}

/-- Well-foundedness and linearity of the independent structural
comparison on admitted position names. -/
structure Good (P:Nat→Nat→Prop)(R:Nat→Nat→Nat→Prop)(e:Ty):Prop where
  irrefl : ∀ a:Domain P R e, ¬domainLT P R e a a
  trans : ∀ a b c:Domain P R e,domainLT P R e a b→domainLT P R e b c→domainLT P R e a c
  total : ∀ a b:Domain P R e,a=b∨domainLT P R e a b∨domainLT P R e b a
  wf : WellFounded (domainLT P R e)

def Good.order {e:Ty}(h:Good P R e):RelationalOrder where
  Carrier:=Domain P R e
  lt:=domainLT P R e
  irrefl:=h.irrefl
  trans:=h.trans
  total:=h.total

/-- An exact structural copy of a conventional relational order.
The map is only a witness for the proof, not the definition of comparison. -/
structure Copy (A:RelationalOrder)(P:Nat→Nat→Prop)(R:Nat→Nat→Nat→Prop)(e:Ty) where
  map : A.Carrier→Domain P R e
  injective : ∀ a b,map a=map b→a=b
  onto : ∀ x,∃ a,map a=x
  exact : ∀ a b,domainLT P R e (map a) (map b)↔A.lt a b

noncomputable def Copy.inverse {A:RelationalOrder}{e:Ty}(c:Copy A P R e)(x:Domain P R e):A.Carrier:=
  Classical.choose (c.onto x)

theorem Copy.inverseEq {A:RelationalOrder}{e:Ty}(c:Copy A P R e)(x:Domain P R e):c.map (c.inverse x)=x:=
  Classical.choose_spec (c.onto x)

theorem Copy.relIff {A:RelationalOrder}{e:Ty}(c:Copy A P R e)(x y:Domain P R e):
    domainLT P R e x y↔A.lt (c.inverse x) (c.inverse y):=by
  rw [←c.exact,c.inverseEq,c.inverseEq]

theorem Copy.good {A:RelationalOrder}{e:Ty}(c:Copy A P R e)(w:WellFounded A.lt):Good P R e:=by
  constructor
  · intro x h;exact A.irrefl _ ((c.relIff _ _).mp h)
  · intro x y z h k;exact (c.relIff _ _).mpr (A.trans _ _ _ ((c.relIff _ _).mp h) ((c.relIff _ _).mp k))
  · intro x y
    rcases A.total (c.inverse x) (c.inverse y) with eq|lt|lt
    · exact Or.inl ((c.inverseEq x).symm.trans ((congrArg c.map eq).trans (c.inverseEq y)))
    · exact Or.inr (Or.inl ((c.relIff _ _).mpr lt))
    · exact Or.inr (Or.inr ((c.relIff _ _).mpr lt))
  · exact Subrelation.wf (fun h=>(c.relIff _ _).mp h) (InvImage.wf c.inverse w)

theorem goodZero : Good P R zero:=by
  have no (a:Domain P R zero):False:=noZero a.property
  exact ⟨fun a=>False.elim (no a),fun a=>False.elim (no a),fun a=>False.elim (no a),⟨fun a=>False.elim (no a)⟩⟩

theorem goodOne : Good P R one:=by
  have eq (a:Domain P R one):a.val=.unit:=validOne.mp a.property
  have notlt (a b:Domain P R one):¬domainLT P R one a b:=by
    unfold domainLT
    rw [eq a,eq b];intro h;cases h
  refine ⟨fun a=>notlt a a,fun a b _ h=>False.elim (notlt a b h),
    fun a b=>Or.inl (Subtype.ext ((eq a).trans (eq b).symm)),⟨?_⟩⟩
  intro a;constructor;intro b h;exact False.elim (notlt b a h)

structure BaseOrders (P:Nat→Nat→Prop)(R:Nat→Nat→Nat→Prop):Prop where
  irrefl:∀ i (a: {n:Nat // P i n}),¬R i a.val a.val
  trans:∀ i (a b c:{n:Nat // P i n}),R i a.val b.val→R i b.val c.val→R i a.val c.val
  total:∀ i (a b:{n:Nat // P i n}),a=b∨R i a.val b.val∨R i b.val a.val
  wf:∀ i,WellFounded (fun a b:{n:Nat // P i n}=>R i a.val b.val)

def BaseOrders.order (h:BaseOrders P R)(i:Nat):RelationalOrder:=
  ⟨{n:Nat // P i n},fun a b=>R i a.val b.val,h.irrefl i,h.trans i,h.total i⟩

def paramCopy (h:BaseOrders P R)(i:Nat):Copy (h.order i) P R (param i) where
  map a:=⟨.base i a.val,.base (.refl _) a.property⟩
  injective a b eq:=by
    apply Subtype.ext
    exact (Position.base.inj (congrArg Subtype.val eq)).2
  onto x:=by
    obtain ⟨n,eq,h⟩:=validParam.mp x.property
    exact ⟨⟨n,h⟩,Subtype.ext eq.symm⟩
  exact:=by
    intro a b;constructor
    · intro h;cases h with | base h=>exact h
    · intro h;exact .base h

theorem goodParam (h:BaseOrders P R)(i:Nat):Good P R (param i):=(paramCopy h i).good (h.wf i)

def equalCopy {a b:Ty}(h:Good P R a)(eq:TyEq a b):Copy h.order P R b where
  map x:=⟨x.val,(validEq eq).mp x.property⟩
  injective _ _ eq:=Subtype.ext (congrArg (fun z:Domain P R b=>z.val) eq)
  onto x:=⟨⟨x.val,(validEq eq).mpr x.property⟩,rfl⟩
  exact _ _:=Iff.rfl

theorem goodEq {a b:Ty}(h:Good P R a)(eq:TyEq a b):Good P R b:=(equalCopy h eq).good h.wf

#print axioms Copy.good
#print axioms goodParam
#print axioms goodEq
end NativeLongAsk.EquationalOrders

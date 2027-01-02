import OrdinalAnalysisAdaptersAggregate436.UntypedReceiptObstruction
set_option autoImplicit false
set_option warningAsError true
namespace NativeLongAsk.EquationalOrders
open NativeLongAsk

/-- An exact equational representation of a rooted numerical tree.
Its instances may be compiled from any recursive membership test by
an ordinary untyped fixed-point equation. -/
structure TreeEquations (T:List Nat→Prop) where
  expr : List Nat→Ty
  family : List Nat→Ty
  root : ∀ s,TyEq (expr s) (plus (indexedSum (family s)) one)
  child : ∀ s n,T (s++[n])→TyEq (.app (family s) (num n)) (expr (s++[n]))
  absent : ∀ s n,¬T (s++[n])→TyEq (.app (family s) (num n)) zero

abbrev Nodes (T:List Nat→Prop):=Subtype T
def treeChild {T:List Nat→Prop}(a b:Nodes T):Prop:=∃ n,a.val=b.val++[n]

def treePos : List Nat→Position
  | []=>.right .unit
  | n::ns=>.left (.index n (treePos ns))

theorem treePosStep (R:Nat→Nat→Nat→Prop)(s:List Nat)(n:Nat):
    Before R (treePos (s++[n])) (treePos s):=by
  induction s with
  | nil=>exact .across
  | cons m s ih=>exact .left (.indexP ih)

theorem treePosValid {T:List Nat→Prop}(E:TreeEquations T)
    (prefixClosed:∀ s u,T (s++u)→T s)(P:Nat→Nat→Prop)(R:Nat→Nat→Nat→Prop)
    (s u:List Nat)(h:T (s++u)):Valid P R (E.expr s) (treePos u):=by
  induction u generalizing s with
  | nil=>exact .right (E.root _) (.unit (.refl _))
  | cons n u ih=>
    have ht:T ((s++[n])++u):=by simpa [List.append_assoc] using h
    exact .left (E.root _) (.index (.refl _)
      ((validEq (E.child s n (prefixClosed _ _ ht))).mpr (ih _ ht)))

theorem treeGenerated {T:List Nat→Prop}(E:TreeEquations T)
    (root:T [])(w:WellFounded (treeChild (T:=T))):Generated (E.expr []):=by
  have all:∀ s:Nodes T,Generated (E.expr s.val):=by
    intro s
    induction s using w.induction with
    | h s ih=>
      apply Generated.eq (.symm (E.root _))
      apply Generated.plus _ .one
      apply Generated.indexed
      intro n
      by_cases hc:T (s.val++[n])
      · exact .eq (.symm (E.child _ _ hc)) (ih ⟨_,hc⟩ ⟨n,rfl⟩)
      · exact .eq (.symm (E.absent _ _ hc)) .zero
  exact all ⟨[],root⟩

theorem treeWFOfGenerated {T:List Nat→Prop}(E:TreeEquations T)
    (prefixClosed:∀ s u,T (s++u)→T s)(g:Generated (E.expr [])):
    WellFounded (treeChild (T:=T)):=by
  let P:Nat→Nat→Prop:=fun _ _=>False
  let R:Nat→Nat→Nat→Prop:=fun _ a b=>a<b
  have base:BaseOrders P R := by
    constructor
    · intros;exact Nat.lt_irrefl _
    · intros;exact Nat.lt_trans ‹_› ‹_›
    · intro i ⟨a,ha⟩;exact False.elim ha
    · intro i;exact ⟨fun ⟨_,ha⟩=>False.elim ha⟩
  let embed (s:Nodes T):Domain P R (E.expr []):=
    ⟨treePos s.val,treePosValid E prefixClosed P R [] s.val s.property⟩
  apply Subrelation.wf (r:=InvImage (domainLT P R (E.expr [])) embed) ?_
    (InvImage.wf embed (generatedGood base g).wf)
  intro a b h
  obtain ⟨n,e⟩:=h
  change Before R (treePos a.val) (treePos b.val)
  rw [e]
  exact treePosStep R _ _

theorem treeGeneratedIff {T:List Nat→Prop}(E:TreeEquations T)
    (root:T [])(prefixClosed:∀ s u,T (s++u)→T s):
    Generated (E.expr [])↔WellFounded (treeChild (T:=T)):=
  ⟨treeWFOfGenerated E prefixClosed,treeGenerated E root⟩

theorem treePosReadback {T:List Nat→Prop}(E:TreeEquations T)
    (P:Nat→Nat→Prop)(R:Nat→Nat→Nat→Prop)(s:List Nat)(p:Position)
    (hs:T s)(h:Valid P R (E.expr s) p):
    ∃ u,T (s++u)∧p=treePos u:=by
  have all : ∀ k,∀ s p,sizeOf p<k→T s→Valid P R (E.expr s) p→∃ u,T (s++u)∧p=treePos u:=by
    intro k
    induction k with
    | zero=>omega
    | succ k ih=>
      intro s p hp hs h
      have eq:=validPlus.mp ((validEq (E.root s)).mp h)
      rcases eq with ⟨q,rfl,hq⟩|⟨q,rfl,hq⟩
      · obtain ⟨n,v,rfl,hv⟩:=validIndexed.mp hq
        by_cases ht:T (s++[n])
        · obtain ⟨u,hu,rfl⟩:=ih (s++[n]) v (by simp only [Position.left.sizeOf_spec,Position.index.sizeOf_spec] at hp;omega) ht
            ((validEq (E.child s n ht)).mp hv)
          exact ⟨n::u,by simpa [List.append_assoc] using hu,rfl⟩
        · exact False.elim (noZero ((validEq (E.absent s n ht)).mp hv))
      · have e:=validOne.mp hq
        subst q
        exact ⟨[],by simpa using hs,rfl⟩
  exact all (sizeOf p+1) s p (by omega) hs h

theorem treeAlphabet {T:List Nat→Prop}(E:TreeEquations T)
    (root:T [])(prefixClosed:∀ s u,T (s++u)→T s)
    (P:Nat→Nat→Prop)(R:Nat→Nat→Nat→Prop)(p:Position):
    Valid P R (E.expr []) p↔∃ u,T u∧p=treePos u:=by
  constructor
  · exact treePosReadback E P R [] p root
  · rintro ⟨u,hu,rfl⟩
    exact treePosValid E prefixClosed P R [] u hu

#print axioms treeAlphabet

#print axioms treeGeneratedIff
end NativeLongAsk.EquationalOrders

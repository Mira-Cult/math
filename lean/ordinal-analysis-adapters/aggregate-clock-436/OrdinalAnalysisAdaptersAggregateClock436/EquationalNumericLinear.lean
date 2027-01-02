import OrdinalAnalysisAdaptersAggregateClock436.EquationalNumericOrder
set_option autoImplicit false
set_option warningAsError true
namespace NativeLongAsk.EquationalOrders
open NativeLongAsk OrdinalAnalysis

theorem numericTrans (k:Nat){e:Ty}(h:Generated e)(a b c:Nat)
    (ab:numericBefore k e a b=true)(bc:numericBefore k e b c=true):
    numericBefore k e a c=true:=by
  cases ha:canonicalRead k e a with
  | none=>
    cases hc:canonicalRead k e c with
    | some z=>simp [numericBefore,ha,hc]
    | none=>
      cases hb:canonicalRead k e b with
      | none=>
        have l:a<b:=by simpa [numericBefore,ha,hb] using ab
        have r:b<c:=by simpa [numericBefore,hb,hc] using bc
        simpa [numericBefore,ha,hc] using Nat.lt_trans l r
      | some x=>simp [numericBefore,hb,hc] at bc
  | some x=>
    cases hb:canonicalRead k e b with
    | none=>simp [numericBefore,ha,hb] at ab
    | some y=>
      cases hc:canonicalRead k e c with
      | none=>simp [numericBefore,hb,hc] at bc
      | some z=>
        obtain ⟨p,hp,ep⟩:=(canonicalRange k e x).mp ⟨a,ha⟩
        obtain ⟨q,hq,eq⟩:=(canonicalRange k e y).mp ⟨b,hb⟩
        obtain ⟨r,hr,er⟩:=(canonicalRange k e z).mp ⟨c,hc⟩
        rw [←ep] at ha
        rw [←eq] at hb
        rw [←er] at hc
        exact (validCompare h hp hr ha hc).mpr
          ((generatedGood (finiteBaseOrders k) h).trans ⟨p,hp⟩ ⟨q,hq⟩ ⟨r,hr⟩
            ((validCompare h hp hq ha hb).mp ab) ((validCompare h hq hr hb hc).mp bc))

theorem numericTotal (k:Nat){e:Ty}(h:Generated e)(a b:Nat):
    a=b∨numericBefore k e a b=true∨numericBefore k e b a=true:=by
  cases ha:canonicalRead k e a with
  | none=>
    cases hb:canonicalRead k e b with
    | some y=>exact .inr (.inl (by simp [numericBefore,ha,hb]))
    | none=>
      rcases Nat.lt_trichotomy a b with l|eq|r
      · exact .inr (.inl (by simpa [numericBefore,ha,hb] using l))
      · exact .inl eq
      · exact .inr (.inr (by simpa [numericBefore,ha,hb] using r))
  | some x=>
    cases hb:canonicalRead k e b with
    | none=>exact .inr (.inr (by simp [numericBefore,ha,hb]))
    | some y=>
      obtain ⟨p,hp,ep⟩:=(canonicalRange k e x).mp ⟨a,ha⟩
      obtain ⟨q,hq,eq⟩:=(canonicalRange k e y).mp ⟨b,hb⟩
      rw [←ep] at ha
      rw [←eq] at hb
      rcases (generatedGood (finiteBaseOrders k) h).total ⟨p,hp⟩ ⟨q,hq⟩ with same|l|r
      · have same' : p=q:=congrArg Subtype.val same
        subst q
        exact .inl (canonicalUnique ha hb)
      · exact .inr (.inl ((validCompare h hp hq ha hb).mpr l))
      · exact .inr (.inr ((validCompare h hq hp hb ha).mpr r))

theorem numericIrrefl (k:Nat){e:Ty}(h:Generated e)(a:Nat):
    ¬numericBefore k e a a=true:=by
  intro lt
  have w:=numericWellFounded k h
  have acc:=w.apply a
  induction acc with
  | intro a _ ih=>exact ih a lt lt

def numericOrder (k:Nat){e:Ty}(h:Generated e):RelationalOrder where
  Carrier:=Nat
  lt:=fun a b=>numericBefore k e a b=true
  irrefl:=numericIrrefl k h
  trans:=numericTrans k h
  total:=numericTotal k h

#print axioms numericOrder
#print axioms numericWellFounded
end NativeLongAsk.EquationalOrders

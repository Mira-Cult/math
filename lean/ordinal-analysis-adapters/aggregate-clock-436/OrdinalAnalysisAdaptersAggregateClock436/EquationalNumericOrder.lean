import OrdinalAnalysisAdaptersAggregateClock436.EquationalNumericCodec
import OrdinalAnalysisAdaptersAggregate436.EquationalStageExact
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.EquationalOrders
open NativeLongAsk OrderSemantic OrdinalAnalysis

def finiteRead (k:Nat)(e:Ty)(n:Nat):Option Nat:=
  numericRead (fun i m=>decide (i=0∧m<k)) (fun _ a b=>decide (a<b)) e n

theorem finiteReadExact (k:Nat)(e:Ty)(a:Nat):
    (∃ n,finiteRead k e n=some a)↔∃ x,Valid (finiteBase k) numRel e x∧(legacy x).code=a:=
  numericReadExact _ _ _ _ (by intro i n; simp [finiteBase]) (by intro i a b; simp [numRel]) _ _

/-- Canonical numerical name: the least finite equational receipt
for this bare legacy address. This bounded test adds no oracle. -/
def canonicalRead (k:Nat)(e:Ty)(n:Nat):Option Nat:=
  match finiteRead k e n with
  | none=>none
  | some a=>if (List.range n).all (fun m=>decide (finiteRead k e m≠some a)) then some a else none

theorem canonicalExact (k:Nat)(e:Ty)(n a:Nat):
    canonicalRead k e n=some a↔
      finiteRead k e n=some a∧∀m,m<n→finiteRead k e m≠some a:=by
  cases h:finiteRead k e n with
  | none=>simp [canonicalRead,h]
  | some x=>
    have kEq : (List.range n).all (fun m=>decide (finiteRead k e m≠some x))=true ↔
        ∀ m,m<n→finiteRead k e m≠some x:=by simp
    by_cases q:(List.range n).all (fun m=>decide (finiteRead k e m≠some x))=true
    · simp only [canonicalRead,h,q,ite_true,Option.some.injEq]
      constructor
      · rintro rfl;exact ⟨rfl,kEq.mp q⟩
      · exact fun h=>h.1
    · simp only [canonicalRead,h,q,ite_false,reduceCtorEq,Option.some.injEq,false_iff]
      rintro ⟨rfl,h⟩
      exact q (kEq.mpr h)

theorem canonicalUnique {k:Nat}{e:Ty}{n m a:Nat}
    (hn:canonicalRead k e n=some a)(hm:canonicalRead k e m=some a):n=m:=by
  have p:=(canonicalExact _ _ _ _).mp hn
  have q:=(canonicalExact _ _ _ _).mp hm
  rcases Nat.lt_trichotomy n m with lt|eq|lt
  · exact False.elim (q.2 n lt p.1)
  · exact eq
  · exact False.elim (p.2 m lt q.1)

theorem canonicalExists {k:Nat}{e:Ty}{a:Nat}(h:∃ n,finiteRead k e n=some a):∃ n,canonicalRead k e n=some a:=by
  obtain ⟨n,h⟩:=h
  induction n using Nat.strongRecOn with
  | ind n ih=>
    by_cases b:∀m,m<n→finiteRead k e m≠some a
    · exact ⟨n,(canonicalExact _ _ _ _).mpr ⟨h,b⟩⟩
    · have ex:∃ m,m<n∧finiteRead k e m=some a:=by
        exact Classical.byContradiction (fun hn=>b (fun m hm hq=>hn ⟨m,hm,hq⟩))
      obtain ⟨m,hm,hq⟩:=ex
      exact ih m hm hq

theorem canonicalRange (k:Nat)(e:Ty)(a:Nat):
    (∃ n,canonicalRead k e n=some a)↔∃ x,Valid (finiteBase k) numRel e x∧(legacy x).code=a:=by
  rw [←finiteReadExact]
  exact ⟨fun ⟨n,h⟩=>⟨n,((canonicalExact _ _ _ _).mp h).1⟩,canonicalExists⟩

def numericBefore (k:Nat)(e:Ty)(n m:Nat):Bool:=
  match canonicalRead k e n,canonicalRead k e m with
  | none,none=>decide (n<m)
  | none,some _=>true
  | some _,none=>false
  | some a,some b=>decide (Aperture.Bridge.test addressComparePR a b=1)

theorem validCompare {k:Nat}{e:Ty}(h:Generated e){n m:Nat}{x y:Position}
    (hx:Valid (finiteBase k) numRel e x)(hy:Valid (finiteBase k) numRel e y)
    (hn:canonicalRead k e n=some (legacy x).code)(hm:canonicalRead k e m=some (legacy y).code):
    numericBefore k e n m=true↔Before numRel x y:=by
  simp [numericBefore,hn,hm,legacyPRExact h hx hy]

theorem finiteBaseOrders (k:Nat):BaseOrders (finiteBase k) numRel where
  irrefl _ _:=Nat.lt_irrefl _
  trans _ _ _ _:=Nat.lt_trans
  total _ a b:=by
    rcases Nat.lt_trichotomy a.val b.val with lt|eq|lt
    · exact .inr (.inl lt)
    · exact .inl (Subtype.ext eq)
    · exact .inr (.inr lt)
  wf _:=InvImage.wf Subtype.val Nat.lt_wfRel.wf

theorem numericWellFounded (k:Nat){e:Ty}(h:Generated e):
    WellFounded (fun n m=>numericBefore k e n m=true):=by
  let good:=generatedGood (finiteBaseOrders k) h
  have absent : ∀ n,canonicalRead k e n=none→Acc (fun n m=>numericBefore k e n m=true) n:=by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih=>
      intro hn;constructor;intro m hm
      cases mm:canonicalRead k e m with
      | none=>exact ih _ (by simpa [numericBefore,hn,mm] using hm) mm
      | some a=>simp [numericBefore,hn,mm] at hm
  have present : ∀ x:Domain (finiteBase k) numRel e,∀ n,
      canonicalRead k e n=some (legacy x.val).code→Acc (fun n m=>numericBefore k e n m=true) n:=by
    intro x
    induction x using good.wf.induction with
    | h x ih=>
      intro n hn;constructor;intro m hm
      cases mm:canonicalRead k e m with
      | none=>exact absent m mm
      | some a=>
        obtain ⟨y,hy,he⟩:=(canonicalRange k e a).mp ⟨m,mm⟩
        have hmy:canonicalRead k e m=some (legacy y).code:=by rw [he];exact mm
        have lt:domainLT (finiteBase k) numRel e ⟨y,hy⟩ x:=
          (validCompare h hy x.property hmy hn).mp hm
        exact ih ⟨y,hy⟩ lt m hmy
  constructor
  intro n
  cases hn:canonicalRead k e n with
  | none=>exact absent _ hn
  | some a=>
    obtain ⟨x,hx,he⟩:=(canonicalRange _ _ _).mp ⟨n,hn⟩
    exact present ⟨x,hx⟩ n (by rw [he];exact hn)

#print axioms canonicalRange
#print axioms canonicalUnique
#print axioms numericWellFounded
end NativeLongAsk.EquationalOrders

import OpenTraversalAdmission
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace NativeLongAsk.OrderSemantic.OpenAggregate
open NativeLongAsk OrdinalAnalysis
open TraversalPathHost TraversalPath NativeQuery.RawSourceOrder
open NativeLongAsk.ReceiptProofPlan.Numeric
open Aperture.Bridge Aperture.Code Aperture.Batch Aperture.MarkerAddress

/-- Finite search only. Canonical observation and child programs have
at most one accepted witness per key. -/
def searchBelow (p : PR 2) (key : Nat) : Nat→Option Nat
  | 0=>none
  | n+1=>if test p n key=1 then some n else searchBelow p key n

theorem searchBelowSound {p : PR 2} {key fuel r : Nat} (h : searchBelow p key fuel=some r) :
    test p r key=1 := by
  induction fuel with
  | zero=>simp [searchBelow] at h
  | succ f ih=>rw [searchBelow] at h;split at h
               · cases h;assumption
               · exact ih h

theorem searchBelowComplete {p : PR 2} {key r : Nat}
    (hr : test p r key=1) (hu : ∀ s,test p s key=1→s=r) :
    ∀ fuel>r,searchBelow p key fuel=some r := by
  intro fuel hf
  induction fuel with
  | zero=>omega
  | succ f ih=>
    rw [searchBelow]
    split
    · rename_i h;rw [hu f h]
    · have hne : f≠r := by intro e; subst f; contradiction
      exact ih (by omega)

def tagFuel (fuel q : Nat) : Option Nat :=
  (searchBelow openCanonicalTag q fuel).map (fun o=>(decode o).1)

def childFuel (fuel q arity index : Nat) : Option Nat :=
  (searchBelow canonicalChild (childKey q arity index) fuel).map (fun p=>test (checkStatusPR sourceI) p q-1)

theorem tagFuelSound {fuel q tag : Nat} (h : tagFuel fuel q=some tag) : TagAt q tag := by
  unfold tagFuel at h
  cases e : searchBelow openCanonicalTag q fuel with
  | none=>simp [e] at h
  | some o=>simp [e] at h;exact ⟨o,searchBelowSound e,h⟩

theorem childFuelSound {fuel q arity index u : Nat} (h : childFuel fuel q arity index=some u) :
    ChildAt q arity index u := by
  unfold childFuel at h
  cases e : searchBelow canonicalChild (childKey q arity index) fuel with
  | none=>simp [e] at h
  | some p=>simp [e] at h;exact ⟨p,searchBelowSound e,h⟩

theorem tagFuelComplete {q tag : Nat} (h : TagAt q tag) :
    ∃ m,∀ fuel≥m,tagFuel fuel q=some tag := by
  obtain ⟨o,ho,ht⟩:=h
  refine ⟨o+1,?_⟩
  intro fuel hf
  have he:=searchBelowComplete ho (fun s hs=>leastAcceptUnique hs ho) fuel (by omega)
  simp [tagFuel,he,ht]

theorem childFuelComplete {q arity index u : Nat} (h : ChildAt q arity index u) :
    ∃ m,∀ fuel≥m,childFuel fuel q arity index=some u := by
  obtain ⟨p,hp,hu⟩:=h
  refine ⟨p+1,?_⟩
  intro fuel hf
  have he:=searchBelowComplete hp (fun s hs=>leastAcceptUnique hs hp) fuel (by omega)
  simp [childFuel,he,hu]

def runChild (fuel q arity index : Nat) (check : Nat→Address→Bool) (a : Address) : Bool :=
  match childFuel fuel q arity index with
  | none=>false
  | some u=>check u a

def runWord (fuel q : Nat) (check : Nat→Address→Bool) (a : Address) : Bool :=
  match word a,childFuel fuel q 1 0 with
  | some xs,some u=>sorted xs && xs.all (check u)
  | _,_=>false

def traceCheck (k : Nat) : Nat→Nat→Address→Bool
  | 0,_,_=>false
  | fuel+1,q,a=>
    let tag := tagFuel fuel q
    let f:=traceCheck k fuel
    match a with
    | .unit=>tag==some 1
    | .left a=>tag==some 2 && runChild fuel q 2 0 f a
    | .right a=>tag==some 2 && runChild fuel q 2 1 f a
    | .product a b=>tag==some 3 && (runChild fuel q 2 1 f a && runChild fuel q 2 0 f b)
    | .expNil=>tag==some 4 && runWord fuel q f .expNil
    | .expCons a b=>tag==some 4 && runWord fuel q f (.expCons a b)
    | .indexed i a=>
      if i%2=0 then tag==some 6 && decide (i/2<k ∧ a=.unit)
      else tag==some 5 && runChild fuel q 2 (i/2) f a

theorem runChildSound {fuel q arity index : Nat} {f : Nat→Address→Bool} {a : Address}
    (h : runChild fuel q arity index f a=true) :
    ∃ u,ChildAt q arity index u ∧ f u a=true := by
  unfold runChild at h
  split at h
  · contradiction
  · exact ⟨_,childFuelSound (by assumption),h⟩

theorem runWordSound {fuel q : Nat} {f : Nat→Address→Bool} {a : Address}
    (h : runWord fuel q f a=true) :
    ∃ xs u,a=Address.exponent xs ∧ ChildAt q 1 0 u ∧
      xs.Pairwise (fun x y=>Address.before x y=false) ∧ ∀ x∈xs,f u x=true := by
  unfold runWord at h
  split at h
  · rename_i xs u hw hu
    simp only [Bool.and_eq_true] at h
    exact ⟨xs,u,wordSound hw,childFuelSound hu,(sortedExact _).mp h.1,List.all_eq_true.mp h.2⟩
  · contradiction

theorem traceCheckSound {k fuel q : Nat} {a : Address}
    (h : traceCheck k fuel q a=true) : TraceAdmits k q a := by
  induction fuel generalizing q a with
  | zero=>simp [traceCheck] at h
  | succ f ih=>
    cases a <;> simp only [traceCheck,Bool.and_eq_true,beq_iff_eq] at h
    · exact .one (tagFuelSound h)
    · obtain ⟨u,hu,ha⟩:=runChildSound h.2
      exact .left (tagFuelSound h.1) hu (ih ha)
    · obtain ⟨u,hu,ha⟩:=runChildSound h.2
      exact .right (tagFuelSound h.1) hu (ih ha)
    · obtain ⟨u,hu,ha⟩:=runChildSound h.2.1
      obtain ⟨v,hv,hb⟩:=runChildSound h.2.2
      exact .product (tagFuelSound h.1) hu hv (ih ha) (ih hb)
    · obtain ⟨xs,u,he,hu,hs,hx⟩:=runWordSound h.2
      rw [he]
      exact .exp (tagFuelSound h.1) hu (fun x hx'=>ih (hx x hx')) hs
    · obtain ⟨xs,u,he,hu,hs,hx⟩:=runWordSound h.2
      rw [he]
      exact .exp (tagFuelSound h.1) hu (fun x hx'=>ih (hx x hx')) hs
    · split at h
      · rename_i i a hi
        simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
        obtain ⟨ht,hk,rfl⟩:=h
        have e : 2*(i/2)=i := by omega
        rw [←e]
        exact .atom _ (tagFuelSound ht) hk
      · rename_i i a hi
        simp only [Bool.and_eq_true,beq_iff_eq] at h
        obtain ⟨u,hu,ha⟩:=runChildSound h.2
        have e : 2*(i/2)+1=i := by omega
        simpa only [e] using TraceAdmits.indexed (tagFuelSound h.1) hu (ih ha)

theorem traceCheckComplete {k q : Nat} {a : Address} (h : TraceAdmits k q a) :
    ∃ m,∀ fuel≥m,traceCheck k fuel q a=true := by
  induction h with
  | atom i ht hi=>
    obtain ⟨m,hm⟩:=tagFuelComplete ht
    refine ⟨m+1,?_⟩
    intro fuel hf;cases fuel with
    | zero=>omega
    | succ fuel=>simp [traceCheck,hm fuel (by omega),hi]
  | one ht=>
    obtain ⟨m,hm⟩:=tagFuelComplete ht
    refine ⟨m+1,?_⟩
    intro fuel hf;cases fuel with | zero=>omega | succ fuel=>simp [traceCheck,hm fuel (by omega)]
  | left ht hc ha ih=>
    obtain ⟨m,hm⟩:=tagFuelComplete ht
    obtain ⟨r,hr⟩:=childFuelComplete hc
    obtain ⟨s,hs⟩:=ih
    refine ⟨max m (max r s)+1,?_⟩
    intro fuel hf;cases fuel with
    | zero=>omega
    | succ fuel=>simp [traceCheck,runChild,hm fuel (by omega),hr fuel (by omega),hs fuel (by omega)]
  | right ht hc ha ih=>
    obtain ⟨m,hm⟩:=tagFuelComplete ht
    obtain ⟨r,hr⟩:=childFuelComplete hc
    obtain ⟨s,hs⟩:=ih
    refine ⟨max m (max r s)+1,?_⟩
    intro fuel hf;cases fuel with
    | zero=>omega
    | succ fuel=>simp [traceCheck,runChild,hm fuel (by omega),hr fuel (by omega),hs fuel (by omega)]
  | product ht hc hd ha hb ia ib=>
    obtain ⟨m,hm⟩:=tagFuelComplete ht
    obtain ⟨r,hr⟩:=childFuelComplete hc
    obtain ⟨s,hs⟩:=childFuelComplete hd
    obtain ⟨u,hu⟩:=ia
    obtain ⟨v,hv⟩:=ib
    refine ⟨max m (max r (max s (max u v)))+1,?_⟩
    intro fuel hf;cases fuel with
    | zero=>omega
    | succ fuel=>simp [traceCheck,runChild,hm fuel (by omega),hr fuel (by omega),hs fuel (by omega),hu fuel (by omega),hv fuel (by omega)]
  | exp ht hc ha he ih=>
    obtain ⟨m,hm⟩:=tagFuelComplete ht
    obtain ⟨r,hr⟩:=childFuelComplete hc
    obtain ⟨s,hs⟩:=listBound _ _ ih
    refine ⟨max m (max r s)+1,?_⟩
    intro fuel hf;cases fuel with
    | zero=>omega
    | succ fuel=>
      rename_i q q' xs
      cases xs with
      | nil=>simp [Address.exponent,traceCheck,runWord,word,hm fuel (by omega),hr fuel (by omega),sorted]
      | cons a xs=>
        have hx : (a::xs).all (traceCheck k fuel q')=true := List.all_eq_true.mpr (hs fuel (by omega))
        simp [Address.exponent,traceCheck,runWord,word,wordExponent,hm fuel (by omega),hr fuel (by omega),(sortedExact _).mpr he,hx]
  | indexed ht hc ha ih=>
    obtain ⟨m,hm⟩:=tagFuelComplete ht
    obtain ⟨r,hr⟩:=childFuelComplete hc
    obtain ⟨s,hs⟩:=ih
    refine ⟨max m (max r s)+1,?_⟩
    intro fuel hf;cases fuel with
    | zero=>omega
    | succ fuel=>
      rename_i q q' n a
      have e : (2*n+1)/2=n := by omega
      simp [traceCheck,runChild,e,hm fuel (by omega),hr fuel (by omega),hs fuel (by omega)]

theorem traceCheckExact {k q : Nat} {a : Address} :
    TraceAdmits k q a ↔ ∃ fuel,traceCheck k fuel q a=true := by
  constructor
  · intro h
    obtain ⟨m,hm⟩:=traceCheckComplete h
    exact ⟨m,hm _ (Nat.le_refl _)⟩
  · rintro ⟨m,hm⟩
    exact traceCheckSound hm

#print axioms traceCheckExact
end NativeLongAsk.OrderSemantic.OpenAggregate

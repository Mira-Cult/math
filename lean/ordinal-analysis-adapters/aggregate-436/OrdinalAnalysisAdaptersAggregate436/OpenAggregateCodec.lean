import OrdinalAnalysisAdaptersAggregate436.OpenAggregatePrefix
set_option autoImplicit false
namespace NativeLongAsk.OrderSemantic.OpenAggregate
open NativeLongAsk OrdinalAnalysis
open Aperture.Batch (encode decode decoded encoded)

def stageCheck (g b k fuel : Nat) (a : Address) : Bool :=
  match openStageTerm g b with
  | none=>false
  | some t=>match runFuel fuel (.eval t parameterEnv) with
    | none=>false
    | some v=>checkFuel k fuel v a

theorem stageCheckSound {g b k fuel : Nat} {a : Address} (h : stageCheck g b k fuel a=true) :
    StageAdmits g b k a := by
  unfold stageCheck at h
  split at h
  · contradiction
  · rename_i t ht
    split at h
    · contradiction
    · rename_i v hv
      exact .intro ht (runFuelSound hv) (checkFuelSound h)

theorem stageCheckComplete {g b k : Nat} {a : Address} (h : StageAdmits g b k a) :
    ∃ fuel,stageCheck g b k fuel a=true := by
  cases h with
  | intro ht hv ha=>
    obtain ⟨m,hm⟩:=hv.fuelComplete
    obtain ⟨r,hr⟩:=ha.fuelComplete
    refine ⟨max m r,?_⟩
    simp [stageCheck,ht,hm (max m r) (by omega),hr (max m r) (by omega)]

def prefixCheck (g n k fuel : Nat) : Address→Bool
  | .left (.indexed i .unit)=>decide (i%2=1)
  | .right (.indexed i (.right .unit))=>decide (i%2=1 ∧ i/2≤n)
  | .right (.indexed i (.left a))=>decide (i%2=1 ∧ i/2≤n) && stageCheck g (i/2) k fuel a
  | _=>false

theorem prefixCheckSound {g n k fuel : Nat} {a : Address} (h : prefixCheck g n k fuel a=true) :
    PrefixAdmits g n k a := by
  unfold prefixCheck at h
  split at h <;> try contradiction
  · rename_i i
    have hi:=of_decide_eq_true h
    have e : 2*(i/2)+1=i := by omega
    rw [←e]
    exact .base _
  · rename_i i
    obtain ⟨hi,hb⟩:=of_decide_eq_true h
    have e : 2*(i/2)+1=i := by omega
    rw [←e]
    exact .sep _ hb
  · rename_i i a
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    have e : 2*(i/2)+1=i := by omega
    have H := PrefixAdmits.body (i/2) h.1.2 (stageCheckSound h.2)
    simpa only [e] using H

theorem prefixCheckComplete {g n k : Nat} {a : Address} (h : PrefixAdmits g n k a) :
    ∃ fuel,prefixCheck g n k fuel a=true := by
  cases h with
  | base i=>exact ⟨0,by simp [prefixCheck]⟩
  | sep b hb=>
    have he : (2*b+1)/2=b := by omega
    exact ⟨0,by simp [prefixCheck,he,hb]⟩
  | body b hb ha=>
    obtain ⟨fuel,hf⟩:=stageCheckComplete ha
    have he : (2*b+1)/2=b := by omega
    exact ⟨fuel,by simp [prefixCheck,he,hb,hf]⟩

def leastFuel (g n k : Nat) (a : Address) (fuel : Nat) : Bool :=
  prefixCheck g n k fuel a && (List.range fuel).all (fun r=>!(prefixCheck g n k r a))

theorem leastFuelExact (g n k : Nat) (a : Address) (fuel : Nat) :
    leastFuel g n k a fuel=true ↔ prefixCheck g n k fuel a=true ∧ ∀ r<fuel,prefixCheck g n k r a=false := by
  simp [leastFuel,List.all_eq_true]

theorem leastFuelUnique {g n k : Nat} {a : Address} {r s : Nat}
    (hr : leastFuel g n k a r=true) (hs : leastFuel g n k a s=true) : r=s := by
  obtain ⟨hr,hmin⟩:=(leastFuelExact g n k a r).mp hr
  obtain ⟨hs,hmin'⟩:=(leastFuelExact g n k a s).mp hs
  rcases Nat.lt_trichotomy r s with e|e|e
  · rw [hmin' r e] at hr; contradiction
  · exact e
  · rw [hmin s e] at hs; contradiction

theorem leastFuelExists {g n k : Nat} {a : Address} (h : PrefixAdmits g n k a) :
    ∃ r,leastFuel g n k a r=true := by
  obtain ⟨r,hr⟩:=prefixCheckComplete h
  induction r using Nat.strongRecOn with
  | ind r ih=>
    by_cases hmin : ∃ s<r,prefixCheck g n k s a=true
    · obtain ⟨s,hs,hs'⟩:=hmin
      exact ih s hs hs'
    · refine ⟨r,(leastFuelExact _ _ _ _ _).mpr ⟨hr,?_⟩⟩
      intro s hs
      cases e : prefixCheck g n k s a
      · rfl
      · exact False.elim (hmin ⟨s,hs,e⟩)

/-- Full-support labels encode arity, address, and its unique least
finite acceptance receipt. This is a literal terminating test on every
natural, not an oracle for semantic admission. -/
def labelCode (k : Nat) (a : Address) (fuel : Nat) : Nat := encode k (encode a.code fuel)

def labelArity (r : Nat) : Nat := (decode r).1

def labelAddress (r : Nat) : Option Address := Address.decode (decode (decode r).2).1

def labelFuel (r : Nat) : Nat := (decode (decode r).2).2

def fullCheck (k : Nat) (a : Address) : Bool :=
  (List.range k).all (fun i=> (atoms a).contains i)

theorem fullCheckExact (k : Nat) (a : Address) :
    fullCheck k a=true ↔ ∀ i<k,i∈atoms a := by
  simp [fullCheck,List.all_eq_true]

def labelCheck (g n r : Nat) : Bool :=
  match labelAddress r with
  | none=>false
  | some a=>leastFuel g n (labelArity r) a (labelFuel r) && fullCheck (labelArity r) a

theorem labelCodeFields (k : Nat) (a : Address) (fuel : Nat) :
    labelArity (labelCode k a fuel)=k ∧ labelAddress (labelCode k a fuel)=some a ∧ labelFuel (labelCode k a fuel)=fuel := by
  simp [labelArity,labelAddress,labelFuel,labelCode,decoded,Address.decodeCode]

theorem labelRecode {r : Nat} {a : Address} (h : labelAddress r=some a) :
    labelCode (labelArity r) a (labelFuel r)=r := by
  have h₀ := Address.decodeSound h
  change a.code=(decode (decode r).2).1 at h₀
  simp [labelCode,labelArity,labelFuel,h₀,encoded]

theorem labelCheckExact {g n r : Nat} :
    labelCheck g n r=true ↔ ∃ a,labelAddress r=some a ∧
      leastFuel g n (labelArity r) a (labelFuel r)=true ∧ fullCheck (labelArity r) a=true := by
  cases h : labelAddress r <;> simp [labelCheck,h]

end NativeLongAsk.OrderSemantic.OpenAggregate

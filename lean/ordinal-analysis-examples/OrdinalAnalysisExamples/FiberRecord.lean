import OrdinalAnalysisExamples.ListingInterpreter

set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Listing.Fiber
open Nat.Partrec (Code)
open Nat.Partrec.Code

-- The stage is the least simultaneous successful time for queries of ONE fiber.
def query (I : Interpreter) (p i : Nat) : Code × Nat :=
  if i % 2 = 0 then (I.domainProgram p, i/2)
  else (I.comparisonProgram p, i/2)

theorem queryPR (I : Interpreter) : Primrec₂ (query I) := by
  unfold Primrec₂ query
  have even : Primrec (fun a : Nat × Nat => decide (a.2 % 2 = 0)) :=
    (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)) (Primrec.const 0)).decide
  have half : Primrec (fun a : Nat × Nat => a.2/2) :=
    Primrec.nat_div.comp Primrec.snd (Primrec.const 2)
  apply Primrec.of_eq (Primrec.cond even ((I.domainProgramPR.comp Primrec.fst).pair half)
    ((I.comparisonProgramPR.comp Primrec.fst).pair half))
  intro ⟨p,i⟩; by_cases h : i%2=0 <;> simp [h]

def observed (I : Interpreter) (p i t : Nat) : Option Nat :=
  evaln t (query I p i).1 (query I p i).2

theorem observedPR (I : Interpreter) :
    Primrec (fun a : (Nat × Nat) × Nat => observed I a.1.1 a.1.2 a.2) := by
  unfold observed
  exact primrec_evaln.comp ((Primrec.snd.pair ((Primrec.fst.comp (queryPR I)).comp Primrec.fst)).pair
    ((Primrec.snd.comp (queryPR I)).comp Primrec.fst))

def finished (I : Interpreter) (p n t : Nat) : Bool :=
  (List.range n).all fun i => (observed I p i t).isSome

theorem finishedPR (I : Interpreter) :
    Primrec (fun a : (Nat × Nat) × Nat => finished I a.1.1 a.1.2 a.2) := by
  unfold finished
  refine Primrec.list_all (Primrec.list_range.comp (Primrec.snd.comp Primrec.fst)) ?_
  unfold Primrec₂
  exact Primrec.option_isSome.comp ((observedPR I).comp
    ((((Primrec.fst.comp Primrec.fst).comp Primrec.fst).pair Primrec.snd).pair
      (Primrec.snd.comp Primrec.fst)))

theorem finishedIff (I : Interpreter) (p n t : Nat) :
    finished I p n t = true ↔ ∀ i, i<n → (observed I p i t).isSome = true := by
  simp [finished, List.all_eq_true]

theorem isSomeMono {I : Interpreter} {p i s t : Nat} (le : s≤t)
    (h : (observed I p i s).isSome = true) : (observed I p i t).isSome = true := by
  cases e : observed I p i s with
  | none => simp [e] at h
  | some v =>
    have mem : v ∈ evaln s (query I p i).1 (query I p i).2 := by
      change observed I p i s = some v; exact e
    have := evaln_mono le mem
    cases et : observed I p i t with
    | none => change observed I p i t = some v at this; simp [et] at this
    | some _ => rfl

theorem finishMono {I : Interpreter} {p n s t : Nat} (le : s≤t)
    (h : finished I p n s = true) : finished I p n t = true :=
  (finishedIff I p n t).2 fun i hi => isSomeMono le ((finishedIff I p n s).1 h i hi)

def valid (I : Interpreter) (p n t : Nat) : Bool :=
  finished I p n t && (t == 0 || !finished I p n (t-1))

theorem validPR (I : Interpreter) :
    Primrec (fun a : (Nat × Nat) × Nat => valid I a.1.1 a.1.2 a.2) := by
  unfold valid
  exact Primrec.and.comp (finishedPR I)
    (Primrec.or.comp (Primrec.beq.comp Primrec.snd (Primrec.const 0))
      (Primrec.not.comp ((finishedPR I).comp (Primrec.fst.pair (Primrec.pred.comp Primrec.snd)))))

theorem leastValid (I : Interpreter) {p n t : Nat} (h : finished I p n t = true) :
    ∃ s, s≤t ∧ valid I p n s = true := by
  induction t with
  | zero => exact ⟨0,Nat.le_refl _,by simp [valid,h]⟩
  | succ t ih =>
    by_cases h' : finished I p n t = true
    · obtain ⟨s,hs,hv⟩ := ih h'
      exact ⟨s,by omega,hv⟩
    · exact ⟨t+1,Nat.le_refl _,by simp [valid,h,h']⟩

theorem validUnique (I : Interpreter) {p n s t : Nat}
    (hs : valid I p n s = true) (ht : valid I p n t = true) : s=t := by
  simp only [valid,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,Bool.not_eq_true'] at hs ht
  rcases Nat.lt_trichotomy s t with h|h|h
  · have f := finishMono (I:=I) (p:=p) (n:=n) (t:=t-1) (by omega : s≤t-1) hs.1
    rcases ht.2 with hz|hz <;> simp_all
  · exact h
  · have f := finishMono (I:=I) (p:=p) (n:=n) (t:=s-1) (by omega : t≤s-1) ht.1
    rcases hs.2 with hz|hz <;> simp_all

theorem observedEventually (I : Interpreter) (p i : Nat) (ok : I.accept p = true) :
    ∃ t, (observed I p i t).isSome = true := by
  have dom : (eval (query I p i).1 (query I p i).2).Dom := by
    unfold query
    split
    · exact I.domainTotal p ok _
    · exact I.comparisonTotal p ok _
  obtain ⟨v,hv⟩ := Part.dom_iff_mem.mp dom
  obtain ⟨t,ht⟩ := evaln_complete.mp hv
  refine ⟨t,?_⟩
  cases e : observed I p i t with
  | none => change observed I p i t = some v at ht; simp [e] at ht
  | some v => rfl

theorem finishedEventually (I : Interpreter) (p n : Nat) (ok : I.accept p = true) :
    ∃ t, finished I p n t = true := by
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    obtain ⟨a,ha⟩ := ih
    obtain ⟨b,hb⟩ := observedEventually I p n ok
    refine ⟨max a b,(finishedIff I p (n+1) (max a b)).2 ?_⟩
    intro i hi
    by_cases hn : i<n
    · exact isSomeMono (Nat.le_max_left _ _) ((finishedIff I p n a).1 ha i hn)
    · have eq : i=n := by omega
      subst i
      exact isSomeMono (Nat.le_max_right _ _) hb

theorem canonical (I : Interpreter) (p n : Nat) (ok : I.accept p = true) :
    ∃! t, valid I p n t = true := by
  obtain ⟨t,h⟩ := finishedEventually I p n ok
  obtain ⟨s,_,hs⟩ := leastValid I h
  exact ⟨s,hs,fun z hz => validUnique I hz hs⟩

def lookup (I : Interpreter) (p t i : Nat) : Nat :=
  bif (observed I p i t).getD 0 == 1 then 1 else 0

theorem lookupPR (I : Interpreter) :
    Primrec (fun a : (Nat × Nat) × Nat => lookup I a.1.1 a.1.2 a.2) := by
  unfold lookup
  exact Primrec.cond
    (Primrec.beq.comp (Primrec.option_getD_default.comp ((observedPR I).comp
      (((Primrec.fst.comp Primrec.fst).pair Primrec.snd).pair (Primrec.snd.comp Primrec.fst))))
      (Primrec.const 1))
    (Primrec.const 1) (Primrec.const 0)

theorem lookupExact (I : Interpreter) {p n t i : Nat}
    (ok : I.accept p = true) (h : valid I p n t = true) (lt : i<n) :
    lookup I p t i = tableTest I.certificates p i := by
  have hf : finished I p n t = true := by
    simp only [valid,Bool.and_eq_true] at h; exact h.1
  have hit := (finishedIff I p n t).1 hf i lt
  unfold lookup observed at *
  cases e : evaln t (query I p i).1 (query I p i).2 with
  | none => simp [e] at hit
  | some v =>
    have hv := evaln_sound (k:=t) (show v ∈ evaln t (query I p i).1 (query I p i).2 by simp [e])
    by_cases even : i%2=0
    · have hdom : v ∈ guardedEval I I.domainProgram p (i/2) := by
        simpa [guardedEval,ok,query,even] using hv
      have eq : actualValue I I.domainProgram I.domainTotal p (i/2) = v :=
        Part.mem_unique (Part.get_mem _) hdom
      simp [tableTest,even,Interpreter.certificates,eq]
    · have hdom : v ∈ guardedEval I I.comparisonProgram p (i/2) := by
        simpa [guardedEval,ok,query,even] using hv
      have eq : actualValue I I.comparisonProgram I.comparisonTotal p (i/2) = v :=
        Part.mem_unique (Part.get_mem _) hdom
      simp [tableTest,even,Interpreter.certificates,Nat.pair_unpair,eq]

#print axioms canonical
#print axioms lookupExact
end OrdinalProperties.Listing.Fiber

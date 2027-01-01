import WidthZeroHistoryCost
import OrdinalAnalysis.Adapters
set_option autoImplicit false
namespace OrdinalAnalysisAdapters.WidthZero
open OrdinalAnalysis OrdinalAnalysis.Operational
open Aperture.Graded

/-- Signature of the actual fixed-launch physical digit protocol.
The source/program is an allowance, not an arithmetic proof. No
Gentzen, compilation or proof-repair interface is claimed. -/
abbrev signature : Signature where
 Source := Nat
 Judgment := Unit
 Program := Nat
 View := St
 State := St
 Arm := Nat
 Port := Unit
 Reply := Nat

def labelDigit : Label signature → Nat
 | .quiet a => a
 | .answer _ a => a

def labelFor (o : I) (a : Nat) : Label signature :=
 match o with
 | .ask _ => .answer () a
 | _ => .quiet a

def actualStep (s : St) (l : Label signature) (t : St) : Prop :=
 ∃ x k o a, s=.run x (o::k) ∧ l=labelFor o a ∧ t=step (clock 0 0) x k a o

def waitingState (s : St) : Prop := ∃ x k f, s=.run x (.ask f::k)

def reached (p : Nat) (s : St) : Prop := ∃ w, run (afterLaunch p) w=some s

def target : Target signature where
 source := fun _=>True
 contradiction := fun _=>False
 infer := fun _=>some ()
 ordinaryWitness := ⟨0,(),trivial,rfl⟩
 typed := (·=·)
 enters := fun p s=>s=afterLaunch p
 step := actualStep
 waiting := fun s _=>waitingState s
 owns := fun p s _=>reached p s ∧ waitingState s
 legalReply := fun s _ _=>waitingState s
 finished := fun s p=>reached p s ∧ ∃ x,s=.run x []
 belongs := reached
 consumed := fun _ _=>False
 edit := fun p _ q=>p=q
 owed := fun _ _ _=>False
 normal := (·=·)
 observeEdit := fun _ _ _ _ _ _ _=>False

theorem labelDigitFor (o : I) (a : Nat) : labelDigit (labelFor o a)=a := by cases o <;> rfl

theorem traceRun {s t : St} {ls : List (Label signature)} (h : Trace target s ls t) :
    run s (ls.map labelDigit)=some t := by
 refine Trace.recOn (motive:=fun x ls y _ => run x (ls.map labelDigit)=some y) h (fun _=>rfl) ?_
 intro x y z l ls ht hrest ih
 obtain ⟨c,k,o,a,rfl,rfl,rfl⟩:=ht
 rw [List.map_cons,labelDigitFor]; exact ih

theorem runTrace {s t : St} {w : Word} (h : run s w=some t) :
    ∃ ls : List (Label signature), ls.map labelDigit=w ∧ Trace target s ls t := by
 induction w generalizing s with
 | nil =>
   cases h; exact ⟨[],rfl,.nil _⟩
 | cons a w ih =>
   cases s with
   | blocked => contradiction
   | run x k =>
     cases k with
     | nil => contradiction
     | cons o k =>
       obtain ⟨ls,hl,ht⟩:=ih (s:=step (clock 0 0) x k a o) h
       exact ⟨labelFor o a::ls,by simp [hl,labelDigitFor],.cons ⟨x,k,o,a,rfl,rfl,rfl⟩ ht⟩

/-- Admissibility fixes the launch allowance before execution, not
its eventual cost. Every finite legal prefix is included. -/
def traceAdmitted (p : Nat) (x : signature.View) (_ls : List (Label signature))
    (_y : signature.View) : Prop := x=afterLaunch p

theorem traceUpper : Capability.Resource.TraceCostUpper target List.length traceAdmitted exactBound := by
 intro p x ls y ht hx
 subst x
 have hr := traceRun ht
 have hu := costUpper p (ls.map labelDigit) (by change (run (afterLaunch p) (ls.map labelDigit)).isSome=true; rw [hr]; rfl)
 simpa using hu

theorem traceAttained : Capability.Resource.TraceCostAttained target List.length traceAdmitted exactBound := by
 intro p
 obtain ⟨w,hw,hcost⟩:=costAttained p
 obtain ⟨y,hy⟩:=Option.isSome_iff_exists.mp hw
 obtain ⟨ls,hl,ht⟩:=runTrace hy
 refine ⟨afterLaunch p,ls,y,ht,rfl,?_⟩
 simpa using (congrArg List.length hl).trans hcost

theorem maximalTraceTerminal (p : Nat) {ls : List (Label signature)} {y : St}
    (ht : Trace target (afterLaunch p) ls y) (hl : ls.length=exactBound p) : terminal y :=
  maximalTerminal p (traceRun ht) (by simpa using hl)

theorem terminalTraceAttainment (p : Nat) :
    ∃ ls y, Trace target (afterLaunch p) ls y ∧ ls.length=exactBound p ∧ terminal y := by
  obtain ⟨w,y,hy,hw,ht⟩:=terminalAttainment p
  obtain ⟨ls,hl,htrace⟩:=runTrace hy
  exact ⟨ls,y,htrace,by simpa using (congrArg List.length hl).trans hw,ht⟩

#print axioms maximalTraceTerminal
#print axioms terminalTraceAttainment

def unrestrictedTraceAdmitted (_n : Nat) (x : signature.View) (_ls : List (Label signature))
    (_y : signature.View) : Prop := x=start

theorem noUnrestrictedTraceUpper (bound : Nat→Nat) :
    ¬ Capability.Resource.TraceCostUpper target List.length unrestrictedTraceAdmitted bound := by
 intro h
 obtain ⟨w,hw,hlen⟩:=unboundedCost (bound 0)
 obtain ⟨y,hy⟩:=Option.isSome_iff_exists.mp hw
 obtain ⟨ls,hl,ht⟩:=runTrace hy
 have hu:=h 0 start ls y ht rfl
 have hlen' : bound 0<ls.length := by
   have he : ls.length=w.length := by simpa using congrArg List.length hl
   rw [he]; exact hlen
 exact (Nat.not_lt_of_ge hu) hlen'

structure TraceCostProfile where
  target : Target signature
  cost : List (Label signature) → Nat
  admitted : Nat → signature.View → List (Label signature) → signature.View → Prop
  bound : Nat → Nat

abbrev TraceUpperDictionary (p : TraceCostProfile) :=
  Capability.Resource.TraceCostUpper p.target p.cost p.admitted p.bound
abbrev TraceAttainedDictionary (p : TraceCostProfile) :=
  Capability.Resource.TraceCostAttained p.target p.cost p.admitted p.bound

noncomputable def traceProfile : Adapters.Profile
    ⟨"Z_2", "grade-zero width-zero physical protocol (fixed launch allowance)", none⟩ TraceCostProfile :=
  ⟨⟨target,List.length,traceAdmitted,exactBound⟩⟩

noncomputable scoped instance providesTraceUpper : Adapters.Provides traceProfile TraceUpperDictionary :=
  Adapters.provide _ _ traceUpper
noncomputable scoped instance providesTraceAttained : Adapters.Provides traceProfile TraceAttainedDictionary :=
  Adapters.provide _ _ traceAttained

open scoped OrdinalAnalysisAdapters.WidthZero in
noncomputable example : Adapters.Provides traceProfile TraceUpperDictionary := inferInstance
open scoped OrdinalAnalysisAdapters.WidthZero in
noncomputable example : Adapters.Provides traceProfile TraceAttainedDictionary := inferInstance

def unrestrictedTraceProfile (bound : Nat→Nat) : Adapters.Profile
    ⟨"Z_2", "grade-zero width-zero physical protocol (unrestricted launch)", none⟩ TraceCostProfile :=
  ⟨⟨target,List.length,unrestrictedTraceAdmitted,bound⟩⟩

scoped instance refutesUnrestrictedTraceUpper (bound : Nat→Nat) :
    Adapters.Refutes (unrestrictedTraceProfile bound) TraceUpperDictionary :=
  Adapters.refute _ _ (noUnrestrictedTraceUpper bound)

open scoped OrdinalAnalysisAdapters.WidthZero in
example (bound : Nat→Nat) : Adapters.Refutes (unrestrictedTraceProfile bound) TraceUpperDictionary := inferInstance

#print axioms refutesUnrestrictedTraceUpper
#print axioms providesTraceUpper
#print axioms providesTraceAttained
#print axioms traceRun
#print axioms runTrace
#print axioms traceUpper
#print axioms traceAttained
#print axioms noUnrestrictedTraceUpper
end OrdinalAnalysisAdapters.WidthZero

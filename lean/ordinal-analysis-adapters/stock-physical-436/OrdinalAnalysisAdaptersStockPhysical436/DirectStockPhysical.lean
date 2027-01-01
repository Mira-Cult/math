import OriginalSeedRecoder.Transport.DriverRun
import PrimitiveDescent.Internal.DriverStops
import OrdinalAnalysis.Capability.Reduction
import OrdinalAnalysis.Adapters

/-! The original direct-empty Stock compiler as a physical termination
calculus. Finished means a source-indexed genuine stopped execution
acknowledgement; it does NOT mean returning a normalized proof.
The partial runtime refuses ticks at zero stack. A reachable ready
prefix may include its last, terminal state. -/
set_option autoImplicit false
namespace DirectStockPhysical
open OrdinalAnalysis OrdinalAnalysis.Operational Capability.Reduction
open Z3Source Aperture.Bridge Aperture.Batch Aperture.Graded
open Aperture.Graded.PrimitiveDescent DescentReview
open Aperture.Code (unary loop)

abbrev sig : Signature where
  Source := Nat
  Judgment := Nat
  Program := Nat
  State := Nat
  View := Nat × Nat × Nat
  Arm := Unit
  Port := Empty
  Reply := Nat

def parts (x : Nat) : sig.View :=
  ((decode (decode x).2).1,(decode x).1,(decode (decode x).2).2)
def rebuild (v : sig.View) : Nat := encode v.2.1 (encode v.1 v.2.2)
theorem recover (x : Nat) : rebuild (parts x) = x := by simp only [rebuild,parts,encoded]

def admitted (x : Nat) : Prop :=
  ∃ (g : Nat) (p : Pf) (j : Seq), Walk.input g p = x ∧ infer (Ctx.empty (g+2)) p = some j
def emptyCheck (x : Nat) : Prop := unary Q.uniform x = 1
def typedSeed (x z : Nat) : Prop :=
  ∃ (g : Nat) (p : Pf) (j : Seq), Walk.input g p = x ∧ infer (Ctx.empty (g+2)) p = some j ∧
    z = Syntax.startSeed g p

def terminal (v : sig.View) : Prop := (decode v.1).2 = 0
def run (seed n : Nat) : Nat := loop (unary Encoded.next) n (unary Encoded.init seed)
def choose (p n : Nat) : Nat := run (unary Walk.buildCode p) n

/-- Exact source-indexed ready prefix. Terminal endpoints themselves
remain included, so the later nonfinish theorem is not tautological. -/
def invariant (p x : Nat) : Prop :=
  ∃ (g : Nat) (q : Pf) (j : Seq) (n : Nat), Walk.input g q = p ∧
    infer (Ctx.empty (g+2)) q = some j ∧ Ready (Source.body g q (Syntax.reserve g q)) start n ∧
    x = run (Syntax.startSeed g q) n

open Classical in
def target : Target sig where
  source := admitted
  contradiction := emptyCheck
  infer x := (Read.checkRaw x).map Walk.sequent
  ordinaryWitness := ⟨Walk.input 0 .botL,Walk.sequent ⟨[.bot],[]⟩,
    ⟨0,.botL,_,rfl,rfl⟩,by
      have h := (Read.raw_ok (Walk.input 0 .botL) ⟨[.bot],[]⟩).mpr ⟨0,.botL,rfl,rfl⟩
      rw [h]; rfl⟩
  typed := typedSeed
  enters z v := v = parts (unary Encoded.init z)
  step v _ w := ¬ terminal v ∧ w = parts (unary Encoded.next (rebuild v))
  waiting _ p := nomatch p
  owns _ _ p := nomatch p
  legalReply _ p := nomatch p
  finished v p := terminal v ∧ admitted p ∧ typedSeed p v.2.1
  belongs z v := v.2.1 = z
  consumed _ p := nomatch p
  edit _ p := nomatch p
  owed _ p := nomatch p
  normal _ _ := False
  observeEdit _ _ _ _ p := nomatch p

def machine : Machine sig where
  compile := unary Walk.buildCode
  init p := choose p 0
  view := parts
  update x _ := if (decode (parts x).1).2 = 0 then none else some (unary Encoded.next x)
  valid x := ∃ p, invariant p x
  invariant := invariant

theorem typedCompile (p : Nat) (h : admitted p) : typedSeed p (machine.compile p) := by
  obtain ⟨g,q,j,rfl,ok⟩ := h
  exact ⟨g,q,j,rfl,ok,Walk.buildSpec ok⟩

theorem compileSpec : CompilationSpec target machine := by
  constructor
  intro p h
  exact ⟨typedCompile p h,rfl⟩

theorem sourceEmpty (p : Nat) (h : emptyCheck p) :
    ∃ (g : Nat) (q : Pf), Walk.input g q = p ∧ infer (Ctx.empty (g+2)) q = some ⟨[],[]⟩ :=
  (Read.raw_ok _ _).mp ((Q.uniform_ok _).mp h)

theorem contradictionAdmission : ∀ p, target.contradiction p → target.source p := by
  intro p h
  obtain ⟨g,q,e,ok⟩ := sourceEmpty p h
  exact ⟨g,q,_,e,ok⟩

theorem sourceReady (p n : Nat) (h : emptyCheck p) :
    machine.invariant p (choose p n) := by
  obtain ⟨g,q,rfl,ok⟩ := sourceEmpty p h
  refine ⟨g,q,_,n,rfl,ok,StockDriverReady.emptyReady g q ok n,?_⟩
  rw [choose,Walk.buildSpec ok]

theorem contradictionLive (p x : Nat) (h : emptyCheck p) (hi : invariant p x) :
    ¬ terminal (parts x) := by
  obtain ⟨g,q,j,n,e,ok,_,rfl⟩ := hi
  have checker : unary Q.uniform (Walk.input g q) = 1 := e.symm ▸ h
  have empty : infer (Ctx.empty (g+2)) q = some ⟨[],[]⟩ := by
    have a := (Q.uniform_ok _).mp checker
    have b := (Read.raw_ok _ _).mpr ⟨g,q,rfl,ok⟩
    have eq : j = (⟨[],[]⟩ : Seq) := Option.some.inj (b.symm.trans a)
    simpa only [eq] using ok
  change StockDriverReady.liveRegister (run (Syntax.startSeed g q) n)
  exact StockDriverReady.liveAccumulator _ n (StockDriverReady.emptyReady g q empty (n+1))

theorem cannotFinish : ContradictionCannotFinish target machine := by
  intro p x q h hi hf
  exact contradictionLive p x h hi hf.1

def select (_ : Nat) : Label sig := .quiet ()

theorem progress : DriverProgress target machine choose select := by
  intro p n h
  have live := contradictionLive p _ h (sourceReady p n h)
  change (if (decode (parts (choose p n)).1).2 = 0 then none
    else some (unary Encoded.next (choose p n))) = some (choose p (n+1))
  change (decode (parts (choose p n)).1).2 ≠ 0 at live
  rw [ite_eq_right live]
  rfl

def driver : DriverSpec target machine where
  choose := choose
  selectLabel := select
  runZero := fun _ => rfl
  runStep := progress

theorem runCapture {g : Nat} (q : Pf) (n : Nat)
    (ready : Ready (Source.body g q (Syntax.reserve g q)) start n) :
    run (Syntax.startSeed g q) n =
      Encoded.capture (Source.body g q (Syntax.reserve g q))
        (after (Source.body g q (Syntax.reserve g q)) start n)
        (word (Source.body g q (Syntax.reserve g q)) start n).reverse := by
  unfold run Syntax.startSeed Source.seed
  rw [Encoded.initSpec,Encoded.many _ _ _ _ ready,List.append_nil]

/-- Literal quiet trace along any finite physically live prefix. -/
theorem traceFrom (x n : Nat)
    (live : ∀ j < n, ¬terminal (parts (loop (unary Encoded.next) j x))) :
    Trace target (parts x) (List.replicate n (.quiet ()))
      (parts (loop (unary Encoded.next) n x)) := by
  induction n generalizing x with
  | zero => exact .nil _
  | succ n ih =>
    rw [List.replicate_succ,Aperture.Code.loopStep]
    have e : target.step (parts x) (.quiet ()) (parts (unary Encoded.next x)) := by
      exact ⟨live 0 (Nat.zero_lt_succ _),by rw [recover]⟩
    exact .cons e (ih _ (fun j hj => by
      have h := live (j+1) (Nat.succ_lt_succ hj)
      rw [Aperture.Code.loopStep] at h; exact h))

/-- A particular genuine admitted, non-contradictory source proof.
Its direct compiler output reaches a terminal physical state along
an actual legal quiet trace; the endpoint remains in the prefix
invariant. This prevents the nonfinish theorem being merely vacuous. -/
def ordinaryInput : Nat := Walk.input 0 .botL

theorem botLeftCompletion :
    ∃ n, target.source ordinaryInput ∧ ¬target.contradiction ordinaryInput ∧
      Trace target (machine.view (machine.init ordinaryInput)) (List.replicate n (.quiet ()))
        (machine.view (choose ordinaryInput n)) ∧
      machine.invariant ordinaryInput (choose ordinaryInput n) ∧
      target.finished (machine.view (choose ordinaryInput n)) ordinaryInput := by
  let q : Pf := .botL
  let p := Walk.input 0 q
  let j : Seq := ⟨[.bot],[]⟩
  have ok : infer (Ctx.empty 2) q = some j := rfl
  have check : Read.checkRaw p = some j := (Read.raw_ok _ _).mpr ⟨0,q,rfl,ok⟩
  have notEmpty : ¬ emptyCheck p := fun e => by
    have bad := (Q.uniform_ok _).mp e
    rw [check] at bad
    exact (by decide : (some (⟨[.bot],[]⟩ : Seq)) ≠ some ⟨[],[]⟩) bad
  let b := Source.body 0 q (Syntax.reserve 0 q)
  obtain ⟨n,ready,stop⟩ := StockDriverReady.bodyActuallyTerminal b
  have seed : unary Walk.buildCode p = Syntax.startSeed 0 q := Walk.buildSpec ok
  have atStage (m : Nat) : choose p m = run (Syntax.startSeed 0 q) m := by rw [choose,seed]
  have terminalNow : terminal (parts (choose p n)) := by
    rw [atStage]
    exact Classical.byContradiction fun h => stop h
  have invReady : invariant p (choose p n) := ⟨0,q,j,n,rfl,ok,ready,atStage n⟩
  have field : (parts (choose p n)).2.1 = Syntax.startSeed 0 q := by
    rw [atStage,runCapture q n ready]
    simp only [parts,Encoded.capture,decoded]
    rfl
  have adm : admitted p := ⟨0,q,j,rfl,ok⟩
  refine ⟨n,adm,notEmpty,?_,invReady,terminalNow,adm,0,q,j,rfl,ok,field⟩
  change Trace target (parts (unary Encoded.init (unary Walk.buildCode p)))
    (List.replicate n (.quiet ())) (parts (choose p n))
  rw [seed,atStage]
  apply traceFrom
  intro m hm
  change StockDriverReady.liveRegister (run (Syntax.startSeed 0 q) m)
  exact StockDriverReady.liveAccumulator b m
    (fun k hk => ready k (Nat.lt_of_lt_of_le hk (Nat.succ_le_of_lt hm)))

theorem ordinaryCompletion :
    ∃ p n, target.source p ∧ ¬target.contradiction p ∧
      Trace target (machine.view (machine.init p)) (List.replicate n (.quiet ()))
        (machine.view (choose p n)) ∧
      machine.invariant p (choose p n) ∧ target.finished (machine.view (choose p n)) p :=
  ⟨ordinaryInput,botLeftCompletion⟩

/-- The profile fixes this exact source-indexed physical machine and
its actual driver. No proof-returning normalizer is part of the data. -/
structure PhysicalProfileData where
  target : Target sig
  machine : Machine sig
  choose : Nat → Nat → Nat
  select : Nat → Label sig

def profileKey : OrdinalAnalysis.Adapters.AdapterKey :=
  ⟨"Z_omega", "direct-empty Stock physical terminal acknowledgement", none⟩

def profile : OrdinalAnalysis.Adapters.Profile profileKey PhysicalProfileData :=
  ⟨⟨target,machine,choose,select⟩⟩

@[instance_reducible] def progressWitness : OrdinalAnalysis.Adapters.Provides profile
    (fun d => DriverProgress d.target d.machine d.choose d.select) :=
  OrdinalAnalysis.Adapters.provide profile _ progress

@[instance_reducible] def nonfinishWitness : OrdinalAnalysis.Adapters.Provides profile
    (fun d => ContradictionCannotFinish d.target d.machine) :=
  OrdinalAnalysis.Adapters.provide profile _ cannotFinish

#print axioms compileSpec
#print axioms cannotFinish
#print axioms progress
#print axioms ordinaryCompletion
#print axioms botLeftCompletion
#print axioms progressWitness
#print axioms nonfinishWitness
end DirectStockPhysical

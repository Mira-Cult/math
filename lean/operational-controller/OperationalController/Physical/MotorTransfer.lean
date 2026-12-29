import OperationalController.Physical.MotorDriveCore
/-! The exact original Motor history is the concrete deterministic
terminal trace, not merely another run with the same terminal result.
The final send transfers to a supplied continuation in the original
driver; ordinary continuation construction is not supplied here. -/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Motor
open Aperture.Descent (Stream)
open WOEditor.Direct (Source)
open WOEditor.Direct.Terminal (State Result installed asks advance)
open Physical.Deterministic
variable {k : Nat} {s : Source k} {o : Stream}
variable {x y : Motor s}
abbrev rawChange (x y : Motor s) : State s × State s := (x.val,y.val)

theorem Replay.raw {L : List (Entry (k-2) (State s × State s))}
    (h : Replay rawChange o x L y) :
    Physical.Deterministic.Replay (advance s o) x.val (L.map Entry.action) y.val := by
  induction h with
  | nil => exact .nil _
  | cons e _ ih => exact .cons e ih

theorem physical_trace_unique {X : Type} {step : X → Option X}
    {x z w : X} {L M : List (X × X)}
    (h : Physical.Deterministic.Replay step x L z) (a : step z = none)
    (j : Physical.Deterministic.Replay step x M w) (b : step w = none) : L = M ∧ z = w := by
  induction h generalizing M w with
  | nil x =>
    cases j with
    | nil => exact ⟨rfl,rfl⟩
    | cons e _ => rw [a] at e; contradiction
  | @cons x y z L e p ih =>
    cases j with
    | nil => rw [b] at e; contradiction
    | cons f q =>
      cases Option.some.inj (e.symm.trans f)
      obtain ⟨c,d⟩ := ih a q b
      exact ⟨congrArg (List.cons _) c,d⟩

theorem rawTrace {m n l : Nat} {q : Z3Source.Pf} {z : WOEditor.Machine.SampleOf s.reader}
    (r : Result s o m z n q l) :
    ∃ x L, x.val = .work z (.done (some (q,installed s z.saved.reverse q))) ∧
      Replay rawChange o (start s) L x ∧
      L.map Entry.action = (Physical.Terminal.runTrace s o).log ∧
      L.length = l := by
  obtain ⟨x,L,f,a,b⟩ := segment rawChange r.finalState
  have c : advance s o x.val = none := by rw [f]; rfl
  have d := Physical.Terminal.replay s o
  have e := physical_trace_unique a.raw c d.1 d.2
  exact ⟨x,L,f,a,e.1,b⟩

variable {E A : Type}
theorem executePrefix {i : Input k} (v : Window i) (o : Stream)
    (change : Motor v.job.1 → Motor v.job.1 → E)
    (leave : Motor v.job.1 → E)
    (cont : Motor v.job.1 → Route (k-2) E A 2) :
    ∃ m z n q l r, ∃ (x : Motor v.job.1) (L : List (Entry (k-2) E)),
      Result v.job.1 o m z n q l ∧
      x.val = .work z (.done (some (q,installed v.job.1 z.saved.reverse q))) ∧
      Replay change o (start v.job.1) L x ∧ L.length = l ∧
      Receipt.take v.job.1 x.val = some r ∧ r.From o z.saved n q ∧
      (drive change leave cont (start v.job.1)).result o = ((cont x).code ()).result o ∧
      (drive change leave cont (start v.job.1)).history o =
        L ++ ⟨x.mark,leave x,none,(cont x).root⟩ :: ((cont x).code ()).history o := by
  obtain ⟨m,z,n,q,l,b⟩ := WOEditor.Direct.Terminal.total v.job.1 o
  obtain ⟨x,L,f,a,c⟩ := segment change b.finalState
  obtain ⟨r,h,d⟩ := Receipt.recover b
  rw [← f] at h
  have p : asks x.val = none := by rw [f]; rfl
  have g : advance v.job.1 (fun _ => 0) x.val = none := by rw [f]; rfl
  obtain ⟨y,j⟩ := along change leave cont a
  rw [closed _ _ _ p g,Script.result] at y
  rw [closed _ _ _ p g,Script.history] at j
  exact ⟨m,z,n,q,l,r,x,L,b,f,a,c,h,d,y,j⟩

#print axioms rawTrace
#print axioms executePrefix
end StockSponsor.Live.Gentzen.Motor

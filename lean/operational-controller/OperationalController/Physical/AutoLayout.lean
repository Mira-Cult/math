import OperationalController.Physical.ContinuousProof
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Bare.Discharge
open RichGentzen.Internal (CutTree)
variable {k : Nat}
def before (y : Move k) := y.board.view
def after (y : Move k) := (y.board.turn y.op y.next).view
end StockSponsor.Live.Gentzen.Bare.Discharge
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Frontier
open RichGentzen RichGentzen.Signed StockIndexedCutTree
open StockTheoryLeafEnvelope (Root nominal)
open StockLazyShellLocal (Handle)
open StockLazyUnifiedFront
open StockLazyUnifiedCommand (Instr)
open RichGentzen.Internal (CutTree)
open StockReadyAll (SourceTree)
open Z3Source (Pf Fm Ctx infer)
open StockIndexedSourceScopedRoute (lookupExact lookupScope scopedChild)
variable {k j : Nat} {hk : 1 < k} {R : Root} {F D V : Frame}
    {u : Handle R k F} {i : Input k}
variable {p q : Pf} {t z : CutTree} {a b : Z3Source.Site} {x : Nat}
    {C H : Ctx} {A : Fm} {α : E}
variable {L M : Zipper} {l₀ l₁ : List Bool} {r : Bool}
namespace FixedSite
open Bare (Plan Strategy Move)
open Bare.Discharge (before)
open Bare.Discharge renaming after → nextView
open StockLogicalBase (embed)
open Printed (cuts)
variable {u₀ v y : CutTree} {g : Assignment i}
variable {w : List Nat} {l s : List (Move k)} {Y : Move k}

inductive Ordinary (i : Input k) : CutTree → List (Move k) → CutTree → Prop where
  | nil (t : CutTree) : Ordinary i t [] t
  | step {y : Move k} {l : List (Move k)} {t : CutTree} (own : y.job = i)
      (e : Ordinary i (nextView y) l t) : Ordinary i (before y) (y::l) t

theorem ordinaryBoard (d : i.Board) :
    Ordinary i d.view (Plan.live d).moves (Plan.live d).finish := by
  rw [Plan.live]
  split
  · exact .nil _
  · rename_i j h
    exact Ordinary.step (y:=Move.direct d j h) rfl (ordinaryBoard (d.turn j h))
termination_by d
decreasing_by exact decreases i.high (by assumption)

theorem Ordinary.under (a : Ordinary i t l z) (L : Zipper) :
    Ordinary i t (l.map (fun y => y.under L)) z := by
  induction a with
  | nil => exact .nil _
  | @step y _ _ u _ ih => exact .step (y:=y.under L) u ih

theorem ordinaryRound (g : Assignment i) (w : List Nat) (x : Nat) :
    let j := g.current (x::w)
    Ordinary j (Input.Board.first j).view ((Strategy.live g).round w x) (embed j.result) := by
  dsimp only
  rw [Strategy.round,Strategy.live]
  dsimp only [Bare.Task.issued]
  erw [Plan.moves_index]
  rw [←(Plan.launched _).1]
  exact (ordinaryBoard _).under _

end FixedSite
end StockSponsor.Live.Gentzen.Frontier
section

/-!
**Search terms** · ordered decomposition of every automatic proof run |
response, main and arithmetic chains | ordinary command log with stutters |
recovering all jobs with their actual mount points
-/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Bare
open RichGentzen Signed
open StockLogicalBase (embed)
open RichGentzen.Internal (CutTree)
open Printed (press cuts)
open Shift (reserve)
open Online
open Aperture WOEditor
open Descent (Stream)
open WOEditor.Direct (Source)
open Graded.Wide (literalOrder literalSpec)
open Levels.Widths (widths)
variable {k n m j x : Nat} {i d : Input k} {t z : CutTree} {v : Window i}
    {a : Mark (k-2)} {o : Stream} {s : Source k} {B : Type}
namespace Auto
open Account (credits charges Flow Valid)
variable {p : Auto k} {R P : List (Account.Record k)} {r : Receipt v.job.1}

structure Block (k : Nat) where
  phase : Phase
  job : Input k
  port : Zipper

def Block.moves (b : Block k) :=
  (Plan.start b.job).moves.map (fun y => y.under b.port)

def Block.entries (b : Block k) := b.moves.map (fun y => (b.phase,y))

def lineup (L : List (Block k)) := (L.map Block.entries).flatten

def asEdit : Event k → Option (Phase × Move k)
  | .edit h y => some (h,y)
  | _ => none

def main (i : Input k) : Block k := ⟨.main,i,[]⟩

def question (v : Window i) (w : List Nat) (x : Nat) : Block k :=
  ⟨.response,v.slot.live (x::w),Bare.active i w x ((Strategy.revised v).archive w)⟩

def queue (v : Window i) : List Nat → List (Block k)
  | [] => []
  | x::w => queue v w ++ [question v w x]

def finalBlock (v : Window i) (r : Receipt v.job.1) : Block k :=
  ⟨.arithmetic,r.arithmetic,Dock.left i v.job.1.code ((Strategy.revised v).archive r.tape)⟩

def jobs (v : Window i) (r : Receipt v.job.1) :=
  queue v r.tape ++ [main (v.slot.doneAt r),finalBlock v r]

theorem Block.ordinary (b : Block k) :
    Frontier.FixedSite.Ordinary b.job (Input.Board.first b.job).view b.moves
      (embed b.job.result) := by
  rw [←(Plan.launched _).1]
  exact (Frontier.FixedSite.ordinaryBoard _).under _

theorem Block.amount (b : Block k) :
    Chain.charge b.moves = b.job.balance ∧ b.moves.length = b.job.visits := by
  rw [moves,Chain.sameCost,List.length_map,Plan.size]
  exact ⟨(Plan.start _).receipt.2.1.symm,rfl⟩

theorem placed (v : Window i) (w : List Nat) (x : Nat) :
    (question v w x).moves = (Strategy.revised v).round w x := by
  rw [Strategy.round,Strategy.revised,Strategy.live]
  dsimp only [Task.issued]
  erw [Plan.moves_index]
  rfl

def Block.actions (b : Block k) := b.moves.map (Event.edit b.phase)

theorem Block.transcript (b : Block k) :
    b.actions.filterMap asEdit = b.entries := by
  rw [actions,List.filterMap_map]
  exact congrFun (List.filterMap_eq_map (f:=fun y => (b.phase,y))) b.moves

theorem response (v : Window i) (w : List Nat) (x : Nat) :
    (Strategy.revised v).block w x = (question v w x).actions ++
      [.close .response ((Strategy.revised v).archive (x::w))] := by
  rw [Strategy.block,Block.actions,placed]
  rfl

theorem principal (t : CutTree) (i : Input k) :
    Dock.mainLog t i = .begin i t (Input.Board.first i).view ::
      ((main i).actions ++ [.close .main (embed i.result)]) := by
  rw [Dock.mainLog,Block.actions,Block.moves,List.map_map]
  rfl

theorem terminal (v : Window i) (r : Receipt v.job.1) :
    let t := (Strategy.revised v).archive r.tape
    let z := v.job.1.code
    let j := r.arithmetic
    Dock.arithLog i z t j = .join j t (Dock.put i z t (Input.Board.first j).view) ::
      ((finalBlock v r).actions ++ [.close .arithmetic (Dock.put i z t (embed j.result))]) := by
  dsimp only
  rw [Dock.arithLog,Block.actions,Block.moves,List.map_map]
  rfl

#print axioms response
#print axioms principal
#print axioms terminal

#print axioms Block.ordinary
#print axioms Block.amount
#print axioms placed
#print axioms Block.transcript
end Auto
end StockSponsor.Live.Gentzen.Bare

end

section

/-!
**Search terms** · physical block boundaries | unique place for each
job even when there are no commands | ordered disjoint log intervals |
no unassigned proof edit, no unassigned close
-/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Bare
open RichGentzen Signed
open StockLogicalBase (embed)
open RichGentzen.Internal (CutTree)
open Printed (press cuts)
open Shift (reserve)
open Online
open Aperture WOEditor
open Descent (Stream)
open WOEditor.Direct (Source)
open Graded.Wide (literalOrder literalSpec)
open Levels.Widths (widths)
variable {k n m j x : Nat} {i d : Input k} {t z : CutTree} {v : Window i}
    {a : Mark (k-2)} {o : Stream} {s : Source k} {B : Type}
namespace Auto
open Account (credits charges Flow Valid)
variable {p : Auto k} {R P : List (Account.Record k)} {r : Receipt v.job.1}
variable {b : Block k} {L M N : List (Block k)} {E F : List (Event k)}
    {e : Event k} {y : Move k} {h : Phase}

inductive Opens (k : Nat) : Phase → Event k → Prop where
  | answer {op : Op k} {s t : CutTree} : Opens k .response (.launch op s t)
  | main {j : Input k} {s t : CutTree} : Opens k .main (.begin j s t)
  | solution {j : Input k} {s t : CutTree} : Opens k .arithmetic (.join j s t)

inductive Outside (k : Nat) : Event k → Prop where
  | tick {op : Op k} : Outside k (.physical op)
  | emit {q : Forge.Event k} : Outside k (.write q)

inductive Layout (k : Nat) : List (Block k) → List (Event k) → Prop where
  | nil : Layout k [] []
  | skip {e : Event k} {L : List (Block k)} {E : List (Event k)} (u : Outside k e) (rest : Layout k L E) : Layout k L (e::E)
  | job {b : Block k} {e : Event k} {t : CutTree} {L : List (Block k)} {E : List (Event k)} (u : Opens k b.phase e) (rest : Layout k L E) :
      Layout k (b::L) (e::(b.actions ++ (.close b.phase t :: E)))

theorem Opens.empty (a : Opens k h e) : asEdit e = none := by cases a <;> rfl

theorem Layout.append (a : Layout k L E) (d : Layout k M F) :
    Layout k (L++M) (E++F) := by
  induction a with
  | nil => exact d
  | skip h _ ih => exact .skip h ih
  | job h _ ih =>
    rw [List.cons_append,List.cons_append,List.append_assoc,List.cons_append]
    exact .job h ih

theorem Layout.transcript (a : Layout k L E) : E.filterMap asEdit = lineup L := by
  induction a with
  | nil => rfl
  | skip h _ ih => cases h <;> exact ih
  | @job b e t L E h _ ih =>
    have q := h.empty
    rw [List.filterMap_cons,q,List.filterMap_append,b.transcript,List.filterMap_cons,ih]
    rfl

theorem Layout.around (a : Layout k (M ++ b::N) E) :
    ∃ P e t Q, E = P ++ e::(b.actions ++ (.close b.phase t :: Q)) ∧
      Layout k M P ∧ Opens k b.phase e ∧ Layout k N Q := by
  generalize eq : M ++ b::N = L at a
  induction a generalizing M with
  | nil => simp at eq
  | @skip u L E h _ ih =>
    obtain ⟨P,e,t,Q,g,d,v,z⟩ := ih eq
    exact ⟨u::P,e,t,Q,congrArg (u::·) g,.skip h d,v,z⟩
  | @job y u s L E h r ih =>
    cases M with
    | nil =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj eq
      exact ⟨[],u,s,E,rfl,.nil,h,r⟩
    | cons x M =>
      obtain ⟨rfl,d⟩ := List.cons.inj eq
      obtain ⟨P,e,t,Q,g,c,v,z⟩ := ih d
      refine ⟨u::(x.actions ++ (.close x.phase s :: P)),e,t,Q,?_,.job h c,v,z⟩
      rw [g,List.cons_append,List.append_assoc,List.cons_append]

#print axioms Opens.empty
#print axioms Layout.append
#print axioms Layout.transcript
#print axioms Layout.around
end Auto
end StockSponsor.Live.Gentzen.Bare

end

section

/-!
**Search terms** · compute job list from the actual pilot return |
arithmetic invoice on the same input | complete segmentation of each
physical execution | no selected schedule or supplied answers beyond stream
-/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Bare
open RichGentzen Signed
open StockLogicalBase (embed)
open RichGentzen.Internal (CutTree)
open Printed (press cuts)
open Shift (reserve)
open Online
open Aperture WOEditor
open Descent (Stream)
open WOEditor.Direct (Source)
open Graded.Wide (literalOrder literalSpec)
open Levels.Widths (widths)
variable {k n m j x : Nat} {i d : Input k} {t z : CutTree} {v : Window i}
    {a : Mark (k-2)} {o : Stream} {s : Source k} {B : Type}
namespace Auto
open Account (credits charges Flow Valid)
variable {p : Auto k} {R P : List (Account.Record k)} {r : Receipt v.job.1}
variable {b : Block k} {L M N : List (Block k)} {E F : List (Event k)}
    {e : Event k} {y : Move k} {h : Phase}

def schedule (i : Input k) (o : Stream) : List (Block k) :=
  match Window.select i with
  | none => [main i]
  | some v =>
    let j := v.pilot.result o
    let w := Strategy.tape (v.pilot.history o)
    queue v w ++ (main j :: (v.invoice j).toList.map (fun y =>
      ⟨.arithmetic,y,Dock.left i v.job.1.code ((Strategy.revised v).archive w)⟩))

theorem programmed (e : Window.select i = some v) (a : v.Executed o n r) :
    schedule i o = jobs v r := by
  rw [schedule,e]
  dsimp only
  rw [Strategy.content a,a.pilotCore.1,((Strategy.revised v).returned a).2.1]
  rfl

theorem expand (v : Window i) (l : Controller.Log k) (w : List Nat) :
    ∃ M, queue v (Strategy.tape l ++ w) = queue v w ++ M ∧
      Layout k M ((Strategy.revised v).expand l w) := by
  induction l generalizing w with
  | nil => exact ⟨[],(List.append_nil _).symm,.nil⟩
  | cons e l ih =>
    obtain ⟨a,e,_|⟨j,x⟩,b⟩ := e
    · obtain ⟨M,h,d⟩ := ih w
      exact ⟨M,h,.skip .tick d⟩
    obtain ⟨M,h,d⟩ := ih (x::w)
    rw [Strategy.tape_step,List.append_assoc,List.singleton_append,h,queue,
      List.append_assoc,List.singleton_append,Strategy.expand,response,List.append_assoc,
      List.singleton_append]
    exact ⟨_,rfl,.job .answer d⟩

theorem suffix (v : Window i) (r : Receipt v.job.1) :
    Layout k [main (v.slot.doneAt r),finalBlock v r] ((Strategy.revised v).finishLog v r) := by
  have empty (l : List (Forge.Event k)) : Layout k [] (l.map Event.write) := by
    induction l with
    | nil => exact .nil
    | cons a l ih => exact .skip .emit ih
  rw [Strategy.finishLog,principal,terminal v r]
  simp only [List.cons_append,List.append_assoc,List.nil_append]
  exact .job .main (.job .solution (empty _))

theorem layout (i : Input k) (o : Stream) :
    Layout k (schedule i o) ((compile i).actions o) := by
  cases e : Window.select i with
  | none =>
    rw [schedule,e,dormant e,(ordinaryCore i o).2.2.1,principal]
    exact .job .main .nil
  | some v =>
    obtain ⟨n,r,a⟩ := v.execute o
    rw [programmed e a,selected e]
    change Layout k (jobs v r) ((Strategy.revised v).actions v o)
    obtain ⟨M,q,h⟩ := expand v (v.pilot.history o) []
    rw [Strategy.content a,List.append_nil,queue,List.nil_append] at q
    rw [((Strategy.revised v).executedActual a).2.2.1,jobs,q]
    exact h.append (suffix _ _)

theorem edits (i : Input k) (o : Stream) :
    ((compile i).actions o).filterMap asEdit = lineup (schedule i o) :=
  (layout i o).transcript

#print axioms programmed
#print axioms expand
#print axioms suffix
#print axioms layout
#print axioms edits
end Auto
end StockSponsor.Live.Gentzen.Bare

end

section

/-!
**Search terms** · total checked Gentzen computation | ordinary proof
and the selected interaction on one desk | acceptance at all intermediate
states | valid output for arbitrary open input and any replies
-/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Bare
open RichGentzen Signed
open StockLogicalBase (embed)
open RichGentzen.Internal (CutTree)
open Printed (press cuts)
open Shift (reserve)
open Online
open Aperture WOEditor
open Descent (Stream)
open WOEditor.Direct (Source)
open Graded.Wide (literalOrder literalSpec)
open Levels.Widths (widths)
variable {k n m j x : Nat} {i d : Input k} {t z : CutTree} {v : Window i}
    {a : Mark (k-2)} {o : Stream} {s : Source k} {B : Type}
namespace Auto
open Account (credits charges Flow Valid)
variable {p : Auto k} {R P : List (Account.Record k)} {r : Receipt v.job.1}
variable {b : Block k} {L M N : List (Block k)} {E F : List (Event k)}
    {e : Event k} {y : Move k} {h : Phase}

theorem continuous (i : Input k) (o : Stream) :
    let p := compile i
    (p.code.result o).1.audit k i.goal = true ∧
      ∃ c, Run k ((policy i).before []) (p.actions o) c ∧ Done c ∧
        c.2 = some (i.goal,embed (p.code.result o).1) := by
  cases e : Window.select i with
  | none =>
    rw [dormant e,policy,e]
    dsimp only
    rw [(ordinaryCore i o).1,(ordinaryCore i o).2.2.1]
    refine ⟨i.audited,_,(Strategy.fixed i).primary [] i,⟨((Strategy.fixed i).saved []).2,?_⟩,rfl⟩
    intro a v
    cases v
    exact Printed.clear _
  | some v =>
    obtain ⟨n,r,a⟩ := v.execute o
    rw [selected e,policy,e]
    let f := Strategy.revised v
    change ((f.machine v).result o).1.audit k i.goal = true ∧
      ∃ c, Run k (f.before []) (f.actions v o) c ∧ Done c ∧
        c.2 = some (i.goal,embed ((f.machine v).result o).1)
    rw [(f.executed a).1]
    exact ⟨a.answers.2.2.2.2.1,_,f.continuous a,f.done a,rfl⟩

theorem each (q : (compile i).actions o = E++F) :
    ∃ c d, Run k ((policy i).before []) E c ∧ Accepted k c ∧
      Run k c F d ∧ Accepted k d ∧ Done d ∧
      d.2 = some (i.goal,embed ((compile i).code.result o).1) := by
  obtain ⟨d,g,h,v⟩ := (continuous i o).2
  obtain ⟨c,l,u,m⟩ := Run.each (q ▸ g) ((policy i).accepted [])
  exact ⟨c,d,l,u,m,m.preserves u,h,v⟩

theorem exactEdit (q : Event.edit h y ∈ (compile i).actions o) :
    ∃ C, y.atGoal C ∧ y.src.audit k C = true ∧ y.dst.audit k C = true := by
  obtain ⟨l,b,eq⟩ := List.append_of_mem q
  obtain ⟨c,_,_,g,f,_⟩ := each eq
  cases f with
  | step a _ =>
    cases a with
    | @edit _ _ C _ u =>
      refine ⟨C,u,?_⟩
      have p : y.src.audit k C = true := by
        cases h with
        | main => exact g.2 _ rfl
        | response | arithmetic => exact g.1
      exact ⟨p,y.preserves u p⟩

#print axioms continuous
#print axioms each
#print axioms exactEdit
end Auto
end StockSponsor.Live.Gentzen.Bare

end
section

/-!
**Search terms** · numerical offset of any job | scan the actual
administrative log | ordinal of a response or terminal block |
strict separation even for adjacent duplicate jobs
-/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Bare
open RichGentzen Signed
open StockLogicalBase (embed)
open RichGentzen.Internal (CutTree)
open Printed (press cuts)
open Shift (reserve)
open Online
open Aperture WOEditor
open Descent (Stream)
open WOEditor.Direct (Source)
open Graded.Wide (literalOrder literalSpec)
open Levels.Widths (widths)
variable {k n m j x : Nat} {i d : Input k} {t z : CutTree} {v : Window i}
    {a : Mark (k-2)} {o : Stream} {s : Source k} {B : Type}
namespace Auto
open Account (credits charges Flow Valid)
variable {p : Auto k} {R P : List (Account.Record k)} {r : Receipt v.job.1}
variable {b : Block k} {L M N : List (Block k)} {E F : List (Event k)}
    {e : Event k} {y : Move k} {h : Phase}

def begins : Event k → Bool
  | .launch .. | .begin .. | .join .. => true
  | _ => false

/-- Zero-based row of the first command, or the close for an empty job.
Scanning beyond the last opening returns the length of the log. -/
def offset : List (Event k) → Nat → Nat
  | [],_ => 0
  | e::l,n => if begins e then
      match n with
      | 0 => 1
      | j+1 => offset l j + 1
    else offset l n + 1

theorem noFee (a : Opens k h e) : begins e = true ∧ e.fee = 0 := by
  cases a <;> exact ⟨rfl,rfl⟩

theorem untouched (a : Outside k e) : begins e = false ∧ e.fee = 0 := by
  cases a <;> exact ⟨rfl,rfl⟩

theorem across (h : Phase) (s : List (Move k)) (t : CutTree) (E : List (Event k)) (n : Nat) :
    offset (s.map (Event.edit h) ++ .close h t :: E) n = s.length + 1 + offset E n := by
  induction s with
  | nil => change offset E n + 1 = 1 + _; omega
  | cons y s ih =>
    rw [List.map_cons,List.cons_append,offset.eq_def]
    change offset _ n + 1 = _
    rw [ih,List.length_cons]
    omega

theorem Layout.past (a : Layout k L E) (F : List (Event k)) (n : Nat) :
    offset (E++F) (L.length+n) = E.length + offset F n := by
  induction a with
  | nil => simp
  | skip h _ ih =>
    rw [List.cons_append,offset.eq_def]
    simp only [(untouched h).1,Bool.false_eq_true,ite_false,ih,List.length_cons]
    omega
  | @job b e t L E h _ ih =>
    rw [List.cons_append,List.length_cons,Nat.succ_add,offset,(noFee h).1,ite_eq_left rfl,
      List.append_assoc,List.cons_append,Block.actions,across,ih,
      List.length_cons,List.length_append,List.length_map,List.length_cons]
    omega

theorem bounds (a : Layout k (M ++ b::N) E) :
    let d := offset E M.length
    let z := d + b.moves.length
    (∀ {j}, M.length < j → z < offset E j) ∧
    (∀ {j y}, b.moves[j]? = some y → E[d+j]? = some (.edit b.phase y)) ∧
    ∃ t, E[z]? = some (.close b.phase t) := by
  obtain ⟨P,e,t,Q,rfl,u,h,_⟩ := a.around
  have d := u.past (e :: (b.actions ++ .close b.phase t :: Q)) 0
  rw [Nat.add_zero,offset,(noFee h).1,ite_eq_left rfl] at d
  dsimp only
  rw [d]
  refine ⟨?_,?_,t,?_⟩
  · intro j r
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_lt r
    rw [Nat.add_assoc M.length,u.past,offset,(noFee h).1,ite_eq_left rfl,Block.actions,across]
    omega
  · intro j y r
    rw [Nat.add_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      Nat.add_comm 1,List.getElem?_cons_succ,Block.actions,
      List.getElem?_append_left (by rw [List.length_map]; exact List.getElem?_eq_some_iff.mp r |>.choose),
      List.getElem?_map,r]
    rfl
  · rw [Nat.add_assoc,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
      Nat.add_comm 1,List.getElem?_cons_succ,Block.actions,
      List.getElem?_append_right (by rw [List.length_map]; exact Nat.le_refl _),List.length_map,Nat.sub_self]
    rfl

#print axioms noFee
#print axioms untouched
#print axioms across
#print axioms Layout.past
#print axioms bounds
end Auto
end StockSponsor.Live.Gentzen.Bare

end

section

/-!
**Search terms** · exact charge and operational account at the
computed row | closed balance in every phase | numerical wide graph
decrease even at a silent guarded edit
-/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Bare
open RichGentzen Signed
open StockLogicalBase (embed)
open RichGentzen.Internal (CutTree)
open Printed (press cuts)
open Shift (reserve)
open Online
open Aperture WOEditor
open Descent (Stream)
open WOEditor.Direct (Source)
open Graded.Wide (literalOrder literalSpec)
open Levels.Widths (widths)
variable {k n m j x : Nat} {i d : Input k} {t z : CutTree} {v : Window i}
    {a : Mark (k-2)} {o : Stream} {s : Source k} {B : Type}
namespace Auto
open Account (credits charges Flow Valid)
variable {p : Auto k} {R P : List (Account.Record k)} {r : Receipt v.job.1}
variable {b : Block k} {L M N : List (Block k)} {E F : List (Event k)}
    {e : Event k} {y : Move k} {h : Phase}

theorem Layout.fees (q : Layout k L E) :
    Event.bill E = (L.map (fun b => b.job.balance)).sum := by
  induction q with
  | nil => rfl
  | skip h _ ih => rw [Event.cons,(untouched h).2,Nat.zero_add,ih]
  | @job b e t L E h _ ih =>
    rw [Event.cons,(noFee h).2,Nat.zero_add,Event.append,Block.actions,
      (Event.moves ..).1,b.amount.1,Event.cons,ih]
    simp only [Event.fee,Nat.zero_add,List.map_cons,List.sum_cons]

theorem budget (i : Input k) (o : Stream) :
    credits ((compile i).log o) = ((schedule i o).map (fun b => b.job.balance)).sum ∧
    charges ((compile i).log o) = ((schedule i o).map (fun b => b.job.balance)).sum :=
  ⟨(pays i o).1.trans (layout i o).fees,(layout i o).fees⟩

def index (i : Input k) (o : Stream) (n : Nat) := offset ((compile i).actions o) n

theorem separated (a : schedule i o = M ++ b::N) (d : M.length < j) :
    index i o M.length + b.job.visits < index i o j := by
  have p := layout i o
  rw [a] at p
  rw [←b.amount.2]
  exact (bounds p).1 d

#print axioms budget
#print axioms separated
end Auto
end StockSponsor.Live.Gentzen.Bare
end
section

/-!
**Search terms** · invert a physical row | every physical proof edit
lies in exactly one block | no orphan commands | the scan gives a unique
pair of block and command positions
-/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Bare
open RichGentzen Signed
open StockLogicalBase (embed)
open RichGentzen.Internal (CutTree)
open Printed (press cuts)
open Shift (reserve)
open Online
open Aperture WOEditor
open Descent (Stream)
open WOEditor.Direct (Source)
open Graded.Wide (literalOrder literalSpec)
open Levels.Widths (widths)
variable {k n m j x : Nat} {i d : Input k} {t z : CutTree} {v : Window i}
    {a : Mark (k-2)} {o : Stream} {s : Source k} {B : Type}
namespace Auto
open Account (credits charges Flow Valid)
variable {p : Auto k} {R P : List (Account.Record k)} {r : Receipt v.job.1}
variable {b : Block k} {L M N : List (Block k)} {E F : List (Event k)}
    {e : Event k} {y : Move k} {h : Phase}

theorem Layout.decompose (u : Layout k L E) (v : E[n]? = some (.edit h y)) :
    ∃ M b N j, L = M ++ b::N ∧ b.phase = h ∧ b.moves[j]? = some y ∧
      n = offset E M.length + j := by
  induction u generalizing n with
  | nil => cases v
  | @skip e L E a _ ih =>
    cases n with
    | zero => cases a <;> cases v
    | succ n =>
      obtain ⟨M,b,N,j,g,d,p,w⟩ := ih v
      refine ⟨M,b,N,j,g,d,p,?_⟩
      rw [offset.eq_def]
      simp only [(untouched a).1,Bool.false_eq_true,ite_false]
      omega
  | @job b e t L E a _ ih =>
    cases n with
    | zero =>
      have d : e = .edit h y := Option.some.inj v
      have w := noFee a
      rw [d] at w
      cases w.1
    | succ n =>
      rw [List.getElem?_cons_succ] at v
      by_cases d : n < b.actions.length
      · rw [List.getElem?_append_left d,Block.actions,List.getElem?_map] at v
        obtain ⟨z,p,r⟩ := Option.map_eq_some_iff.mp v
        obtain ⟨rfl,rfl⟩ := Event.edit.inj r
        refine ⟨[],b,L,n,rfl,rfl,p,?_⟩
        rw [List.length_nil,offset,(noFee a).1,ite_eq_left rfl]
        exact Nat.add_comm n 1
      · rw [List.getElem?_append_right (Nat.le_of_not_gt d)] at v
        cases w : n - b.actions.length with
        | zero => rw [w] at v; cases v
        | succ m =>
          rw [w,List.getElem?_cons_succ] at v
          obtain ⟨M,b',N,j,g,c,p,r⟩ := ih v
          refine ⟨b::M,b',N,j,congrArg (b::·) g,c,p,?_⟩
          rw [List.length_cons,offset,(noFee a).1,ite_eq_left rfl,Block.actions,across]
          rw [Block.actions,List.length_map] at w
          omega

theorem uniqueIndex {M' N' : List (Block k)} {b' : Block k}
    (g : schedule i o = M ++ b::N) (d : schedule i o = M' ++ b'::N')
    (u : n < b.moves.length) (v : m < b'.moves.length)
    (w : index i o M.length + n = index i o M'.length + m) :
    M = M' ∧ b = b' ∧ N = N' ∧ n = m := by
  have l : M.length = M'.length := by
    rcases Nat.lt_trichotomy M.length M'.length with t|t|t
    · have c := separated g t
      rw [←b.amount.2] at c
      omega
    · exact t
    · have c := separated d t
      rw [←b'.amount.2] at c
      omega
  have z := g.symm.trans d
  have r := congrArg (List.take M.length) z
  rw [List.take_left,l,List.take_left] at r
  subst M'
  obtain ⟨f,y⟩ := List.cons.inj (List.append_cancel_left z)
  exact ⟨rfl,f,y,Nat.add_left_cancel w⟩

#print axioms Layout.decompose
#print axioms uniqueIndex
end Auto
end StockSponsor.Live.Gentzen.Bare

end


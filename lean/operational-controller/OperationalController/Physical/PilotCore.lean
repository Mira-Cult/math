import OperationalController.Physical.SocketCore
/-! Original physical-only pilot and precise reply socket, before the
interleaving response archive and final suffix. -/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen
open Aperture.Descent (Stream)
open WOEditor.Rounds (Same)
variable {g : Nat} {E F A B : Type} {a b : Mark g}

def Entry.rename (f : E → F) (e : Entry g E) : Entry g F :=
  ⟨e.src,f e.action,e.reply,e.dst⟩

namespace Script

def Ends (b : Mark g) : {m : Mark g} → Script g E A m → Prop
  | m, .stop _ => m = b
  | _, .tick _ _ t => Ends b (t ())
  | _, .ask _ _ _ _ t => ∀ r, Ends b (t r)

theorem ends (p : Script g E A a) (d : Nat) (o : Stream)
    (h : ∀ z, Same d o z → consecutive d (replies (p.history z)))
    (u : ∀ z, Same d o z → p.terminal z = b) : p.Ends b := by
  induction p generalizing d o with
  | stop => exact u o (fun _ _ => rfl)
  | tick _ _ _ ih => exact ih () d o h u
  | ask j _ y _ t ih =>
    have e : j = d := (h o (fun _ _ => rfl)).1
    subst j
    intro r
    let w := WOEditor.Machine.replace o d r
    have m : Same d o w := (WOEditor.Machine.available o d r).1
    have c : w d = r := (WOEditor.Machine.available o d r).2
    have before {z} (e : Same (d+1) w z) : Same d o z :=
      fun j b => (m _ b).trans (e _ (Nat.lt_succ_of_lt b))
    have now {z} (e : Same (d+1) w z) : z d = r := (e d (Nat.lt_succ_self _)).symm.trans c
    apply ih r (d+1) w
    · intro z e
      have f := h z (before e)
      rw [history,now e] at f
      exact f.2
    · intro z e
      have f := u z (before e)
      rwa [terminal,now e] at f

variable (f : E → F) (q : A → Script g F B b)

def attach : {m : Mark g} → (p : Script g E A m) → p.Ends b → Script g F B m
  | _, .stop x, h => (show _ = b from h).symm ▸ q x
  | _, .tick e h t, u => .tick (f e) h (fun _ => attach (t ()) u)
  | _, .ask j e y h t, u => .ask j (fun r => f (e r)) y h (fun r => attach (t r) (u r))

variable {p : Script g E A a} (v : p.Ends b) (o : Stream)

theorem attached :
    (p.attach f q v).history o =
      ((p.history o).map (Entry.rename f)) ++ (q (p.result o)).history o ∧
    (p.attach f q v).result o = (q (p.result o)).result o ∧
    (p.attach f q v).terminal o = (q (p.result o)).terminal o := by
  induction p with
  | @stop m x =>
    change m = b at v
    subst m
    exact ⟨rfl,rfl,rfl⟩
  | tick _ _ _ ih =>
    obtain ⟨x,y,z⟩ := ih () v
    exact ⟨congrArg (List.cons _) x,y,z⟩
  | ask j _ _ _ _ ih =>
    obtain ⟨x,y,z⟩ := ih (o j) (v _)
    exact ⟨congrArg (List.cons _) x,y,z⟩

theorem attachedTree (keep : F → Bool)
    (h : ∀ x, (q x).tree keep = .leaf) :
    (p.attach f q v).tree keep = p.tree (keep ∘ f) := by
  induction p with
  | @stop m x =>
    change m = b at v
    subst m
    exact h x
  | tick _ _ _ ih => rw [attach,tree,tree,ih () v]; rfl
  | ask _ _ _ _ _ ih => exact congrArg Aperture.Tree.node (funext fun r => ih r (v r))

#print axioms ends
#print axioms attached
#print axioms attachedTree
end Script
end StockSponsor.Live.Gentzen

namespace StockSponsor.Live.Gentzen
open Aperture.Descent (Stream)
variable {g : Nat} {E A : Type} {m : Mark g}
theorem Script.endpoint (p : Script g E A m) (o : Stream) :
    (p.history o).foldl (fun _ x => x.dst) m = p.terminal o := by
  induction p with
  | stop => rfl
  | tick _ _ _ ih => exact ih ()
  | ask j _ _ _ _ ih => exact ih (o j)
end StockSponsor.Live.Gentzen

namespace StockSponsor.Live.Gentzen.Motor
open WOEditor.Direct (Source)
open WOEditor.Direct.Terminal (asks Plays)
open WOEditor.Direct.Terminal renaming advance → physical
open Aperture
variable {k : Nat} {s : Source k} {E A : Type}
theorem roomCore (u : Use s) (f : Motor s → Route (k-2) (Op k) A 2)
    (ready : ∀ x, ((f x).code ()).Every RoomFor) {a b : Tree Nat}
    {z : WOEditor.Direct.Terminal.State s} (p : Plays s z a b)
    (x : Motor s) (h : x.val = z) :
    (drive (Controller.move u) (Controller.send u) f x).Every RoomFor := by
  induction p generalizing x with
  | stop output endAt =>
    subst_vars
    have w : asks x.val = none := by
      generalize x.val = t at output ⊢
      cases t with
      | work => rfl
      | reader => contradiction
    rw [closed _ _ _ w (endAt _)]
    exact ⟨trivial,ready x⟩
  | silent a e _ ih =>
    subst_vars
    let y := x.move (e (fun _ => 0))
    rw [progress _ _ _ a (y:=y) (e _)]
    exact ⟨trivial,ih y rfl⟩
  | @get _ j z _ _ a e _ ih =>
    subst_vars
    rw [request _ _ _ a]
    intro n
    exact ⟨Socket.fromMotor a n,
      ih n _ (Option.some.inj ((answered a (fun _ => n)).symm.trans (e _)))⟩

#print axioms roomCore
end StockSponsor.Live.Gentzen.Motor

namespace StockSponsor.Live.Gentzen.Window
open WOEditor.Direct (Source)
open WOEditor.Direct.Terminal (asks)
open WOEditor.Direct.Terminal renaming advance → physical
open Aperture.Descent (Stream)
variable {k n : Nat} {i : Input k} {s : Source k} {o : Stream}
variable {v : Window i} {r : Receipt v.job.1}
def transfer (v : Window i) (x : Motor v.job.1) :
    Route (k-2) (Op k) (Input k) 2 :=
  ⟨Mark.top _ 1,by exact Nat.lt_succ_self _,fun _ => .stop (v.completed x)⟩

def pilot (v : Window i) :=
  Motor.drive (Controller.move v.job.2) (Controller.send v.job.2) v.transfer (Motor.start _)

theorem pilotReads (v : Window i) :
    v.pilot.reads = Aperture.Tier.Source.Target.tree v.job.1.reader false := by
  obtain ⟨_,a⟩ := WOEditor.Direct.Terminal.realizationCore v.job.1
  exact Motor.reads _ _ _ (fun _ => rfl) a (Motor.start _) rfl


theorem Executed.pilotCore (a : v.Executed o n r) :
    v.pilot.result o = v.slot.doneAt r ∧
    v.recover (v.pilot.result o) = some (v.residual r) ∧
    ∃ (L : Controller.Log k) (x : Motor v.job.1),
      Motor.Replay (Controller.move v.job.2) o (Motor.start v.job.1) L x ∧
      v.pilot.history o = L ++ [⟨x.mark,Controller.send v.job.2 x,none,Mark.top _ 1⟩] ∧
      v.main.history o = L ++ ⟨x.mark,Controller.send v.job.2 x,none,(v.last r).root⟩ ::
        ((v.last r).code ()).history o := by
  obtain ⟨m,z,q,l,x,L,_,f,p,_,h,d,_,w⟩ := a
  have g : asks x.val = none := by rw [f]; rfl
  have c : physical v.job.1 (fun _ => 0) x.val = none := by rw [f]; rfl
  obtain ⟨y,j⟩ := Motor.along (Controller.move v.job.2) (Controller.send v.job.2) v.transfer p
  rw [Motor.closed _ _ _ g c,Script.result] at y
  rw [Motor.closed _ _ _ g c,Script.history] at j
  have eq : v.pilot.result o = v.slot.doneAt r := by
    change v.pilot.result o = v.completed x at y
    rw [y,completed,h]
  exact ⟨eq,eq ▸ v.printed d,L,x,p,j,w⟩

theorem pilotComparison (v : Window i) (o : Stream) :
    v.pilot.terminal o = Mark.top _ 1 ∧
    Gentzen.replies (v.pilot.history o) = Gentzen.replies (v.main.history o) ∧
    ∀ e ∈ v.pilot.history o, e ∈ v.main.history o ∨ e.reply = none := by
  obtain ⟨_,r,a⟩ := v.execute o
  obtain ⟨_,_,L,x,p,h,b⟩ := a.pilotCore
  refine ⟨?_,?_,?_⟩
  · rw [←Script.endpoint,h,List.foldl_append]
    rfl
  · have g : Gentzen.replies (((v.last r).code ()).history o) = [] := (Finish.trace (v.slot.doneAt r) (some (v.residual r))).replies_eq o
    rw [h,b,Gentzen.replies,Gentzen.replies,List.filterMap_append,List.filterMap_append]
    exact congrArg (Gentzen.replies L ++ ·) g.symm
  · intro e m
    rw [h] at m
    rw [b]
    rcases List.mem_append.mp m with h|h
    · exact .inl (List.mem_append_left _ h)
    cases List.mem_singleton.mp h
    exact .inr rfl

theorem pilotFresh (v : Window i) (o : Stream) :
    consecutive 0 (Gentzen.replies (v.pilot.history o)) := by
  rw [(v.pilotComparison o).2.1]
  exact v.chronological o


theorem pilotRoom (v : Window i) : v.pilot.Every RoomFor := by
  obtain ⟨_,a⟩ := WOEditor.Direct.Terminal.realizationCore v.job.1
  exact Motor.roomCore v.job.2 v.transfer (fun _ => trivial) a (Motor.start _) rfl

theorem pilotEnds (v : Window i) : v.pilot.Ends (Mark.top _ 1) :=
  Script.ends _ 0 (fun _ => 0) (fun z _ => v.pilotFresh z)
    (fun z _ => (v.pilotComparison z).1)


#print axioms pilotReads
#print axioms Executed.pilotCore
#print axioms pilotComparison
#print axioms pilotFresh
#print axioms pilotRoom
#print axioms pilotEnds
end StockSponsor.Live.Gentzen.Window

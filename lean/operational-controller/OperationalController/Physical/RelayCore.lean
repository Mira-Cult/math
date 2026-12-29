import OperationalController.Physical.ArchiveCore
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen
open Aperture.Descent (Stream)
variable {k g : Nat} {E A : Type} {a b : Mark g}
namespace Script
theorem Front.terminal_eq {p : Script g E A a} {q : Script g E A b} {l : List E}
    (h : Front p l q) (o : Stream) : p.terminal o = q.terminal o := by
  induction h with
  | nil => rfl
  | cons _ ih => exact ih

end Script
end StockSponsor.Live.Gentzen
section

/-!
**Search terms** · reply-driven controller carrying the previous
guarded proof, not a trace replay | only the chosen branch is entered.
The next page embeds the old one literally even on a zero-price turn.
-/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Bare
open RichGentzen Signed
open StockLogicalBase (embed embed_check)
open RichGentzen.Internal (CutTree)
open Printed (press cuts)
variable {k n m j x : Nat} {i : Input k} {t u : CutTree} {C D : Br}
open Shift (reserve)
open Online
variable {w : List Nat}
open Aperture.Descent (Stream)
open Aperture.Graded (prefixOf)
variable {a b : Mark (k-2)} {o : Stream} {A : Type} {d : Input k} {v : Window d}
  {r : Receipt v.job.1}
namespace Strategy
variable (f : Strategy i) {p : Script (k-2) (Op k) A a}

def serve (s : Range (k-2) a) (w : List Nat) (x : Nat) (u : CutTree)
    (cont : CutTree → Unit → Program k A a) :=
  (f.pick w x).run.play s .response (Bare.active i w x u)
    (wrap i w x u) (fun t => cont (wrap i w x u t))

theorem served (s : Range (k-2) a) (w : List Nat) (x : Nat)
    (cont : CutTree → Unit → Program k A a) :
    Script.Front (f.serve s w x (f.archive w) cont)
      (((f.round w x).map (Event.edit .response)) ++ [.close .response (f.archive (x::w))])
      (cont (f.archive (x::w)) ()) := by
  rw [round,List.map_map,archive]
  exact Plan.played ..

def relay : {m : Mark (k-2)} → (p : Script (k-2) (Op k) A m) → p.Every RoomFor →
    List Nat → CutTree → Program k (A × CutTree) m
  | _,.stop y,_,_,u => .stop (y,u)
  | _,.tick e h t,c,w,u => .tick (.physical e) h (fun _ => relay (t ()) c.2 w u)
  | _,.ask d e y _ t,c,w,u =>
    let s (x : Nat) : Socket _ x (y x) := (c x).1
    .ask d (fun x => .launch (e x) u (wrap i w x u (f.pick w x).start))
      (fun x => (s x).funds.scale.label (f.pick w x).fee (f.pick w x).debt)
      (fun x => (s x).starts ..)
      (fun x => f.serve (s x).funds w x u (fun v _ => relay (t x) (c x).2 (x::w) v))

theorem relayReads (c : p.Every RoomFor) (w : List Nat) :
    (f.relay p c w (f.archive w)).reads = p.reads := by
  induction p generalizing w with
  | stop => rfl
  | tick _ _ _ ih => exact ih () c.2 w
  | @ask m d e y h t ih =>
    rw [relay]
    apply congrArg Aperture.Tree.node
    funext x
    exact (f.served ((show Socket m x (y x) from (c x).1).funds) w x
      (fun v _ => f.relay (t x) (c x).2 (x::w) v)).reads.trans (ih _ _ _)

theorem relayBills (c : p.Every RoomFor) (w : List Nat) (h : cuts u = 0) :
    (f.relay p c w u).Every Event.Billed := by
  induction p generalizing u w with
  | stop => trivial
  | tick _ _ _ ih => exact ⟨trivial,ih () c.2 _ h⟩
  | @ask m d e y b t ih =>
    rw [relay]
    intro x
    have q : ∀ v, cuts v = 0 → cuts (wrap i w x u v) = 0 := by
      intro v a
      rw [wrap,Carry.extend,Carry.count,(untouched ..).2,h,a]
    exact ⟨trivial, Plan.priced _ _ _ _ _ _ q (fun z a => ih x (c x).2 (x::w) (q z a))⟩

#print axioms served
#print axioms relay
#print axioms relayReads
#print axioms relayBills
end Strategy
end StockSponsor.Live.Gentzen.Bare

end

section

/-!
**Search terms** · exact interleaving of the physical reader with
arbitrary whole-board reductions | executable returns match the
chronological fold, including the last concrete proof before readout.
-/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Bare
open RichGentzen Signed
open StockLogicalBase (embed embed_check)
open RichGentzen.Internal (CutTree)
open Printed (press cuts)
variable {k n m j x : Nat} {i : Input k} {t u : CutTree} {C D : Br}
open Shift (reserve)
open Online
variable {w : List Nat}
open Aperture.Descent (Stream)
open Aperture.Graded (prefixOf)
variable {a b : Mark (k-2)} {o : Stream} {A : Type} {d : Input k} {v : Window d}
  {r : Receipt v.job.1}
namespace Strategy
variable (f : Strategy i) {p : Script (k-2) (Op k) A a}

def block (w : List Nat) (x : Nat) :=
  (f.round w x).map (Event.edit .response) ++ [.close .response (f.archive (x::w))]

def expand : Controller.Log k → List Nat → List (Event k)
  | [],_ => []
  | ⟨_,e,none,_⟩::l,w => .physical e :: expand l w
  | ⟨_,e,some (_,x),_⟩::l,w =>
    .launch e (f.archive w) (f.onset w x) :: (f.block w x ++ expand l (x::w))

def tape (l : Controller.Log k) := (Gentzen.replies l).reverse.map Prod.snd

theorem tape_step (e : Op k) (l : Controller.Log k) (j x : Nat) :
    tape (⟨a,e,some (j,x),b⟩::l) = tape l ++ [x] := by
  rw [tape,Gentzen.replies,List.filterMap_cons]
  change List.map Prod.snd ((j,x)::Gentzen.replies l).reverse = _
  rw [List.reverse_cons,List.map_append]
  rfl

theorem replay (c : p.Every RoomFor) (w : List Nat) (o : Stream) :
    let q := f.relay p c w (f.archive w)
    (q.history o).map Entry.action = f.expand (p.history o) w ∧
    Gentzen.replies (q.history o) = Gentzen.replies (p.history o) ∧
    q.result o = (p.result o,f.archive (tape (p.history o) ++ w)) ∧
    q.terminal o = p.terminal o := by
  dsimp only
  induction p generalizing w with
  | stop => exact ⟨rfl,rfl,rfl,rfl⟩
  | tick e b t ih =>
    obtain ⟨a,d,g,r⟩ := ih () c.2 w
    exact ⟨congrArg (List.cons (Event.physical e)) a,d,g,r⟩
  | @ask m d e y h t ih =>
    let s : Socket m (o d) (y (o d)) := (c (o d)).1
    let rest (u : CutTree) (_ : Unit) := f.relay (t (o d)) (c (o d)).2 (o d::w) u
    have g := f.served s.funds w (o d) rest
    obtain ⟨l,b,z,r⟩ := ih (o d) (c (o d)).2 (o d::w)
    rw [relay,Script.history,Script.history,Script.result,Script.result,Script.terminal,
      Script.terminal,expand,List.map_cons,tape_step,List.append_assoc,List.singleton_append]
    exact ⟨congrArg (List.cons _) ((g.actions o).trans (congrArg (f.block w (o d) ++ ·) l)),
      congrArg (List.cons _) ((g.replies_eq o).trans b),
      (g.result o).trans z,(g.terminal_eq o).trans r⟩

def driver (v : Window d) := f.relay v.pilot v.pilotRoom [] (Carry.start (reserve i))

theorem ends (v : Window d) : (f.driver v).Ends (Mark.top _ 1) := by
  apply Script.ends _ 0 (fun _ => 0)
  · intro z _
    rw [driver,←show f.archive [] = Carry.start (reserve i) from rfl,(f.replay _ _ _).2.1]
    exact v.pilotFresh z
  · intro z _
    exact (f.replay v.pilotRoom [] z).2.2.2.trans (v.pilotComparison z).1

#print axioms replay
#print axioms ends
end Strategy
end StockSponsor.Live.Gentzen.Bare

end

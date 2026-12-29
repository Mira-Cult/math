import OperationalController.Physical.DirectWindowCore
import ArithmeticSemantics.Diagram.Structural
/-! Original cut-consumer source interface, exact decoder, complete Window
selection, and actual installation. No guarded output normalization imported. -/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Splice
open Z3Source Diagram

variable {c : Ctx} {p q : Pf} {a : Fm} {Γ Δ X : List Fm}

def before : List Fm → Pf → Pf
  | [], p => p
  | a::w, p => .wkL a (before w p)

def right : List Fm → Pf → Pf
  | [], p => p
  | a::w, p => .unfocusR 1 (.wkR a (right w p))

def after (l : Nat) : List Fm → Pf → Pf
  | [], p => p
  | a::w, p => .unfocusL l (.wkL a (after l w p))

theorem before_ok (w : Diagram.Fits c Γ) (h : infer c p = some ⟨X,Δ⟩) :
    infer c (before Γ p) = some ⟨Γ ++ X,Δ⟩ := by
  induction Γ with
  | nil => exact h
  | cons a _ ih => simp only [before,infer,w a List.mem_cons_self,↓reduceIte,ih w.tail,List.cons_append]

theorem right_ok (w : Diagram.Fits c Δ) (h : infer c p = some ⟨X,[a]⟩) :
    infer c (right Δ p) = some ⟨X,a::Δ⟩ := by
  induction Δ with
  | nil => exact h
  | cons b _ ih =>
    simp only [right,infer,w b List.mem_cons_self,↓reduceIte,ih w.tail,insertAt?,Option.map_some]

theorem after_ok (w : Diagram.Fits c X) (h : infer c q = some ⟨Γ,Δ⟩) :
    infer c (after Γ.length X q) = some ⟨Γ ++ X,Δ⟩ := by
  induction X with
  | nil => rw [List.append_nil]; exact h
  | cons b _ ih =>
    simp only [after,infer,w b List.mem_cons_self,↓reduceIte,ih w.tail,slot,Option.map_some]

def mix (a : Fm) (X Γ Δ : List Fm) (p q : Pf) : Pf :=
  .cut a (before Γ (right Δ p)) (after (a::Γ).length X q)

theorem inferred (h : infer c p = some ⟨X,[a]⟩) (u : infer c q = some ⟨a::Γ,Δ⟩) :
    infer c (mix a X Γ Δ p q) = some ⟨Γ ++ X,Δ⟩ := by
  have l := OpenWf.checked h
  have r := OpenWf.checked u
  simp only [Z3Source.Seq.wf,Bool.and_eq_true,List.all_eq_true] at l r
  have v : Diagram.Fits c (a::Γ) := r.1
  have t := before_ok v.tail (right_ok r.2 h)
  have e := after_ok l.1 u
  simp only [mix,infer,v a List.mem_cons_self,t,e,List.cons_append,decide_true,
    Bool.and_self,↓reduceIte]

def peelLeft : Nat → Pf → Pf
  | l+1, .wkL _ p => peelLeft l p
  | _, p => p

def peelRight : Nat → Pf → Pf
  | l+1, .unfocusR _ (.wkR _ p) => peelRight l p
  | _, p => p

theorem unbefore (Γ : List Fm) (p : Pf) : peelLeft Γ.length (before Γ p) = p := by
  induction Γ with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem unright (Δ : List Fm) (p : Pf) : peelRight Δ.length (right Δ p) = p := by
  induction Δ with
  | nil => rfl
  | cons _ _ ih => exact ih

#print axioms inferred
#print axioms unright
end StockSponsor.Live.Gentzen.Splice

namespace StockSponsor.Live.Gentzen.Tight
open Z3Source
open Aperture.Bridge (PR test)
open WOEditor (entry context negated firstBody secondBody thirdBody)
open Aperture.Names (numeral)
variable {k : Nat} {q : Pf}
def sequent (p : PR 2) (n x y : Nat) : Z3Source.Seq :=
  ⟨[entry n x,entry (n+1) y],[WOEditor.output p]⟩
/-- Source version. The context has two entries and no totality or
uniqueness assumption. No copy of the initial derivation appears here. -/
def stock (p : PR 2) (n x y : Nat) (q : Pf) : Pf :=
  let a := entry n x
  let b := entry (n+1) y
  .exR .nat (firstBody p) (.num (numeral n))
    (.exR .nat (secondBody p n) (.num (numeral x))
    (.exR .nat (thirdBody p n x) (.num (numeral y))
      (.andR (.unfocusL 1 (.wkL b (.id a))) (.andR (.wkL a (.id b)) (.wkL a (.wkL b q))))))

theorem inferred (g : 2 ≤ k) (p : PR 2) (n x y : Nat)
    (h : infer (Ctx.empty k) q = some ⟨[],[negated p x y]⟩) :
    infer (context k) (stock p n x y q) = some (sequent p n x y) := by
  have a : (Fm.ex .nat (firstBody p)).wf (context k) = true := (WOEditor.scope g p).2
  have b : (Fm.ex .nat (secondBody p n)).wf (context k) = true := WOEditor.instanceOK g n a
  have c : (Fm.ex .nat (thirdBody p n x)).wf (context k) = true := WOEditor.instanceOK g x b
  have v : infer (context k) q = some ⟨[],[negated p x y]⟩ :=
    WOEditor.Room.grow (WOEditor.Room.empty .real) h
  refine WOEditor.emit g _ n a (WOEditor.emit g _ x b (WOEditor.emit g _ y c ?_))
  rw [WOEditor.instantiate]
  simp only [infer,WOEditor.entryOK g,v,insertAt?,Option.map_some,decide_true,
    Bool.and_self,↓reduceIte]


#print axioms inferred
end StockSponsor.Live.Gentzen.Tight
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen
open Z3Source
open Z3Source.Diagram.Ren (Sound idMap)
open WOEditor (context entry packet negated)
open WOEditor.Direct (Source)
variable {k n x y : Nat} {s : Source k}

structure Use (s : Source k) where
  scope : Ctx
  len : scope.length = k
  real : 0 < scope.depth .real
  left : List Fm
  right : List Fm
  proof : Pf
  checked : infer scope proof = some ⟨WOEditor.output s.code :: left,right⟩

namespace Use

theorem available (g : 2 ≤ k) : 0 < (context k).depth .real := by
  have h : (Ctx.empty k).allows .real = true := by
    simpa [Ctx.allows,Ctx.empty,SortTy.real,SortTy.level] using (show 1 < k from g)
  rw [context,Diagram.depth h]
  simp [under]

variable (u : Use s)

def attach (w : List Fm) (p : Pf) :=
  Splice.mix (WOEditor.output s.code) w u.left u.right p u.proof

def target (w : List Fm) : Z3Source.Seq := ⟨u.left ++ w,u.right⟩

theorem accepts {w : List Fm} {p : Pf}
    (h : infer (context k) p = some ⟨w,[WOEditor.output s.code]⟩) :
    infer u.scope (u.attach w p) = some (u.target w) :=
  Splice.inferred (WOEditor.Room.grow (space u.len u.real) h) u.checked

def launch : Input k :=
  ⟨s.level,⟨u.scope,u.attach [packet] s.proof⟩,u.len,u.target [packet],u.accepts s.checked⟩

def answer (n x y : Nat) (q : Pf)
    (e : infer (Ctx.empty k) q = some ⟨[],[negated s.code x y]⟩) : Input k :=
  ⟨s.level,⟨u.scope,u.attach [entry n x,entry (n+1) y] (Tight.stock s.code n x y q)⟩,
    u.len,u.target [entry n x,entry (n+1) y],u.accepts (Tight.inferred s.level _ _ _ _ e)⟩

def identity (s : Source k) : Use s :=
  ⟨context k,by simp [context,Ctx.empty,Ctx.push_length],available s.level,[],
    [WOEditor.output s.code],.id (WOEditor.output s.code),by
      simp only [infer,(WOEditor.scope s.level s.code).2,↓reduceIte]⟩

#print axioms accepts
#print axioms launch
#print axioms answer
end Use
end StockSponsor.Live.Gentzen

set_option autoImplicit false
namespace StockSponsor.Live.Gentzen
open StockTheoryLeafEnvelope (Root)
open Z3Source
open WOEditor.Direct (Source read openRead)
open Splice

abbrev Job (k : Nat) := Σ s : Source k, Use s

namespace Job
variable {k : Nat}

def input (j : Job k) := j.2.launch

def valid (s : Source k) (c : Ctx) (len : c.length = k) (real : 0 < c.depth .real)
    (Γ Δ : List Fm) (r : Pf) : Option (Job k) :=
  if e : infer c r = some ⟨WOEditor.output s.code :: Γ,Δ⟩ then
    some ⟨s,c,len,real,Γ,Δ,r,e⟩
  else none

def sides (k : Nat) (c : Ctx) (l r : Pf) : Option (Job k) :=
  if len : c.length = k then
    if real : 0 < c.depth .real then do
      let someSeq ← infer c r
      let Γ := someSeq.ant.tail
      let Δ := someSeq.suc
      let s ← read k (peelRight Δ.length (peelLeft Γ.length l))
      valid s c len real Γ Δ r
    else none
  else none

def seek (k : Nat) (c : Ctx) : Pf → Option (Job k)
  | .cut _ l (.unfocusL _ (.wkL _ r)) => sides k c l r
  | _ => none

def decode (k : Nat) (r : Root) : Option (Job k) :=
  (seek k r.context r.original).bind fun j =>
    if j.input.root = r then some j else none

theorem identified (j : Job k) :
    seek k j.input.root.context j.input.root.original = some j := by
  rcases j with ⟨s,u⟩
  change sides k u.scope (before u.left (right u.right s.proof)) u.proof = _
  rw [sides,dite_eq_left u.len,dite_eq_left u.real]
  simp only [bind]
  rw [u.checked,Option.bind_some]
  simp only [List.tail_cons,unbefore,unright,openRead,Option.bind_some]
  rw [valid,dite_eq_left u.checked]

theorem complete (j : Job k) : decode k j.input.root = some j := by
  rw [decode,identified]
  simp

theorem sound {j : Job k} {r : Root} (e : decode k r = some j) : j.input.root = r := by
  obtain ⟨_,_,a⟩ := Option.bind_eq_some_iff.mp e
  split at a
  · cases a; assumption
  · contradiction

theorem unique {j l : Job k} (e : j.input.root = l.input.root) : j = l :=
  Option.some.inj ((complete j).symm.trans ((congrArg (decode k) e).trans (complete l)))

#print axioms complete
#print axioms sound
#print axioms unique
end Job
end StockSponsor.Live.Gentzen

set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Replug
open Z3Source
open StockIndexedSourceScopedRoute (child scopedChild lookupScope)
open WOEditor.Pivot (replace)
variable {c d : Ctx} {p q : Pf} {a b : Z3Source.Site} {i j : Nat}

theorem other (v : scopedChild (c,p) i = some (d,q)) (h : i ≠ j) (u : Pf) :
    scopedChild (c,replace u p i) j = scopedChild (c,p) j := by
  rcases i with _|_|i <;> cases p <;>
    simp only [scopedChild,child,Option.map_some,Option.map_none,Option.some.injEq,
      Option.elim,Prod.mk.injEq,reduceCtorEq] at v <;> try contradiction
  all_goals rcases j with _|_|j <;> first | contradiction | rfl

inductive Apart : Z3Source.Site → Z3Source.Site → Prop where
  | fork {i j : Nat} {a b : Z3Source.Site} (h : i ≠ j) : Apart (i::a) (j::b)
  | deeper {i : Nat} {a b : Z3Source.Site} (h : Apart a b) : Apart (i::a) (i::b)

theorem unaffected {u : Pf} (v : lookupScope ⟨c,p⟩ a = some (d,q))
    (g : infer d u = infer d q) (h : Apart a b) :
    lookupScope ⟨c,put c p a u⟩ b = lookupScope ⟨c,p⟩ b := by
  induction h generalizing c p with
  | fork ne =>
    obtain ⟨e,x,l,_⟩ := descend v
    simp only [put,l,lookupScope,List.foldlM_cons,other l ne]
  | @deeper i a b _ ih =>
    obtain ⟨e,x,l,r⟩ := descend v
    have w := (exchange (fun _ => false) r g).2.1
    have m := (WOEditor.Pivot.congruent (P:=fun _ => false) l w).1
    simp only [put,l]
    exact (cons m b).trans ((ih r).trans (cons l b).symm)

theorem faithful {u t : Pf} (v : lookupScope ⟨c,p⟩ a = some (d,q))
    (g : infer d u = infer d q) (f : infer d t = infer d q)
    (h : put c p a u = put c p a t) : u = t := by
  have e := (exchange (fun _ => false) v g).1
  rw [h,(exchange (fun _ => false) v f).1] at e
  exact (congrArg Prod.snd (Option.some.inj e)).symm

#print axioms unaffected
#print axioms faithful
end StockSponsor.Live.Gentzen.Replug

namespace StockSponsor.Live.Gentzen
open Z3Source
open WOEditor (context)
open WOEditor.Direct (Source)
open StockIndexedSourceScopedRoute (lookupScope)
variable {k : Nat} {i : Input k} {s : Source k}
namespace Slot
variable (l : Slot i s) {p : Pf}
theorem outside (a : infer (context k) p = some (Trial.goal s)) {t : List Nat} (h : Replug.Apart l.site t) :
    lookupScope (l.insert p a).root t = lookupScope i.root t :=
  Replug.unaffected l.located (l.agrees a) h


end Slot
end StockSponsor.Live.Gentzen
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen
open Z3Source
open StockIndexedSourceScopedRoute (lookupScope)
open WOEditor.Direct (Source)
open Splice (before)
variable {k : Nat} {s : Source k} {i : Input k}

namespace Use

def leftSteps : List Fm → List Nat
  | [] => []
  | _::xs => 0::leftSteps xs

def rightSteps : List Fm → List Nat
  | [] => []
  | _::xs => 0::0::rightSteps xs

theorem left_path (c : Ctx) (w : List Fm) (p : Pf) :
    lookupScope ⟨c,before w p⟩ (leftSteps w) = some (c,p) := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ih

theorem right_path (c : Ctx) (w : List Fm) (p : Pf) :
    lookupScope ⟨c,Splice.right w p⟩ (rightSteps w) = some (c,p) := by
  induction w with
  | nil => rfl
  | cons a w ih => exact ih

def path (u : Use s) := 0 :: (leftSteps u.left ++ rightSteps u.right)

theorem premise (u : Use s) :
    lookupScope u.launch.root u.path = some (u.scope,s.proof) :=
  (Replug.app (left_path u.scope u.left (Splice.right u.right s.proof))
    (rightSteps u.right)).trans (right_path ..)

theorem retained (u : Use s) :
    lookupScope u.launch.root [1,0,0] = some (u.scope,u.proof) := rfl

end Use

/-- A direct occurrence needs no added cut. A cut occurrence records
the whole consumer rather than recovering it later from its sequent. -/
inductive Window (i : Input k) where
  | direct (s : Source k) (l : Slot i s)
  | cut (s : Source k) (u : Use s) (a : List Nat)
      (located : lookupScope i.root a = some (u.scope,u.launch.root.original))

namespace Window

def job : Window i → Job k
  | .direct s _ => ⟨s,Use.identity s⟩
  | .cut s u _ _ => ⟨s,u⟩

def slot : (v : Window i) → Slot i v.job.1
  | .direct _ l => l
  | .cut _ u a h => ⟨a ++ u.path,u.scope,u.len,u.real,(Replug.app h _).trans u.premise⟩

def root (u : Use s) : Window u.launch := .cut s u [] rfl

theorem right {u : Use s} {a : List Nat}
    (h : lookupScope i.root a = some (u.scope,u.launch.root.original)) {p : Pf}
    (v : infer (WOEditor.context k) p = some (Trial.goal s)) :
    let l := (Window.cut s u a h).slot
    lookupScope (l.insert p v).root (a ++ [1,0,0]) = some (u.scope,u.proof) := by
  have z : Replug.Apart (a ++ u.path) (a ++ [1,0,0]) := by
    clear h
    induction a with
    | nil => exact .fork (by decide)
    | cons j a ih => exact .deeper ih
  exact ((Window.cut s u a h).slot.outside v z).trans ((Replug.app h _).trans u.retained)

#print axioms Use.premise
#print axioms slot
#print axioms right
end Window
end StockSponsor.Live.Gentzen

set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Window
open Z3Source
open StockIndexedSourceScopedRoute (lookupScope)
open WOEditor.Direct (Source)
variable {k : Nat} {i : Input k} {s : Source k}

def directAt (i : Input k) (a : List Nat) : Option (Window i) := do
  let (c,p) ← lookupScope i.root a
  let t ← WOEditor.Direct.read k p
  if len : c.length = k then
    if real : 0 < c.depth .real then
      if e : lookupScope i.root a = some (c,t.proof) then
        some (.direct t ⟨a,c,len,real,e⟩)
      else none
    else none
  else none

def cutAt (i : Input k) (a : List Nat) : Option (Window i) := do
  let (c,p) ← lookupScope i.root a
  let j ← Job.decode k ⟨c,p⟩
  if e : lookupScope i.root a = some (j.2.scope,j.2.launch.root.original) then
    some (.cut j.1 j.2 a e)
  else none

theorem direct_found (l : Slot i s) : directAt i l.site = some (.direct s l) := by
  unfold directAt
  simp only [bind,Option.bind_some,l.located,WOEditor.Direct.openRead]
  rw [dite_eq_left l.len,dite_eq_left l.real,dite_eq_left True.intro]

theorem cut_found (u : Use s) (a : List Nat)
    (e : lookupScope i.root a = some (u.scope,u.launch.root.original)) :
    cutAt i a = some (.cut s u a e) := by
  have h : Job.decode k ⟨u.scope,u.launch.root.original⟩ = some ⟨s,u⟩ :=
    Job.complete ⟨s,u⟩
  unfold cutAt
  simp only [bind,Option.bind_some,e,h]
  rw [dite_eq_left True.intro]

def choices (i : Input k) (a : List Nat) : List (Window i) :=
  (cutAt i a).toList ++ (directAt i a).toList

def menu (i : Input k) := (Sites.all i.root).flatMap (choices i)

theorem exhaustive (v : Window i) : v ∈ menu i := by
  cases v with
  | direct s l =>
    apply List.mem_flatMap.mpr
    exact ⟨_,Sites.member l.located,by simp [choices,direct_found l]⟩
  | cut s u a e =>
    apply List.mem_flatMap.mpr
    exact ⟨_,Sites.member e,by simp [choices,cut_found u a e]⟩

def select (i : Input k) := (menu i).head?

theorem empty (i : Input k) :
    select i = none ↔ ¬ ∃ s : Source k, Nonempty (Slot i s) := by
  constructor
  · intro h
    rintro ⟨s,⟨l⟩⟩
    have b := exhaustive (.direct s l)
    rw [List.head?_eq_none_iff.mp h] at b
    contradiction
  · intro h
    cases e : select i with
    | none => rfl
    | some z => exact (h ⟨_,⟨z.slot⟩⟩).elim

theorem selected (u : Use s) : select u.launch = some (root u) := by
  obtain ⟨l,e⟩ := Sites.first u.launch.root
  rw [select,menu,e,List.flatMap_cons,choices,cut_found u [] (i:=u.launch) rfl]
  rfl

#print axioms exhaustive
#print axioms empty
#print axioms selected
end StockSponsor.Live.Gentzen.Window

namespace StockSponsor.Live.Gentzen.Window
open Z3Source
open Aperture.Descent (Stream)
open WOEditor.Direct (Source)
open StockIndexedSourceScopedRoute (lookupScope)
variable {k : Nat} {i : Input k}

/-- Exact existing complete source-window selector through the shared
combinator. -/
theorem select_transfer (i : Input k) :
    select i = Physical.Selection.select (Sites.all i.root) (cutAt i) (directAt i) := rfl

/-- Every selected Window computes its original updated enclosing proof. -/
def executeSource (v : Window i) (o : Stream) : Option (Input k) :=
  v.slot.execute o

theorem executedSource (v : Window i) (o : Stream) :
    ∃ r, Receipt.take v.job.1 (Physical.Terminal.runTrace v.job.1 o).terminal = some r ∧
      v.executeSource o = some (v.slot.doneAt r) ∧
      (v.slot.doneAt r).root.context = i.root.context ∧
      (v.slot.doneAt r).sequent = i.sequent ∧
      (v.slot.doneAt r).goal = i.goal ∧
      infer (v.slot.doneAt r).root.context (v.slot.doneAt r).root.original = some i.sequent ∧
      lookupScope (v.slot.doneAt r).root v.slot.site = some (v.slot.scope,Trial.final r) :=
  v.slot.executed o

#print axioms select_transfer
#print axioms executedSource
end StockSponsor.Live.Gentzen.Window

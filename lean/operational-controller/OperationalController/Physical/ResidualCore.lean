import OperationalController.Physical.NormalizerBoard
import OperationalCommon.WOPilot.StockSponsorLiveWOPilotMake
/-! Exact installed-proof receipt recovery and original residual
consumer proof; this connects the two actual guarded normalizations. -/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Trial
open Z3Source StockInferVisitBound
open WOEditor.Direct (Source)
open Aperture.Names (numeral)
open Aperture.Graded (prefixOf)
open Aperture.Descent (Stream)
variable {k x y n : Nat} {s : Source k} {p q : Pf} {o : Stream} {w : List Nat}

def number : NumTm → Nat
  | .succ t => number t + 1
  | _ => 0

theorem num (n : Nat) : number (numeral n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [numeral,number,ih]

abbrev View := List Nat × Option Pf

def read : Pf → View
  | .ctrR (.exR _ _ _ (.exR _ _ (.num x) (.wkR _ _))) => ([number x],none)
  | .ctrR (.exR _ _ _ (.exR _ _ (.num x) (.exR _ _ _ (.andR _ (.andR _ (.wkR _ p)))))) =>
      let v := read p
      (number x::v.1,v.2)
  | .ctrR (.exR _ _ _ (.exR _ _ (.num x) (.exR _ _ (.num y) (.andR _ (.andR _
      (.unfocusR _ (.wkR _ (.wkL _ q)))))))) => ([number x,number y],some q)
  | _ => ([],none)

theorem before (s : Source k) (x : Nat) (w : List Nat) (p : Pf) :
    read (back s x w p) = (w.reverse ++ (read p).1,(read p).2) := by
  induction w generalizing x p with
  | nil => rfl
  | cons i w ih =>
    rw [back,ih]
    have h : read (layer s w.length i x p) = (i::(read p).1,(read p).2) := by
      simp only [layer,both,start,read,num]
    rw [h]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]

theorem partialRead (s : Source k) (x : Nat) (w : List Nat) :
    read (pending s (x::w)) = ((x::w).reverse,none) := by
  rw [pending,before]
  simp only [partialAt,start,read,num,List.reverse_cons]

theorem finalRead (s : Source k) (x y : Nat) (w : List Nat) (q : Pf) :
    read (finish s x y w q) = ((y::x::w).reverse,some q) := by
  rw [finish,before]
  simp only [both,start,close,read,num,List.reverse_cons,List.append_assoc,List.singleton_append]

theorem readFrom {r : Receipt s} (a : r.From o w n q) :
    read (final r) = (prefixOf (n+2) o,some r.ground) := by
  have b : r.tape.reverse = prefixOf (n+2) o := a.same.symm ▸ a.prefixEq
  rw [final,← b,history a,a.a,a.b]
  exact finalRead ..

theorem changed (s : Source k) (x y : Nat) (w : List Nat) (q : Pf) :
    pending s (y::x::w) ≠ finish s x y w q := by
  intro h
  have a := congrArg read h
  rw [partialRead,finalRead] at a
  cases (Prod.mk.inj a).2

theorem branches (s : Source k) (a b : List Nat) {i j : Nat} :
    pending s (i::a) = pending s (j::b) ↔ i = j ∧ a = b := by
  constructor
  · intro h
    have e := congrArg read h
    rw [partialRead,partialRead] at e
    have v := congrArg List.reverse (Prod.mk.inj e).1
    simpa using v
  · rintro ⟨rfl,rfl⟩; rfl

#print axioms branches
#print axioms readFrom
#print axioms changed
end StockSponsor.Live.Gentzen.Trial

set_option autoImplicit false
namespace StockSponsor.Live.Gentzen
open Z3Source
open WOEditor.Direct (Source)
open StockIndexedSourceScopedRoute (lookupScope)
open Aperture.Descent (Stream)
open Aperture.Graded (prefixOf)
variable {k n : Nat} {i : Input k} {s : Source k}
  {q : Pf} {o : Stream} {w : List Nat} {r : Receipt s}

namespace Receipt

def parse (s : Source k) (l : List Nat) (u : Option Pf) : Option (Receipt s) :=
  match l,u with
  | y::x::past,some p => validate s l past.length x y p
  | _,_ => none

def read (s : Source k) (p : Pf) : Option (Receipt s) := do
  let z := Trial.read p
  let a ← parse s z.1.reverse z.2
  if Trial.final a = p then some a else none

theorem authenticated {p : Pf} (h : read s p = some r) : Trial.final r = p := by
  obtain ⟨t,_,u⟩ := Option.bind_eq_some_iff.mp h
  split at u
  · cases u; assumption
  · contradiction

theorem own (r : Receipt s) :
    validate s r.tape r.index r.x r.y r.ground = some r := by
  rw [validate,dite_eq_left r.left,dite_eq_left r.right,dite_eq_left r.checked]

theorem parse_from (a : r.From o w n q) : parse s r.tape (some r.ground) = some r := by
  conv => lhs; rw [Trial.history a,parse]
  rw [List.length_reverse,card]
  have b := own r
  rw [Trial.history a,a.index,a.a,a.b] at b
  exact b

theorem final (a : r.From o w n q) : read s (Trial.final r) = some r := by
  have v : (prefixOf (n+2) o).reverse = r.tape := by
    rw [a.same,←a.prefixEq,List.reverse_reverse]
  simp only [read,Trial.readFrom a,v,parse_from a,bind,Option.bind_some,↓reduceIte]

theorem pending (s : Source k) (x : Nat) (w : List Nat) :
    read s (Trial.pending s (x::w)) = none := by
  cases w <;> simp only [read,Trial.partialRead,List.reverse_reverse,parse,bind,Option.bind_none]

end Receipt

namespace Slot

def ticket (l : Slot i s) (j : Input k) : Option (Receipt s) := do
  let (c,p) ← lookupScope j.root l.site
  if c = l.scope then Receipt.read s p else none

theorem certified (l : Slot i s) {j : Input k} (h : l.ticket j = some r) :
    lookupScope j.root l.site = some (l.scope,Trial.final r) := by
  obtain ⟨⟨c,p⟩,v,a⟩ := Option.bind_eq_some_iff.mp h
  change (if c = l.scope then Receipt.read s p else none) = _ at a
  split at a
  · rw [Receipt.authenticated a,← ‹c = l.scope›]
    exact v
  · contradiction

theorem load (l : Slot i s) (a : r.From o w n q) : l.ticket (l.doneAt r) = some r := by
  rw [ticket,doneAt,l.inside (Trial.sealed r)]
  simp only [bind,Option.bind_some,↓reduceIte,Receipt.final a]

theorem waiting (l : Slot i s) (x : Nat) (w : List Nat) :
    l.ticket (l.live (x::w)) = none := by
  rw [ticket,live,l.inside (Trial.accepted s _)]
  simp only [bind,Option.bind_some,↓reduceIte,Receipt.pending]

#print axioms certified
#print axioms load
#print axioms waiting
end Slot
end StockSponsor.Live.Gentzen

namespace StockSponsor.Live.Gentzen
open Z3Source RichGentzen
open WOEditor (context entry negated Cursor)
open WOEditor.Direct (Source)
open WOEditor.Dialogue (History Facts snapshot)
open WOEditor.Fibres.Motor.Pilot (finishList assembled)
variable {k : Nat} {s : Source k}
namespace Input
def openInput (s : Source k) : Input k where
  level := s.level
  root := ⟨context k,s.proof⟩
  len := by simp [context,Ctx.push_length,Ctx.empty]
  sequent := Cursor.goal s.code .start
  ok := s.checked


end Input
namespace Use
def boundary (u : Use s) (H : History) := translate u.scope (u.target (Facts H))


variable (u : Use s)
def discharge {H : History} {n x y : Nat} (l : (n,x) ∈ H) (r : (n+1,y) ∈ H) (q : Pf)
    (e : infer (Ctx.empty k) q = some ⟨[],[negated s.code x y]⟩) : Input k :=
  ⟨s.level,⟨u.scope,u.attach (Facts H) (finishList s.code (Facts H) n x y q)⟩,u.len,
    u.target (Facts H),
    u.accepts (assembled s.level (WOEditor.Fibres.Motor.Pilot.Display.facts H) l r e)⟩


end Use
namespace Receipt
def input (u : Use s) (r : Receipt s) : Input k :=
  u.discharge r.left r.right r.ground r.checked

theorem audited (u : Use s) (r : Receipt s) :
    (input u r).result.audit k (u.boundary (ledger r.tape)) = true :=
  (input u r).audited


end Receipt
end StockSponsor.Live.Gentzen
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen
open Z3Source
open WOEditor.Direct (Source)
open WOEditor.Dialogue (Facts)
open WOEditor.Fibres.Motor.Pilot (finishList assembled)
open StockIndexedSourceScopedRoute (lookupScope)
open Aperture.Descent (Stream)
variable {k n : Nat} {s : Source k} {i : Input k} {o : Stream}
  {w : List Nat} {q : Pf}

namespace Receipt

/-- At a direct premise there is no consumer cut in the source. -/
def direct (r : Receipt s) : Input k :=
  ⟨s.level,⟨WOEditor.context k,finishList s.code (Facts (ledger r.tape))
    r.index r.x r.y r.ground⟩,(Input.openInput s).len,
    ⟨Facts (ledger r.tape),[WOEditor.output s.code]⟩,
    assembled s.level (WOEditor.Fibres.Motor.Pilot.Display.facts _)
      r.left r.right r.checked⟩

end Receipt

namespace Window

def residual : (v : Window i) → Receipt v.job.1 → Input k
  | .direct _ _, r => r.direct
  | .cut _ u _ _, r => r.input u

def present (v : Window i) (j : Input k) : Bool :=
  match v with
  | .direct .. => true
  | .cut _ u a _ => decide (lookupScope j.root (a++[1,0,0]) = some (u.scope,u.proof))

def recover (v : Window i) (j : Input k) : Option (Input k) := do
  if v.present j then
    let r ← v.slot.ticket j
    some (v.residual r)
  else none

theorem rightSeen (v : Window i) (r : Receipt v.job.1) :
    v.present (v.slot.doneAt r) = true := by
  cases v with
  | direct => rfl
  | cut s u a h => exact decide_eq_true (right h (Trial.sealed r))

theorem printed (v : Window i) {r : Receipt v.job.1} (b : r.From o w n q) :
    v.recover (v.slot.doneAt r) = some (v.residual r) := by
  simp only [recover,rightSeen,↓reduceIte,v.slot.load b,bind,Option.bind_some]

theorem sound (v : Window i) {j b : Input k} (h : v.recover j = some b) :
    v.present j = true ∧ ∃ r : Receipt v.job.1, b = v.residual r ∧
    lookupScope j.root v.slot.site = some (v.slot.scope,Trial.final r) := by
  unfold recover at h
  split at h
  · obtain ⟨r,g,t⟩ := Option.bind_eq_some_iff.mp h
    exact ⟨by assumption,r,(Option.some.inj t).symm,v.slot.certified g⟩
  · contradiction

theorem goal (v : Window i) (r : Receipt v.job.1) :
    (v.residual r).goal = v.job.2.boundary (ledger r.tape) := by
  cases v <;> rfl

theorem audited (v : Window i) {r : Receipt v.job.1} (b : r.From o w n q) :
    (v.residual r).result.audit k (v.job.2.boundary (sample o (n+2))) = true := by
  rw [← b.seenAll,← v.goal r]
  exact (v.residual r).audited

#print axioms recover
#print axioms printed
#print axioms sound
#print axioms audited
end Window
end StockSponsor.Live.Gentzen

import GuardedSequentEditor.Draft.Forms
set_option autoImplicit false
set_option warningAsError true
namespace StockSponsor.Live
open RichGentzen RichGentzen.Signed StockIndexedCutTree
open RichGentzen.Internal (opened)
variable {k : Nat} {C F D : Frame}
variable {H G : Frame → Type}
abbrev Address := List Bool
abbrev Site (H : Frame → Type) := Address × Sigma H

namespace Draft

def todo {C : Frame} : Draft k H C → List (Sigma H)
  | .port x => [⟨_,x⟩]
  | .leaf _ => []
  | .wrap _ p => p.todo
  | .fork _ p q => p.todo ++ q.todo

def localAt {C : Frame} : Draft k H C → Address → Option (Sigma H)
  | .port x,[] => some ⟨_,x⟩
  | .wrap _ p,false::i | .fork _ p _,false::i => p.localAt i
  | .fork _ _ q,true::i => q.localAt i
  | _,_ => none

def used {C : Frame} : Draft k H C → Address → Prop
  | .port _,_ => False
  | _,[] => True
  | .wrap _ p,false::i | .fork _ p _,false::i => p.used i
  | .fork _ _ q,true::i => q.used i
  | _,_ => False

def mark (b : Bool) (z : Site H) : Site H := (b::z.1,z.2)

def first {C : Frame} : Draft k H C → Option (Site H)
  | .port x => some ([],⟨_,x⟩)
  | .leaf _ => none
  | .wrap _ p => p.first.map (mark false)
  | .fork _ p q =>
    match p.first with
    | some z => some (mark false z)
    | none => q.first.map (mark true)

def put {C : Frame} (f : ∀ {D : Frame}, H D → Draft k H D) : Draft k H C → Address → Draft k H C
  | .port x,[] => f x
  | .wrap l p,false::i => .wrap l (p.put f i)
  | .fork t p q,false::i => .fork t (p.put f i) q
  | .fork t p q,true::i => .fork t p (q.put f i)
  | p,_ => p

theorem closed (p : Draft k H C) : p.first = none ↔ p.todo = [] := by
  induction p with
  | port | leaf => simp [first,todo]
  | wrap _ _ ih => simp [first,todo,ih]
  | fork _ p q ih jh =>
    rw [first,todo,List.append_eq_nil_iff,← ih,← jh]
    cases p.first <;> simp

/-- The printer cannot be used at an outstanding leaf. -/
def finish {C : Frame} (p : Draft k H C) (w : typed k (bracket C)) (h : p.todo = []) :
    {t : Tree // t.check k (bracket C) = true} :=
  match p with
  | .port _ => False.elim (by contradiction)
  | .leaf c => ⟨c.plug,c.check w⟩
  | .wrap l p =>
    let u := p.finish (l.down w) h
    ⟨l.plug u.val,l.check u.property⟩
  | .fork t p q =>
    let l := p.finish (t.down w).1 (List.append_eq_nil_iff.mp h).1
    let r := q.finish (t.down w).2 (List.append_eq_nil_iff.mp h).2
    ⟨t.plug l.val r.val,t.check l.property r.property⟩
termination_by structural p

theorem tagged (p : Draft k H C) (i : Address) {x : Sigma H}
    (h : p.first = some (i,x)) : p.localAt i = some x ∧ ¬p.used i := by
  induction p generalizing i with
  | port => cases h; exact ⟨rfl,id⟩
  | leaf => contradiction
  | wrap l p ih =>
    rw [first,Option.map_eq_some_iff] at h
    obtain ⟨⟨j,y⟩,h,r⟩ := h
    cases r
    exact ih j h
  | fork t p q ih jh =>
    rw [first] at h
    cases e : p.first with
    | some z =>
      rcases z with ⟨j,y⟩
      rw [e] at h
      cases h
      exact ih j e
    | none =>
      rw [e] at h
      obtain ⟨⟨j,y⟩,right,r⟩ := Option.map_eq_some_iff.mp h
      cases r
      exact jh j right

theorem stable (f : ∀ {D : Frame}, H D → Draft k H D) (p : Draft k H C)
    (i j : Address) (h : p.used j) : (p.put f i).used j := by
  induction p generalizing i j with
  | port => contradiction
  | leaf => exact h
  | wrap l p ih =>
    cases i with
    | nil => exact h
    | cons a i =>
      cases a
      · cases j with
        | nil => trivial
        | cons b j => cases b; exact ih i j h; contradiction
      · exact h
  | fork t p q ih jh =>
    cases i with
    | nil => exact h
    | cons a i =>
      cases j with
      | nil => cases a <;> trivial
      | cons b j =>
        cases a <;> cases b
        · exact ih i j h
        · exact h
        · exact h
        · exact jh i j h

theorem consumes (f : ∀ {D : Frame}, H D → Draft k H D)
    (moves : ∀ {D} (x : H D), (f x).used []) (p : Draft k H C)
    (i : Address) {x : Sigma H} (h : p.localAt i = some x) : (p.put f i).used i := by
  induction p generalizing i with
  | port x => cases i <;> first | exact moves x | contradiction
  | leaf => cases i <;> contradiction
  | wrap l p ih =>
    cases i with
    | nil => contradiction
    | cons a i => cases a; exact ih i h; contradiction
  | fork t p q ih jh =>
    cases i with
    | nil => contradiction
    | cons a i => cases a; exact ih i h; exact jh i h

end Draft

#print axioms Draft.finish
#print axioms Draft.tagged
#print axioms Draft.stable
#print axioms Draft.consumes

end StockSponsor.Live

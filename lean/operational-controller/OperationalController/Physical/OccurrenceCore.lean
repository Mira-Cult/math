import OperationalController.Physical.TerminalTrace
import OperationalController.Physical.Selection
import OperationalCommon.WOPatch.StockSponsorLiveWOPatch
import OperationalCommon.WORoom.StockSponsorLiveWORoom
/-! Exact historical scoped replacement and occurrence scan, separated from the
runtime normalization and cut-consumer generator. -/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Replug
open Z3Source
open StockIndexedSourceScopedRoute (child scopedChild lookupScope)
open StockInferVisitBound (nodes)
open WOEditor.Pivot (replace count congruent)

variable {c d : Ctx} {p q u : Pf} {a b : Z3Source.Site} {i j : Nat}

def put (c : Ctx) (p : Pf) (a : Z3Source.Site) (u : Pf) : Pf :=
  match a with
  | [] => u
  | i::w => match scopedChild (c,p) i with
    | none => p
    | some (d,q) => replace (put d q w u) p i

theorem app (h : lookupScope ⟨c,p⟩ a = some (d,q)) (b : Z3Source.Site) :
    lookupScope ⟨c,p⟩ (a++b) = lookupScope ⟨d,q⟩ b := by
  unfold lookupScope at *
  rw [List.foldlM_append,h]
  rfl

theorem cons (h : scopedChild (c,p) i = some (d,q)) (a : Z3Source.Site) :
    lookupScope ⟨c,p⟩ (i::a) = lookupScope ⟨d,q⟩ a := by
  unfold lookupScope
  rw [List.foldlM_cons,h]
  rfl

theorem descend (h : lookupScope ⟨c,p⟩ (i::a) = some (d,q)) :
    ∃ e x, scopedChild (c,p) i = some (e,x) ∧ lookupScope ⟨e,x⟩ a = some (d,q) := by
  cases v : scopedChild (c,p) i with
  | none => simp [lookupScope,List.foldlM_cons,v] at h
  | some z =>
    obtain ⟨e,x⟩ := z
    exact ⟨e,x,rfl,(cons v _).symm.trans h⟩

theorem exchange (P : Fm → Bool) (h : lookupScope ⟨c,p⟩ a = some (d,q))
    (g : infer d u = infer d q) :
    lookupScope ⟨c,put c p a u⟩ a = some (d,u) ∧
    infer c (put c p a u) = infer c p ∧
    nodes (put c p a u) + nodes q = nodes p + nodes u ∧
    count P (put c p a u) + count P q = count P p + count P u := by
  induction a generalizing c p with
  | nil =>
    cases Option.some.inj (show some (c,p) = some (d,q) from h)
    exact ⟨rfl,g,Nat.add_comm ..,Nat.add_comm ..⟩
  | cons i a ih =>
    obtain ⟨e,x,v,r⟩ := descend h
    obtain ⟨l,j,n,b⟩ := ih r
    obtain ⟨u',w,t,z⟩ := congruent (P:=P) v j
    simp only [put,v]
    exact ⟨(cons u' a).trans l,w,by omega,by omega⟩

theorem own (v : scopedChild (c,p) i = some (d,q)) : replace q p i = p := by
  rcases i with _|_|i <;> cases p <;>
    simp only [scopedChild,child,Option.map_some,Option.map_none,Option.some.injEq,
      Option.elim,Prod.mk.injEq,reduceCtorEq] at v <;> try contradiction
  all_goals obtain ⟨rfl,rfl⟩ := v; rfl

theorem original (h : lookupScope ⟨c,p⟩ a = some (d,q)) : put c p a q = p := by
  induction a generalizing c p with
  | nil => cases Option.some.inj (show some (c,p) = some (d,q) from h); rfl
  | cons i a ih =>
    obtain ⟨e,x,v,r⟩ := descend h
    simp only [put,v,ih r,own v]

#print axioms exchange
#print axioms original
end StockSponsor.Live.Gentzen.Replug

set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Sites
open Z3Source
open StockTheoryLeafEnvelope (Root)
open StockIndexedSourceScopedRoute (scopedChild child lookupScope)
open StockInferVisitBound (nodes positive)
variable {c d : Ctx} {p q : Pf} {a : List Nat} {i m : Nat}

def under (f : Ctx → Pf → List (List Nat)) (c : Ctx) (p : Pf) (i : Nat) :=
  match scopedChild (c,p) i with
  | none => []
  | some (d,q) => (f d q).map (List.cons i)

def scan : Nat → Ctx → Pf → List (List Nat)
  | 0, _, _ => []
  | n+1, c, p => [] :: (under (scan n) c p 0 ++ under (scan n) c p 1)

theorem step (v : scopedChild (c,p) i = some (d,q)) :
    (i = 0 ∨ i = 1) ∧ nodes q < nodes p := by
  rcases i with _|_|i <;> cases p <;>
    simp only [scopedChild,child,Option.map_some,Option.map_none,Option.some.injEq,
      Option.elim,Prod.mk.injEq,reduceCtorEq] at v <;> try contradiction
  all_goals
    obtain ⟨rfl,rfl⟩ := v
    refine ⟨by first | exact .inl rfl | exact .inr rfl,?_⟩
    simp only [nodes]; omega

theorem beneath (f : Ctx → Pf → List (List Nat)) (v : scopedChild (c,p) i = some (d,q))
    (h : a ∈ f d q) :
    i::a ∈ under f c p 0 ++ under f c p 1 := by
  have e : i::a ∈ under f c p i := by
    rw [under,v]
    exact List.mem_map_of_mem h
  rcases (step v).1 with rfl|rfl
  · exact List.mem_append_left _ e
  · exact List.mem_append_right _ e

theorem complete (b : nodes p ≤ m) (h : lookupScope ⟨c,p⟩ a = some (d,q)) :
    a ∈ scan m c p := by
  induction a generalizing c p m with
  | nil =>
    have w := positive p
    cases m with
    | zero => omega
    | succ m => rw [scan]; exact List.mem_cons_self
  | cons i a ih =>
    obtain ⟨e,x,r,w⟩ := Replug.descend h
    have d' := (step r).2
    cases m with
    | zero => omega
    | succ m =>
      rw [scan]
      exact List.mem_cons_of_mem _ (beneath _ r (ih (by omega) w))

def all (r : Root) := scan (nodes r.original) r.context r.original

theorem first (r : Root) : ∃ l, all r = []::l := by
  have e := positive r.original
  unfold all
  cases h : nodes r.original with
  | zero => omega
  | succ m => exact ⟨_,rfl⟩

theorem member {r : Root} (h : lookupScope r a = some (d,q)) : a ∈ all r :=
  complete (Nat.le_refl _) h

#print axioms member
#print axioms first
end StockSponsor.Live.Gentzen.Sites

namespace StockSponsor.Live.Gentzen
open Z3Source
open Z3Source.Diagram.Ren (Sound idMap)
open WOEditor (context)
open WOEditor.Direct (Source)
open StockIndexedSourceScopedRoute (lookupScope)
variable {k : Nat} {i : Input k} {s : Source k}
namespace Use
theorem space {c : Ctx} (len : c.length = k) (r : 0 < c.depth .real) :
    Sound (context k) c idMap := by
  refine ⟨by simp [len,context,Ctx.push_length,Ctx.empty],?_⟩
  intro t h i a
  change ((Ctx.empty k).push .real).allows t = true at h
  rw [Ctx.allows_push] at h
  rw [context,Diagram.depth h] at a
  have d : (Ctx.empty k).depth t = 0 := by
    simp [Ctx.depth,Ctx.empty,List.getD,List.getElem?_replicate]
    split <;> rfl
  rw [d] at a
  by_cases e : t = .real
  · subst t
    simp [under] at a
    exact a ▸ r
  · simp [under,e] at a


end Use
structure Slot (i : Input k) (s : Source k) where
  site : List Nat
  scope : Ctx
  len : scope.length = k
  real : 0 < scope.depth .real
  located : lookupScope i.root site = some (scope,s.proof)

namespace Slot
variable (l : Slot i s) {p q : Pf}

theorem agrees (l : Slot i s) (a : infer (context k) p = some (WOEditor.Cursor.goal s.code .start)) :
    infer l.scope p = infer l.scope s.proof :=
  (WOEditor.Room.grow (Use.space l.len l.real) a).trans
    (WOEditor.Room.grow (Use.space l.len l.real) s.checked).symm

def insert (l : Slot i s) (p : Pf) (a : infer (context k) p = some (WOEditor.Cursor.goal s.code .start)) : Input k :=
  ⟨i.level,⟨i.root.context,Replug.put i.root.context i.root.original l.site p⟩,
    i.len,i.sequent,((Replug.exchange (fun _ => true) l.located (l.agrees a)).2.1.trans i.ok)⟩

theorem inside (a : infer (context k) p = some (WOEditor.Cursor.goal s.code .start)) :
    lookupScope (l.insert p a).root l.site = some (l.scope,p) :=
  (Replug.exchange (fun _ => true) l.located (l.agrees a)).1


end Slot

/-- Same direct-occurrence decoder as Window.directAt, but exposes only
the direct case of that sum. Cut consumers are not recognized here. -/
def directSlotAt (i : Input k) (a : List Nat) : Option (Σ s : Source k, Slot i s) := do
  let (c,p) ← lookupScope i.root a
  let t ← WOEditor.Direct.read k p
  if len : c.length = k then
    if real : 0 < c.depth .real then
      if e : lookupScope i.root a = some (c,t.proof) then
        some ⟨t,⟨a,c,len,real,e⟩⟩
      else none
    else none
  else none

theorem directSlot_found (l : Slot i s) : directSlotAt i l.site = some ⟨s,l⟩ := by
  unfold directSlotAt
  simp only [bind,Option.bind_some,l.located,WOEditor.Direct.openRead]
  rw [dite_eq_left l.len,dite_eq_left l.real,dite_eq_left True.intro]

#print axioms Slot.insert
#print axioms directSlot_found
end StockSponsor.Live.Gentzen

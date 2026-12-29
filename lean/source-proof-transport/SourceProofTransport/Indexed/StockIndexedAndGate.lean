import GuardedSequentEditor.Interaction.IndexedFull
import GuardedSequent.Normalize.DirectNormalizer

/-! A small new proof-machine gate for an actual indexed AndT(A,A).
A suspended proof producer mints a receipt only when tick executes it.
The operator is not an old Stock or Native observer. -/
namespace StockIndexedCutTree.AndGate

open RichGentzen RichGentzen.Internal RichGentzen.Signed
open StockIndexedCutTree (Row Role Frame Read ThinMap bracket)
open StockIndexedCutTree.Full (ITree)

structure Reindex (C D : Frame) where
  index : Nat → Nat
  hit : ∀ i cell, C[i]? = some cell → D[index i]? = some cell

def Reindex.read {C D : Frame} (m : Reindex C D) {r s} (d : Read C r s) : Read D r s :=
  ⟨m.index d.slot,m.hit _ _ d.hit⟩

def Reindex.thin {C D F : Frame} (m : Reindex C D) : ThinMap C F → ThinMap D F
  | .nil => .nil
  | .cons d t => .cons (m.read d) (m.thin t)

def parentIndex {C D : Frame} : ThinMap C D → Nat → Option Nat
  | .nil,_ => none
  | .cons h _,0 => some h.slot
  | .cons _ hs,i+1 => parentIndex hs i

theorem parentExact {C D : Frame} (t : ThinMap C D) (i : Nat) (x : Row)
    (h : D[i]? = some x) :
    ∃ n, parentIndex t i = some n ∧ C[n]? = some x := by
  induction t generalizing i with
  | nil => simp at h
  | cons p rest ih =>
    cases i with
    | zero =>
      have eq : _ = x := Option.some.inj h
      exact ⟨p.slot,rfl,eq ▸ p.hit⟩
    | succ i =>
      obtain ⟨n,hn,he⟩ := ih i (by simpa using h)
      exact ⟨n,hn,he⟩

def readParent {C D : Frame} (t : ThinMap C D) {r s} (d : Read D r s) : Read C r s :=
  match e : parentIndex t d.slot with
  | none => False.elim (by
    obtain ⟨_,p,_⟩ := parentExact t d.slot ⟨r,s⟩ d.hit
    simp [e] at p)
  | some n => ⟨n,by
    obtain ⟨i,p,h⟩ := parentExact t d.slot ⟨r,s⟩ d.hit
    have eq := Option.some.inj (e.symm.trans p)
    exact eq ▸ h⟩

theorem readParent_index {C D : Frame} (t : ThinMap C D) {r s} (d : Read D r s) :
    parentIndex t d.slot = some (readParent t d).slot := by
  unfold readParent
  split
  · contradiction
  · assumption

theorem parentIndex_commutes {C D F : Frame} (m : Reindex C D) (t : ThinMap C F) (i : Nat) :
    parentIndex (m.thin t) i = (parentIndex t i).map m.index := by
  induction t generalizing i with
  | nil => rfl
  | cons h rest ih => cases i <;> simp [Reindex.thin,parentIndex,Reindex.read,ih]

theorem read_ext {C : Frame} {r : Role} {s : Signed} (a b : Read C r s)
    (h : a.slot = b.slot) : a = b := by
  cases a with
  | mk i hi =>
    cases b with
    | mk j hj =>
      change i = j at h
      subst j
      rfl

theorem readParent_commutes {C D F : Frame} (m : Reindex C D) (t : ThinMap C F)
    {r s} (d : Read F r s) : readParent (m.thin t) d = m.read (readParent t d) := by
  have a := readParent_index (m.thin t) d
  rw [parentIndex_commutes,readParent_index] at a
  have slots : (readParent (m.thin t) d).slot = (m.read (readParent t d)).slot :=
    (Option.some.inj a).symm
  exact read_ext _ _ slots

def switch : Nat → Nat
  | 0 => 1
  | 1 => 0
  | n+2 => n+2

def swapFirst (a b : Row) (C : Frame) : Reindex (a::b::C) (b::a::C) where
  index := switch
  hit := by
    intro i cell h
    cases i with
    | zero => simpa [switch] using h
    | succ i =>
      cases i with
      | zero => simpa [switch] using h
      | succ n => simpa [switch] using h

structure Pick (C : Frame) where
  role : Role
  atom : E
  selection : Read C role (pos atom)

def Pick.rehost {C D : Frame} (m : Reindex C D) (w : Pick C) : Pick D :=
  ⟨w.role,w.atom,m.read w.selection⟩

/-- Focused input fragment: a positive atomic read, optionally reached
through actual Thin nodes. It does not search by formula. -/
def focusedRead {k : Nat} {C : Frame} : ITree k C → Option (Pick C)
  | @ITree.ident _ _ r _ x y h _ => some ⟨r,.ap x y,h⟩
  | .thin map t =>
    (focusedRead t).map fun q => ⟨q.role,q.atom,readParent map q.selection⟩
  | _ => none

abbrev SitePick := Σ C : Frame, Pick C

def enterAnd {k : Nat} {C : Frame} : ITree k C → Option SitePick
  | @ITree.andT _ _ _ a b l r _ t => do
    let q ← focusedRead t
    if (q.role = l ∧ q.selection.slot = 0) ∨ (q.role = r ∧ q.selection.slot = 1)
    then some ⟨⟨l,pos a⟩::⟨r,pos b⟩::C,q⟩
    else none
  | _ => none

def transpose {C : Frame} (w : Pick C) : Option SitePick :=
  match C with
  | a::b::t => some ⟨b::a::t,w.rehost (swapFirst a b t)⟩
  | _ => none

structure Producer (k : Nat) (B : Br) where
  source : Role
  claim : E
  conclusion : neg claim ∈ B
  original : CutTree
  checked : original.audit k B = true

structure Receipt (k : Nat) (B : Br) where
  birth : Nat
  producer : Producer k B
  body : Tree
  actual : body = Direct.normalize producer.checked

theorem Receipt.audited {k B} (r : Receipt k B) : r.body.audit k B = true := by
  rw [r.actual]
  exact Direct.accepted r.producer.checked

inductive Event where
  | emitted (source : Role) (birth : Nat)
  | selected (source : Role) (slot birth : Nat)
  deriving BEq, DecidableEq, Repr

structure State (k : Nat) (B : Br) where
  pending : List (Producer k B)
  receipts : List (Receipt k B)
  next : Nat
  spent : Bool
  events : List Event

def launch {k B} (p : List (Producer k B)) : State k B := ⟨p,[],0,false,[]⟩

/-- Actual producer step. Its own checked proof is normalized here and
its stored result is linked by equality to that exact normalization. -/
def tick {k B} (s : State k B) : Option (State k B) :=
  match s.pending with
  | [] => none
  | p::ps =>
    let r : Receipt k B := ⟨s.next,p,Direct.normalize p.checked,rfl⟩
    some ⟨ps,s.receipts++[r],s.next+1,s.spent,s.events++[.emitted p.source r.birth]⟩

/-- The table exposes only IDs of stored actual emissions, not untrusted
proof trees or an asserted source tag. Refusal yields no successor state. -/
def selectReceipt {k B C} (s : State k B) (w : Pick C) (table : List Nat) :
    Option (Receipt k B) := do
  if s.spent || !s.pending.isEmpty then none else
    let n ← table[w.selection.slot]?
    let r ← s.receipts.find? (fun q => q.birth == n)
    if r.producer.source = w.role ∧ r.producer.claim = w.atom then some r else none

theorem selectReceipt_exact {k B C} {s : State k B} {w : Pick C} {table : List Nat}
    {r : Receipt k B} (h : selectReceipt s w table = some r) :
    r ∈ s.receipts ∧ table[w.selection.slot]? = some r.birth ∧
      r.producer.source = w.role ∧ r.producer.claim = w.atom := by
  unfold selectReceipt at h
  split at h
  · contradiction
  · cases ht : table[w.selection.slot]? with
    | none => simp [ht] at h
    | some n =>
      cases he : s.receipts.find? (fun q => q.birth == n) with
      | none => simp [ht,he] at h
      | some q =>
        by_cases hs : q.producer.source = w.role ∧ q.producer.claim = w.atom
        · have hr : q = r := by simpa [ht,he,hs] using h
          subst r
          have birth : q.birth = n := by simpa using (List.find?_some he)
          exact ⟨List.mem_of_find?_eq_some he,by simp [birth],hs⟩
        · simp [ht,he,hs] at h

def demand {k B C} (s : State k B) (w : Pick C) (table : List Nat) :
    Option (State k B × Receipt k B) :=
  (selectReceipt s w table).map fun r =>
    ({s with spent := true, events := s.events++[.selected w.role w.selection.slot r.birth]},r)

/-- A coherent rehost can change the recorded physical slot, but cannot
change the selected receipt. No equality of receipt bodies is needed. -/
theorem sameReceiptRehost {k B C D} (s : State k B) (w : Pick C) (m : Reindex C D)
    (old new : List Nat) (transported : new[m.index w.selection.slot]? = old[w.selection.slot]?) :
    selectReceipt s (w.rehost m) new = selectReceipt s w old := by
  unfold selectReceipt Pick.rehost Reindex.read
  dsimp only
  rw [transported]

theorem demandReceiptRehost {k B C D} (s : State k B) (w : Pick C) (m : Reindex C D)
    (old new : List Nat) (transported : new[m.index w.selection.slot]? = old[w.selection.slot]?) :
    (demand s (w.rehost m) new).map Prod.snd = (demand s w old).map Prod.snd := by
  simp [demand,Option.map_map,Function.comp_def,sameReceiptRehost s w m old new transported]

namespace Smoke

open StockIndexedCutTree.Smoke (head atom)

def l : Role := ⟨[0],[]⟩
def r : Role := ⟨[1],[]⟩
def pair : Role := ⟨[2],[]⟩
def bot : Role := ⟨[3],[]⟩
def other : Role := ⟨[4],[]⟩
def goal : Role := ⟨[5],[]⟩
def A : E := atom
def roof : Br := [pos .bot,pos A,neg A]

def leftProducer : Producer 2 roof :=
  ⟨l,A,by decide,.bot,by decide⟩
def rightProducer : Producer 2 roof :=
  ⟨r,A,by decide,.clash head .zero,by decide⟩

def ambient : Frame := [⟨pair,pos (.conj A A)⟩,⟨bot,pos .bot⟩,⟨other,pos A⟩,⟨goal,neg A⟩]
def opened : Frame := ⟨l,pos A⟩::⟨r,pos A⟩::ambient
def bodyFrame : Frame := [⟨r,pos A⟩,⟨goal,neg A⟩]
def bodyThin : ThinMap opened bodyFrame :=
  .cons (r := r) ⟨1,rfl⟩ (.cons (r := goal) ⟨5,rfl⟩ .nil)
def sourceAnd : ITree 2 ambient :=
  .andT A A l r (r := pair) ⟨0,rfl⟩
    (.thin bodyThin (.ident head .zero (r := r) (n := goal) ⟨0,rfl⟩ ⟨1,rfl⟩))

example : sourceAnd.erase.audit 2 (bracket ambient) = true := by decide
example : ((enterAnd sourceAnd).map (fun s => (s.2.role,s.2.selection.slot))) = some (r,1) := by decide
example : parentIndex (Reindex.thin (swapFirst ⟨l,pos A⟩ ⟨r,pos A⟩ ambient) bodyThin) 0 = some 0 := by decide

def ready : Option (State 2 roof) :=
  (tick (launch [leftProducer,rightProducer])).bind tick

def run (coherent donorOnly : Bool) : Option (State 2 roof × Receipt 2 roof) := do
  let s ← ready
  let s' ← enterAnd sourceAnd
  let t ← if coherent then transpose s'.2 else some s'
  let seats := if coherent || donorOnly then [1,0] else [0,1]
  demand s t.2 seats

def projection (x : Option (State 2 roof × Receipt 2 roof)) : Option (Role × Nat × List Event) :=
  x.map fun (s,r') => (r'.producer.source,r'.birth,s.events)

theorem rightSelected :
    projection (run false false) = some (r,1,[.emitted l 0,.emitted r 1,.selected r 1 1]) := by decide
theorem permutationKeepsRight :
    projection (run true false) = some (r,1,[.emitted l 0,.emitted r 1,.selected r 0 1]) := by decide
theorem donorsOnlyRefused : (run false true).isNone = true := by decide

def reuseRefused : Bool := Id.run do
  let some (s,_) := run false false | return false
  let some p := enterAnd sourceAnd | return false
  return (demand s p.2 [0,1]).isNone

example : reuseRefused = true := by decide

#eval (show IO Unit from do
  let some s := ready | throw <| IO.userError "pair did not emit"
  let [x,y] := s.receipts | throw <| IO.userError "incorrect emission count"
  let (.bot,.clash _ _) := (x.body,y.body) | throw <| IO.userError "did not run both real producers"
  unless x.body.audit 2 roof && y.body.audit 2 roof && (run false true).isNone && reuseRefused do
    throw <| IO.userError "receipt audit/refusal"
  IO.println s!"ordinary: {repr (projection (run false false))}"
  IO.println s!"coherent swap: {repr (projection (run true false))}"
  IO.println "donor-only swap and repeated spend refused")

end Smoke

#print axioms readParent_commutes
#print axioms Receipt.audited
#print axioms selectReceipt_exact
#print axioms demandReceiptRehost
#print axioms Smoke.rightSelected
#print axioms Smoke.permutationKeepsRight
#print axioms Smoke.donorsOnlyRefused
end StockIndexedCutTree.AndGate


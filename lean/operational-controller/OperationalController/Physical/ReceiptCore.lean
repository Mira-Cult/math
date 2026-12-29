import OperationalController.Physical.OccurrenceCore
/-! Actual terminal receipt decoding, independent of the later proof
normalizer and consumer-specific continuation. -/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen
open Z3Source
open WOEditor (negated)
open WOEditor.Direct (Source)
open WOEditor.Direct.Terminal (Result installed)
open Aperture.Descent (Stream)
open Aperture.Graded (prefixOf)
open Aperture.Bridge (PR test)
variable {k i x n m l : Nat} {s : Source k} {o : Stream}
def ledger : List Nat → List (Nat × Nat)
  | [] => []
  | z::l => (l.length,z) :: ledger l

def sample (o : Stream) (m : Nat) := ledger (prefixOf m o).reverse

theorem card (m : Nat) (o : Stream) : (prefixOf m o).length = m := by
  induction m with
  | zero => rfl
  | succ _ ih => rw [WOEditor.Machine.snoc,List.length_append,ih]; rfl

theorem sample_succ (o : Stream) (m : Nat) :
    sample o (m+1) = (m,o m) :: sample o m := by
  rw [sample,WOEditor.Machine.snoc,List.reverse_append]
  change ledger (o m :: (prefixOf m o).reverse) = _
  rw [ledger,List.length_reverse,card]; rfl

theorem seen : (i,x) ∈ sample o m ↔ i < m ∧ o i = x := by
  induction m with
  | zero => simp [sample,prefixOf,ledger]
  | succ m ih =>
    rw [sample_succ,List.mem_cons,Prod.mk.injEq,ih]
    constructor
    · rintro (⟨rfl,rfl⟩|⟨e,a⟩)
      · exact ⟨Nat.lt_succ_self _,rfl⟩
      · exact ⟨Nat.lt_succ_of_lt e,a⟩
    · rintro ⟨e,rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp e with e|rfl
      · exact .inr ⟨e,rfl⟩
      · exact .inl ⟨rfl,rfl⟩

/-- The exact proof recovered from the emitted Stock tree. -/
def inner : Pf → Option Pf
  | .exR _ _ _ (.exR _ _ _ (.exR _ _ _ (.andR _ (.andR _ (.wkL _ (.wkL _ (.wkL _ j))))))) =>
    some j
  | _ => none

theorem inner_close (p : PR 2) (n x y : Nat) (j : Pf) :
    inner (WOEditor.close p n x y j) = some j := rfl

structure Receipt (s : Source k) where
  tape : List Nat
  index : Nat
  x : Nat
  y : Nat
  ground : Pf
  left : (index,x) ∈ ledger tape
  right : (index+1,y) ∈ ledger tape
  checked : infer (Ctx.empty k) ground = some ⟨[],[negated s.code x y]⟩

namespace Receipt

def validate (s : Source k) (w : List Nat) (i a b : Nat) (p : Pf) : Option (Receipt s) :=
  if l : (i,a) ∈ ledger w then
    if r : (i+1,b) ∈ ledger w then
      if e : infer (Ctx.empty k) p = some ⟨[],[negated s.code a b]⟩ then
        some ⟨w,i,a,b,p,l,r,e⟩
      else none
    else none
  else none

def take (s : Source k) : WOEditor.Direct.Terminal.State s → Option (Receipt s)
  | .work z (.done (some (q,_))) => do
    let (i,a,b) ← WOEditor.Machine.answer z.core
    let p ← inner q
    validate s z.saved i a b p
  | _ => none

variable {q : Pf} {z : WOEditor.Machine.SampleOf s.reader}

structure From (r : Receipt s) (o : Stream) (w : List Nat) (n : Nat) (q : Pf) : Prop where
  same : r.tape = w
  index : r.index = n
  a : r.x = o n
  b : r.y = o (n+1)
  sub : inner q = some r.ground
  made : WOEditor.Tile.arithmetic s.code (o n) (o (n+1)) = some r.ground
  prefixEq : w.reverse = prefixOf (n+2) o

theorem From.seenAll {w : List Nat} {r : Receipt s} (h : r.From o w n q) :
    ledger r.tape = sample o (n+2) := by
  rw [h.same,sample,←h.prefixEq,List.reverse_reverse]

theorem recover (a : Result s o m z n q l) :
    ∃ r, take s (.work z (.done (some (q,installed s z.saved.reverse q)))) = some r ∧
      r.From o z.saved n q := by
  obtain ⟨p,b,t,e⟩ := a.boundary.install.inner
  have h : inner q = some p := by rw [e,inner_close]
  have w : ledger z.saved = sample o (n+2) := by
    rw [sample,←a.boundary.exactPath,List.reverse_reverse]
  have v : (n,o n) ∈ ledger z.saved := by rw [w]; exact seen.mpr ⟨by omega,rfl⟩
  have j : (n+1,o (n+1)) ∈ ledger z.saved := by rw [w]; exact seen.mpr ⟨by omega,rfl⟩
  refine ⟨⟨_,_,_,_,_,v,j,t⟩,?_,rfl,rfl,rfl,rfl,h,b,a.boundary.exactPath⟩
  simp only [take,a.boundary.out,bind,Option.bind,h]
  rw [validate,dite_eq_left v,dite_eq_left j,dite_eq_left t]

theorem fromRun (s : Source k) (o : Stream) :
    ∃ r, take s (Physical.Terminal.runTrace s o).terminal = some r ∧
      ∃ m z n q l, Result s o m z n q l ∧ r.From o z.saved n q := by
  obtain ⟨m,z,n,q,l,a⟩ := WOEditor.Direct.Terminal.total s o
  obtain ⟨r,h,b⟩ := recover a
  rw [(Physical.Terminal.exactTrace a).2]
  exact ⟨r,h,m,z,n,q,l,a,b⟩

#print axioms recover
#print axioms fromRun
end Receipt
end StockSponsor.Live.Gentzen

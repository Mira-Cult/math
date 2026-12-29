import OperationalController.Physical.DisplayRetain
/-! Exact source display reconstruction and chain. -/

/-!
**Search terms** · physical subproof address | zipper decomposition |
disjoint siblings unchanged | one-hole indexed context | stuttering

The command address counts all administrative links. The actual tree
address ignores just these identity contexts. Both the old and new
proofs have the same one-hole context. Looking up the actual address
recovers the entire indexed subproof, with no quotient by erasure.
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Live.Display
open RichGentzen RichGentzen.Signed StockIndexedCutTree
open RichGentzen.Internal (opened)
open StockIndexedCutTree.Full (ILine)
open StockReadyAll
open StockReadyMath (Zig Path rootBeta liftRead)
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle)

variable {R : Root} {k : Nat} {C D F : Frame}
variable {a b t x y : E} {m : Signed} {r : Role}

open StockLogicalBase (embed)
open Eager (Board Stamp expose convert History Local)
variable {hk : 1 < k}

abbrev Node (k : Nat) := Sigma (SourceTree k)

def seek {C : Frame} (t : SourceTree k C) (i : Address) : Option (Node k) :=
  match i with
  | [] => some ⟨_,t⟩
  | s::j =>
    match t with
    | .andF _ _ _ _ _ p q | .cut _ _ _ _ p q => if s then seek q j else seek p j
    | .andT _ _ _ _ _ p | .fresh _ _ _ _ _ _ p | .allT _ _ _ _ _ _ p
    | .notT _ _ _ p | .notF _ _ _ p | .thin _ p
    | .betaT _ _ _ _ _ p | .betaF _ _ _ _ _ p => if s then none else seek p j
    | _ => none
termination_by structural i

inductive Context (k : Nat) : Frame → Frame → Type where
  | hole {C : Frame} : Context k C C
  | wrap {C D A : Frame} (l : Link k C D) : Context k D A → Context k C A
  | left {C D F A : Frame} (l : Fork C D F) : Context k D A → SourceTree k F → Context k C A
  | right {C D F A : Frame} (l : Fork C D F) : SourceTree k D → Context k F A → Context k C A

namespace Context

def put {C D : Frame} (f : Context k C D) (p : SourceTree k D) : SourceTree k C :=
  match f with
  | .hole => p
  | .wrap l g => unary l (g.put p)
  | .left l g t => binary l (g.put p) t
  | .right l t g => binary l t (g.put p)

def trail : {C D : Frame} → Context k C D → Address
  | _,_,.hole => []
  | _,_,.wrap _ g | _,_,.left _ g _ => false::g.trail
  | _,_,.right _ _ g => true::g.trail

def path : {C D : Frame} → Context k C D → Address
  | _,_,.hole => []
  | _,_,.wrap .pass g => g.path
  | _,_,.wrap _ g | _,_,.left _ g _ => false::g.path
  | _,_,.right _ _ g => true::g.path

theorem lookup (f : Context k C D) (p : SourceTree k D) :
    seek (f.put p) f.path = some ⟨_,p⟩ := by
  induction f with
  | hole => rfl
  | wrap l _ ih => cases l <;> exact ih p
  | left l _ _ ih | right l _ _ ih => cases l <;> exact ih p

theorem injective (f : Context k C D) (p q : SourceTree k D) (e : f.put p = f.put q) :
    p = q := by
  have h := f.lookup p
  rw [e,f.lookup] at h
  exact eq_of_heq (Sigma.mk.inj (Option.some.inj h.symm)).2

end Context

/-- A local rewrite is a recorded eager reduction with *both* ends
read back in the same context. The input command carries no license
to replace the proof by another proof of its end sequent. -/
inductive Change (hk : 1 < k) (C : Frame) :
    SourceTree k C → Stamp k → SourceTree k C → Prop where
  | focus {D : Frame} (f : Context k C D) (w : typed k (bracket D))
      {c : Cmd k D} {a : Action k D} {u : Tip a} (d : Recorded k D c a u) (h : Legal c) :
      Change hk C (f.put (readback hk c h)) (f.trail,⟨D,c⟩)
        (f.put (replacement hk w a (preserves hk w d.forget h) u))

theorem Change.located {t t' : SourceTree k C} {z : Stamp k} (e : Change hk C t z t') :
    ∃ (f : Context k C z.2.1) (w : typed k (bracket z.2.1))
      (h : Legal z.2.2) (a : Action k z.2.1) (u : Tip a) (d : Recorded k z.2.1 z.2.2 a u),
      let old := readback hk z.2.2 h
      let new := replacement hk w a (preserves hk w d.forget h) u
      f.trail = z.1 ∧ t = f.put old ∧ t' = f.put new ∧
      seek t f.path = some ⟨_,old⟩ ∧ seek t' f.path = some ⟨_,new⟩ ∧
      (t = t' ↔ old = new) := by
  cases e with
  | focus f w d h =>
    exact ⟨f,w,h,_,_,d,rfl,rfl,rfl,f.lookup _,f.lookup _,
      f.injective _ _,congrArg f.put⟩

theorem Change.up {p q : SourceTree k D} {i : Address} {x : Sigma (Cmd k)}
    (l : Link k C D) (e : Change hk D p (i,x) q) :
    Change hk C (unary l p) (false::i,x) (unary l q) := by
  cases e with
  | focus f w d h => exact .focus (.wrap l f) w d h

theorem Change.left {p q : SourceTree k D} {i : Address} {x : Sigma (Cmd k)}
    (l : Fork C D F) (t : SourceTree k F) (e : Change hk D p (i,x) q) :
    Change hk C (binary l p t) (false::i,x) (binary l q t) := by
  cases e with
  | focus f w d h => exact .focus (.left l f t) w d h

theorem Change.right {p q : SourceTree k F} {i : Address} {x : Sigma (Cmd k)}
    (l : Fork C D F) (t : SourceTree k D) (e : Change hk F p (i,x) q) :
    Change hk C (binary l t p) (true::i,x) (binary l t q) := by
  cases e with
  | focus f w d h => exact .focus (.right l t f) w d h

#print axioms Context.lookup
#print axioms Change.located

end StockSponsor.Live.Display


/-!
**Search terms** · residual proof simulation | coupled proof edits |
source-paid occurrence | same complete leftmost schedule | all prefixes

Derive a local conversion from the independently defined eager edit
and the displayed proof. Then perform this on the actual live history
with an exact queue withdrawal or strict finite debt at every step.
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Live.Display
open RichGentzen RichGentzen.Signed StockIndexedCutTree
open RichGentzen.Internal (opened)
open StockIndexedCutTree.Full (ILine)
open StockReadyAll
open StockReadyMath (Zig Path rootBeta liftRead)
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle)

variable {R : Root} {k : Nat} {C D F : Frame}
variable {a b t x y : E} {m : Signed} {r : Role}

open StockLogicalBase (embed)
open Eager (Board Stamp expose convert History Local)
variable {hk : 1 < k}

theorem liftEdit {p q : Board k C} {i : Address} {x : Sigma (Cmd k)}
    (e : Contextual k (Cmd k) convert p i x q)
    (w : typed k (bracket C)) {t : SourceTree k C} (d : Shows hk p t) :
    ∃ u, Change hk C t (i,x) u ∧ Shows hk q u := by
  induction e with
  | here conv =>
    obtain ⟨a,f,rfl⟩ := conv
    obtain ⟨tip,recorder⟩ := keepTip f
    cases d with
    | pending c h =>
      exact ⟨_,.focus .hole w recorder h,replace_shows hk w a (preserves hk w f h) tip⟩
  | under l _ ih =>
    cases d with
    | unary _ dp =>
      obtain ⟨_,e,h⟩ := ih (l.down w) dp
      exact ⟨_,e.up l,.unary l h⟩
  | left l _ _ ih =>
    cases d with
    | binary _ dp dq =>
      obtain ⟨_,e,h⟩ := ih (l.down w).1 dp
      exact ⟨_,e.left l _,.binary l h dq⟩
  | right l _ _ ih =>
    cases d with
    | binary _ dp dq =>
      obtain ⟨_,e,h⟩ := ih (l.down w).2 dq
      exact ⟨_,e.right l _,.binary l dp h⟩

open Eager (board stamp)

structure Transition (hk : 1 < k) (p : Page R k C) (t : SourceTree k C)
    (z : Event R k) (q : Page R k C) (u : SourceTree k C) : Prop where
  before : Shows hk (board hk p) t
  selected : p.first = some z
  revision : q = revise hk p z.1
  same : Local (board hk p) (stamp hk z) (board hk q)
  edit : Change hk C t (stamp hk z) u
  after : Shows hk (board hk q) u
  pays : Moves (costSteps hk z.2.2) (funds hk p).queue (funds hk q).queue
  silent : costSteps hk z.2.2 = 0 → (funds hk q).debt < (funds hk p).debt

variable {p q v : Page R k C} {s t u : SourceTree k C} {z : Event R k}
variable {es fs : List (Event R k)}

theorem advanceOne (w : typed k (bracket C)) (d : Shows hk (board hk p) t)
    (e : p.first = some z) :
    ∃ u, Transition hk p t z (revise hk p z.1) u := by
  obtain ⟨i,x⟩ := z
  have here := Eager.at_occurrence hk e
  obtain ⟨u,a,h⟩ := liftEdit here.edit w d
  have cost := one_dial hk e
  exact ⟨u,d,e,rfl,here,a,h,cost.1,cost.2⟩

theorem Transition.strict (e : Transition hk p t z q u) :
    Falls (funds hk q) (funds hk p) := ⟨_,e.pays,e.silent⟩

theorem Transition.traced (e : Transition hk p t z q u) :
    Trace hk p [z] q := by
  rw [e.revision]
  exact .one e.selected

theorem Transition.fresh (e : Transition hk p t z q u) :
    ¬p.used z.1 ∧ q.used z.1 := by
  have key := p.tagged _ e.selected
  rw [e.revision]
  exact ⟨key.2,p.consumes (expand hk) (fun _ => spread_used _) _ key.1⟩

inductive Reduction (hk : 1 < k) :
    Page R k C → SourceTree k C → List (Event R k) → Page R k C → SourceTree k C → Prop where
  | nil {p : Page R k C} {t : SourceTree k C} :
      Shows hk (board hk p) t → Reduction hk p t [] p t
  | cons {p q v : Page R k C} {s t u : SourceTree k C} {z : Event R k} {es : List (Event R k)} :
      Transition hk p s z q t → Reduction hk q t es v u → Reduction hk p s (z::es) v u

theorem advanceAll (w : typed k (bracket C)) (h : Trace hk p es q)
    (d : Shows hk (board hk p) t) : ∃ u, Reduction hk p t es q u := by
  induction h generalizing t with
  | nil => exact ⟨_,.nil d⟩
  | cons e _ ih =>
    obtain ⟨t',a⟩ := advanceOne w d e
    obtain ⟨u,b⟩ := ih a.after
    exact ⟨u,.cons a b⟩

theorem Reduction.forget (h : Reduction hk p s es q t) : Trace hk p es q := by
  induction h with
  | nil => exact .nil _
  | cons a _ ih => exact a.traced.append ih

theorem Reduction.last (h : Reduction hk p s es q t) : Shows hk (board hk q) t := by
  induction h with
  | nil d => exact d
  | cons _ _ ih => exact ih

theorem Reduction.split (h : Reduction hk p s (es++fs) v u) :
    ∃ q t, Reduction hk p s es q t ∧ Reduction hk q t fs v u := by
  induction es generalizing p s with
  | nil =>
    have b : Shows hk (board hk p) s := by
      cases h with
      | nil e => exact e
      | cons e _ => exact e.before
    exact ⟨p,s,.nil b,h⟩
  | cons z es ih =>
    cases h with
    | cons a b =>
      obtain ⟨q,t,x,y⟩ := ih b
      exact ⟨q,t,.cons a x,y⟩

theorem Reduction.occurrence (h : Reduction hk p s (es++z::fs) v u) :
    ∃ q t q' t', Reduction hk p s es q t ∧ Transition hk q t z q' t' ∧
      Reduction hk q' t' fs v u := by
  obtain ⟨q,t,l,r⟩ := h.split
  cases r with
  | cons a b => exact ⟨q,t,_,_,l,a,b⟩

#print axioms advanceOne
#print axioms advanceAll
#print axioms Reduction.occurrence

end StockSponsor.Live.Display


/-!
**Search terms** · actual indexed cut elimination | guarded proof
normalization | arbitrary original Stock proof | Z omega |
complete residual proofs at every prefix | exact erased normal form

No simulation is assumed at the open holes. The input is the actual
eager tree computed before interaction. Every prefix now has a full
indexed cut proof at exactly its original frame. At the endpoint the
only erasure is the ordinary role erasure of this very proof.
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Live.Display
open RichGentzen RichGentzen.Signed StockIndexedCutTree
open RichGentzen.Internal (opened)
open StockIndexedCutTree.Full (ILine)
open StockReadyAll
open StockReadyMath (Zig Path rootBeta liftRead)
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle)

variable {R : Root} {k : Nat} {C D F : Frame}
variable {a b t x y : E} {m : Signed} {r : Role}

open StockLogicalBase (embed)
open Eager (Board Stamp expose convert History Local)
variable {hk : 1 < k}

open Eager (input board stamp)
open StockLazyShellLocal (rootHandle)
open Z3Source (Seq infer)

theorem launch_shows (hk : 1 < k) (u : Handle R k C) :
    Shows hk (board hk (start u)) (input hk u) := by
  rw [Eager.begins]
  have v := Shows.pending (hk:=hk) (kickoff (input hk u)) (seeded (well_iff.mp u.sorted))
  rw [initial hk (well_iff.mp u.sorted)] at v
  exact v

theorem normalizes (hk : 1 < k) (u : Handle R k C) :
    let a := run hk u
    ∃ t : SourceTree k C, Reduction hk (start u) (input hk u) a.log a.result t ∧
      t.erase = embed (output hk u) ∧ t.erase.audit k (bracket C) = true := by
  have w := well_iff.mp u.sorted
  obtain ⟨t,d⟩ := advanceAll w (run hk u).actual (launch_shows hk u)
  refine ⟨t,d,?_,t.erase_audit u.sorted⟩
  exact (d.last.last w (Eager.end_closed hk u)).trans
    (congrArg embed (Eager.ordinary hk u).2.2.1)

/-- Cut the very same reduction immediately before and after any event.
The two queue states are funded, both residual proofs audit, and the
selected address on the source page is retired permanently. -/
theorem every_event (hk : 1 < k) (u : Handle R k C)
    {t : SourceTree k C} {es fs : List (Event R k)} {z : Event R k}
    (d : Reduction hk (start u) (input hk u) (es++z::fs) (run hk u).result t) :
    ∃ p s q r, Reduction hk (start u) (input hk u) es p s ∧
      Transition hk p s z q r ∧ Reduction hk q r fs (run hk u).result t ∧
      s.erase.audit k (bracket C) = true ∧ r.erase.audit k (bracket C) = true ∧
      Backed (funds hk p).queue ∧ Backed (funds hk q).queue ∧
      Falls (funds hk q) (funds hk p) ∧ costSteps hk z.2.2 ≤ 5 ∧
      ¬p.used z.1 ∧ q.used z.1 ∧ z.1 ∉ fs.map Prod.fst := by
  obtain ⟨p,s,q,r,x,y,v⟩ := d.occurrence
  have b := x.forget.covered (seated_backed hk u)
  exact ⟨p,s,q,r,x,y,v,s.erase_audit u.sorted,r.erase_audit u.sorted,b,b.moves y.pays,
    y.strict,costBound _ _,y.fresh.1,y.fresh.2,v.forget.fresh _ y.fresh.2⟩

theorem original (r : Root) (hk : 1 < r.context.length) (q : Seq)
    (ok : infer r.context r.original = some q) :
    let u := rootHandle r q ok hk
    let a := run hk u
    let b := input hk u
    let t := output hk u
    compile r = some (q,t) ∧
    b.erase.audit r.context.length (translate r.context q) = true ∧
    (∃ v, Reduction hk (start u) b a.log a.result v ∧ v.erase = embed t) ∧
    t.audit r.context.length (translate r.context q) = true ∧
    CF r.context.length (translate r.context q) ∧
    a.log ≠ [] ∧ (a.log.map Prod.fst).Nodup ∧
    Funded (launch hk u) ∧
    Moves (a.log.map (fun z => costSteps hk z.2.2)).sum [launch hk u] [] := by
  intro u a b t
  obtain ⟨c,h,cf,_,_,ne,nd,m⟩ := Live.original r hk q ok
  obtain ⟨v,d,e,_⟩ := normalizes hk u
  refine ⟨c,?_,⟨v,d,e⟩,h,cf,ne,nd,launch_valid hk u,m⟩
  rw [←roof_eq]
  exact b.erase_audit u.sorted

#print axioms normalizes
#print axioms every_event
#print axioms original

end StockSponsor.Live.Display


/-!
**Search terms** · physical path determined by input board |
synchronous context | exact selected action | frozen sibling |
administrative path compression | no post hoc path choice

Matching the machine trail alone is insufficient, since the same
direction can pass through either a logical link or an identity link.
Compute the proof address on the selected input. At the same time
recover the *one* context shared by the actual before and after pages
and the two unmarked indexed proofs.
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Live.Display
open RichGentzen RichGentzen.Signed StockIndexedCutTree
open RichGentzen.Internal (opened)
open StockIndexedCutTree.Full (ILine)
open StockReadyAll
open StockReadyMath (Zig Path rootBeta liftRead)
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle)

variable {R : Root} {k : Nat} {C D F : Frame}
variable {a b t x y : E} {m : Signed} {r : Role}

open StockLogicalBase (embed)
open Eager (Board Stamp expose convert History Local)
variable {hk : 1 < k}

open Eager (board stamp picture image)
variable {p q v : Page R k C} {s t u : SourceTree k C} {z : Event R k}
variable {es fs : List (Event R k)}

def pushLink (l : Link k C D) (i : Address) : Address :=
  match l with
  | .pass => i
  | _ => false::i

def physical {H : Frame → Type} {C : Frame} :
    Draft k H C → Address → Option Address
  | .port _,[] => some []
  | .wrap l p,false::i => (physical p i).map (pushLink l)
  | .fork _ p _,false::i => (physical p i).map (false::·)
  | .fork _ _ q,true::i => (physical q i).map (true::·)
  | _,_ => none

theorem physical_map {H G : Frame → Type} (f : ∀ {D}, H D → G D)
    (p : Draft k H C) (i : Address) : physical (p.map f) i = physical p i := by
  induction p generalizing i with
  | port | leaf => cases i <;> rfl
  | wrap _ _ ih =>
    cases i with
    | nil => rfl
    | cons s i => cases s <;> simp only [Draft.map,physical,ih]
  | fork _ _ _ ih jh =>
    cases i with
    | nil => rfl
    | cons s i => cases s <;> simp only [Draft.map,physical,ih,jh]

/-- Record the full left and right pages at the *same* physical context.
In particular the sibling indexed proof is the display of the sibling
page that was actually present, including all its pending commands. -/
inductive Placed (hk : 1 < k) {D : Frame} (x : Work R k D) :
    {C : Frame} → Context k C D → Page R k C → Page R k C → Prop where
  | here : Placed hk x .hole (.port x) (expand hk x)
  | wrap {C F : Frame} (l : Link k C F) {f : Context k F D} {p q : Page R k F} :
      Placed hk x f p q → Placed hk x (.wrap l f) (.wrap l p) (.wrap l q)
  | left {C F G : Frame} (l : Fork C F G) {f : Context k F D} {p q : Page R k F}
      {u : SourceTree k G} {v : Page R k G} :
      Placed hk x f p q → Shows hk (board hk v) u →
      Placed hk x (.left l f u) (.fork l p v) (.fork l q v)
  | right {C F G : Frame} (l : Fork C F G) {f : Context k G D} {p q : Page R k G}
      {u : SourceTree k F} {v : Page R k F} :
      Shows hk (board hk v) u → Placed hk x f p q →
      Placed hk x (.right l u f) (.fork l v p) (.fork l v q)

variable {x : Work R k D} {f : Context k C D}

theorem Placed.path (h : Placed hk x f p q) :
    physical p f.trail = some f.path := by
  induction h with
  | here => rfl
  | wrap l _ ih => rw [Context.trail,physical,ih]; cases l <;> rfl
  | left _ _ _ ih | right _ _ _ ih => rw [Context.trail,physical,ih]; rfl

theorem Placed.eager_path (h : Placed hk x f p q) :
    physical (board hk p) f.trail = some f.path :=
  (physical_map (picture hk) p _).trans h.path

theorem Placed.after (h : Placed hk x f p q) {d : SourceTree k D}
    (v : Shows hk (board hk (expand hk x)) d) : Shows hk (board hk q) (f.put d) := by
  induction h with
  | here => exact v
  | wrap l _ ih => exact .unary l ih
  | left l _ e ih => exact .binary l ih e
  | right l e _ ih => exact .binary l e ih

/-- The actual input page and its display determine the live
occurrence, before reading the price or constructing a replacement. -/
theorem findPlace (d : Shows hk (board hk p) t) (w : typed k (bracket C))
    (i : Address) (atSite : p.localAt i = some ⟨D,x⟩) :
    ∃ (f : Context k C D) (h : Legal (picture hk x)), typed k (bracket D) ∧
      f.trail = i ∧ Placed hk x f p (revise hk p i) ∧
      t = f.put (readback hk (picture hk x) h) := by
  induction p generalizing i with
  | port c =>
    cases i with
    | nil =>
      cases atSite
      cases d with
      | pending _ h => exact ⟨.hole,h,w,rfl,.here,rfl⟩
    | cons => contradiction
  | leaf => cases i <;> contradiction
  | wrap l _ ih =>
    cases i with
    | nil => contradiction
    | cons b i =>
      cases b
      · cases d with
        | unary _ e =>
          obtain ⟨f,h,o,rfl,a,rfl⟩ := ih e (l.down w) i atSite
          exact ⟨.wrap l f,h,o,rfl,.wrap l a,rfl⟩
      · contradiction
  | fork l _ _ ih jh =>
    cases i with
    | nil => contradiction
    | cons b i =>
      cases d with
      | binary _ u v =>
        cases b
        · obtain ⟨f,h,o,rfl,a,rfl⟩ := ih u (l.down w).1 i atSite
          exact ⟨.left l f _,h,o,rfl,.left l a v,rfl⟩
        · obtain ⟨f,h,o,rfl,a,rfl⟩ := jh v (l.down w).2 i atSite
          exact ⟨.right l _ f,h,o,rfl,.right l u a,rfl⟩

#print axioms Placed.eager_path
#print axioms findPlace

end StockSponsor.Live.Display


/-!
**Search terms** · same subproof on the before page | all owed occurrences |
joint board and proof update | one funded transition | no ghost port

Upgrade Display.Transition by requiring the exact common decomposition,
including the recorded image of the *chosen* action. Coverage starts
from the independently selected eager port on the input board.
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Live.Display
open RichGentzen RichGentzen.Signed StockIndexedCutTree
open RichGentzen.Internal (opened)
open StockIndexedCutTree.Full (ILine)
open StockReadyAll
open StockReadyMath (Zig Path rootBeta liftRead)
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle)

variable {R : Root} {k : Nat} {C D F : Frame}
variable {a b t x y : E} {m : Signed} {r : Role}

open StockLogicalBase (embed)
open Eager (Board Stamp expose convert History Local)
variable {hk : 1 < k}

open Eager (board stamp picture image)
variable {p q v : Page R k C} {s t u : SourceTree k C} {z : Event R k}
variable {es fs : List (Event R k)}

def chosen (hk : 1 < k) (x : Work R k C) := image hk (Live.step hk x)

def Precise (hk : 1 < k) (p : Page R k C) (t : SourceTree k C)
    (z : Event R k) (q : Page R k C) (u : SourceTree k C) : Prop :=
  ∃ (f : Context k C z.2.1) (w : typed k (bracket z.2.1))
    (h : Legal (picture hk z.2.2)) (v : Tip (chosen hk z.2.2))
    (d : Recorded k z.2.1 (picture hk z.2.2) (chosen hk z.2.2) v),
      Placed hk z.2.2 f p q ∧ f.trail = z.1 ∧
      t = f.put (readback hk (picture hk z.2.2) h) ∧
      u = f.put (replacement hk w _ (preserves hk w d.forget h) v)

structure Exact (hk : 1 < k) (p : Page R k C) (t : SourceTree k C)
    (z : Event R k) (q : Page R k C) (u : SourceTree k C) : Prop
    extends Transition hk p t z q u where
  cutout : Precise hk p t z q u

theorem Exact.position (a : Exact hk p t z q u) :
    ∃ (f : Context k C z.2.1) (w : typed k (bracket z.2.1))
      (h : Legal (picture hk z.2.2)) (v : Tip (chosen hk z.2.2))
      (d : Recorded k z.2.1 (picture hk z.2.2) (chosen hk z.2.2) v),
      let before := readback hk (picture hk z.2.2) h
      let after := replacement hk w _ (preserves hk w d.forget h) v
      Placed hk z.2.2 f p q ∧ f.trail = z.1 ∧
      physical p z.1 = some f.path ∧ physical (board hk p) z.1 = some f.path ∧
      t = f.put before ∧ u = f.put after ∧
      seek t f.path = some ⟨_,before⟩ ∧ seek u f.path = some ⟨_,after⟩ ∧
      (t = u ↔ before = after) := by
  obtain ⟨f,w,h,v,d,e,b,rfl,rfl⟩ := a.cutout
  exact ⟨f,w,h,v,d,e,b,b ▸ e.path,b ▸ e.eager_path,rfl,rfl,f.lookup _,f.lookup _,
    f.injective _ _,congrArg f.put⟩

theorem selectOne (w : typed k (bracket C)) (d : Shows hk (board hk p) t)
    (e : p.first = some z) :
    ∃ u, Exact hk p t z (revise hk p z.1) u := by
  rcases z with ⟨i,⟨D,x⟩⟩
  obtain ⟨f,h,o,rfl,a,rfl⟩ := findPlace d w i (p.tagged _ e).1
  have red := Eager.simulates hk x
  obtain ⟨tip,record⟩ := keepTip red
  have ready := replace_shows hk o _ (preserves hk o red h) tip
  rw [←Eager.on_spread] at ready
  have pay := one_dial hk e
  exact ⟨_,⟨d,e,rfl,Eager.at_occurrence hk e,.focus f o record h,
      a.after ready,pay.1,pay.2⟩,f,o,h,tip,record,a,rfl,rfl,rfl⟩

theorem covers (w : typed k (bracket C)) (d : Shows hk (board hk p) t)
    {j : Stamp k} (owed : (board hk p).first = some j) :
    ∃ x u, stamp hk (j.1,x) = j ∧ Exact hk p t (j.1,x) (revise hk p j.1) u := by
  rw [board,Draft.map_first,Option.map_eq_some_iff] at owed
  obtain ⟨⟨i,x⟩,e,rfl⟩ := owed
  obtain ⟨u,a⟩ := selectOne w d e
  exact ⟨x,u,rfl,a⟩

inductive Chain (hk : 1 < k) :
    Page R k C → SourceTree k C → List (Event R k) → Page R k C → SourceTree k C → Prop where
  | nil {p : Page R k C} {t : SourceTree k C} :
      Shows hk (board hk p) t → Chain hk p t [] p t
  | cons {p q v : Page R k C} {s t u : SourceTree k C} {z : Event R k} {es : List (Event R k)} :
      Exact hk p s z q t → Chain hk q t es v u → Chain hk p s (z::es) v u

theorem Chain.reduction (c : Chain hk p s es q t) : Reduction hk p s es q t := by
  induction c with
  | nil d => exact .nil d
  | cons e _ ih => exact .cons e.toTransition ih

theorem Chain.cut (c : Chain hk p s (es++fs) v u) :
    ∃ q t, Chain hk p s es q t ∧ Chain hk q t fs v u := by
  induction es generalizing p s with
  | nil =>
    have b : Shows hk (board hk p) s := by
      cases c with
      | nil e => exact e
      | cons e _ => exact e.before
    exact ⟨p,s,.nil b,c⟩
  | cons z es ih =>
    cases c with
    | cons a b =>
      obtain ⟨q,t,x,y⟩ := ih b
      exact ⟨q,t,.cons a x,y⟩

/-- Same-chain completeness, including the case of an administratively
silent displayed move. No second reduction is chosen for coverage. -/
theorem Chain.owed (c : Chain hk p s es v u) (closed : (board hk v).todo = [])
    {j : Stamp k} (pending : (board hk p).first = some j) :
    ∃ x q t fs, es = (j.1,x)::fs ∧ stamp hk (j.1,x) = j ∧
      Exact hk p s (j.1,x) q t ∧ Chain hk q t fs v u := by
  cases c with
  | nil =>
    have h := (Draft.closed _).mpr closed
    rw [h] at pending
    contradiction
  | @cons p q v s t u z es e r =>
    have a := e.same.selected
    rw [pending] at a
    obtain rfl := Option.some.inj a
    exact ⟨z.2,q,t,es,rfl,rfl,e,r⟩

theorem trace (w : typed k (bracket C)) (h : Trace hk p es q)
    (d : Shows hk (board hk p) t) : ∃ u, Chain hk p t es q u := by
  induction h generalizing t with
  | nil => exact ⟨_,.nil d⟩
  | cons e _ ih =>
    obtain ⟨t',a⟩ := selectOne w d e
    obtain ⟨u,b⟩ := ih a.after
    exact ⟨u,.cons a b⟩

theorem actual (hk : 1 < k) (h : Handle R k C) :
    let a := run hk h
    ∃ t : SourceTree k C, Chain hk (start h) (Eager.input hk h) a.log a.result t ∧
      t.erase = embed (output hk h) := by
  have w := well_iff.mp h.sorted
  obtain ⟨t,c⟩ := trace w (run hk h).actual (launch_shows hk h)
  exact ⟨t,c,(c.reduction.last.last w (Eager.end_closed hk h)).trans
    (congrArg embed (Eager.ordinary hk h).2.2.1)⟩

#print axioms Exact.position
#print axioms covers
#print axioms Chain.owed
#print axioms actual

end StockSponsor.Live.Display

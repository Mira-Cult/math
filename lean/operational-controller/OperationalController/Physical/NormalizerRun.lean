import OperationalController.Physical.NormalizerAgenda
import GuardedSequentEditor.Draft.Root
import SourceProofTransport.Sponsor.StockSponsorOmega
/-! Historical exact ordinary normalizer execution and output,
reusing the already canonical Draft structure and contextual lemmas.
No eager readback simulation is needed to construct the original result. -/

/-!
**Search terms** · contextual edit | same sibling | extension under ordered
proof context | decomposed frontier | selected active turn |
single-use permission
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Live
open RichGentzen RichGentzen.Signed StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle Leaf)
open StockLazyUnifiedFront
open StockLazyUnifiedCommand (Instr Cmd readyHead codeTransport)
open StockLazyUnifiedCell (Cell Env Kont)
open StockLazyLogicalPlan (routeIndices)
open StockIndexedCutTree.Full (ILine)

variable {R : Root} {k : Nat} {C F D : Frame}

open StockLazyUnifiedPlay
open StockReadyMath (Zig rootBeta Path)
open StockReadyAll (appendZig reverseZig pathZig rigidEq)

open StockLazyUnifiedSafe (Strong Keeps children)

variable {H G : Frame → Type}

abbrev Page (R : Root) (k : Nat) := Draft k (Work R k)

/-- A single ordinary action produces a proof context with precisely
the actual ordered children at the new open positions. -/
def spread : Edit R k C → Page R k C
  | .go x => .wrap .pass (.port x)
  | .andT a b l r h x => .wrap (.andT a b l r h) (.port x)
  | .andF a b l r h x y => .fork (.andF a b l r h) (.port x) (.port y)
  | .fresh s a n l h t x => .wrap (.fresh s a n l h t) (.port x)
  | .notT a l h x => .wrap (.notT a l h) (.port x)
  | .notF a l h x => .wrap (.notF a l h) (.port x)
  | .allT s a t l h ht x => .wrap (.allT s a t l h ht) (.port x)
  | .betaT s a t l h x => .wrap (.betaT s a t l h) (.port x)
  | .betaF s a t l h x => .wrap (.betaF s a t l h) (.port x)
  | .done t ht => .leaf (.done t ht)
  | .identity p n => .leaf (.identity p n)

theorem spread_children (a : Edit R k C) : (spread a).todo = children a := by cases a <;> rfl

theorem spread_used (a : Edit R k C) : (spread a).used [] := by cases a <;> trivial

def expand (hk : 1 < k) (x : Work R k C) := spread (step hk x)
def revise (hk : 1 < k) (p : Page R k C) (i : Address) := p.put (expand hk) i
def funds (hk : 1 < k) (p : Page R k C) := dial hk p.todo

theorem turn (hk : 1 < k) {p : Page R k C} {i : Address} {x : Job R k}
    (e : p.first = some (i,x)) : ∃ w,
    p.todo = x :: w ∧ (revise hk p i).todo = children (step hk x.2) ++ w := by
  simpa only [revise,expand,spread_children] using p.head_tail (expand hk) i x e

theorem one_dial (hk : 1 < k) {p : Page R k C} {i : Address} {x : Job R k}
    (e : p.first = some (i,x)) :
    Moves (costSteps hk x.2) (funds hk p).queue (funds hk (revise hk p i)).queue ∧
    (costSteps hk x.2 = 0 → (funds hk (revise hk p i)).debt < (funds hk p).debt) := by
  obtain ⟨w,b,a⟩ := turn hk e
  unfold funds
  rw [b,a]
  exact scheduled hk x.2 w

theorem decreases (hk : 1 < k) {p : Page R k C} {i : Address} {x : Job R k}
    (e : p.first = some (i,x)) :
    Falls (funds hk (revise hk p i)) (funds hk p) := ⟨_,one_dial hk e⟩

#print axioms Draft.location
#print axioms Draft.head_tail
#print axioms turn
#print axioms decreases

end StockSponsor.Live


/-!
**Search terms** · normalize arbitrary proof | full ordered editor trace |
deterministic complete traversal | no repeated activation |
well-founded recursion on live bills | every sibling
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Live
open RichGentzen RichGentzen.Signed StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle Leaf)
open StockLazyUnifiedFront
open StockLazyUnifiedCommand (Instr Cmd readyHead codeTransport)
open StockLazyUnifiedCell (Cell Env Kont)
open StockLazyLogicalPlan (routeIndices)
open StockIndexedCutTree.Full (ILine)

variable {R : Root} {k : Nat} {C F D : Frame}

open StockLazyUnifiedPlay
open StockReadyMath (Zig rootBeta Path)
open StockReadyAll (appendZig reverseZig pathZig rigidEq)

open StockLazyUnifiedSafe (Strong Keeps children)

abbrev Event (R : Root) (k : Nat) := Site (Work R k)

/-- Each event retains the *command*, not a digest or a price.
The original pending key, mount and environment are recovered by
Front.next before the deterministic internal publication. -/
inductive Trace (hk : 1 < k) : Page R k C → List (Event R k) → Page R k C → Prop where
  | nil (p : Page R k C) : Trace hk p [] p
  | cons {p q : Page R k C} {i : Address} {x : Job R k} {es : List (Event R k)} :
      p.first = some (i,x) → Trace hk (revise hk p i) es q → Trace hk p ((i,x)::es) q

variable {hk : 1 < k} {p q r : Page R k C} {es fs : List (Event R k)}

theorem Trace.one {i : Address} {x : Job R k} (e : p.first = some (i,x)) :
    Trace hk p [(i,x)] (revise hk p i) := .cons e (.nil _)

theorem Trace.append (h : Trace hk p es q) (j : Trace hk q fs r) :
    Trace hk p (es++fs) r := by
  induction h with
  | nil => exact j
  | cons e _ ih => exact .cons e (ih j)

theorem Trace.keeps (h : Trace hk p es q) (i : Address) (u : p.used i) : q.used i := by
  induction h with
  | nil => exact u
  | cons _ _ ih => exact ih (Draft.stable _ _ _ _ u)

theorem Trace.fresh (h : Trace hk p es q) (i : Address) (u : p.used i) :
    i ∉ es.map Prod.fst := by
  induction h with
  | nil => simp
  | cons e _ ih =>
    rintro m
    rcases List.mem_cons.mp m with eq|mem
    · subst i
      exact (Draft.tagged _ _ e).2 u
    exact ih (Draft.stable _ _ _ _ u) mem

theorem Trace.single_use (h : Trace hk p es q) : (es.map Prod.fst).Nodup := by
  induction h with
  | nil => exact .nil
  | cons e t ih =>
    have used := Draft.consumes (expand hk) (fun _ => spread_used _) _ _ (Draft.tagged _ _ e).1
    exact List.nodup_cons.mpr ⟨t.fresh _ used,ih⟩

theorem Trace.paid (h : Trace hk p es q) :
    Moves (es.map (fun z => costSteps hk z.2.2)).sum (funds hk p).queue (funds hk q).queue := by
  induction h with
  | nil => exact .nil _
  | cons e _ ih => exact (one_dial hk e).1.trans ih

theorem Trace.covered (h : Trace hk p es q) (b : Backed (funds hk p).queue) :
    Backed (funds hk q).queue := b.moves h.paid

def Secure (p : Page R k C) := ∀ z ∈ p.todo, Strong z.2

theorem next_secure (hk : 1 < k) {i : Address} {x : Job R k}
    (e : p.first = some (i,x)) (s : Secure p) : Secure (revise hk p i) := by
  obtain ⟨w,a,b⟩ := turn hk e
  unfold Secure at *
  rw [a] at s
  rw [b]
  intro z m
  rcases List.mem_append.mp m with u|u
  · exact strongChild hk (s _ List.mem_cons_self) u
  · exact s _ (List.mem_cons_of_mem _ u)

theorem Trace.secure (h : Trace hk p es q) (s : Secure p) : Secure q := by
  induction h with
  | nil => exact s
  | cons e _ ih => exact ih (next_secure hk e s)

/-- A full deterministic execution with the actual sequence of
selected occurrences and the finished proof context. -/
structure Solution (hk : 1 < k) (p : Page R k C) where
  log : List (Event R k)
  result : Page R k C
  actual : Trace hk p log result
  closed : result.todo = []

def solve (hk : 1 < k) (p : Page R k C) (a : Acc Falls (funds hk p)) : Solution hk p :=
  WellFounded.fixF (r:=InvImage Falls (funds hk)) (C:=Solution hk) (fun b rec =>
    match e : b.first with
    | none => ⟨[],b,.nil b,b.closed.mp e⟩
    | some (i,x) =>
      let u := rec (revise hk b i) (decreases hk e)
      ⟨(i,x)::u.log,u.result,.cons e u.actual,u.closed⟩)
    p (InvImage.accessible _ a)

def start (u : Handle R k C) : Page R k C := .port (seed u)

def run (hk : 1 < k) (u : Handle R k C) : Solution hk (start u) :=
  solve hk _ (funded_wf _ (seated_backed hk u))

theorem start_secure (u : Handle R k C) : Secure (start u) := by
  intro z m
  cases List.mem_singleton.mp m
  exact StockLazyUnifiedSafe.seed _

theorem trace_unique (h : Trace hk p es q) (j : Trace hk p fs r)
    (u : q.todo = []) (v : r.todo = []) : es = fs ∧ q = r := by
  induction h generalizing fs r with
  | nil p =>
    cases j with
    | nil => exact ⟨rfl,rfl⟩
    | cons e => rw [p.closed.mpr u] at e; contradiction
  | @cons p q i x es e _ ih =>
    cases j with
    | nil => rw [(Draft.closed _).mpr v] at e; contradiction
    | cons d t =>
      rw [e] at d
      cases d
      obtain ⟨rfl,rfl⟩ := ih t u v
      exact ⟨rfl,rfl⟩

#print axioms solve
#print axioms run
#print axioms Trace.single_use
#print axioms Trace.paid
#print axioms trace_unique

end StockSponsor.Live


/-!
**Search terms** · universal ordinary Stock theorem | live readback |
cut elimination by original machine | arbitrary finite order |
all proof heads | guarded ordered roof | actual complete trace |
normalization of explicit indexed cuts
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Live
open RichGentzen RichGentzen.Signed StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle Leaf)
open StockLazyUnifiedFront
open StockLazyUnifiedCommand (Instr Cmd readyHead codeTransport)
open StockLazyUnifiedCell (Cell Env Kont)
open StockLazyLogicalPlan (routeIndices)
open StockIndexedCutTree.Full (ILine)

variable {R : Root} {k : Nat} {C F D : Frame}

open StockLazyUnifiedPlay
open StockReadyMath (Zig rootBeta Path)
open StockReadyAll (appendZig reverseZig pathZig rigidEq)

open StockLazyUnifiedSafe (Strong Keeps children)

open StockLazyShellLocal (rootHandle canonicalRoot)
open Z3Source (Seq infer)

/-- Read out the completed proof. All calls to the interpreter were made
in constructing the trace, before the final printing of the proof. -/
def output (hk : 1 < k) (u : Handle R k C) : Tree :=
  let a := run hk u
  (a.result.finish (well_iff.mp u.sorted) a.closed).val

theorem output_audit (hk : 1 < k) (u : Handle R k C) :
    (output hk u).audit k (bracket C) = true := by
  have h : (output hk u).check k (bracket C) = true :=
    ((run hk u).result.finish (well_iff.mp u.sorted) (run hk u).closed).property
  simp only [Tree.audit,u.sorted,h,Bool.true_and]

/-- A total front end. The exact source sequent stays attached to the
checked proof of its fixed guarded translation. -/
def compile (r : Root) : Option (Seq × Tree) :=
  if hk : 1 < r.context.length then
    match h : infer r.context r.original with
    | none => none
    | some q => some (q,output hk (rootHandle r q h hk))
  else none

theorem compile_exact (r : Root) (hk : 1 < r.context.length) (q : Seq)
    (ok : infer r.context r.original = some q) :
    compile r = some (q,output hk (rootHandle r q ok hk)) := by
  unfold compile
  rw [dite_eq_left hk]
  split <;> rename_i e <;> rw [ok] at e
  · contradiction
  cases e
  rfl

theorem compiled (r : Root) {q : Seq} {t : Tree} (e : compile r = some (q,t)) :
    1 < r.context.length ∧ infer r.context r.original = some q ∧
      t.audit r.context.length (translate r.context q) = true := by
  unfold compile at e
  split at e <;> try contradiction
  rename_i hk
  split at e <;> try contradiction
  rename_i v ok
  cases e
  rw [←roof_eq]
  exact ⟨hk,ok,output_audit hk _⟩

theorem complete (hk : 1 < k) (u : Handle R k C) :
    let a := run hk u
    Trace hk (start u) a.log a.result ∧ a.result.todo = [] ∧
    a.log ≠ [] ∧ (a.log.map Prod.fst).Nodup ∧
    Moves (a.log.map (fun e => costSteps hk e.2.2)).sum [launch hk u] [] ∧
    (output hk u).audit k (bracket C) = true := by
  let a := run hk u
  refine ⟨a.actual,a.closed,?_,a.actual.single_use,?_,output_audit hk u⟩
  · have aux (p q : Page R k C) (h : Trace hk p [] q) : p = q := by cases h; rfl
    intro empty
    have he : a.log = [] := empty
    have act := a.actual
    rw [he] at act
    have impossible := a.closed
    rw [←aux _ _ act] at impossible
    contradiction
  · have paid := a.actual.paid
    simpa only [start,funds,dial,Draft.todo,bills,List.map_cons,List.map_nil,seed_price,a.closed]
      using paid

/-- Every original sequent, with no badness requirement, source
selector, external provider or fuel. The log is the actual sequence
of occurrences in the proof being edited. -/
theorem original (r : Root) (hk : 1 < r.context.length) (q : Seq)
    (ok : infer r.context r.original = some q) :
    let u := rootHandle r q ok hk
    let t := output hk u
    let a := run hk u
    compile r = some (q,t) ∧
    t.audit r.context.length (translate r.context q) = true ∧
    CF r.context.length (translate r.context q) ∧
    Trace hk (start u) a.log a.result ∧ a.result.todo = [] ∧
    a.log ≠ [] ∧ (a.log.map Prod.fst).Nodup ∧
    Moves (a.log.map (fun z => costSteps hk z.2.2)).sum [launch hk u] [] := by
  intro u t a
  have e := compile_exact r hk q ok
  have check := (compiled r e).2.2
  obtain ⟨act,closed,nonempty,unique,paid,_⟩ := complete hk u
  exact ⟨e,check,Tree.sound (Bool.and_eq_true _ _ |>.mp check).2,act,closed,nonempty,unique,paid⟩

/-- The construction also works directly on an arbitrary indexed
cut proof, including arbitrary nested cuts, independent of whether it
is in the image of the original compiler. -/
def literalRun (hk : 1 < k) (v : Full.ITree k C) (w : well k (bracket C) = true) :
    Solution hk (.port (.exec (.ready (R:=R) v) (Env.seed C))) := by
  apply solve
  apply funded_wf
  intro b m
  cases List.mem_singleton.mp m
  change Funded (price hk (.exec (.ready (R:=R) v) (Env.seed C)))
  rw [price,seed_env]
  exact safe (issue hk (.ready (R:=R) v)) (well_iff.mp w) _
    (StockLazyUnifiedFront.ScopeCredit.ScopedSem.free_typed (algebra k) k) _ (seated k _ C)

#print axioms compile
#print axioms original
#print axioms literalRun

end StockSponsor.Live

namespace StockSponsor.Live.Gentzen.Input
open StockSponsor.Live
variable {k : Nat}
def result (i : Input k) := output i.high i.handle
theorem compiled (i : Input k) : compile i.root = some (i.sequent,i.result) :=
  compile_exact _ _ _ _
theorem audited (i : Input k) : i.result.audit k i.goal = true := by
  have w := (Live.compiled _ i.compiled).2.2
  rw [i.len] at w
  exact w
#print axioms audited
end StockSponsor.Live.Gentzen.Input

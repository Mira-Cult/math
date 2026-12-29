import OperationalController.Physical.DisplayEagerBuild
/-! Exact source display reconstruction: EagerStep, EagerMap, EagerTrace. -/

/-!
**Search terms** · indexed proof reduction | genuine eager redex |
all ordinary moves | no supplied Realization | exact alpha and beta |
every original contradiction and ordinary proof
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

open StockScopeReady (Ren mapFrame mapRow mapSign readMap treeMap thinMap lookup transport)
open RichGentzen.Internal (paint)
open StockReadyAll (SourceTree)
open StockLazyUnifiedCommand (sourceInstruction)

namespace Eager

def picture (hk : 1 < k) (x : Work R k C) : StockReadyAll.Cmd k C := x.picture (project hk)
def image (hk : 1 < k) (a : Edit R k C) : StockReadyAll.Action k C := a.picture (project hk)

/-- Interpret an uncommitted Front result with the same two original
implementations. The statement distinguishes general identity, the one
derived rule, from the unmodified eager step. -/
private def sameAction (hk : 1 < k) (f : StockReadyAll.Action k C → Prop) :
    Result R k C → Prop
  | .act a => f (image hk a)
  | .pending p => f (image hk (.go (.exec (p.mount.install (.ready (material hk p.leaf))) p.env)))
  | .guard g m u => f (image hk (.go ((guardBody hk g).resume m u)))
  | .uncompiled .. => False

private theorem apply_actual (hk : 1 < k) (f : StockReadyAll.Action k C → Prop)
    (x : Work R k C) (u : sameAction hk f (next hk x)) : f (image hk (step hk x)) := by
  suffices ∀ (y : Result R k C) (ok : y.Proper), sameAction hk f y → f (image hk (publish hk y ok)) from
    this _ _ u
  intro y ok h
  cases y <;> first | exact h | contradiction

/-- On every indexed instruction, including a cut supplying its own
suspended donor, the projected command is exactly the existing step. -/
theorem instruction_step (hk : 1 < k) {c : Code R k F} {i : Instr (Code R k) k F}
    (g : Env (Code R k) k C F) (e : revealHead hk c = .rule i) :
    StockReadyAll.step (picture hk (.exec c g)) = image hk (step hk (.exec c g)) := by
  symm
  apply apply_actual hk (· = _)
  rw [next,e]
  change StockReadyAll.Action.go ((StockLazyUnifiedCommand.exec i g).picture (project hk)) =
    StockReadyAll.step (.exec (project hk c) (g.picture (project hk)))
  rw [exact_rule hk e,sourceInstruction]

theorem active (hk : 1 < k) (c : Code R k F) (g : Env (Code R k) k C F) :
    Redex k C (picture hk (.exec c g)) (image hk (step hk (.exec c g))) := by
  have form := shape hk c
  cases e : revealHead hk c with
  | rule i =>
    rw [←instruction_step hk g e]
    exact .ready _
  | ident p q =>
    rw [e] at form
    obtain ⟨t,b,eq⟩ := form
    apply apply_actual hk (Redex _ _ _)
    rw [next,e]
    simp only [sameAction,picture,image,Cmd.picture,Action.picture,StockLazyUnifiedCell.readPicture,eq]
    exact .eta p q _ b
  | demand l m | guard l m =>
    rw [e] at form
    simp only [Shape] at form
    apply apply_actual hk (Redex _ _ _)
    rw [next,e]
    simp only [sameAction,picture,image,Action.picture,StockLazyUnifiedGuardPublish.GuardBody.resume,
      Cmd.picture,form]
    rw [←release]
    exact .ready _
  | uncompiled => rw [e] at form; contradiction

theorem simulates (hk : 1 < k) (x : Work R k C) :
    Redex k C (picture hk x) (image hk (step hk x)) := by
  cases x with
  | exec c g => exact active hk c g
  | play p q z =>
    change Redex _ _ _ ((playStep _ p q z).picture (project hk))
    rw [playPicture _ _ _ _ _ (scope hk)]
    exact .ready _
  | arith d g j =>
    change Redex _ _ _ ((arithStep d g j).picture (project hk))
    rw [arithPicture]
    exact .ready _
  | retLine d j =>
    change Redex _ _ _ ((retLineStep d j).picture (project hk))
    rw [retLinePicture]
    exact .ready _

theorem seed_env (hk : 1 < k) (C : Frame) :
    (Env.seed (Code:=Code R k) C).picture (project hk) = StockReadyAll.Env.seed C := by
  induction C with
  | nil => rfl
  | cons row C ih =>
    rw [Env.seed,Env.picture,envLiftPicture,ih]
    rfl

theorem kickoff (hk : 1 < k) (u : Handle R k F) :
    picture hk (seed u) = StockReadyAll.kickoff (project hk (.authored u)) := by
  rw [picture,seed,Cmd.picture,seed_env]
  rfl

#print axioms simulates
#print axioms kickoff

end Eager
end StockSponsor.Live


/-!
**Search terms** · commuting proof context | leftmost redex |
same ordered site | exact eager frontier | admissible proof substitution |
same terminal tree

A context functor changes only the residual commands. The history
addresses, the proof shells, their exact reads and the final answer
are invariant. There is no quotient by formula or by cost.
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

namespace Draft

def transfer (f : ∀ {D}, H D → G D) (x : Sigma H) : Sigma G := ⟨x.1,f x.2⟩
def event (f : ∀ {D}, H D → G D) (x : Site H) : Site G := (x.1, transfer f x.2)

def map {C : Frame} (f : ∀ {D}, H D → G D) : Draft k H C → Draft k G C
  | .port x => .port (f x)
  | .leaf c => .leaf c
  | .wrap l p => .wrap l (p.map f)
  | .fork t p q => .fork t (p.map f) (q.map f)

variable (f : ∀ {D}, H D → G D)

theorem map_todo (p : Draft k H C) : (p.map f).todo = p.todo.map (transfer f) := by
  induction p <;> simp only [map,todo,List.map_nil,List.map_cons,List.map_append, *] <;> rfl

theorem map_first (p : Draft k H C) : (p.map f).first = p.first.map (event f) := by
  induction p with
  | port | leaf => rfl
  | wrap l p ih =>
    rw [map,first,ih,first]
    cases p.first <;> rfl
  | fork t p q ih jh =>
    rw [map,first,ih,jh,first]
    cases p.first <;> cases q.first <;> rfl

theorem map_local (p : Draft k H C) (i : Address) :
    (p.map f).localAt i = (p.localAt i).map (transfer f) := by
  induction p generalizing i with
  | port | leaf => cases i <;> rfl
  | wrap l p ih =>
    cases i with
    | nil => rfl
    | cons b i => cases b; exact ih i; rfl
  | fork t p q ih jh =>
    cases i with
    | nil => rfl
    | cons b i => cases b; exact ih i; exact jh i

theorem map_used (p : Draft k H C) (i : Address) : (p.map f).used i ↔ p.used i := by
  induction p generalizing i with
  | port | leaf => cases i <;> rfl
  | wrap l p ih =>
    cases i with
    | nil => rfl
    | cons b i => cases b; exact ih i; rfl
  | fork t p q ih jh =>
    cases i with
    | nil => rfl
    | cons b i => cases b; exact ih i; exact jh i

theorem map_finish (p : Draft k H C) (w : typed k (bracket C))
    (s : p.todo = []) (v : (p.map f).todo = []) :
    ((p.map f).finish w v).val = (p.finish w s).val := by
  induction p with
  | port => contradiction
  | leaf => rfl
  | wrap l p ih =>
    rw [map] at v
    exact congrArg l.plug (ih (l.down w) s v)
  | fork t p q ih jh =>
    rw [map] at v
    have a := ih (t.down w).1 (List.append_eq_nil_iff.mp s).1 (List.append_eq_nil_iff.mp v).1
    have b := jh (t.down w).2 (List.append_eq_nil_iff.mp s).2 (List.append_eq_nil_iff.mp v).2
    exact (congrArg (fun u => t.plug u _) a).trans (congrArg (fun u => t.plug _ u) b)

theorem change_at (red : ∀ {D}, G D → Draft k G D → Prop)
    (u : ∀ {D}, H D → Draft k H D)
    (h : ∀ {D} (x : H D), red (f x) ((u x).map f))
    (p : Draft k H C) (i : Address) {z : Sigma H} (e : p.localAt i = some z) :
    Contextual k G red (p.map f) i (transfer f z) ((p.put u i).map f) := by
  have old := p.location u (fun x y => red (f x) (y.map f)) h i e
  generalize p.put u i = q at old ⊢
  clear e
  induction old with
  | here a => exact .here a
  | under l _ ih => exact .under l ih
  | left t _ _ ih => exact .left t _ ih
  | right t _ _ ih => exact .right t _ ih

end Draft

#print axioms Draft.map_first
#print axioms Draft.map_finish
#print axioms Draft.change_at

end StockSponsor.Live


/-!
**Search terms** · whole live contextual reduction | eager proof tree |
leftmost coverage | nonempty same occurrence | complete paid trace |
cut elimination in an explicit substitution calculus

The relation on indexed proofs is fixed before any source root or
schedule is chosen. Its goals are the original StockReadyAll commands.
An active substitution is a constructor, not permission to solve a
sequent by an unrelated derivation. Each move rewrites one occurrence.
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

open StockScopeReady (Ren mapFrame mapRow mapSign readMap treeMap thinMap lookup transport)
open RichGentzen.Internal (paint)
open StockReadyAll (SourceTree)
open StockLazyUnifiedCommand (sourceInstruction)

namespace Eager

abbrev Board (k : Nat) := Draft k (StockReadyAll.Cmd k)
abbrev Stamp (k : Nat) := Site (StockReadyAll.Cmd k)

def expose : StockReadyAll.Action k C → Board k C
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

def convert (x : StockReadyAll.Cmd k C) (q : Board k C) : Prop :=
  ∃ a, Redex k C x a ∧ q = expose a

/-- Select an actual eager proof occurrence by its unmodified syntax.
The conversion must have the prescribed contextual shape. -/
structure Local (p : Board k C) (z : Stamp k) (q : Board k C) : Prop where
  selected : p.first = some z
  address : p.localAt z.1 = some z.2
  edit : Contextual k _ convert p z.1 z.2 q

inductive History : Board k C → List (Stamp k) → Board k C → Prop where
  | nil (p : Board k C) : History p [] p
  | cons {p q r : Board k C} {z zs} : Local p z q → History q zs r → History p (z::zs) r

def board (hk : 1 < k) (p : Page R k C) := p.map (picture hk)
def stamp (hk : 1 < k) (e : Event R k) : Stamp k := Draft.event (picture hk) e

theorem on_spread (hk : 1 < k) (a : Edit R k C) :
    board hk (spread a) = expose (image hk a) := by cases a <;> rfl

theorem conversions (hk : 1 < k) (x : Work R k C) :
    convert (picture hk x) (board hk (expand hk x)) :=
  ⟨_,simulates hk x,on_spread hk _⟩

theorem at_occurrence (hk : 1 < k) {p : Page R k C} {i : Address} {z : Job R k}
    (e : p.first = some (i,z)) :
    Local (board hk p) (stamp hk (i,z)) (board hk (revise hk p i)) := by
  have original := (p.tagged i e).1
  refine ⟨?_,?_,p.change_at (picture hk) convert (expand hk) (conversions hk) i original⟩
  · rw [board,Draft.map_first,e]
    rfl
  · change (board hk p).localAt i = _
    rw [board,Draft.map_local,original]
    rfl

/-- Every independently selected eager port has a matching unique
source-machine focus and a nonempty one-edit continuation from the
current page. A quiet edit must still consume its address. -/
theorem covers (hk : 1 < k) (p : Page R k C) (z : Stamp k)
    (owed : (board hk p).first = some z) :
    ∃ x : Job R k, p.first = some (z.1,x) ∧ stamp hk (z.1,x) = z ∧
      Trace hk p [(z.1,x)] (revise hk p z.1) ∧
      Local (board hk p) z (board hk (revise hk p z.1)) ∧
      ¬p.used z.1 ∧ (revise hk p z.1).used z.1 ∧
      Falls (funds hk (revise hk p z.1)) (funds hk p) := by
  rw [board,Draft.map_first,Option.map_eq_some_iff] at owed
  obtain ⟨⟨i,x⟩,e,rfl⟩ := owed
  have tag := p.tagged i e
  exact ⟨x,e,rfl,.one e,at_occurrence hk e,tag.2,
    p.consumes (expand hk) (fun _ => spread_used _) _ tag.1,decreases hk e⟩

theorem follows {hk : 1 < k} {p q : Page R k C} {es : List (Event R k)}
    (h : Trace hk p es q) : History (board hk p) (es.map (stamp hk)) (board hk q) := by
  induction h with
  | nil => exact .nil _
  | cons e _ ih => exact .cons (at_occurrence hk e) ih

def input (hk : 1 < k) (u : Handle R k C) := project hk (.authored u)

theorem begins (hk : 1 < k) (u : Handle R k C) :
    board hk (start u) = .port (StockReadyAll.kickoff (input hk u)) :=
  congrArg Draft.port (kickoff hk u)

theorem end_closed (hk : 1 < k) (u : Handle R k C) :
    (board hk (run hk u).result).todo = [] := by
  rw [board,Draft.map_todo,(run hk u).closed]
  rfl

theorem ordinary (hk : 1 < k) (u : Handle R k C) :
    let a := run hk u
    let w := well_iff.mp u.sorted
    (input hk u).erase.audit k (bracket C) = true ∧
    History (.port (StockReadyAll.kickoff (input hk u))) (a.log.map (stamp hk)) (board hk a.result) ∧
    ((board hk a.result).finish w (end_closed hk u)).val = output hk u ∧
    (output hk u).audit k (bracket C) = true ∧
    Moves (a.log.map (fun z => costSteps hk z.2.2)).sum [launch hk u] [] := by
  intro a w
  refine ⟨(input hk u).erase_audit u.sorted,?_,?_,output_audit hk u,
    (complete hk u).2.2.2.2.1⟩
  · rw [←begins]
    exact follows a.actual
  · exact a.result.map_finish (picture hk) w a.closed (end_closed hk u)

#print axioms covers
#print axioms follows
#print axioms ordinary

end Eager
end StockSponsor.Live

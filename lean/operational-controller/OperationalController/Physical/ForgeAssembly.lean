import OperationalController.Physical.StrategyCore
/-! Original rule-only postfix assembler with explicit renaming instructions. -/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen
open RichGentzen
def rules : Tree → Nat
  | .bot | .clash .. | .clashE .. | .impossible .. => 1
  | .notT _ t | .notF _ t | .andT _ _ t | .allT _ _ _ t | .fresh _ _ _ t
  | .betaT _ _ _ t | .betaF _ _ _ t => rules t + 1
  | .andF _ _ t u => rules t + rules u + 1


end StockSponsor.Live.Gentzen


/-!
**Search terms** · postfix execution of finite guarded proofs |
one ordered inference per instruction | capture-free transport of
one instruction. Adapt the two premise stack argument of
WOEditor.Reserve.Spool to RichGentzen.Tree with its own arities and
explicit transport of arithmetic lines and eigenparameters.
-/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Forge
open RichGentzen

/-- No premise and no whole proof can be carried by an instruction. -/
inductive Rule where
  | bot
  | clash (x y : E)
  | clashE (l : Line)
  | impossible (x : E) (l : Line)
  | notT (a : E)
  | notF (a : E)
  | andT (a b : E)
  | andF (a b : E)
  | allT (s : Nat) (a w : E)
  | fresh (s : Nat) (a : E) (n : Nat)
  | betaT (s : Nat) (a w : E)
  | betaF (s : Nat) (a w : E)

def Rule.infer : Rule → List Tree → Option (List Tree)
  | .bot,l => some (.bot::l)
  | .clash x y,l => some (.clash x y::l)
  | .clashE d,l => some (.clashE d::l)
  | .impossible x d,l => some (.impossible x d::l)
  | .notT a,t::l => some (.notT a t::l)
  | .notF a,t::l => some (.notF a t::l)
  | .andT a b,t::l => some (.andT a b t::l)
  | .andF a b,u::t::l => some (.andF a b t u::l)
  | .allT s a w,t::l => some (.allT s a w t::l)
  | .fresh s a n,t::l => some (.fresh s a n t::l)
  | .betaT s a w,t::l => some (.betaT s a w t::l)
  | .betaF s a w,t::l => some (.betaF s a w t::l)
  | _,_ => none

def Rule.relabel (r : Map) : Rule → Rule
  | .bot => .bot
  | .clash x y => .clash (act r x) (act r y)
  | .clashE d => .clashE (line r d)
  | .impossible x d => .impossible (act r x) (line r d)
  | .notT a => .notT (act r a)
  | .notF a => .notF (act r a)
  | .andT a b => .andT (act r a) (act r b)
  | .andF a b => .andF (act r a) (act r b)
  | .allT s a w => .allT s (act r a) (act r w)
  | .fresh s a n => .fresh s (act r a) (r n)
  | .betaT s a w => .betaT s (act r a) (act r w)
  | .betaF s a w => .betaF s (act r a) (act r w)

def instructions : Tree → List Rule
  | .bot => [.bot]
  | .clash x y => [.clash x y]
  | .clashE d => [.clashE d]
  | .impossible x d => [.impossible x d]
  | .notT a t => instructions t ++ [.notT a]
  | .notF a t => instructions t ++ [.notF a]
  | .andT a b t => instructions t ++ [.andT a b]
  | .andF a b t u => instructions t ++ instructions u ++ [.andF a b]
  | .allT s a w t => instructions t ++ [.allT s a w]
  | .fresh s a n t => instructions t ++ [.fresh s a n]
  | .betaT s a w t => instructions t ++ [.betaT s a w]
  | .betaF s a w t => instructions t ++ [.betaF s a w]

theorem renamed (r : Map) (t : Tree) :
    (instructions t).map (Rule.relabel r) = instructions (move r t) := by
  induction t <;> simp_all only [instructions,List.map_append,List.map_cons,List.map_nil,
    Rule.relabel,move]

theorem amount (t : Tree) : (instructions t).length = rules t := by
  induction t <;> simp_all only [instructions,List.length_append,List.length_cons,
    List.length_nil,rules]

def eval : List Rule → Option (List Tree) → Option (List Tree)
  | [],s => s
  | r::l,s => eval l (s.bind r.infer)

theorem eval_append (l w : List Rule) (s : Option (List Tree)) :
    eval (l++w) s = eval w (eval l s) := by
  induction l generalizing s with
  | nil => rfl
  | cons r l ih => exact ih _

theorem executed (t : Tree) (l : List Tree) :
    eval (instructions t) (some l) = some (t::l) := by
  induction t generalizing l <;> simp only [instructions,eval_append, *] <;> rfl

#print axioms renamed
#print axioms amount
#print axioms executed
end StockSponsor.Live.Gentzen.Forge



/-!
**Search terms** · defer capture-free weakening to the guarded
instruction that consumes it | exact per-rule renaming count,
including multiple enclosing weakenings.
-/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Forge
open RichGentzen

structure Shift where
  floor : Nat
  offset : Nat

def Shift.map (s : Shift) : Map := fun n => if n < s.floor then n else n + s.offset
def change (C D : Br) : Shift := ⟨bound C,bound D⟩

structure Job where
  rule : Rule
  shifts : List Shift

def Job.read (j : Job) := j.shifts.foldl (fun r a => Rule.relabel a.map r) j.rule
def Job.lift (a : Shift) (j : Job) := { j with shifts := j.shifts ++ [a] }

abbrev Plan := List Job

def one (r : Rule) : Plan := [⟨r,[]⟩]
def copy (t : Tree) : Plan := (instructions t).map (fun r => ⟨r,[]⟩)
def under (C D : Br) (v : Plan) : Plan := v.map (Job.lift (change C D))
def renamings (v : Plan) := (v.map fun j => j.shifts.length).sum

def Builds (v : Plan) (t : Tree) := v.map Job.read = instructions t

variable {v w : Plan} {t u : Tree}

theorem length (a : Builds v t) : v.length = rules t := by
  rw [←List.length_map (f:=Job.read),a,amount]

theorem copied (t : Tree) : Builds (copy t) t := by
  unfold Builds copy
  rw [List.map_map]
  exact List.map_id _

theorem Job.read_lift (a : Shift) (j : Job) :
    (j.lift a).read = Rule.relabel a.map j.read := by
  simp only [Job.lift,Job.read,List.foldl_append,List.foldl_cons,List.foldl_nil]

theorem Builds.under (a : Builds v t) (C D : Br) :
    Builds (Forge.under C D v) (weaken C D t) := by
  unfold Forge.under Builds weaken
  rw [List.map_map,←renamed (clear C D) t,←a,List.map_map]
  exact List.map_congr_left (fun j _ => j.read_lift (change C D))

theorem renamings_copy (t : Tree) : renamings (copy t) = 0 := by
  rw [renamings,copy,List.map_map]
  induction instructions t with
  | nil => rfl
  | cons _ _ ih => exact (Nat.zero_add _).trans ih

theorem renamings_append (v w : Plan) :
    renamings (v++w) = renamings v + renamings w := by
  rw [renamings,List.map_append,List.sum_append]; rfl

theorem renamings_under (v : Plan) (C D : Br) :
    renamings (under C D v) = renamings v + v.length := by
  induction v with
  | nil => rfl
  | cons j l ih =>
    simp only [renamings,under,List.map_cons,List.sum_cons,List.length_cons,Job.lift,
      List.length_append,List.length_nil] at *
    omega

def pair (a b : E) (v w : Plan) := v ++ w ++ one (.andF a b)

theorem Builds.pair (h : Builds v t) (g : Builds w u) (a b : E) :
    Builds (Forge.pair a b v w) (.andF a b t u) := by
  rw [Builds,Forge.pair,List.map_append,List.map_append,h,g]; rfl

#print axioms copied
#print axioms Builds.under
#print axioms renamings_under
#print axioms Builds.pair
end StockSponsor.Live.Gentzen.Forge



/-!
**Search terms** · literal guarded tree assembly | one instruction
loads one rule, transports it once, or consumes its ordered premises.
Reject stack underflow and overlapping rule buffers. Every reachable
prefix succeeds on the emitted code.
-/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen.Forge
open RichGentzen

inductive Step where
  | load (r : Rule)
  | adjust (s : Shift)
  | infer

abbrev State := Option Rule × List Tree

def Step.apply : Step → State → Option State
  | .load r,(none,l) => some (some r,l)
  | .adjust s,(some r,l) => some (some (r.relabel s.map),l)
  | .infer,(some r,l) => (r.infer l).map (fun u => (none,u))
  | _,_ => none

def run : List Step → Option State → Option State
  | [],s => s
  | a::l,s => run l (s.bind a.apply)

def clearStack (l : List Tree) : State := (none,l)
def start := clearStack []
def code (j : Job) := Step.load j.rule :: j.shifts.map Step.adjust ++ [.infer]
def script (v : Plan) := v.flatMap code

theorem follow (l w : List Step) (s : Option State) :
    run (l++w) s = run w (run l s) := by
  induction l generalizing s with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem failed (l : List Step) : run l none = none := by
  induction l with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem applied (a : List Shift) (r : Rule) (s : List Tree) :
    run (a.map Step.adjust) (some (some r,s)) =
      some (some (a.foldl (fun r b => r.relabel b.map) r),s) := by
  induction a generalizing r with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem built (j : Job) (l : Option (List Tree)) :
    run (code j) (l.map clearStack) = (l.bind j.read.infer).map clearStack := by
  cases l with
  | none => exact failed _
  | some l =>
    change run (j.shifts.map Step.adjust ++ [.infer]) (some (some j.rule,l)) = _
    rw [follow,applied]; rfl

theorem run_eq (v : Plan) (l : Option (List Tree)) :
    run (script v) (l.map clearStack) = (eval (v.map Job.read) l).map clearStack := by
  induction v generalizing l with
  | nil => rfl
  | cons j v ih =>
    change run (code j ++ script v) _ = _
    rw [follow,built,ih]; rfl

theorem Builds.correct {v : Plan} {t : Tree} (a : Builds v t) :
    run (script v) (some start) = some (clearStack [t]) := by
  have e := run_eq v (some [])
  rw [a,executed] at e
  exact e

theorem Builds.safe {v : Plan} {t : Tree} (a : Builds v t) {l : List Step}
    (h : l <+: script v) : ∃ s, run l (some start) = some s := by
  obtain ⟨w,b⟩ := h
  have e := a.correct
  rw [←b,follow] at e
  cases z : run l (some start) with
  | some s => exact ⟨s,rfl⟩
  | none => rw [z,failed] at e; contradiction

theorem cost (v : Plan) : (script v).length = 2*v.length + renamings v := by
  induction v with
  | nil => rfl
  | cons j v ih =>
    change (code j ++ script v).length = _
    rw [List.length_append,ih,code]
    simp only [renamings,List.length_cons,List.length_append,List.length_map,List.length_nil,
      List.map_cons,List.sum_cons]
    omega

#print axioms Builds.correct
#print axioms Builds.safe
#print axioms cost
end StockSponsor.Live.Gentzen.Forge

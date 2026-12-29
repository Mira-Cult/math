import OperationalController.Physical.NormalizerRun
import SourceProofTransport.Indexed.StockIndexedCutTreeLift
import GuardedSequentEditor.Occurrence.LogicalBase
/-! Exact source display reconstruction: EagerId, EagerBuild, EagerShape. -/

/-!
**Search terms** · occurrence preserving eta | actual indexed cut tree |
identity thinning | exact administrative publication |
no exchange of equal prints | expansion of general identity

The eager proof calculus and its contractions here use only
Full.ITree, ReadyAll and the original printer. No program counter,
source handle, price or oracle occurs in the definition of Redex.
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
open StockLazyShellLocal (Thin.front)
open StockReadyMath (liftRead)

/-- The syntactic identity thinning records one open-and-enter
boundary. Even duplicate rows keep their physical slots. -/
def same : (F : Frame) → ThinMap F F
  | [] => .nil
  | x::xs => .cons ⟨0,rfl⟩ (Thin.front x (same xs))

theorem pullFront {x : Row} (v : StockReadyAll.Value k C x.sign)
    (g : StockReadyAll.Env k C F) (m : ThinMap F D) :
    (StockReadyAll.Env.cons (r:=x) v g).pull (Thin.front x m) = g.pull m := by
  induction m with
  | nil => rfl
  | @cons r s D p m ih =>
    change StockReadyAll.Env.cons (r:=⟨r,s⟩)
        ((StockReadyAll.Env.cons (r:=x) v g).read (liftRead p x))
        ((StockReadyAll.Env.cons (r:=x) v g).pull (Thin.front x m)) = _
    rw [StockReadyAll.Env.read_old,ih]
    rfl

theorem pullSame (g : StockReadyAll.Env k C F) : g.pull (same F) = g := by
  induction F with
  | nil => cases g; rfl
  | cons x xs ih =>
    cases g with
    | cons v g =>
      rw [same,StockReadyAll.Env.pull,pullFront,ih]
      rfl

theorem paintFront (ρ : Ren k) (x : Row) (m : ThinMap F D) :
    thinMap ρ (Thin.front x m) = Thin.front (mapRow ρ x) (thinMap ρ m) := by
  induction m with
  | nil => rfl
  | cons p _ ih =>
    exact congrArg (ThinMap.cons (liftRead (readMap ρ p) (mapRow ρ x))) ih

theorem paintSame (ρ : Ren k) (F : Frame) : thinMap ρ (same F) = same (mapFrame ρ F) := by
  induction F with
  | nil => rfl
  | cons x xs ih =>
    rw [same,thinMap,paintFront,ih]
    rfl

variable {a : E} {l r : Role}
def twin (l r : Role) (a : E) : Frame := [⟨l,pos a⟩,⟨r,neg a⟩]

def etaTree (a : E) := StockReadyAll.idEmit (StockReadyAll.idDepth a + 1) [pos a,neg a] a

theorem eta_checked (l r : Role) (w : OK k [] a .fm) :
    (StockLogicalBase.embed (etaTree a)).check k (bracket (twin l r a)) = true := by
  rw [StockLogicalBase.embed_check]
  exact StockReadyAll.idEmit_checked w (Nat.lt_succ_self _) (by simp [twin,bracket]) (by simp [twin,bracket])

/-- Annotate only the isolated eta proof. Its outer interface has one
read per polarity. The map back to the actual frame is given separately. -/
def expandId (l r : Role) (w : OK k [] a .fm) : SourceTree k (twin l r a) :=
  (Full.Lift.annotateTree _ _ [] _ (eta_checked l r w)).val

theorem expandId_exact (l r : Role) (w : OK k [] a .fm) :
    (expandId l r w).erase = StockLogicalBase.embed (etaTree a) :=
  (Full.Lift.annotateTree _ _ [] _ (eta_checked l r w)).property

def pick (p : Read F l (pos a)) (q : Read F r (neg a)) : ThinMap F (twin l r a) :=
  .cons p (.cons q .nil)

/-- Keep the *old* identity proof under a later caller substitution.
The identity expansion of the new matrix need not have the same shape. -/
inductive Eta (k : Nat) (l r : Role) : {a : E} → SourceTree k (twin l r a) → Prop where
  | base {a : E} (w : OK k [] a .fm) : Eta k l r (expandId l r w)
  | shift {a : E} {p : SourceTree k (twin l r a)} (ρ : Ren k) :
      Eta k l r p → Eta k l r (a:=paint (lookup ρ) a) (treeMap ρ p)

/-- Existing eager explicit-substitution reductions plus the admissible
contraction of an isolated expanded identity against its two actual
operands. There is no permission to substitute a proof of an arbitrary
end sequent or to read another occurrence of the same formula. -/
inductive Redex (k : Nat) (C : Frame) : StockReadyAll.Cmd k C → StockReadyAll.Action k C → Prop where
  | ready (x : StockReadyAll.Cmd k C) : Redex k C x (StockReadyAll.step x)
  | eta {F : Frame} {a : E} {l r : Role} (p : Read F l (pos a)) (q : Read F r (neg a))
      {t : SourceTree k (twin l r a)} (g : StockReadyAll.Env k C F) :
      Eta k l r t → Redex k C (.exec (.thin (pick p q) t) g)
        (.go (.play (g.read p) (g.read q) (.nil a)))

theorem release (t : SourceTree k F) (g : StockReadyAll.Env k C F) :
    StockReadyAll.step (.exec (.thin (same F) t) g) = .go (.exec t g) := by
  rw [StockReadyAll.step,StockReadyAll.execStep,pullSame]

#print axioms pullSame
#print axioms paintSame
#print axioms expandId_exact
#print axioms release

end Eager
end StockSponsor.Live


/-!
**Search terms** · source materialization | finite eager indexed proof |
actual provider bodies | before any interaction | mass of source plan |
all lexical closures | projected cut syntax

Compute an honest indexed proof with cuts and ordered thinnings from
each piece of code. Reuse the structural decrease of StockSponsorIssue.
The second coordinate peels outer scope operators without inspecting an
environment. This compiler never executes a command.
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

/-- Missing-head exclusion from Front. A general identity also needs
a sorted formula for its isolated expansion. -/
def Prepared : Head R k F → Prop
  | .ident (a:=a) _ _ => OK k [] a .fm
  | .uncompiled .. => False
  | _ => True

theorem prepared (hk : 1 < k) (c : Code R k F) : Prepared (revealHead hk c) := by
  induction c with
  | authored u =>
    have ok := selectedCompiled hk (.authored u)
    cases e : revealHead hk (.authored u) with
    | ident l _ => exact (well_iff.mp u.sorted) _ l.mem
    | uncompiled => rw [e] at ok; exact False.elim ok
    | _ => trivial
  | paint ρ u ih =>
    rw [revealHead]
    cases e : revealHead hk u <;> rw [e] at ih
    case ident => exact RichGentzen.Internal.repaint ih (StockScopeReady.lookup_typed ρ)
    all_goals first | trivial | contradiction
  | cast e u ih =>
    cases e
    rw [revealHead]
    cases h : revealHead hk u <;> rw [h] at ih <;> exact ih
  | _ => trivial

abbrev Prior (R : Root) (hk : 1 < k) (p : Plan) :=
  ∀ {J : Frame} (d : Code R k J), (StockSponsor.write hk d).mass < p.mass → SourceTree k J

def rule (hk : 1 < k) (i : Instr (Code R k) k F)
    (sub : Prior R hk (instruction (StockSponsor.write hk) i)) : SourceTree k F := by
  cases i with
  | thin m c => exact .thin m (sub c (by simp [Plan.mass,instruction,thin] <;> omega))
  | cut a l r h p q =>
    exact .cut a l r h
      (sub p (by simp [Plan.mass,Arg.mass,instruction,cut] <;> omega))
      (sub q (by simp [Plan.mass,Arg.mass,instruction,cut] <;> omega))
  | andT a b l r h p =>
    exact .andT a b l r h (sub p (by simp [Plan.mass,Arg.mass,instruction,splitAt] <;> omega))
  | andF a b l r h p q =>
    exact .andF a b l r h
      (sub p (by simp [Plan.mass,Arg.mass,instruction,offer,give] <;> omega))
      (sub q (by simp [Plan.mass,Arg.mass,instruction,offer,give] <;> omega))
  | fresh s a n l h hf p =>
    exact .fresh s a n l h hf (sub p (by simp [Plan.mass,Arg.mass,instruction,family,give] <;> omega))
  | notT a r h p => exact .notT a r h (sub p (by simp [Plan.mass,Arg.mass,instruction,extend] <;> omega))
  | notF a r h p => exact .notF a r h (sub p (by simp [Plan.mass,Arg.mass,instruction,extend] <;> omega))
  | allT s a t r h ht p =>
    exact .allT s a t r h ht (sub p (by simp [Plan.mass,Arg.mass,instruction,extend] <;> omega))
  | betaT s a t l h p =>
    exact .betaT s a t l h (sub p (by simp [Plan.mass,Arg.mass,instruction,aliasAt] <;> omega))
  | betaF s a t l h p =>
    exact .betaF s a t l h (sub p (by simp [Plan.mass,Arg.mass,instruction,aliasAt] <;> omega))
  | bot h => exact .bot h
  | ident a b h j => exact .ident a b h j
  | clashE l h => exact .clashE l h
  | impossible x l => exact .impossible x l

def sealedBody (hk : 1 < k) (m : Mount k D F) (t : SourceTree k D)
    (sub : Prior R hk (.reserve (literal t))) : SourceTree k F :=
  .thin (same F) (sub (m.install (.ready t)) (by
    rw [write_mount]
    change (literal t).mass < Plan.mass (.reserve (literal t))
    exact Nat.lt_succ_self _))

def build (hk : 1 < k) (h : Head R k F) (ok : Prepared h)
    (sub : Prior R hk (head hk (StockSponsor.write hk) h)) : SourceTree k F := by
  cases h with
  | rule i => exact rule hk i sub
  | ident l r => exact .thin (pick l r) (expandId _ _ ok)
  | demand l m => exact sealedBody hk m (material hk l) sub
  | guard g m => exact sealedBody hk m (guardBody hk g).body sub
  | uncompiled => exact False.elim ok

def layers {F : Frame} : Code R k F → Nat
  | .cast _ p | .paint _ p => layers p + 1
  | _ => 0

def project (hk : 1 < k) {F : Frame} (c : Code R k F) : SourceTree k F :=
  match c with
  | .paint ρ p => treeMap ρ (project hk p)
  | .cast e p => transport e (project hk p)
  | p => build hk (revealHead hk p) (prepared hk p) (fun d _ => project hk d)
termination_by ((StockSponsor.write hk c).mass,layers c)
decreasing_by
  · apply Prod.Lex.right
    exact Nat.lt_succ_self _
  · apply Prod.Lex.right
    exact Nat.lt_succ_self _
  · apply Prod.Lex.left
    rw [write_eq hk p]
    assumption

theorem project_paint (hk : 1 < k) (ρ : Ren k) (p : Code R k F) :
    project hk (.paint ρ p) = treeMap ρ (project hk p) := by rw [project]

theorem project_cast (hk : 1 < k) (e : F = D) (p : Code R k F) :
    project hk (.cast e p) = transport e (project hk p) := by rw [project]

theorem scope (hk : 1 < k) : ScopePicture (sourceScopes R k) (project hk) := by
  constructor <;> intros <;> simp only [sourceScopes] <;> erw [project_cast,project_paint] <;> rfl

#print axioms prepared
#print axioms project
#print axioms scope

end Eager
end StockSponsor.Live


/-!
**Search terms** · head-for-head eager correspondence | real cut source |
actual ordered identity reads | exact body of mounted provider |
old capture commuting with specialization | guard publication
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

def Shape (hk : 1 < k) : Head R k F → SourceTree k F → Prop
  | .rule i,t => t = i.picture (project hk)
  | .ident l r,t => ∃ p, Eta k _ _ p ∧ t = .thin (pick l r) p
  | .demand l m,t => t = .thin (same F) (project (R:=R) hk (m.install (.ready (material hk l))))
  | .guard g m,t => t = .thin (same F) (project (R:=R) hk (m.install (.ready (guardBody hk g).body)))
  | .uncompiled ..,_ => False

theorem build_shape (hk : 1 < k) (h : Head R k F) (ok : Prepared h) :
    Shape hk h (build hk h ok (fun c _ => project hk c)) := by
  cases h with
  | rule i => cases i <;> rfl
  | ident l r => exact ⟨_,.base ok,rfl⟩
  | demand | guard => rfl
  | uncompiled => contradiction

theorem shape_paint (hk : 1 < k) (ρ : Ren k) (h : Head R k F) (t : SourceTree k F)
    (e : Shape hk h t) : Shape hk (h.paint ρ) (treeMap ρ t) := by
  cases h with
  | rule i =>
    unfold Shape at e
    rw [e]
    exact (StockLazyUnifiedCommand.paintHeadPicture ρ i Code.paint (project hk)
      (fun ρ {_} q => project_paint hk ρ q)).symm
  | ident l r =>
    obtain ⟨p,ok,rfl⟩ := e
    exact ⟨_,.shift ρ ok,rfl⟩
  | demand | guard =>
    simp only [Shape] at e
    rw [e]
    simp only [Head.paint,Shape,treeMap,paintSame,Mount.install,project_paint]
  | uncompiled => contradiction

theorem shape_cast (hk : 1 < k) (e : F = D) (h : Head R k F) (t : SourceTree k F)
    (w : Shape hk h t) : Shape hk (h.cast e) (transport e t) := by
  cases e
  cases h with
  | rule | ident | uncompiled => exact w
  | demand | guard =>
    simp only [Head.cast,Shape,Mount.install,project_cast]
    exact w

theorem shape (hk : 1 < k) (c : Code R k F) :
    Shape hk (revealHead hk c) (project hk c) := by
  induction c with
  | paint ρ c ih =>
    rw [revealHead,project_paint]
    exact shape_paint hk ρ _ _ ih
  | cast e c ih =>
    rw [revealHead,project_cast]
    exact shape_cast hk e _ _ ih
  | _ =>
    rw [project]
    · exact build_shape hk _ _
    · intro _ _ _ e bad; cases e; cases bad
    · intro _ _ _ bad; cases bad

theorem exact_rule (hk : 1 < k) {c : Code R k F} {i : Instr (Code R k) k F}
    (e : revealHead hk c = .rule i) : project hk c = i.picture (project hk) := by
  have h := shape hk c
  rw [e] at h
  exact h

/-- Literal trees are fixed pointwise. No recolouring, read lookup
or proof search occurs at insertion. -/
theorem unchanged (hk : 1 < k) (t : SourceTree k F) :
    project hk (Code.ready (R:=R) t) = t := by
  induction t <;> rw [exact_rule hk (i:=readyHead _ Code.ready) rfl] <;>
    simp only [readyHead,Instr.picture, *]

theorem project_cut (hk : 1 < k) {c : Code R k F} {a : E} {l r : Role}
    {h : a.kind k [] = some .fm} {p : Code R k (⟨l,neg a⟩::F)}
    {q : Code R k (⟨r,pos a⟩::F)}
    (chosen : revealHead hk c = .rule (.cut a l r h p q)) :
    project hk c = .cut a l r h (project hk p) (project hk q) := exact_rule hk chosen

#print axioms shape
#print axioms unchanged
#print axioms project_cut

end Eager
end StockSponsor.Live

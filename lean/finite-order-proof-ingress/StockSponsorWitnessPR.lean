import StockSponsorGuardSelection
/-!
**Search terms** · allL exR witness obligations | source guard quotation |
primitive recursive branch split | real prefix length | nominal proof address

Specializing the actual canonical arc fixes the two different quantifier
prefixes. It also supplies the inherited nominal order, without copying
the scope from a separately chosen request.
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Static
open Aperture.Bridge (PR test)
open Aperture.Batch (encode decode decoded)
open Aperture.Code (unary one two left right pair inc pred constant consCode hd tl
  chooseZero eqIf ltIf add sub)
open StockIndexedUnifiedPRScaffold (vec nodeCode)

variable {X Y Z A B C : Type} {u v w : X → Nat} {r : X → Nat → Nat → Prop}

open RichGentzen RichGentzen.Signed
open Z3Source (SortTy NumTm Tm Fm Pf Seq)
open StockIndexedUnifiedPRPaint (termWord)
open StockIndexedUnifiedFiniteWords (signWord)
open StockIndexedUnifiedPRArithmetic (inspectWord inspectVec inspectNode)
open StockIndexedSourcePRScope (packVec)

open StockIndexedCutTree (Frame Row Role Read)
open StockIndexedCutTree.Full (ILine ITree)
open StockIndexedCutTree.Full.Lift (firstRead chooseRead annotateLine annotateTree rewriteLine)
open StockLogicalBase (embed)
open StockIndexedCutTree renaming bracket → rows

open StockTheoryLeafEnvelope (Root Sealed construct Reply Kit)
open StockLazyShellLocal (Handle Leaf)
open StockPreparedReady (prepareStart Installed)
open StockRetainedTheory (constructRetained constructExact)
open StockAllTheoryReadyUnified (policy)
variable {R : Root} {k : Nat} {F : Frame} {h : Handle R k F}

open Z3Source (Ctx)
open StockLogicalInput23 (GuardKey GuardRequest GuardBasis variableKey keyIndex guardKeys provideGuard)
open StockLazyUnifiedFront (Guard)
open StockSourceGuardTotal (K)
open StockLazyUnifiedGuardPublish (GuardBody variableFormula)
open StockIndexedUnifiedGuardSelector (chooseGuardBody variableCandidate)
open StockTheoryLeafEnvelope (nominal Binder)
open StockTheoryNatCovKits (selfLayout)
open StockScopedLinkedNumber (prepareNumber)
open RichGentzen.Internal (CutTree)

open StockLazyLogicalPlan (recipeChoices scopeFrame)
open StockTheoryLeafEnvelope (Cursor)
open StockCanonicalArcAll (specializes)
open Z3Source (Site infer)
open StockCanonicalArc (Wanted)

namespace Port

def witness (ex : Bool) (l : Scope) (c : Ctx) (q : Seq) (s : SortTy) (a : Fm) (w : Tm) :=
  let C := Scope.roof l c q
  let h := Scope.expression (Scope.bind l s) a
  let t := Scope.term l w
  let G := E.guard s (.slot 0)
  let g := E.plug t 0 G
  let b := E.plug t 0 h
  if ex then
    let U := E.all s.level (.neg (.conj G h))
    let j := E.conj g b
    quote l c w 4 g (neg g :: neg j :: pos (.neg j) :: pos U :: C)
  else
    let d := E.conj g (.neg b)
    quote l c w 3 g (neg g :: neg d :: pos (.neg d) :: C)

variable {path : Site} {q : Seq} {s : SortTy} {a : Fm} {w : Tm}
  {d : Pf} {r : GuardRequest} {xs : List Wanted}

theorem allL {c : Cursor} (chk : infer c.ctx c.proof = some q)
    (head : c.proof = .allL s a w d)
    (actual : recipeChoices c path = some (xs,some r)) :
    request r = witness false (Scope.trace c.binders) c.ctx q s a w := by
  have mapped := congrArg (Option.map (fun x => x.2.map request)) actual
  rw [head] at chk
  cases h : infer c.ctx d with
  | none => simp [recipeChoices,head,specializes,chk,h] at actual
  | some child =>
    simp only [recipeChoices,head,specializes,chk,h,Option.bind_eq_bind,Option.bind_some,
      Option.map_some] at mapped
    simpa [witness,request,prior,scopeFrame,Scope.roof,Scope.expression,Scope.term,
      Scope.bind_eq,Scope.trace_eq,List.map_map,Function.comp_def] using! mapped.symm

theorem exR {c : Cursor} (chk : infer c.ctx c.proof = some q)
    (head : c.proof = .exR s a w d)
    (actual : recipeChoices c path = some (xs,some r)) :
    request r = witness true (Scope.trace c.binders) c.ctx q s a w := by
  have mapped := congrArg (Option.map (fun x => x.2.map request)) actual
  rw [head] at chk
  cases h : infer c.ctx d with
  | none => simp [recipeChoices,head,specializes,chk,h] at actual
  | some child =>
    simp only [recipeChoices,head,specializes,chk,h,Option.bind_eq_bind,Option.bind_some,
      Option.map_some] at mapped
    simpa [witness,request,prior,scopeFrame,Scope.roof,Scope.expression,Scope.term,
      Scope.bind_eq,Scope.trace_eq,List.map_map,Function.comp_def] using! mapped.symm

theorem left (hk : 1 < k) (g : Guard R k F) (hd : g.owner.source.cursor.proof = .allL s a w d) :
    literal (guardBody hk g).body =
      witness false (Scope.trace g.owner.source.cursor.binders) g.owner.source.cursor.ctx
        g.owner.source.header s a w := by
  have issued := g.sealed.actual
  rw [g.aperture.original] at issued
  exact (selected hk g).trans (allL g.owner.source.checked hd issued)

theorem right (hk : 1 < k) (g : Guard R k F) (hd : g.owner.source.cursor.proof = .exR s a w d) :
    literal (guardBody hk g).body =
      witness true (Scope.trace g.owner.source.cursor.binders) g.owner.source.cursor.ctx
        g.owner.source.header s a w := by
  have issued := g.sealed.actual
  rw [g.aperture.original] at issued
  exact (selected hk g).trans (exR g.owner.source.checked hd issued)

end Port

def Rep.Port_witness {e : X → Bool} {l : X → Scope} {c : X → Ctx} {q : X → Seq}
    {s : X → SortTy} {a : X → Fm} {w : X → Tm} (choice : Rep u e) (f : Rep u l)
    (ctx : Rep u c) (hdr : Rep u q) (sort : Rep u s) (body : Rep u a) (p : Rep u w) :
    Rep u (fun x => Port.witness (e x) (l x) (c x) (q x) (s x) (a x) (w x)) := by
  simp only [Port.witness]
  apply Rep.ifBit choice
  all_goals assemble_words

#print axioms Port.left
#print axioms Port.right
#print axioms Rep.Port_witness
end StockSponsor.Static

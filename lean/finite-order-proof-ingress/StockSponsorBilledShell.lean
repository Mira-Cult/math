import StockSponsorStructuralCodes
/-!
**Search terms** · exact binary shell prices | signed cut and conjunction-right |
ordered split frame | actual authored pivots | PR scope transport

StockIndexedSponsorForkQuotient.signedCut and signedBoth work at
explicit blocks. Here we discharge the transport casts made by the
two actual reveal operations and recover their child source words.
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Static
open Aperture.Bridge (PR test)
open Aperture.Batch (encode decode decoded)
open Aperture.Code (unary one two left right pair inc pred constant consCode hd tl
  chooseZero eqIf ltIf add sub)
open Aperture.Tier.RigidLazyCompiler.SourceCodes (proof nodeArgSmaller)
open StockIndexedUnifiedPRScaffold (vec nodeCode)
open StockIndexedUnifiedPRArithmetic (inspectWord inspectVec inspectNode)
open Z3Source (SortTy NumTm Tm Fm Pf Seq Ctx Site infer)
open RichGentzen RichGentzen.Signed
open StockIndexedCutTree (Frame Role Read Row ThinMap)
open StockIndexedCutTree renaming bracket → rows
open StockTheoryLeafEnvelope (Root Cursor nominal move moveWith seek asRule)
open StockLazyShellLocal (Handle Origin hdr)
open StockLazyUnifiedFront (Code Head originalHead revealHead)
open StockLazyLogicalPlan (routeIndices)
open Occurrence

variable {X Y Z A B : Type} {u v w : X → Nat} {r : X → Nat → Nat → Prop}
variable {R : Root} {k : Nat} {F D P : Frame} {h : Handle R k F}

open StockLazyShellLocal (View sideG sideL sideR seekKid splitFrame)
open StockLazyTerminal (prepare exactRead)
open StockLazyUnifiedPreparation (guardWidth)
open StockLazyUnifiedFront (thinView)
open StockIndexedCutTree.AndGate (parentIndex readParent readParent_index)
open StockIndexedCutTree.Full.Graft.LazyView (dropSlot)
open StockIndexedCutTree.Full.Graft.LazyStructural
open StockIndexedCutTree.Full.Graft.LazyExchange
open StockLazyStructuralRun (unfocusView focusInput)
open StockIndexedSponsorForkQuotient (listOf routeLength)
open Paths
open Rules


open StockLazyShellLocal (Shell CutInput AndInput revealCut revealAnd revealCutHeader
  revealAndHeader revealAuthCut revealAuthAnd childCursor)
open StockIndexedCutTree.Full.Graft.LazyView (castThin_mpr_index moveThin_cast andRoute)
open StockIndexedCutTree.Full.Graft.Deferred (branchSlot rotateSlot)
open StockIndexedSponsorForkQuotient (signedCut signedBoth exactCutWrite exactAndWrite
  shellPlan numerical)

namespace Rules

def cut (S : Setting) (p q : Return) : Plan :=
  StockIndexedSponsorForkQuotient.cut (left0 S.1) S.2.2.ant.length S.2.2.suc.length p.2 q.2

def andR (S : Setting) (p q : Return) : Plan :=
  StockIndexedSponsorForkQuotient.both (right0 S.1 S.2.2) (S.2.2.suc.length - 1) p.2 q.2

def current (s : Origin R) : Setting := (s.cursor.ctx,Scope.trace s.cursor.binders,s.header)

def Billed (hk : 1 < k) (s : Origin R) (p q : Pf) (t : Return → Return → Plan)
    (shell : Shell R k F) :=
  ∃ y z : Occurrence, y.address = same (current s) p ∧ z.address = same (current s) q ∧
    shellPlan hk shell = t (answer y) (answer z)

theorem castBilled (hk : 1 < k) (s : Origin R) (p q : Pf) (t : Return → Return → Plan)
    (e : D = F) (shell : Shell R k D) (g : Billed hk s p q t shell) :
    Billed hk s p q t (e ▸ shell) := by cases e; exact g

theorem cast_ids {C D C' D' : Frame} (ce : C = C') (de : D = D')
    (e : ThinMap C' D' = ThinMap C D) (m : ThinMap C D) :
    routeIndices (e.mpr m) = routeIndices m := by
  cases ce
  cases de
  rfl

theorem cutBody (hk : 1 < k) {G : Frame}
    (u : Handle R k (G++P++D)) (a : Fm) (L K : Pf)
    (tag : u.source.cursor.proof = .cut a L K)
    (I : CutInput u.source.cursor.ctx a L K u.source.header) (l r : Role)
    (ok : (form (nominal u.source.cursor.binders) a).kind k [] = some .fm)
    (gEq : rows G = sideG u.source.cursor)
    (pEq : rows P = sideL u.source.cursor I.ant)
    (dEq : rows D = sideR u.source.cursor I.suc) :
    Billed hk u.source L K (cut (current u.source)) (revealCut u a L K tag I l r ok gEq pEq dEq) := by
  let A := form (nominal u.source.cursor.binders) a
  let rx : Row := ⟨r,pos A⟩
  have g : G.length = left0 u.source.cursor.ctx := by
    simpa only [rows,List.length_map,left_width] using congrArg List.length gEq
  have p : P.length = I.ant.length := by
    simpa only [rows,List.length_map,sideL] using congrArg List.length pEq
  have d : D.length = I.suc.length := by
    simpa only [rows,List.length_map,sideR] using congrArg List.length dEq
  apply show ∀ {B : E} {l r : Role} {wf : B.kind k [] = some .fm}
      {v : View R k (⟨l,neg B⟩::(G++P++D))} {w : View R k (⟨r,pos B⟩::(G++P++D))},
      (locate hk v.h).address = same (current u.source) L →
      (locate hk w.h).address = same (current u.source) K →
      shellPlan hk (Shell.cut B l r wf v w) =
        cut (current u.source) (answer (locate hk v.h)) (answer (locate hk w.h)) →
      Billed hk u.source L K (cut (current u.source)) (Shell.cut B l r wf v w) from
    fun {_ _ _ _ v w} x y z => ⟨locate hk v.h,locate hk w.h,x,y,z⟩
  · rfl
  · rfl
  · simp only [shellPlan,cut,current,answer,output,locate]
    rw [cast_ids (congrArg (List.cons rx) (List.append_assoc G P D).symm) rfl,
      signedCut,g,p,d,congrArg Seq.ant I.root,congrArg Seq.suc I.root]

theorem andBody (hk : 1 < k) {focus : Role} {a b : E}
    (u : Handle R k (P++⟨focus,neg (E.conj a b)⟩::D)) (L K : Pf)
    (tag : u.source.cursor.proof = .andR L K)
    (I : AndInput u.source.cursor.ctx L K u.source.header) (l r : Role)
    (aEq : a = form (nominal u.source.cursor.binders) I.lhs)
    (bEq : b = form (nominal u.source.cursor.binders) I.rhs)
    (pEq : rows P = sideG u.source.cursor ++ sideL u.source.cursor I.ant)
    (dEq : rows D = sideR u.source.cursor I.suc) :
    Billed hk u.source L K (andR (current u.source)) (revealAnd u L K tag I l r aEq bEq pEq dEq) := by
  let f : Row := ⟨focus,neg (E.conj a b)⟩
  let lx : Row := ⟨l,neg a⟩
  let rx : Row := ⟨r,neg b⟩
  have p : P.length = left0 u.source.cursor.ctx + I.ant.length := by
    simpa only [rows,List.length_map,sideL,List.length_append,left_width] using
      congrArg List.length pEq
  have d : D.length = I.suc.length := by
    simpa only [rows,List.length_map,sideR] using congrArg List.length dEq
  apply show ∀ {a b : E} {l r : Role} {i : Read (P++f::D) focus (neg (.conj a b))}
      {v : View R k (⟨l,neg a⟩::(P++f::D))} {w : View R k (⟨r,neg b⟩::(P++f::D))},
      (locate hk v.h).address = same (current u.source) L →
      (locate hk w.h).address = same (current u.source) K →
      shellPlan hk (Shell.andF a b l r i v w) =
        andR (current u.source) (answer (locate hk v.h)) (answer (locate hk w.h)) →
      Billed hk u.source L K (andR (current u.source)) (Shell.andF a b l r i v w) from
    fun {_ _ _ _ _ v w} x y z => ⟨locate hk v.h,locate hk w.h,x,y,z⟩
  · rfl
  · rfl
  · simp only [shellPlan,andR,current,answer,output,locate]
    rw [moveThin_cast (List.append_assoc P [lx] (f::D)) (List.append_assoc P [lx] D),
      moveThin_cast (List.append_assoc P [rx] (f::D)) (List.append_assoc P [rx] D)]
    exact (signedBoth lx rx f P D _ _).trans (by
      unfold right0
      rw [p,d,congrArg Seq.ant I.root,congrArg Seq.suc I.root]
      rfl)

#print axioms cutBody
#print axioms andBody
end Rules
end StockSponsor.Static

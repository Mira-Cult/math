import SourceProofTransport.Sponsor.StockSponsorRelationJobs
/-!
**Search terms** · symbolic relation movement | primitive recursive
branch compiler | reverse transitivity | exact continuation stitching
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

open StockPALeavesSymbolicThree (impF impT rightF leftT numberFrom)
open StockPALeavesSymbolicSix (rightT)
open StockSealedRelationTermSelf (Desc NatTerm Mode Request Sketch NumSupport NatView)
open StockScopedLinkedNumber (Basis Layout prepareNumber)
open Numerals (Term)

open Relate

open StockSetRefutePass (CodeRoof)

namespace Relate

local macro "lower " j:ident : tactic =>
  `(tactic|
    (intro x
     unfold $j
     simp only [weight,Link.swap,Link.old,Link.there,D.ht,ht_both,id_eq]
     apply Nat.mul_lt_mul_of_pos_left
     · omega
     · exact Nat.succ_pos _))

def readIn (x : E × E × SortTy × Bool × Link) : Job :=
  .move (D.read x.1 x.2.1) x.2.2.1 x.2.2.2.1 x.2.2.2.2

def readCase : Task (fun x => code (readIn x)) (fun x => rel (readIn x)) (fun x =>
    travel (solve x.2.2.2.1 x.2.2.1) x.2.2.1 (D.read x.1 x.2.1) x.2.2.2.2) := by
  let z : Rep (fun x => code (readIn x)) (fun x => (D.read x.1 x.2.1,x.2.2)) :=
    Rep.answer (fun _ => 1) _
  have v := z.second.second.second
  have s := z.second.first
  have l := z.second.second.first
  have a := Rep.extract z.first.out 1 (fun x => x.1)
    (by intro x; simp [DRec.shape,descr,inspectNode] <;> rfl)
  have b := Rep.extract z.first.out 2 (fun x => x.2.1)
    (by intro x; simp [DRec.shape,descr,inspectNode] <;> rfl)
  exact opening readIn s l a b v (by lower readIn)

def selfIn (x : E × SortTy × Bool × Link) : Job :=
  .move (D.self x.1) x.2.1 x.2.2.1 x.2.2.2

def selfCase : Task (fun x => code (selfIn x)) (fun x => rel (selfIn x)) (fun x =>
    travel (solve x.2.2.1 x.2.1) x.2.1 (D.self x.1) x.2.2.2) := by
  let z : Rep (fun x => code (selfIn x)) (fun x => (D.self x.1,x.2)) :=
    Rep.answer (fun _ => 1) _
  have v := z.second.second.second
  exact (Rep.nil.pair v.Link_roof).finish

def termIn (x : Term × SortTy × Bool × Link) : Job :=
  .move (D.term x.1) x.2.1 x.2.2.1 x.2.2.2

def termCase : Task (fun x => code (termIn x)) (fun x => rel (termIn x)) (fun x =>
    travel (solve x.2.2.1 x.2.1) x.2.1 (D.term x.1) x.2.2.2) := by
  let z : Rep (fun x => code (termIn x)) (fun x => (D.term x.1,x.2)) :=
    Rep.answer (fun _ => 1) _
  have v := z.second.second.second
  exact (Rep.nil.pair v.Link_roof).finish

def linkIn (x : E × E × Bool × SortTy × Bool × Link) : Job :=
  .move (D.link x.1 x.2.1 x.2.2.1) x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2

def linkCase : Task (fun x => code (linkIn x)) (fun x => rel (linkIn x)) (fun x =>
    travel (solve x.2.2.2.2.1 x.2.2.2.1) x.2.2.2.1 (D.link x.1 x.2.1 x.2.2.1) x.2.2.2.2.2) := by
  let z : Rep (fun x => code (linkIn x)) (fun x => (D.link x.1 x.2.1 x.2.2.1,x.2.2.2)) :=
    Rep.answer (fun _ => 1) _
  have v := z.second.second.second
  exact (Rep.nil.pair v.Link_roof).finish

def diagIn (x : E × E × SortTy × Bool × Link) : Job :=
  .move (D.diag x.1 x.2.1) x.2.2.1 x.2.2.2.1 x.2.2.2.2

def diagCase : Task (fun x => code (diagIn x)) (fun x => rel (diagIn x)) (fun x =>
    travel (solve x.2.2.2.1 x.2.2.1) x.2.2.1 (D.diag x.1 x.2.1) x.2.2.2.2) := by
  let z : Rep (fun x => code (diagIn x)) (fun x => (D.diag x.1 x.2.1,x.2.2)) :=
    Rep.answer (fun _ => 1) _
  have v := z.second.second.second
  have s := z.second.first
  have l := z.second.second.first
  have a := Rep.extract z.first.out 1 (fun x => x.1)
    (by intro x; simp [DRec.shape,descr,inspectNode] <;> rfl)
  have b := Rep.extract z.first.out 2 (fun x => x.2.1)
    (by intro x; simp [DRec.shape,descr,inspectNode] <;> rfl)
  simp only [travel,diagonal]
  apply Task.ifBit v.Link_rev
  · refine (pointing diagIn s l a b (v.Link_there v.Link_roof) (by lower diagIn)).bind ?_
    intro _ g p
    exact (opening diagIn (s.via id g) (l.via id g) (a.via id g) (a.via id g) ((v.via id g).Link_old p.second) (by lower diagIn)).endWith
      fun h q => Rep.Static_stitch (p.via id h) q
  · refine (opening diagIn s l a a v (by lower diagIn)).bind ?_
    intro _ g p
    exact (pointing diagIn (s.via id g) (l.via id g) (a.via id g) (b.via id g) ((v.via id g).Link_there p.second) (by lower diagIn)).endWith
      fun h q => Rep.Static_stitch (p.via id h) q

def flipIn (x : D × SortTy × Bool × Link) : Job :=
  .move (D.flip x.1) x.2.1 x.2.2.1 x.2.2.2

def flipCase : Task (fun x => code (flipIn x)) (fun x => rel (flipIn x)) (fun x =>
    travel (solve x.2.2.1 x.2.1) x.2.1 (D.flip x.1) x.2.2.2) := by
  let z : Rep (fun x => code (flipIn x)) (fun x => (D.flip x.1,x.2)) :=
    Rep.answer (fun _ => 1) _
  have v := z.second.second.second
  have s := z.second.first
  have l := z.second.second.first
  have a := Rep.extract z.first.out 1 (fun x => x.1)
    (by intro x; simp [DRec.shape,descr,inspectNode] <;> rfl)
  simp only [travel]
  exact walk flipIn a s l v.Link_swap (by lower flipIn)

def chainIn (x : D × D × SortTy × Bool × Link) : Job :=
  .move (D.chain x.1 x.2.1) x.2.2.1 x.2.2.2.1 x.2.2.2.2

def chainCase : Task (fun x => code (chainIn x)) (fun x => rel (chainIn x)) (fun x =>
    travel (solve x.2.2.2.1 x.2.2.1) x.2.2.1 (D.chain x.1 x.2.1) x.2.2.2.2) := by
  let z : Rep (fun x => code (chainIn x)) (fun x => (D.chain x.1 x.2.1,x.2.2)) :=
    Rep.answer (fun _ => 1) _
  have v := z.second.second.second
  have s := z.second.first
  have l := z.second.second.first
  have a := Rep.extract z.first.out 1 (fun x => x.1)
    (by intro x; simp [DRec.shape,descr,inspectNode] <;> rfl)
  have b := Rep.extract z.first.out 2 (fun x => x.2.1)
    (by intro x; simp [DRec.shape,descr,inspectNode] <;> rfl)
  simp only [travel]
  apply Task.ifBit v.Link_rev
  · refine (walk chainIn b s l (v.Link_there v.Link_roof) (by lower chainIn)).bind ?_
    intro _ g p
    exact (walk chainIn (a.via id g) (s.via id g) (l.via id g) ((v.via id g).Link_old p.second) (by lower chainIn)).endWith
      fun h q => Rep.Static_stitch (p.via id h) q
  · refine (walk chainIn a s l v (by lower chainIn)).bind ?_
    intro _ g p
    exact (walk chainIn (b.via id g) (s.via id g) (l.via id g) ((v.via id g).Link_there p.second) (by lower chainIn)).endWith
      fun h q => Rep.Static_stitch (p.via id h) q

#print axioms diagCase
#print axioms chainCase
end Relate
end StockSponsor.Static

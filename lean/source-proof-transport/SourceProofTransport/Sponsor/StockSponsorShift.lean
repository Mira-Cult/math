import SourceProofTransport.Sponsor.StockSponsorSyntaxData
import SourceProofTransport.Sponsor.StockSponsorDerive

/-!
**Search terms** · E.up | E.close | binder-sensitive de Bruijn shift |
primitive recursive identity provider | explicit finite substitution

Keep RawPlug.plugStep on every non-slot node including its shifted
predecessor key. Only the slot branch changes. A nonempty *option*
carries a finite stack ending in StockCanonicalSpec's default nominal.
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

open StockIndexedUnifiedPRTable (OnTable)
open StockIndexedUnifiedPRTableAt (appendAt courseAtExact run3 three runThree)
open StockIndexedUnifiedPRArithmetic (field fieldRun matchTag matchTagRun)

open StockIndexedUnifiedPRRawPlug (combinedKey nodeSlack plugStep plugRun plugModel)
open Aperture.Code (runOne runTwo runFirst runSecond runPred runInc runChoose runPair runLt)
open StockIndexedUnifiedPRPaintThin (node2 node2Exact)
open StockIndexedUnifiedPRScaffold (lookupPR lookupVec)

def resolve (l : List E) (i : Nat) := (l[i]?).getD (.p 0 0)

theorem resolve_more (a : E) (l : List E) : resolve (a::l) = E.cons a (resolve l) := by
  funext i
  cases i <;> rfl

def rename (l : Option (List E)) (d : Nat) (a : E) :=
  match l with
  | none => E.up d a
  | some g => E.close (resolve g) d a

def replacement : PR 3 :=
  let s := PR.proj 0
  let i := PR.proj 1
  let d := PR.proj 2
  let atSlot (j : PR 3) := StockIndexedUnifiedPRArithmetic.unary 1 j
  let found := two lookupPR (sub i d) (one pred s)
  ltIf i d (atSlot i)
    (chooseZero s (atSlot (inc i)) (chooseZero found (node2 0 .zero .zero) (one pred found)))

theorem replacement_run (l : Option (List E)) (i d : Nat) :
    run3 replacement (code l) i d = termWord (rename l d (.slot i)) := by
  unfold replacement run3
  simp only [runLt,StockIndexedUnifiedPRArithmetic.unaryExact,runChoose,runInc,runTwo,runOne,
    runPred,Aperture.Code.runSub,node2Exact,PR.eval]
  change (if i<d then nodeCode 1 [i] else if code l=0 then nodeCode 1 [i+1] else
    if test lookupPR (i-d) (code l-1)=0 then nodeCode 0 [0,0]
    else test lookupPR (i-d) (code l-1)-1) = _
  cases l with
  | none => simp [rename,E.up,show code (none : Option (List E)) = 0 from rfl]; split <;> rfl
  | some g =>
    rw [show code (some g) = vec (g.map code)+1 from rfl,Nat.add_sub_cancel,lookupVec,List.getElem?_map]
    cases e : g[i-d]? <;> simp [rename,E.close,resolve,e] <;> split <;> rfl

def shiftStep : PR 3 :=
  let w := PR.proj 0
  let t := PR.proj 1
  let s := PR.proj 2
  let v := one Aperture.Code.first w
  matchTag v 1 (three replacement s (field v 1) (one Aperture.Code.second w))
    (three plugStep w t .zero)

def ShiftRel (l : Option (List E)) (w r : Nat) :=
  ∀ a d, encode (termWord a) d = w → r = termWord (rename l d a)

theorem shift_run (e d t : Nat) (l : Option (List E)) :
    run3 shiftStep (encode e d) t (code l) =
      if inspectWord e 0 = 1 then termWord (rename l d (.slot (inspectWord e 1))) else
        plugModel (encode e d) t 0 := by
  unfold shiftStep run3
  simp only [matchTagRun,runThree,fieldRun,runOne,runFirst,runSecond,PR.eval]
  change (if inspectWord (decode (encode e d)).1 0 = 1 then
    run3 replacement (code l) (inspectWord (decode (encode e d)).1 1) (decode (encode e d)).2
    else run3 plugStep (encode e d) t 0) = _
  rw [decoded,replacement_run,plugRun]

theorem shift_local (l : Option (List E)) (w t : Nat) (sub : OnTable (ShiftRel l) w t) :
    ShiftRel l w (run3 shiftStep w t (code l)) := by
  intro a d e
  subst w
  rw [shift_run]
  have below (child : E) (e : Nat) (room : termWord child+1 < termWord a) (off : e ≤ 1) :=
    sub _ (combinedKey _ _ d e room off) child (d+e) rfl
  cases a
  case slot j => simp only [termWord,inspectNode]; rfl
  case succ a =>
    have h := below a 0 (nodeSlack 3 _ _ (by simp)) (by decide)
    cases l <;> simp [plugModel,decoded,termWord,inspectNode,rename,E.up,E.close] at h ⊢ <;>
      simp [h]
  case add a b =>
    have h := below a 0 (nodeSlack 4 _ _ (by simp)) (by decide)
    have j := below b 0 (nodeSlack 4 _ _ (by simp)) (by decide)
    cases l <;> simp [plugModel,decoded,termWord,inspectNode,rename,E.up,E.close] at h j ⊢ <;>
      simp [h,j]
  case mul a b =>
    have h := below a 0 (nodeSlack 5 _ _ (by simp)) (by decide)
    have j := below b 0 (nodeSlack 5 _ _ (by simp)) (by decide)
    cases l <;> simp [plugModel,decoded,termWord,inspectNode,rename,E.up,E.close] at h j ⊢ <;>
      simp [h,j]
  case abs s a =>
    have h := below a 1 (nodeSlack 6 _ _ (by simp)) (by decide)
    cases l <;> simp [plugModel,decoded,termWord,inspectNode,rename,E.up,E.close] at h ⊢ <;>
      simp [h]
  case eq a b =>
    have h := below a 0 (nodeSlack 8 _ _ (by simp)) (by decide)
    have j := below b 0 (nodeSlack 8 _ _ (by simp)) (by decide)
    cases l <;> simp [plugModel,decoded,termWord,inspectNode,rename,E.up,E.close] at h j ⊢ <;>
      simp [h,j]
  case ap a b =>
    have h := below a 0 (nodeSlack 9 _ _ (by simp)) (by decide)
    have j := below b 0 (nodeSlack 9 _ _ (by simp)) (by decide)
    cases l <;> simp [plugModel,decoded,termWord,inspectNode,rename,E.up,E.close] at h j ⊢ <;>
      simp [h,j]
  case neg a =>
    have h := below a 0 (nodeSlack 10 _ _ (by simp)) (by decide)
    cases l <;> simp [plugModel,decoded,termWord,inspectNode,rename,E.up,E.close] at h ⊢ <;>
      simp [h]
  case conj a b =>
    have h := below a 0 (nodeSlack 11 _ _ (by simp)) (by decide)
    have j := below b 0 (nodeSlack 11 _ _ (by simp)) (by decide)
    cases l <;> simp [plugModel,decoded,termWord,inspectNode,rename,E.up,E.close] at h j ⊢ <;>
      simp [h,j]
  case all s a =>
    have h := below a 1 (nodeSlack 12 _ _ (by simp)) (by decide)
    cases l <;> simp [plugModel,decoded,termWord,inspectNode,rename,E.up,E.close] at h ⊢ <;>
      simp [h]
  all_goals cases l <;> simp [plugModel,decoded,termWord,inspectNode,rename,E.up,E.close]

def Rep.renameAt {l : X → Option (List E)} {d : X → Nat} {a : X → E}
    (g : Rep u l) (n : Rep u d) (p : Rep u a) :
    Rep u (fun x => rename (l x) (d x) (a x)) :=
  ⟨(p.out.zip n.nat).combine g.out (appendAt shiftStep) (fun x =>
    courseAtExact shiftStep (code (l x)) (ShiftRel (l x)) (shift_local _) _ (a x) (d x) rfl)⟩

def Rep.E_up {d : X → Nat} {a : X → E} (n : Rep u d) (p : Rep u a) :
    Rep u (fun x => E.up (d x) (a x)) := Rep.renameAt Rep.none n p

def Rep.closing {l : X → List E} {d : X → Nat} {a : X → E}
    (g : Rep u l) (n : Rep u d) (p : Rep u a) :
    Rep u (fun x => E.close (resolve (l x)) (d x) (a x)) := Rep.renameAt g.some n p

#print axioms Rep.E_up
#print axioms Rep.closing

end StockSponsor.Static

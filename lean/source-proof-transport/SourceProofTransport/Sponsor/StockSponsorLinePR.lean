import SourceProofTransport.Sponsor.StockSponsorPlanPR
import SourceProofTransport.Sponsor.StockSponsorLineRec
/-!
**Search terms** · exact first occurrence | unprotected read |
ordered arithmetic hypothesis slots | equality endpoints |
primitive recursive chargeLine | no contraction of repeated reads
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


def firstSlot (s : Signed) (C : Br) :=
  C.foldr (fun t j => if t = s then 0 else j + 1) 0

theorem first_slot {s : Signed} {F : Frame} {v : Σ r, Read F r s}
    (h : firstRead s F = some v) : v.2.slot = firstSlot s (rows F) := by
  induction F with
  | nil => contradiction
  | cons t F ih =>
    obtain ⟨r,t⟩ := t
    by_cases e : t = s
    · subst t
      simp only [firstRead,dite_true,Option.some.injEq] at h
      subst v
      simp [firstSlot]
    · cases k : firstRead s F with
      | none => simp [firstRead,e,k] at h
      | some p =>
        simp only [firstRead,dite_eq_right e,k,Option.map_some,Option.some.injEq] at h
        subst v
        simpa [firstSlot,e] using congrArg Nat.succ (ih k)

theorem choose_slot {F : Frame} {s : Signed} (h : s ∈ rows F) :
    (chooseRead F s h).2.slot = firstSlot s (rows F) := by
  unfold chooseRead
  split
  · apply first_slot; assumption
  · rename_i hh
    have a := (StockIndexedCutTree.Full.Lift.firstRead_complete s F).mpr h
    simp [hh] at a

def Rep.ifSign [Pack A] {s t : X → Signed} {a b : X → A} (p : Rep u s) (q : Rep u t)
    (f : Rep u a) (g : Rep u b) : Rep u (fun x => if s x = t x then a x else b x) :=
  p.pick StockIndexedUnifiedPRSourceArena.signInjective q f g

def Rep.Static_firstSlot {s : X → Signed} {c : X → Br} (p : Rep u s) (q : Rep u c) :
    Rep u (fun x => firstSlot (s x) (c x)) := by
  let h := Rep.ofInput (id : (Signed × Signed) × Nat → (Signed × Signed) × Nat)
  let pairs := Rep.tabulate (fun x t => (t,s x)) q ((Rep.item u).pair (p.param Signed))
  have f := Rep.foldRight (fun t j => if t.1 = t.2 then 0 else j + 1)
    (h.first.first.ifSign h.first.second (Rep.K 0) (h.second.sum (Rep.K 1))) pairs (Rep.K 0)
  exact f.change (fun x => by simp only [firstSlot,List.foldr_map])

def slots : Line → Br → List Nat
  | .hyp x y,C => [firstSlot (pos (.eq x y)) C]
  | .sym d,C | .succ d,C | .inj _ _ d,C => slots d C
  | .trans d e,C | .add d e,C | .mul d e,C => slots d C ++ slots e C
  | .refl _,_ | .addZ _,_ | .addS ..,_ | .mulZ _,_ | .mulS ..,_ => []

def endsPR : LineRec.Rules (fun d (_ : Br) => d.ends) where
  hypCase _ a b := (a.pair b).finish
  reflCase _ a := (a.pair a).finish
  symCase z _ h := (h z).endWith fun _ r => r.second.pair r.first
  transCase z _ _ h k := (h z).thenBoth (k z) fun _ r s => r.first.pair s.second
  succCase z _ h := (h z).endWith fun _ r => r.first.E_succ.pair r.second.E_succ
  addCase z _ _ h k := (h z).thenBoth (k z) fun _ r s =>
    (r.first.E_add s.first).pair (r.second.E_add s.second)
  mulCase z _ _ h k := (h z).thenBoth (k z) fun _ r s =>
    (r.first.E_mul s.first).pair (r.second.E_mul s.second)
  injCase _ a b _ _ := (a.pair b).finish
  addZCase _ a := ((a.E_add Rep.E_zero).pair a).finish
  addSCase _ a b := ((a.E_add b.E_succ).pair (a.E_add b).E_succ).finish
  mulZCase _ a := ((a.E_mul Rep.E_zero).pair Rep.E_zero).finish
  mulSCase _ a b := ((a.E_mul b.E_succ).pair ((a.E_mul b).E_add a)).finish

def slotsPR : LineRec.Rules slots where
  hypCase z a b := (((a.E_eq b).Signed_pos.Static_firstSlot z).cons Rep.nil).finish
  reflCase _ _ := Rep.nil.finish
  symCase z _ h := h z
  transCase z _ _ h k := (h z).thenBoth (k z) fun _ r s => r.append s
  succCase z _ h := h z
  addCase z _ _ h k := (h z).thenBoth (k z) fun _ r s => r.append s
  mulCase z _ _ h k := (h z).thenBoth (k z) fun _ r s => r.append s
  injCase z _ _ _ h := h z
  addZCase _ _ := Rep.nil.finish
  addSCase _ _ _ := Rep.nil.finish
  mulZCase _ _ := Rep.nil.finish
  mulSCase _ _ _ := Rep.nil.finish

def Rep.Line_ends {d : X → Line} (h : Rep u d) : Rep u (fun x => (d x).ends) :=
  LineRec.applyAt endsPR h Rep.nil
def Rep.Static_slots {d : X → Line} {c : X → Br} (h : Rep u d) (z : Rep u c) :
    Rep u (fun x => slots (d x) (c x)) := LineRec.applyAt slotsPR h z

def assembleLine (d : Line) (C : Br) (a : Arg) :=
  Plan.use ((slots d C).foldr (fun j q => Arg.two passLine (.slot j) q) a) .unit

def Rep.Static_assembleLine {d : X → Line} {c : X → Br} {a : X → Arg}
    (h : Rep u d) (z : Rep u c) (q : Rep u a) :
    Rep u (fun x => assembleLine (d x) (c x) (a x)) := by
  let f := Rep.ofInput (id : Nat × Arg → Nat × Arg)
  have g := Rep.foldRight (fun j r => Arg.two passLine (.slot j) r)
    (Rep.StockSponsor_passLine.Arg_two f.first.Arg_slot f.second) (h.Static_slots z) q
  exact g.Plan_use Rep.Arg_unit

theorem rewrite_slots {k F x y x' y'} (l : ILine k F x y) (p : x = x') (q : y = y') :
    (rewriteLine l p q).hypotheses = l.hypotheses := by cases p; cases q; rfl

theorem line_slots (k : Nat) (F : Frame) (d : Line) (h : d.check k (rows F) = true) :
    (annotateLine k F d h).val.hypotheses.map Prod.snd = slots d (rows F) := by
  induction d <;> rw [annotateLine] <;> simp only [ILine.hypotheses,slots,List.map_cons,
    List.map_nil,List.map_append,choose_slot, *]
  case sym ih | succ ih => exact ih h
  case trans d e p q =>
    erw [rewrite_slots]
    simp only [Line.check,Bool.and_eq_true] at h
    exact congr (congrArg (List.append (α:=Nat)) (p h.1.1)) (q h.1.2)
  case inj x y d ih =>
    erw [rewrite_slots]
    simp only [Line.check,Bool.and_eq_true] at h
    exact ih h.1

theorem line_eq (k : Nat) (F : Frame) (d : Line) (h : d.check k (rows F) = true) (q : Arg) :
    chargeLine (annotateLine k F d h).val q = assembleLine d (rows F) q := by
  rw [chargeLine,assembleLine,← line_slots k F d h]
  generalize ILine.hypotheses _ = l
  induction l with
  | nil => rfl
  | cons x l ih =>
    obtain ⟨r,j⟩ := x
    simp only [lineArgs,List.map_cons,List.foldr_cons,Plan.use.injEq,Arg.two.injEq] at *
    simp only [ih,and_self]

#print axioms line_eq
#print axioms Rep.Static_assembleLine
end StockSponsor.Static

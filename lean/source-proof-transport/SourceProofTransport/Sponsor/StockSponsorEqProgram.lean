import SourceProofTransport.Sponsor.StockSponsorShift
/-!
**Search terms** · literal equality through arbitrary finite order |
recursive lower-sort guard | positive Number package | partial source projection

The recursive call in higher equality changes *both* subject terms to
slots. Only the sort level has to go down. We keep the original two
objects for the final hereditary lifts.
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


def Rep.E_arr {a : X → E} {b : X → E}
    (ha : Rep u a) (hb : Rep u b) :
    Rep u (fun x => E.arr (a x) (b x)) := by
  unfold E.arr
  assemble_words

def Rep.E_iff {a : X → E} {b : X → E}
    (ha : Rep u a) (hb : Rep u b) :
    Rep u (fun x => E.iff (a x) (b x)) := by
  unfold E.iff
  assemble_words

def Rep.E_ex {a : X → Nat} {b : X → E}
    (ha : Rep u a) (hb : Rep u b) :
    Rep u (fun x => E.ex (a x) (b x)) := by
  unfold E.ex
  assemble_words

def Rep.E_disj {a : X → E} {b : X → E}
    (ha : Rep u a) (hb : Rep u b) :
    Rep u (fun x => E.disj (a x) (b x)) := by
  unfold E.disj
  assemble_words

def Rep.E_up2 {a : X → E}
    (ha : Rep u a) :
    Rep u (fun x => E.up2 (a x)) := by
  unfold E.up2
  assemble_words

def Rep.E_invariant {a : X → E}
    (ha : Rep u a) :
    Rep u (fun x => E.invariant (a x)) := by
  unfold E.invariant
  assemble_words

def Rep.E_induct {a : X → E}
    (ha : Rep u a) :
    Rep u (fun x => E.induct (a x)) := by
  unfold E.induct
  assemble_words

def Rep.E_number {a : X → E}
    (ha : Rep u a) :
    Rep u (fun x => E.number (a x)) := by
  unfold E.number
  assemble_words

namespace EqProgram

abbrev Data := SortTy × E × E

def result (p : Data) := code (E.equality p.1 p.2.1 p.2.2)
def rank (p : Data) := p.1.level

def basic (x : E × E) : Data := (.nat,x)
def upper (x : Data) : Data := (.set x.1,x.2)
def lower (x : Data) : Data := (x.1,.slot 1,.slot 0)

abbrev available (p : Data) := Below code rank result p

def zero : Clause (fun x => code (basic x)) (fun x => available (basic x))
    (fun x => result (basic x)) := by
  have h : Rep (fun x => code (basic x)) (fun x => x) :=
    (Rep.ofInput basic).second
  exact ((h.first.E_number).E_conj
    (h.second.E_number.E_conj (h.first.E_eq h.second))).into

def higher : Clause (fun x => code (upper x)) (fun x => available (upper x))
    (fun x => result (upper x)) := by
  let u := fun x => code (upper x)
  have h : Rep u upper := Rep.ofInput upper
  have s : Rep u (fun x => x.1) :=
    ⟨h.first.out.map pred (fun x => by rw [Aperture.Code.runPred]; exact Nat.add_sub_cancel _ _)⟩
  have q : Rep u lower := by unfold lower; assemble_words
  have call : Clause u (fun x => available (upper x)) (fun x => result (lower x)) :=
    q.out.invoke (fun x => ⟨lower x,Nat.lt_succ_self _,rfl,rfl⟩)
  refine call.map ?_
  let v := fun x => encode (u x) (result (lower x))
  have z : Rep v upper := ⟨(input v).fst (w:=fun x => result (lower x))⟩
  have j : Rep v (fun x => E.equality x.1 (.slot 1) (.slot 0)) :=
    ⟨(input v).snd (v:=u)⟩
  have l : Rep v (fun x => x.1) := s.via id ((input v).fst (w:=fun x => result (lower x)))
  have a : Rep v (fun x => x.2.1) := z.second.first
  have b : Rep v (fun x => x.2.2) := z.second.second
  have m : Rep v (fun x => E.all x.1.level (.all x.1.level
      (.arr (E.equality x.1 (.slot 1) (.slot 0))
       (.iff (.ap x.2.1.up2 (.slot 1)) (.ap x.2.2.up2 (.slot 0)))))) := by assemble_words
  exact m.out

def equation : Calc (fun x : Data => code x) result := by
  apply close (t:=rank) _ (Rep.ofInput (id : Data → Data)).first.out
  let pr := Branch.either (left (.proj 0)) zero.box higher.box
  refine ⟨pr.entry,pr.turn,pr.bound,?_⟩
  rintro ⟨s,a,b⟩
  cases s with
  | nat =>
    apply Branch.first (flag:=left (.proj 0)) (l:=zero.box) (q:=higher.box)
    · simp only [clock_code,id_eq,pair_code]; rfl
    exact zero.holds (a,b)
  | set s =>
    apply Branch.second (flag:=left (.proj 0)) (l:=zero.box) (q:=higher.box)
    · simp only [clock_code,id_eq,pair_code]; exact Nat.succ_ne_zero s.level
    exact higher.holds (s,a,b)

end EqProgram

def Rep.E_equality {s : X → SortTy} {a b : X → E} (hs : Rep u s) (ha : Rep u a) (hb : Rep u b) :
    Rep u (fun x => E.equality (s x) (a x) (b x)) :=
  ⟨EqProgram.equation.before (fun x => (s x,a x,b x)) (hs.pair (ha.pair hb)).out⟩

def Rep.E_guard {s : X → SortTy} {a : X → E} (hs : Rep u s) (ha : Rep u a) :
    Rep u (fun x => E.guard (s x) (a x)) := by
  refine ⟨(hs.out.pick (Static.K 0) ha.E_number.out (hs.E_equality ha ha).out).change ?_⟩
  intro x
  cases s x <;> simp only [show ∀ i : SortTy, code i = i.level from fun _ => rfl,
    SortTy.level,Nat.succ_ne_zero,ite_false,ite_true] <;> rfl

#print axioms Rep.E_equality
#print axioms Rep.E_guard

end StockSponsor.Static

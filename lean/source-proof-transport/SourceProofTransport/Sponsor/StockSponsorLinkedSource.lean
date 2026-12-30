import SourceProofTransport.Sponsor.StockSponsorNumFold
/-!
**Search terms** · linked variable basis | source number term |
orientation of equality | no target-subterm search | ordered layout |
exact old program | arithmetic proof before tree audit

The supplementary default implements the separate unlinked program.
For the original linked provider its own guard implies every lookup
succeeds, even for a source tag whose target is a compound term.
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

open StockPALeavesSymbolicThree (impF impT rightF leftT testBody stepBody invMatrix)
open StockPALeavesSymbolicSix (rightT base shift scale fromOldNumber Tester Finish Program
  stepBase enterT enterF invBranch indBranch guardBranch stepRaw)
open StockPALeavesSymbolicSix renaming close → finishTest
open StockScopedLinkedNumber (Basis Layout prepareNumber guarded)
open StockNumberProfileAuthored (ready)


instance : Pack Basis := ⟨fun b => code (b.atSource,b.port,b.toTarget)⟩

def Rep.Basis_mk {a : X → E} {i : X → Nat} {d : X → Line}
    (p : Rep u a) (q : Rep u i) (s : Rep u d) :
    Rep u (fun x => Basis.mk (a x) (i x) (d x)) := ⟨(p.pair (q.pair s)).out⟩

def Rep.fromBasis {b : X → Basis} (p : Rep u b) :
    Rep u (fun x => ((b x).atSource,(b x).port,(b x).toTarget)) := ⟨p.out⟩

def Rep.Basis_atSource {b : X → Basis} (p : Rep u b) :
    Rep u (fun x => (b x).atSource) := p.fromBasis.first
def Rep.Basis_port {b : X → Basis} (p : Rep u b) :
    Rep u (fun x => (b x).port) := p.fromBasis.second.first
def Rep.Basis_toTarget {b : X → Basis} (p : Rep u b) :
    Rep u (fun x => (b x).toTarget) := p.fromBasis.second.second

namespace Numerals
open NumFold (fold)

def fromCell (ν : Names) (L : Layout) (i : Nat) :=
  let y := ν .nat i
  let b := L[i]?.getD ⟨y,0,.refl y⟩
  Term.old b.atSource y b.toTarget

def describe (ν : Names) (L : Layout) :=
  fold (fromCell ν L) .zero Term.succ Term.add Term.mul

theorem value (ν : Names) (L : Layout) (t : NumTm) :
    (describe ν L t).value = num ν t := by
  unfold describe
  induction t <;> simp only [fold,fromCell,Term.value,num, *]

theorem unlinked (ν : Names) (t : NumTm) :
    (describe ν [] t).program = StockScopedNumber.program ν t := by
  have eq := value ν []
  unfold describe at *
  induction t with
  | var i => simp [fold,Term.program,fromCell,StockScopedNumber.program]
  | zero => rfl
  | succ a h => rw [fold,Term.program,h,eq,StockScopedNumber.program]
  | add a b h k => rw [fold,Term.program,h,k,eq,StockScopedNumber.program]
  | mul a b h k => rw [fold,Term.program,h,k,eq,StockScopedNumber.program]

theorem linked (ν : Names) (L : Layout) (t : NumTm) (ok : ready L t) :
    (describe ν L t).program = StockScopedLinkedNumber.program ν L t := by
  have eq := value ν L
  unfold describe at *
  induction t with
  | var i =>
    specialize ok i (by simp [StockScopedNumber.uses])
    cases hi : L[i]? with
    | none => simp [hi] at ok
    | some b =>
      simp only [fold,fromCell,hi,Option.getD,Term.program,StockScopedLinkedNumber.program]
      by_cases h : b.atSource = ν .nat i <;> simp [h]
  | zero => rfl
  | succ a h => rw [fold,Term.program,h ok,eq,StockScopedLinkedNumber.program]
  | add a b h k =>
    have ha := h (fun i m => ok i (by simp [StockScopedNumber.uses,m]))
    have hb := k (fun i m => ok i (by simp [StockScopedNumber.uses,m]))
    rw [fold,Term.program,ha,hb,eq,StockScopedLinkedNumber.program]
  | mul a b h k =>
    have ha := h (fun i m => ok i (by simp [StockScopedNumber.uses,m]))
    have hb := k (fun i m => ok i (by simp [StockScopedNumber.uses,m]))
    rw [fold,Term.program,ha,hb,eq,StockScopedLinkedNumber.program]

theorem plain (ν : Names) (t : NumTm) (C : Br) :
    number (describe ν [] t) C = StockScopedNumber.number ν t C := by
  simp only [number,body_eq,value,unlinked,StockScopedNumber.number]

theorem prepared {k : Nat} {ν : Names} {L : Layout} {t : NumTm} {C : Br} {p : Tree}
    (chosen : prepareNumber k ν L t C = some p) : number (describe ν L t) C = p := by
  cases e : guarded k ν L C t with
  | false => simp [prepareNumber,e] at chosen
  | true =>
    have h := linked ν L t (StockNumberProfilePrepared.readyOfGuarded e)
    let z := number (describe ν L t) C
    have eq : prepareNumber k ν L t C = if z.audit k C then some z else none := by
      unfold prepareNumber
      rw [e]
      simp only [z,number,body_eq,value,h]
      rfl
    rw [eq] at chosen
    split at chosen
    · exact Option.some.inj chosen
    · contradiction

end Numerals

open Numerals

def Rep.describe {ν : X → Names} {L : X → Layout} {t : X → NumTm}
    (nm : Rep (fun z : Nat × X => encode z.1 (u z.2)) (fun z => ν z.2 .nat z.1))
    (lay : Rep u L) (src : Rep u t) :
    Rep u (fun x => Numerals.describe (ν x) (L x) (t x)) := by
  let h := Rep.ofInput (id : Term × Term → Term × Term)
  refine NumFold.read (fun x => fromCell (ν x) (L x)) Term.zero Term.succ Term.add Term.mul
    ?_ (Rep.ofInput (id : Term → Term)).Term_succ (h.first.Term_add h.second)
    (h.first.Term_mul h.second) src
  have b := ((lay.param Nat).get? (Rep.item (A:=Nat) u)).getD
    (nm.Basis_mk (Rep.K 0) nm.Line_refl)
  exact b.Basis_atSource.Term_old nm b.Basis_toTarget

def Rep.plainNumber {ν : X → Names} {t : X → NumTm} {c : X → Br}
    (nm : Rep (fun z : Nat × X => encode z.1 (u z.2)) (fun z => ν z.2 .nat z.1))
    (src : Rep u t) (p : Rep u c) :
    Rep u (fun x => StockScopedNumber.number (ν x) (t x) (c x)) :=
  ((Rep.describe (ν:=ν) nm Rep.nil src).Numerals_number p).change (fun _ => plain ..)

def Rep.linkedNumber {ν : X → Names} {L : X → Layout} {t : X → NumTm}
    {c : X → Br} {k : X → Nat} {p : X → Tree}
    (nm : Rep (fun z : Nat × X => encode z.1 (u z.2)) (fun z => ν z.2 .nat z.1))
    (lay : Rep u L) (src : Rep u t) (roof : Rep u c)
    (ok : ∀ i, prepareNumber (k i) (ν i) (L i) (t i) (c i) = Option.some (p i)) :
    Rep u p :=
  ((Rep.describe (ν:=ν) nm lay src).Numerals_number roof).change (fun i => prepared (ok i))

#print axioms Rep.plainNumber
#print axioms Rep.linkedNumber
#print axioms Numerals.prepared
end StockSponsor.Static

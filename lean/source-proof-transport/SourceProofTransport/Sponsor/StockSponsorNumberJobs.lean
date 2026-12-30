import SourceProofTransport.Sponsor.StockSponsorNumerals
import SourceProofTransport.Sponsor.StockSponsorBounded
import SourceProofTransport.Sponsor.StockSponsorWords

/-!
**Search terms** · primitive recursive Number | tester callback compiler |
subordinate left program | lift arbitrary ordered contexts |
recover exact multiplication and addition calls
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


namespace Numerals

def jobKey : Job → Nat
  | .start p C => encode 0 (code (p,C))
  | .step p v C => encode 1 (code (p,v,C))
  | .run t p C => encode 2 (code (t,p,C))

instance : Pack Job := ⟨jobKey⟩

theorem job_code (j : Job) : code j = jobKey j := rfl

theorem size_le (t : Term) : size t ≤ code t := by
  simp only [term_code]
  induction t with
  | old x y d =>
    exact Nat.one_le_iff_ne_zero.mpr Number.node_pos
  | zero =>
    exact Nat.one_le_iff_ne_zero.mpr Number.node_pos
  | succ t ih =>
    simpa only [size,word] using Nat.le_trans
      (show size t + 1 ≤ code (E.succ t.value) + word t + 1 by omega)
      (Number.two_lower 2 _ _)
  | add a b ia ib =>
    simp only [size,word]
    exact Nat.le_trans (by omega) (Number.three_lower 3 (code (E.add a.value b.value)) (word a) (word b))
  | mul a b ia ib =>
    simp only [size,word]
    exact Nat.le_trans (by omega) (Number.three_lower 4 (code (E.mul a.value b.value)) (word a) (word b))

end Numerals

open Numerals

def Rep.Job_start {p : X → Gauge} {c : X → Br} (a : Rep u p) (b : Rep u c) :
    Rep u (fun x => Job.start (p x) (c x)) := ⟨(Static.K 0).zip (a.pair b).out⟩
def Rep.Job_step {p : X → Gauge} {v : X → E} {c : X → Br}
    (a : Rep u p) (b : Rep u v) (d : Rep u c) :
    Rep u (fun x => Job.step (p x) (v x) (c x)) := ⟨(Static.K 1).zip (a.pair (b.pair d)).out⟩
def Rep.Job_run {t : X → Term} {p : X → Gauge} {c : X → Br}
    (a : Rep u t) (b : Rep u p) (d : Rep u c) :
    Rep u (fun x => Job.run (t x) (p x) (c x)) := ⟨(Static.K 2).zip (a.pair (b.pair d)).out⟩

namespace Numerals

def rel := Below (code : Job → Nat) weight (fun x => code (make x))

def lower (q z : X → Job) (p : Rep u z)
    (small : ∀ x, weight (z x) < weight (q x)) :
    Task u (fun x => rel (q x)) (fun x => make (z x)) :=
  Task.call p _ (fun x => ⟨z x,small x,rfl,rfl⟩)

def startGroundIn (x : E × Br) : Job :=
  .start (Gauge.ground x.1) x.2

def startGroundCase : Task (fun x => code (startGroundIn x)) (fun x => rel (startGroundIn x))
    (fun x => make (startGroundIn x)) := by
  let z : Rep (fun x => code (startGroundIn x)) (fun x => ((Gauge.ground x.1),x.2)) :=
    Rep.answer (fun _ => 0) _
  have Q := Rep.extract z.first.out 1 (fun x => x.1)
    (by intro x; simp [gauge_code,gaugeCode,inspectNode] <;> rfl)
  have C := z.second
  simp only [startGroundIn,make]
  exact (Rep.nil.pair C).finish

def startPlusIn (x : Term × Gauge × Br) : Job :=
  .start (Gauge.plus x.1 x.2.1) x.2.2

def startPlusCase : Task (fun x => code (startPlusIn x)) (fun x => rel (startPlusIn x))
    (fun x => make (startPlusIn x)) := by
  let z : Rep (fun x => code (startPlusIn x)) (fun x => ((Gauge.plus x.1 x.2.1),x.2.2)) :=
    Rep.answer (fun _ => 0) _
  have a := Rep.extract z.first.out 3 (fun x => x.1)
    (by intro x; simp [gauge_code,gaugeCode,inspectNode] <;> rfl)
  have p := Rep.extract z.first.out 4 (fun x => x.2.1)
    (by intro x; simp [gauge_code,gaugeCode,inspectNode] <;> rfl)
  have C := z.second
  have h := lower startPlusIn _ (a.Job_run p C)
    (by intro x; simp only [startPlusIn,weight,load]; omega)
  simp only [startPlusIn,make]
  exact h.endWith fun g y => Rep.Numerals_followAdd (p.via id g) (a.Term_value.via id g) y

def startTimesIn (x : Term × Gauge × Br) : Job :=
  .start (Gauge.times x.1 x.2.1) x.2.2

def startTimesCase : Task (fun x => code (startTimesIn x)) (fun x => rel (startTimesIn x))
    (fun x => make (startTimesIn x)) := by
  let z : Rep (fun x => code (startTimesIn x)) (fun x => ((Gauge.times x.1 x.2.1),x.2.2)) :=
    Rep.answer (fun _ => 0) _
  have a := Rep.extract z.first.out 3 (fun x => x.1)
    (by intro x; simp [gauge_code,gaugeCode,inspectNode] <;> rfl)
  have p := Rep.extract z.first.out 4 (fun x => x.2.1)
    (by intro x; simp [gauge_code,gaugeCode,inspectNode] <;> rfl)
  have C := z.second
  have h := lower startTimesIn _ (p.Job_start C)
    (by intro x; simp only [startTimesIn,weight,load]; omega)
  simp only [startTimesIn,make]
  exact h.endWith fun g y => Rep.Numerals_followMul (p.via id g) (a.Term_value.via id g) y

def startCarryIn (x : E × Gauge × Br) : Job :=
  .start (Gauge.carry x.1 x.2.1) x.2.2

def startCarryCase : Task (fun x => code (startCarryIn x)) (fun x => rel (startCarryIn x))
    (fun x => make (startCarryIn x)) := by
  let z : Rep (fun x => code (startCarryIn x)) (fun x => ((Gauge.carry x.1 x.2.1),x.2.2)) :=
    Rep.answer (fun _ => 0) _
  have c := Rep.extract z.first.out 3 (fun x => x.1)
    (by intro x; simp [gauge_code,gaugeCode,inspectNode] <;> rfl)
  have p := Rep.extract z.first.out 4 (fun x => x.2.1)
    (by intro x; simp [gauge_code,gaugeCode,inspectNode] <;> rfl)
  have C := z.second
  simp only [startCarryIn,make]
  exact (Rep.Numerals_move p c (c.E_add Rep.E_zero) c.Line_addZ.Line_sym C).finish

def stepGroundIn (x : E × E × Br) : Job :=
  .step (Gauge.ground x.1) x.2.1 x.2.2

def stepGroundCase : Task (fun x => code (stepGroundIn x)) (fun x => rel (stepGroundIn x))
    (fun x => make (stepGroundIn x)) := by
  let z : Rep (fun x => code (stepGroundIn x)) (fun x => ((Gauge.ground x.1),x.2.1,x.2.2)) :=
    Rep.answer (fun _ => 1) _
  have Q := Rep.extract z.first.out 1 (fun x => x.1)
    (by intro x; simp [gauge_code,gaugeCode,inspectNode] <;> rfl)
  have v := z.second.first
  have C := z.second.second
  simp only [stepGroundIn,make]
  exact (Rep.Numerals_stepPart Q v C).finish

def stepPlusIn (x : Term × Gauge × E × Br) : Job :=
  .step (Gauge.plus x.1 x.2.1) x.2.2.1 x.2.2.2

def stepPlusCase : Task (fun x => code (stepPlusIn x)) (fun x => rel (stepPlusIn x))
    (fun x => make (stepPlusIn x)) := by
  let z : Rep (fun x => code (stepPlusIn x)) (fun x => ((Gauge.plus x.1 x.2.1),x.2.2.1,x.2.2.2)) :=
    Rep.answer (fun _ => 1) _
  have a := Rep.extract z.first.out 3 (fun x => x.1)
    (by intro x; simp [gauge_code,gaugeCode,inspectNode] <;> rfl)
  have p := Rep.extract z.first.out 4 (fun x => x.2.1)
    (by intro x; simp [gauge_code,gaugeCode,inspectNode] <;> rfl)
  have v := z.second.first
  have C := z.second.second
  have h := lower stepPlusIn _ (p.Job_step (a.Term_value.E_add v) C)
    (by intro x; simp only [stepPlusIn,weight,load]; omega)
  simp only [stepPlusIn,make]
  exact h.endWith fun g y => Rep.Numerals_stepAdd (p.via id g) (a.Term_value.via id g) (v.via id g) y

def stepTimesIn (x : Term × Gauge × E × Br) : Job :=
  .step (Gauge.times x.1 x.2.1) x.2.2.1 x.2.2.2

def stepTimesCase : Task (fun x => code (stepTimesIn x)) (fun x => rel (stepTimesIn x))
    (fun x => make (stepTimesIn x)) := by
  let z : Rep (fun x => code (stepTimesIn x)) (fun x => ((Gauge.times x.1 x.2.1),x.2.2.1,x.2.2.2)) :=
    Rep.answer (fun _ => 1) _
  have a := Rep.extract z.first.out 3 (fun x => x.1)
    (by intro x; simp [gauge_code,gaugeCode,inspectNode] <;> rfl)
  have p := Rep.extract z.first.out 4 (fun x => x.2.1)
    (by intro x; simp [gauge_code,gaugeCode,inspectNode] <;> rfl)
  have v := z.second.first
  have C := z.second.second
  have h := lower stepTimesIn _ (a.Job_run ((a.Term_value.E_mul v).Gauge_carry p) C)
    (by intro x; simp only [stepTimesIn,weight,load]; omega)
  simp only [stepTimesIn,make]
  exact h.endWith fun g y => Rep.Numerals_stepMul (p.via id g) (a.Term_value.via id g) (v.via id g) y

def stepCarryIn (x : E × Gauge × E × Br) : Job :=
  .step (Gauge.carry x.1 x.2.1) x.2.2.1 x.2.2.2

def stepCarryCase : Task (fun x => code (stepCarryIn x)) (fun x => rel (stepCarryIn x))
    (fun x => make (stepCarryIn x)) := by
  let z : Rep (fun x => code (stepCarryIn x)) (fun x => ((Gauge.carry x.1 x.2.1),x.2.2.1,x.2.2.2)) :=
    Rep.answer (fun _ => 1) _
  have c := Rep.extract z.first.out 3 (fun x => x.1)
    (by intro x; simp [gauge_code,gaugeCode,inspectNode] <;> rfl)
  have p := Rep.extract z.first.out 4 (fun x => x.2.1)
    (by intro x; simp [gauge_code,gaugeCode,inspectNode] <;> rfl)
  have v := z.second.first
  have C := z.second.second
  have h := lower stepCarryIn _ (p.Job_step (c.E_add v) C)
    (by intro x; simp only [stepCarryIn,weight,load]; omega)
  simp only [stepCarryIn,make]
  exact h.endWith fun g y => Rep.Numerals_stepAdd (p.via id g) (c.via id g) (v.via id g) y

def runOldIn (x : E × E × Line × Gauge × Br) : Job :=
  .run (Term.old x.1 x.2.1 x.2.2.1) x.2.2.2.1 x.2.2.2.2

def runOldCase : Task (fun x => code (runOldIn x)) (fun x => rel (runOldIn x))
    (fun x => make (runOldIn x)) := by
  let z : Rep (fun x => code (runOldIn x)) (fun x => ((Term.old x.1 x.2.1 x.2.2.1),x.2.2.2.1,x.2.2.2.2)) :=
    Rep.answer (fun _ => 2) _
  have m := Rep.extract z.first.out 2 (fun x => x.1)
    (by intro x; simp [term_code,word,inspectNode] <;> rfl)
  have n := Rep.extract z.first.out 1 (fun x => x.2.1)
    (by intro x; simp [term_code,word,inspectNode] <;> rfl)
  have d := Rep.extract z.first.out 3 (fun x => x.2.2.1)
    (by intro x; simp [term_code,word,inspectNode] <;> rfl)
  have p := z.second.first
  have C := z.second.second
  simp only [runOldIn,make]
  have D := Rep.Numerals_oldAt p m C
  have hl := lower runOldIn _ (p.Job_start (Rep.Numerals_startAt p D).second)
    (by intro x; simp only [runOldIn,weight,size]; omega)
  have hr := lower runOldIn _ (p.Job_step (Rep.Numerals_indAt p D) (Rep.Numerals_stepAt p D).second)
    (by intro x; simp only [runOldIn,weight,size]; omega)
  exact hl.thenBoth hr (fun g l r => Rep.Numerals_linkedPart (p.via id g)
    (m.via id g) (n.via id g) (d.via id g) (C.via id g) l r)

def runZeroIn (x : Gauge × Br) : Job :=
  .run (Term.zero) x.1 x.2

def runZeroCase : Task (fun x => code (runZeroIn x)) (fun x => rel (runZeroIn x))
    (fun x => make (runZeroIn x)) := by
  let z : Rep (fun x => code (runZeroIn x)) (fun x => ((Term.zero),x.1,x.2)) :=
    Rep.answer (fun _ => 2) _
  have p := z.second.first
  have C := z.second.second
  have h := lower runZeroIn _ (p.Job_start C)
    (by intro x; simp only [runZeroIn,weight,size]; omega)
  simp only [runZeroIn,make]
  exact h

def runSuccIn (x : Term × Gauge × Br) : Job :=
  .run (Term.succ x.1) x.2.1 x.2.2

def runSuccCase : Task (fun x => code (runSuccIn x)) (fun x => rel (runSuccIn x))
    (fun x => make (runSuccIn x)) := by
  let z : Rep (fun x => code (runSuccIn x)) (fun x => ((Term.succ x.1),x.2.1,x.2.2)) :=
    Rep.answer (fun _ => 2) _
  have a := Rep.extract z.first.out 2 (fun x => x.1)
    (by intro x; simp [term_code,word,inspectNode] <;> rfl)
  have p := z.second.first
  have C := z.second.second
  have h := lower runSuccIn _ (a.Job_run p C)
    (by intro x; simp only [runSuccIn,weight,size]; omega)
  simp only [runSuccIn,make]
  refine h.bind ?_
  intro s g y
  have q := lower runSuccIn _ ((p.via id g).Job_step (a.Term_value.via id g) y.second)
    (by intro x; simp only [runSuccIn,id_eq,weight,size]; omega)
  exact q.endWith fun f l => Rep.Static_stitch (y.via id f) l

def runAddIn (x : Term × Term × Gauge × Br) : Job :=
  .run (Term.add x.1 x.2.1) x.2.2.1 x.2.2.2

def runAddCase : Task (fun x => code (runAddIn x)) (fun x => rel (runAddIn x))
    (fun x => make (runAddIn x)) := by
  let z : Rep (fun x => code (runAddIn x)) (fun x => ((Term.add x.1 x.2.1),x.2.2.1,x.2.2.2)) :=
    Rep.answer (fun _ => 2) _
  have a := Rep.extract z.first.out 2 (fun x => x.1)
    (by intro x; simp [term_code,word,inspectNode] <;> rfl)
  have b := Rep.extract z.first.out 3 (fun x => x.2.1)
    (by intro x; simp [term_code,word,inspectNode] <;> rfl)
  have p := z.second.first
  have C := z.second.second
  have h := lower runAddIn _ (b.Job_run (a.Gauge_plus p) C)
    (by intro x; simp only [runAddIn,weight,load,size]; omega)
  simp only [runAddIn,make]
  exact h

def runMulIn (x : Term × Term × Gauge × Br) : Job :=
  .run (Term.mul x.1 x.2.1) x.2.2.1 x.2.2.2

def runMulCase : Task (fun x => code (runMulIn x)) (fun x => rel (runMulIn x))
    (fun x => make (runMulIn x)) := by
  let z : Rep (fun x => code (runMulIn x)) (fun x => ((Term.mul x.1 x.2.1),x.2.2.1,x.2.2.2)) :=
    Rep.answer (fun _ => 2) _
  have a := Rep.extract z.first.out 2 (fun x => x.1)
    (by intro x; simp [term_code,word,inspectNode] <;> rfl)
  have b := Rep.extract z.first.out 3 (fun x => x.2.1)
    (by intro x; simp [term_code,word,inspectNode] <;> rfl)
  have p := z.second.first
  have C := z.second.second
  have h := lower runMulIn _ (b.Job_run (a.Gauge_times p) C)
    (by intro x; simp only [runMulIn,weight,load,size]; omega)
  simp only [runMulIn,make]
  exact h

end Numerals
end StockSponsor.Static

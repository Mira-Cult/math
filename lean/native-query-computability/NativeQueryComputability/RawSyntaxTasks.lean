import NativeQueryComputability.CanonicalCoding
import NativeRawCompilerRecipe


/-! A recursive numerical implementation of native term renaming,
using the existing exact finite relational checker. No dependent
typing derivations occur in the machine input or output. -/
namespace NativeQuery.NativeSyntaxShiftMachine
open Aperture Aperture.Bridge Aperture.Batch Aperture.KB
open Aperture.Code (unary iterate)
open Aperture.ComputabilityBridge
open NativeLongAsk NativeLongAsk.ReceiptProofPlan.Numeric
open NativeLongAsk.ReceiptProofPlan
open Nat.Partrec.Code
attribute [local irreducible] relWorkStepPR syntaxFlagPR NativeLongAsk.termCode checkTermShift
set_option maxHeartbeats 200000
set_option maxRecDepth 5000

def taskAcceptWith (step : PR 1) (fuel task : Nat) : Bool :=
  test (iterate step) fuel (pack [task]+1)==1
theorem taskAcceptWithPR (step : PR 1) : Primrec₂ (taskAcceptWith step) :=
  Primrec.beq.comp ((binaryPrim (iterate step)).comp Primrec.fst
    (Primrec.succ.comp (packPrim.comp (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))))
    (Primrec.const 1)
def taskAccept := taskAcceptWith relWorkStepPR
theorem taskAcceptPR : Primrec₂ taskAccept := taskAcceptWithPR _
theorem taskAcceptExact (fuel : Nat) (q : RelTask) :
    taskAccept fuel (relTaskCode q)=true ↔ runWork fuel (some [q])=some [] := by
  unfold taskAccept taskAcceptWith
  rw [show pack [relTaskCode q]+1=stackCode (some [q]) from by simp [stackCode,Nat.add_comm]]
  rw [relIterPR_exact relLocal_agree]
  exact beq_iff_eq.trans (stackCode_empty _)

theorem taskAcceptSound (fuel : Nat) (q : RelTask) (h : taskAccept fuel (relTaskCode q)=true) :
    q.eval=true := by
  have e := runWork_exact fuel (some [q])
  rw [(taskAcceptExact _ _).mp h] at e
  simpa [workValue] using e.symm

theorem taskAcceptComplete (q : RelTask) (h : q.eval=true) :
    ∃ fuel, taskAccept fuel (relTaskCode q)=true := by
  refine ⟨pendingWeight [q],(taskAcceptExact _ _).mpr ?_⟩
  apply (runWork_accept _ _ (Nat.le_refl _)).mpr
  simp [workValue,h]


#print axioms taskAcceptSound
#print axioms taskAcceptComplete
end NativeQuery.NativeSyntaxShiftMachine


/-! A recursive numerical implementation of native term renaming,
using the existing exact finite relational checker. No dependent
typing derivations occur in the machine input or output. -/
namespace NativeQuery.NativeSyntaxShiftMachine
open Aperture Aperture.Bridge Aperture.Batch Aperture.KB
open Aperture.Code (unary iterate)
open Aperture.ComputabilityBridge
open NativeLongAsk NativeLongAsk.ReceiptProofPlan.Numeric
open NativeLongAsk.ReceiptProofPlan
open Nat.Partrec.Code
attribute [local irreducible] relWorkStepPR syntaxFlagPR NativeLongAsk.termCode checkTermShift
set_option maxHeartbeats 200000
set_option maxRecDepth 5000

abbrev ShiftInput := Nat × Nat × Nat × Nat × Nat

def shiftTask (a : ShiftInput) (b : Nat) : Nat :=
  pack [2,a.1,b,0,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2]

theorem shiftTaskPR : Primrec₂ shiftTask := by
  let A := ShiftInput × Nat
  have h1 : Primrec (fun a : A=>a.1.1) := Primrec.fst.comp Primrec.fst
  have h2 : Primrec (fun a : A=>a.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have h3 : Primrec (fun a : A=>a.1.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have h4 : Primrec (fun a : A=>a.1.2.2.2.1) := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  have h5 : Primrec (fun a : A=>a.1.2.2.2.2) := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  exact packPrim.comp (Primrec.list_cons.comp (Primrec.const 2)
    (Primrec.list_cons.comp h1 (Primrec.list_cons.comp Primrec.snd (Primrec.list_cons.comp (Primrec.const 0)
      (Primrec.list_cons.comp h2 (Primrec.list_cons.comp h3 (Primrec.list_cons.comp h4
        (Primrec.list_cons.comp h5 (Primrec.const [])))))))))

attribute [local irreducible] shiftTask
def shiftCheckWith (flag : Nat→Bool) (accept : Nat→Nat→Bool) (a : ShiftInput) (j : Nat) : Bool :=
  bif flag a.1 then
    flag (decode j).1 && accept (decode j).2 (shiftTask a (decode j).1)
  else j==0

theorem shiftCheckWithPR (flag : Nat→Bool) (accept : Nat→Nat→Bool)
    (hf : Primrec flag) (ha : Primrec₂ accept) : Primrec₂ (shiftCheckWith flag accept) := by
  apply Primrec₂.mk
  exact Primrec.cond (hf.comp (Primrec.fst.comp Primrec.fst))
    (Primrec.and.comp (hf.comp (firstPrim.comp Primrec.snd))
      (ha.comp (secondPrim.comp Primrec.snd) (shiftTaskPR.comp Primrec.fst (firstPrim.comp Primrec.snd))))
    (Primrec.beq.comp Primrec.snd (Primrec.const 0))

def shiftCheck := shiftCheckWith termFlag taskAccept
theorem shiftCheckPR : Primrec₂ shiftCheck := shiftCheckWithPR _ _ termFlagPR taskAcceptPR
#print axioms shiftCheckPR
end NativeQuery.NativeSyntaxShiftMachine


/-! A recursive numerical implementation of native term renaming,
using the existing exact finite relational checker. No dependent
typing derivations occur in the machine input or output. -/
namespace NativeQuery.NativeSyntaxShiftMachine
open Aperture Aperture.Bridge Aperture.Batch Aperture.KB
open Aperture.Code (unary iterate)
open Aperture.ComputabilityBridge
open NativeLongAsk NativeLongAsk.ReceiptProofPlan.Numeric
open NativeLongAsk.ReceiptProofPlan
open Nat.Partrec.Code
attribute [local irreducible] relWorkStepPR syntaxFlagPR NativeLongAsk.termCode checkTermShift termFlag taskAccept shiftCheck
set_option maxHeartbeats 20000
set_option maxRecDepth 5000

def shiftedTerm (a : ShiftInput) (t : Term) : Term :=
  (t.ren (shiftCut a.2.1 a.2.2.1)).tyRen (shiftCut a.2.2.2.1 a.2.2.2.2)

theorem shiftTaskExact (a : ShiftInput) (t u : Term) (h : termCode t=a.1) :
    shiftTask a (termCode u)=relTaskCode (.tmShift t u a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2) := by
  change pack [2,a.1,termCode u,0,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2] =
    pack [2,termCode t,termCode u,0,a.2.1,a.2.2.1,a.2.2.2.1,a.2.2.2.2]
  rw [h]

theorem shiftCheckSound (a : ShiftInput) (j : Nat) (t : Term)
    (h : termCode t=a.1) (ha : shiftCheck a j=true) :
    (decode j).1=termCode (shiftedTerm a t) := by
  have hvalid := (termFlagExact a.1).mpr ⟨t,h⟩
  unfold shiftCheck shiftCheckWith at ha
  simp only [hvalid, Bool.cond_true] at ha
  obtain ⟨hb,hc⟩ := Bool.and_eq_true_iff.mp ha
  obtain ⟨u,hu⟩ := (termFlagExact (decode j).1).mp hb
  rw [←hu,shiftTaskExact a t u h] at hc
  have e := taskAcceptSound _ _ hc
  change checkTermShift a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2 t u=true at e
  have g := (checkTermShift_exact _ _ _ _ _ _).mp e
  rw [←hu,←g]
  rfl

theorem shiftCheckComplete (a : ShiftInput) (t : Term) (h : termCode t=a.1) :
    ∃ j, shiftCheck a j=true := by
  let u := shiftedTerm a t
  have e : (RelTask.tmShift t u a.2.1 a.2.2.1 a.2.2.2.1 a.2.2.2.2).eval=true :=
    (checkTermShift_exact _ _ _ _ _ _).mpr rfl
  obtain ⟨fuel,hf⟩ := taskAcceptComplete _ e
  refine ⟨encode (termCode u) fuel,?_⟩
  unfold shiftCheck shiftCheckWith
  simp only [(termFlagExact a.1).mpr ⟨t,h⟩, Bool.cond_true, decoded,shiftTaskExact a t u h]
  simp [(termFlagExact _).mpr ⟨u,rfl⟩,hf]

def shiftPartial (a : ShiftInput) : Part Nat :=
  (Nat.rfind fun j=>Part.some (shiftCheck a j)).map fun j=>(decode j).1

theorem searchMapPartrec {A : Type} [Primcodable A] (check : A→Nat→Bool)
    (hc : Primrec₂ check) : Partrec (fun a=>(Nat.rfind fun j=>Part.some (check a j)).map fun j=>(decode j).1) := by
  have hp : Partrec (fun a=>Nat.rfind fun j=>Part.some (check a j)) := by
    apply Partrec.rfind
    exact hc.to_comp.partrec
  exact hp.map (firstPrim.to_comp.comp (Computable.snd : Computable (Prod.snd : A × Nat→Nat))).to₂
theorem shiftPartialPartrec : Partrec shiftPartial := searchMapPartrec _ shiftCheckPR

def shiftNumber (a : ShiftInput) : Nat :=
  match decTerm (treeDecode a.1) with
  | none=>0
  | some t=>termCode (shiftedTerm a t)

theorem shiftNumberExact (a : ShiftInput) (t : Term) (h : termCode t=a.1) :
    shiftNumber a=termCode (shiftedTerm a t) := by
  unfold shiftNumber
  rw [←h,termCode,tree_roundtrip,rtTerm]

theorem shiftNumberComputable : Computable shiftNumber := by
  apply shiftPartialPartrec.of_eq_tot
  intro a
  by_cases h : termFlag a.1=true
  · obtain ⟨t,ht⟩ := (termFlagExact _).mp h
    obtain ⟨j,hj⟩ := shiftCheckComplete a t ht
    have hex : ∃ l, l ∈ Nat.rfind (fun j=>Part.some (shiftCheck a j)) := by
      apply Part.dom_iff_mem.mp
      apply Nat.rfind_dom.mpr
      refine ⟨j,?_,fun {_} _=>trivial⟩
      simpa using hj
    obtain ⟨l,hl⟩ := hex
    have e := Nat.mem_rfind.mp hl
    have hs := shiftCheckSound a l t ht (by simpa using e.1)
    rw [shiftNumberExact a t ht,←hs]
    exact Part.mem_map _ hl
  · have h0 : shiftCheck a 0=true := by simp [shiftCheck,shiftCheckWith,h]
    have e : (0:Nat) ∈ Nat.rfind (fun j=>Part.some (shiftCheck a j)) :=
      Nat.mem_rfind.mpr ⟨by simpa using h0,fun {i} hi=>False.elim (Nat.not_lt_zero _ hi)⟩
    have no : decTerm (treeDecode a.1)=none := by
      cases q : decTerm (treeDecode a.1) with
      | none=>rfl
      | some t=>
        exact False.elim (h ((termFlagExact _).mpr ⟨t,by rw [termCode,encTerm_of_dec q,treeDecode_inverse]⟩))
    rw [shiftNumber,no]
    change 0 ∈ shiftPartial a
    exact Part.mem_map _ e

#print axioms shiftNumberComputable
#print axioms shiftNumberExact
end NativeQuery.NativeSyntaxShiftMachine


/-! The raw compiler's variable and type weakenings are total recursive
in the original canonical numerical syntax ABI. -/
namespace NativeQuery.NativeRawShifts
open NativeLongAsk NativeLongAsk.ReceiptProofPlan.Numeric
open NativeQuery.NativeSyntaxShiftMachine NativeQuery.NativeRawChurchBuilders
open NativeQuery.NativeSyntaxPrimcodable NativeQuery.NativeSyntaxNumbers
open Aperture.Bridge Aperture.ComputabilityBridge
open Aperture.Code (unary)
open scoped NativeQuery.NativeSyntaxPrimcodable

theorem shiftZero : shiftCut 0 0=id := by rw [shiftCut_zero]; funext n; simp

theorem weakenNumber (t : Term) : shiftNumber (termCode t,0,1,0,0)=termCode (weaken t) := by
  rw [shiftNumberExact _ _ rfl]
  simp only [shiftedTerm,weaken]
  rw [shiftZero,shiftCut_zero,termTyRen_id]

theorem tyWeakenNumber (t : Term) : shiftNumber (termCode t,0,0,0,1)=termCode (tyWeaken t) := by
  rw [shiftNumberExact _ _ rfl]
  simp only [shiftedTerm,tyWeaken]
  rw [shiftZero,shiftCut_zero,termRen_id]

theorem weakenComputable : Computable weaken := by
  apply Computable.encode_iff.mp
  exact (shiftNumberComputable.comp (Computable.encode.pair (Computable.const (0,1,0,0)))).of_eq weakenNumber

theorem tyWeakenComputable : Computable tyWeaken := by
  apply Computable.encode_iff.mp
  exact (shiftNumberComputable.comp (Computable.encode.pair (Computable.const (0,0,0,1)))).of_eq tyWeakenNumber

theorem leftNatPR : Primrec leftNat := (unaryPrim leftPR).of_eq fun n=>by
  unfold leftNat unary
  congr 1
  funext i
  exact Fin.cases rfl (fun j=>j.elim0) i

theorem tyRenNumber (a : Ty) : leftNat (termCode (tyWeaken (.lam a (.var 0))))=tyCode (a.ren (·+1)) := by
  simp [tyWeaken,Term.tyRen]

theorem tyRenComputable : Computable (fun a : Ty=>a.ren (·+1)) := by
  apply Computable.encode_iff.mp
  have h := leftNatPR.to_comp.comp (Computable.encode.comp (tyWeakenComputable.comp (termLamPR.to_comp.comp Computable.id (Computable.const (.var 0)))))
  exact h.of_eq tyRenNumber

#print axioms weakenComputable
#print axioms tyWeakenComputable
#print axioms tyRenComputable
end NativeQuery.NativeRawShifts


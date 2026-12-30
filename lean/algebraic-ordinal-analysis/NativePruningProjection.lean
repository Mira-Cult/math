import MarkerInternalKB

/-! A same-sort projection from a macro/marker pruning set into a
pruning set of literal source-receipt steps. Terms, receipts and
arbitrarily long silent suffixes are internal arithmetic codes. -/
namespace NativeLongAsk.FinitePlan.Numeric
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.Bridge Aperture.Code Aperture.Formula Aperture.MarkerAddress
open Aperture.MarkerAddress.Model
noncomputable section
variable {B : Base}

def setMem (B : Base) (A : Nat) (x : Q B) : Prop := Member B.table .nat (raw x) A

theorem setMemPredicate (B : Base) (A : Nat) : Predicate B (setMem B A) := by
  have h := Form.mem (s := .nat) B.table B.enough (Atom.fresh .nat base) (Atom.fixed (.set .nat) A).old
  refine h.iffOf fun ⟨i,_⟩ => ?_
  unfold setMem
  have e : Equal B.table i (raw (Numerics.lit B i)) := lit_eq.mp (lit_raw _).symm
  exact ⟨Member.change B.enough e,Member.change B.enough (Equal.symm B.enough e)⟩

theorem witnessSetMem {Y : Type} {a : Y → Assign.Map} {f : Y → Q B}
    (rich : Rich a) (A : Nat) (tf : Term a f) :
    Form B.table a (fun y => setMem B A (f y)) :=
  Term.test (setMemPredicate B A) rich tf

theorem termPRA3 {Y : Type} {a : Y → Assign.Map} {f g h : Y → Q B}
    (p : PR 3) (u : Term a f) (v : Term a g) (w : Term a h) :
    Term a (fun y => Aperture.PRA.at3 p (f y) (g y) (h y)) := by
  apply Term.application p (xs := fun y => addArg (f y) (addArg (g y) (addArg (h y) Fin.elim0)))
  intro i
  cases i using Fin.cases with
  | zero => exact u
  | succ i => cases i using Fin.cases with
    | zero => exact v
    | succ i => cases i using Fin.cases with
      | zero => exact w
      | succ i => exact Fin.elim0 i

theorem termRun {Y : Type} {a : Y → Assign.Map} {f g : Y → Q B}
    (p : PR 1) (u : Term a f) (v : Term a g) :
    Term a (fun y => Aperture.PRA.run p (f y) (g y)) := by
  exact termPRA2 (iterate p) u v

theorem termSnoc {Y : Type} {a : Y → Assign.Map} {f g : Y → Q B}
    (rich : Rich a) (u : Term a f) (v : Term a g) :
    Term a (fun y => snoc (f y) (g y)) := by
  unfold snoc revOnto
  have h := termPRA2 reverseOntoPR (termPRA2 reverseOntoPR u (Term.fixed rich Aperture.PRA.Z))
    (termPRA1 (inc (.proj 0)) (termPRA2 (Aperture.Code.pair (.proj 0) (.proj 1)) v (Term.fixed rich Aperture.PRA.Z)))
  have e (x : Q B) : Aperture.PRA.at1 (inc (.proj 0)) (Aperture.PRA.at2 (Aperture.Code.pair (.proj 0) (.proj 1)) x Aperture.PRA.Z) = Aperture.PRA.consN x Aperture.PRA.Z := by
    unfold Aperture.PRA.at1 Aperture.PRA.at2
    rw [Aperture.PRA.incE,Aperture.PRA.Equations.proj,Aperture.PRA.pairE,Aperture.PRA.Equations.proj,Aperture.PRA.Equations.proj]
    rfl
  simpa only [e] using h

abbrev nativeI (qu tf cf : PR 1) : Interface := nativeInterface (macroPR qu sourceRelPR) tf cf

def quietAt (I : Interface) (q : Nat) (p : Q B) :=
  Aperture.PRA.P (ck I p (Aperture.PRA.lit q))
def rowReply (rr : Q B) := Aperture.PRA.G (Aperture.PRA.F rr)
def rowReceipt (rr : Q B) := Aperture.PRA.G rr
def silentLen (rr : Q B) := l (r (rowReceipt rr))
def initialState (qu tf cf : PR 1) (q : Nat) (p rr : Q B) :=
  Aperture.PRA.at3 (macroInitPR qu sourceRelPR) (quietAt (nativeI qu tf cf) q p) (rowReply rr) (rowReceipt rr)
def silentAt (qu tf cf : PR 1) (q : Nat) (p rr j : Q B) :=
  Aperture.PRA.run (silentStepPR sourceRelPR) j (initialState qu tf cf q p rr)
def traceTerm (qu tf cf : PR 1) (q : Nat) (p rr j : Q B) :=
  Aperture.PRA.P (Aperture.PRA.G (silentAt qu tf cf q p rr j))

theorem termQuiet {Y : Type} {a : Y → Assign.Map} {f : Y → Q B}
    (I : Interface) (q : Nat) (rich : Rich a) (u : Term a f) :
    Term a (fun y => quietAt I q (f y)) :=
  termPRA1 pred (termPRA2 (checkStatusPR I) u (Term.fixed rich (Aperture.PRA.lit q)))

theorem termSilentLen {Y : Type} {a : Y → Assign.Map} {f : Y → Q B}
    (u : Term a f) : Term a (fun y => silentLen (f y)) :=
  termPRA1 leftPR (termPRA1 rightPR (termPRA1 second u))

theorem termTrace {Y : Type} {a : Y → Assign.Map} {p rr j : Y → Q B}
    (qu tf cf : PR 1) (q : Nat) (rich : Rich a) (tp : Term a p) (tr : Term a rr) (tj : Term a j) :
    Term a (fun y => traceTerm qu tf cf q (p y) (rr y) (j y)) := by
  exact termPRA1 pred (termPRA1 second (termRun (silentStepPR sourceRelPR) tj
    (termPRA3 (macroInitPR qu sourceRelPR) (termQuiet (nativeI qu tf cf) q rich tp)
      (termPRA1 second (termPRA1 first tr)) (termPRA1 second tr))))

def QuietBad (I : Interface) (q A : Nat) (t : Q B) :=
  ∃ p : Q B, setMem B A p ∧ quietAt I q p = t

def TraceBad (qu tf cf : PR 1) (q A : Nat) (t : Q B) :=
  ∃ p rr j : Q B, setMem B A p ∧ setMem B A (snoc p rr) ∧ j ≤ silentLen rr ∧ traceTerm qu tf cf q p rr j = t

def SourceBad (qu tf cf : PR 1) (q A : Nat) (t : Q B) :=
  QuietBad (nativeI qu tf cf) q A t ∨ TraceBad qu tf cf q A t

theorem quietBadWitness (I : Interface) (q A : Nat) : Predicate B (QuietBad I q A) := by
  unfold QuietBad
  apply someQ
  apply Form.conj
  · exact witnessSetMem ((root.next _).next _) A (Term.here B _)
  · exact same (termQuiet I q ((root.next _).next _) (Term.here B _)) ((Term.here B base).old)

theorem traceBadWitness (qu tf cf : PR 1) (q A : Nat) :
    Predicate B (TraceBad qu tf cf q A) := by
  unfold TraceBad
  apply someQ
  apply someQ
  apply someQ
  have rich := (((root.next SortTy.nat).next SortTy.nat).next SortTy.nat).next SortTy.nat
  have tp := ((Term.here B (ext .nat base)).old (s := .nat)).old (s := .nat)
  have tr := (Term.here B (ext .nat (ext .nat base))).old (s := .nat)
  have tj := Term.here B (ext .nat (ext .nat (ext .nat base)))
  apply Form.conj
  · exact witnessSetMem rich A tp
  · apply Form.conj
    · exact witnessSetMem rich A (termSnoc rich tp tr)
    · apply Form.conj
      · exact witnessLe tj (termSilentLen tr)
      · exact same (termTrace qu tf cf q rich tp tr tj) ((Term.here B base).old.old.old)

theorem sourceBadWitness (qu tf cf : PR 1) (q A : Nat) :
    Predicate B (SourceBad qu tf cf q A) :=
  Form.disj (quietBadWitness _ _ _) (traceBadWitness _ _ _ _ _)

def SourceEdge (a b : Q B) : Prop :=
  ∃ z : Q B, Aperture.PRA.at1 sourceRelPR z = Aperture.PRA.O ∧ l z = a ∧ l (r z) = b

def MarkerPrune (I : Interface) (q A : Nat) : Prop :=
  setMem B A Aperture.PRA.Z ∧
    ∀ p : Q B, setMem B A p → ck I p (Aperture.PRA.lit q) ≠ Aperture.PRA.Z ∧
      ∃ rr : Q B, receiptEval I (ck I p (Aperture.PRA.lit q)) rr ≠ Aperture.PRA.Z ∧ setMem B A (snoc p rr)

def SourcePrune (q : Nat) (A : Nat) : Prop :=
  setMem B A (Aperture.PRA.lit q) ∧
    ∀ t : Q B, setMem B A t → ∃ u, SourceEdge t u ∧ setMem B A u

theorem admittedMacro (qu tf cf : PR 1) (q : Nat) (p rr : Q B)
    (h : receiptEval (nativeI qu tf cf) (ck (nativeI qu tf cf) p (Aperture.PRA.lit q)) rr ≠ Aperture.PRA.Z) :
    let Q := quietAt (nativeI qu tf cf) q p
    Aperture.PRA.at3 (macroPR qu sourceRelPR) Q (rowReply rr) (rowReceipt rr) ≠ Aperture.PRA.Z ∧
      receiptEval (nativeI qu tf cf) (ck (nativeI qu tf cf) p (Aperture.PRA.lit q)) rr =
        Aperture.PRA.at3 (macroPR qu sourceRelPR) Q (rowReply rr) (rowReceipt rr) := by
  dsimp only
  have e := receiptEval_eq_status _ _ _ h
  rw [e] at h
  obtain ⟨_,_,he⟩ := nativeStatusModel (macroPR qu sourceRelPR) tf cf _ _ _ h
  rw [he] at h
  exact ⟨h,e.trans he⟩

theorem liveTrace (qu tf cf : PR 1) (q A : Nat)
    (hA : MarkerPrune (B:=B) (nativeI qu tf cf) q A) (p rr : Q B)
    (hp : setMem B A p) (hr : setMem B A (snoc p rr)) :
    Aperture.PRA.at3 (macroPR qu sourceRelPR) (quietAt (nativeI qu tf cf) q p) (rowReply rr) (rowReceipt rr) ≠ Aperture.PRA.Z ∧
      receiptEval (nativeI qu tf cf) (ck (nativeI qu tf cf) p (Aperture.PRA.lit q)) rr =
        Aperture.PRA.at3 (macroPR qu sourceRelPR) (quietAt (nativeI qu tf cf) q p) (rowReply rr) (rowReceipt rr) := by
  have h := (hA.2 _ hr).1
  rw [ckAppend _ _ _ _ (hA.2 _ hp).1] at h
  exact admittedMacro _ _ _ _ _ _ h

theorem quietSuccessor (qu tf cf : PR 1) (q A : Nat)
    (hA : MarkerPrune (B:=B) (nativeI qu tf cf) q A) (p : Q B)
    (hp : setMem B A p) :
    ∃ u, SourceEdge (quietAt (nativeI qu tf cf) q p) u ∧ SourceBad qu tf cf q A u := by
  obtain ⟨rr,hrr,hr⟩ := (hA.2 p hp).2
  obtain ⟨hm,_⟩ := admittedMacro qu tf cf q p rr hrr
  obtain ⟨_,he,hs,_⟩ := macroInitialGuard qu sourceRelPR _ _ _ hm
  obtain ⟨k,hinit,hvalid⟩ := macroInitShape qu sourceRelPR (quietAt (nativeI qu tf cf) q p) (rowReply rr) (rowReceipt rr)
  have hk := macroAllPrefixesLive qu sourceRelPR _ _ _ Aperture.PRA.Z hm (Aperture.PRA.leZ _)
  rw [Aperture.PRA.runZ,hinit,Aperture.PRA.sndPair] at hk
  have hk' := (hvalid hk).2
  refine ⟨l (r (l (rowReceipt rr))),⟨l (rowReceipt rr),hs,he,rfl⟩,.inr ⟨p,rr,Aperture.PRA.Z,hp,hr,?_,?_⟩⟩
  · rw [praZero]; exact zero_le _
  · unfold traceTerm silentAt initialState
    rw [Aperture.PRA.runZ,hinit,Aperture.PRA.sndPair,hk',Aperture.PRA.predS]

theorem traceEndpoint (qu tf cf : PR 1) (q A : Nat)
    (hA : MarkerPrune (B:=B) (nativeI qu tf cf) q A) (p rr : Q B)
    (hp : setMem B A p) (hr : setMem B A (snoc p rr)) :
    traceTerm qu tf cf q p rr (silentLen rr) = quietAt (nativeI qu tf cf) q (snoc p rr) := by
  obtain ⟨hm,he⟩ := liveTrace qu tf cf q A hA p rr hp hr
  obtain ⟨_,_,ho⟩ := macroLive qu sourceRelPR _ _ _ hm
  unfold quietAt
  rw [ckAppend _ _ _ _ (hA.2 _ hp).1,he,ho,macroOutModel]
  rfl

#print axioms sourceBadWitness
#print axioms quietSuccessor
#print axioms traceEndpoint

theorem traceSuccessor (qu tf cf : PR 1) (q A : Nat)
    (hA : MarkerPrune (B:=B) (nativeI qu tf cf) q A) (p rr j : Q B)
    (hp : setMem B A p) (hr : setMem B A (snoc p rr)) (hj : j ≤ silentLen rr) :
    ∃ u, SourceEdge (traceTerm qu tf cf q p rr j) u ∧ SourceBad qu tf cf q A u := by
  obtain ⟨hm,_⟩ := liveTrace qu tf cf q A hA p rr hp hr
  let st := silentAt qu tf cf q p rr j
  have hk : Aperture.PRA.G st ≠ Aperture.PRA.Z :=
    macroAllPrefixesLive qu sourceRelPR _ _ _ j hm ((praLeBridge _ _).mpr hj)
  by_cases hw : Aperture.PRA.F st = Aperture.PRA.Z
  · have ef : Aperture.PRA.at1 (silentStepPR sourceRelPR) st = st := by
      rw [← Aperture.PRA.Specialize.decode st,hw,silentNil]
    have endEq : silentAt qu tf cf q p rr (silentLen rr) = st :=
      Aperture.PRA.pad rfl ef ((praLeBridge _ _).mpr hj)
    have eq : traceTerm qu tf cf q p rr j = quietAt (nativeI qu tf cf) q (snoc p rr) := by
      rw [← traceEndpoint qu tf cf q A hA p rr hp hr]
      unfold traceTerm
      rw [endEq]
    rw [eq]
    exact quietSuccessor _ _ _ _ _ hA _ hr
  · rcases Aperture.PRA.ltOrEq ((praLeBridge _ _).mpr hj) with hlt|he
    · have nextLive := macroAllPrefixesLive qu sourceRelPR _ _ _ (Aperture.PRA.S j) hm hlt
      have eq : silentAt qu tf cf q p rr (Aperture.PRA.S j) =
        Aperture.PRA.at1 (silentStepPR sourceRelPR) st := Aperture.PRA.runS _ _ _
      change Aperture.PRA.G (silentAt qu tf cf q p rr (Aperture.PRA.S j)) ≠ Aperture.PRA.Z at nextLive
      rw [eq] at nextLive
      have hn : Aperture.PRA.G (Aperture.PRA.at1 (silentStepPR sourceRelPR)
          (Aperture.PRA.pairN (Aperture.PRA.F st) (Aperture.PRA.G st))) ≠ Aperture.PRA.Z := by
        rwa [Aperture.PRA.Specialize.decode]
      obtain ⟨hb,hs,_,hout⟩ := silentStepModel sourceRelPR (Aperture.PRA.F st) (Aperture.PRA.G st) hw hk hn
      rw [Aperture.PRA.Specialize.decode] at hout
      refine ⟨traceTerm qu tf cf q p rr (Aperture.PRA.S j),?_,?_⟩
      · refine ⟨l (Aperture.PRA.F st),hs,hb,?_⟩
        unfold traceTerm
        rw [eq,hout,Aperture.PRA.sndPair,Aperture.PRA.predS]
      · exact .inr ⟨p,rr,Aperture.PRA.S j,hp,hr,(praLeBridge _ _).mp hlt,rfl⟩
    · rw [he,traceEndpoint qu tf cf q A hA p rr hp hr]
      exact quietSuccessor _ _ _ _ _ hA _ hr

/-- Internal arithmetic comprehension projects the actual accepted
macro receipts into a source-step pruning set. Long silent portions
are traversed one actual source receipt at a time, including
nonstandard lengths. -/
theorem projectPruning (qu tf cf : PR 1) (q A : Nat)
    (hA : MarkerPrune (B:=B) (nativeI qu tf cf) q A) :
    ∃ T : Nat, SourcePrune (B:=B) q T := by
  obtain ⟨T,hT⟩ := (sourceBadWitness (B:=B) qu tf cf q A).comprehension B.enough
  have conv (t : Q B) : setMem B T t ↔ SourceBad qu tf cf q A t := by
    unfold setMem; simpa only [lit_raw] using hT (raw t)
  refine ⟨T,(conv _).mpr (.inl ⟨Aperture.PRA.Z,hA.1,?_⟩),?_⟩
  · unfold quietAt
    rw [ckEmpty,Aperture.PRA.predS]
  · intro t ht
    rcases (conv t).mp ht with ⟨p,hp,rfl⟩|⟨p,rr,j,hp,hr,hj,rfl⟩
    · obtain ⟨u,he,hh⟩ := quietSuccessor qu tf cf q A hA p hp
      exact ⟨u,he,(conv _).mpr hh⟩
    · obtain ⟨u,he,hh⟩ := traceSuccessor qu tf cf q A hA p rr j hp hr hj
      exact ⟨u,he,(conv _).mpr hh⟩

/-- The exact independent source-side sufficient condition, with no
reference to a rank-cut or operational compiler. -/
theorem sourceSNToKB (qu tf cf : PR 1) (q : Nat)
    (hSN : ¬ ∃ A : Nat, SourcePrune (B:=B) q A) :
    Terminates B.table (beforeCodePR (nativeI qu tf cf) q) := by
  apply internalKB
  rintro ⟨A,hA⟩
  exact hSN (projectPruning qu tf cf q A hA)

#print axioms traceSuccessor
#print axioms projectPruning
#print axioms sourceSNToKB
end
end NativeLongAsk.FinitePlan.Numeric

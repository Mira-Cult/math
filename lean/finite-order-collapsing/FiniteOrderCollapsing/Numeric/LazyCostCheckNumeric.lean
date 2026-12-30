import FiniteOrderCollapsing.Numeric.LazyCostChildNumeric
namespace FiniteTrace.LazyNumeric
open Aperture.Bridge Aperture.Code Aperture.KB Aperture.Batch
open LazyMajorant
open StructuralMajorant (Expr Value Family)
def five {k : Nat} (f : PR 5) (a b c d e : PR k) : PR k :=
  .comp f (Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d (fun _ => e)))))
theorem runFive {k : Nat} (f : PR 5) (a b c d e : PR k) (xs : Fin k → Nat) :
    (five f a b c d e).eval xs = f.eval (cons (a.eval xs) (cons (b.eval xs) (cons (c.eval xs) (cons (d.eval xs) (cons (e.eval xs) Fin.elim0))))) := by
  unfold five
  rw [PR.eval]
  congr 1
  funext i
  exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.cases rfl (fun l => Fin.cases rfl (fun m => Fin.cases rfl (fun n => Fin.elim0 n) m) l) k) j) i

def nextPR : PR 3 :=
  let c : PR 3 := .proj 0
  let i : PR 3 := .proj 1
  let r : PR 3 := .proj 2
  let z (a : PR 3) := chooseZero (add (field 1 r) (field 2 r)) a .zero
  dispatch (field 0 c) 0 [
    .zero,
    z (dispatch i 0 [oneCostPR,evalCostPR (field 1 c) .zero]),
    z (three appChildPR (field 1 c) (field 2 c) i),
    five checkedCallPR (field 1 c) (field 2 c) i (field 1 r) (field 2 r),
    z (callCostPR (mkPR 5 [field 1 c,i]) (mkPR 0 [field 2 c]))]

theorem nextCallParity (f x : ExprD) (i : Nat) (r : Receipt) :
    nextPR.eval (cons (costCode (.call f x)) (cons i (cons (receiptCode r) Fin.elim0))) =
      costOption (next (.call f x) i r) := by
  unfold nextPR
  rw [dispatchRun]
  have h : (field 0 (.proj 0 : PR 3)).eval
      (cons (costCode (.call f x)) (cons i (cons (receiptCode r) Fin.elim0))) = 3 := by
    simp [fieldAll,costCode,node,PR.eval,cons,unpack_pack]
  rw [h]
  simp only [Nat.zero_le,ite_true,Nat.sub_zero,List.map_cons,List.map_nil,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some]
  rw [runFive]
  have hf : (field 1 (.proj 0 : PR 3)).eval
      (cons (costCode (.call f x)) (cons i (cons (receiptCode r) Fin.elim0))) = descriptorCode f := by
    simp [fieldAll,costCode,node,PR.eval,cons,unpack_pack]
  have hx : (field 2 (.proj 0 : PR 3)).eval
      (cons (costCode (.call f x)) (cons i (cons (receiptCode r) Fin.elim0))) = descriptorCode x := by
    simp [fieldAll,costCode,node,PR.eval,cons,unpack_pack]
  have hr1 : (field 1 (.proj 2 : PR 3)).eval
      (cons (costCode (.call f x)) (cons i (cons (receiptCode r) Fin.elim0))) = r.left := by
    rw [fieldAll]; change ((unpack (receiptCode r))[1]?).getD 0 = _
    simp [receiptCode,node,unpack_pack]
  have hr2 : (field 2 (.proj 2 : PR 3)).eval
      (cons (costCode (.call f x)) (cons i (cons (receiptCode r) Fin.elim0))) = r.right := by
    rw [fieldAll]; change ((unpack (receiptCode r))[2]?).getD 0 = _
    simp [receiptCode,node,unpack_pack]
  rw [hf,hx,hr1,hr2]
  exact checkedCallParity f x i r

theorem nextParity (c : CostD) (i : Nat) (r : Receipt) :
    nextPR.eval (cons (costCode c) (cons i (cons (receiptCode r) Fin.elim0))) =
      costOption (next c i r) := by
  let xs := cons (costCode c) (cons i (cons (receiptCode r) Fin.elim0))
  have hr1 : (field 1 (.proj 2 : PR 3)).eval xs=r.left := by
    rw [fieldAll]; change ((unpack (receiptCode r))[1]?).getD 0 = _
    simp [receiptCode,node,unpack_pack]
  have hr2 : (field 2 (.proj 2 : PR 3)).eval xs=r.right := by
    rw [fieldAll]; change ((unpack (receiptCode r))[2]?).getD 0 = _
    simp [receiptCode,node,unpack_pack]
  change nextPR.eval xs = _
  cases c with
  | call f x => exact nextCallParity f x i r
  | one =>
    have ht : (field 0 (.proj 0 : PR 3)).eval xs=0 := by
      simp [xs,fieldAll,costCode,node,PR.eval,cons,unpack_pack]
    unfold nextPR
    rw [dispatchRun,ht]
    simp only [Nat.zero_le,ite_true,Nat.sub_zero,List.map_cons,List.map_nil,List.getElem?_cons_zero,Option.getD_some]
    simp [next,costOption,PR.eval]
  | root e =>
    have ht : (field 0 (.proj 0 : PR 3)).eval xs=1 := by
      simp [xs,fieldAll,costCode,node,PR.eval,cons,unpack_pack]
    have he : (field 1 (.proj 0 : PR 3)).eval xs=exprCode e := by
      simp [xs,fieldAll,costCode,node,PR.eval,cons,unpack_pack]
    unfold nextPR
    rw [dispatchRun,ht]
    simp only [Nat.zero_le,ite_true,Nat.sub_zero,List.map_cons,List.map_nil,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some]
    rw [runChoose,runAdd,hr1,hr2]
    rcases r with ⟨l,r⟩
    by_cases hz : l+r=0
    · have h1 : l=0 := by omega
      have h2 : r=0 := by omega
      subst l; subst r
      simp only [Nat.zero_add,ite_true,dispatchRun]
      have hi : (PR.proj 1 : PR 3).eval xs=i := rfl
      rw [hi]
      cases i with
      | zero => simp [oneCostPR,runInc,mkPRRun,next,Receipt.empty,emptyReceipt,costOption,costCode]
      | succ i =>
        cases i <;> simp [evalCostPR,runInc,mkPRRun,he,next,Receipt.empty,emptyReceipt,costOption,costCode,valuesCode,PR.eval]
    · have h : (⟨l,r⟩ : Receipt) ≠ emptyReceipt := by intro h; cases h; simp at hz
      change (if l+r=0 then _ else 0)=_
      split
      · contradiction
      simp [next,Receipt.empty,h,costOption]
  | eval e env =>
    have ht : (field 0 (.proj 0 : PR 3)).eval xs=2 := by
      simp [xs,fieldAll,costCode,node,PR.eval,cons,unpack_pack]
    have he : (field 1 (.proj 0 : PR 3)).eval xs=exprCode e := by
      simp [xs,fieldAll,costCode,node,PR.eval,cons,unpack_pack]
    have hv : (field 2 (.proj 0 : PR 3)).eval xs=valuesCode env := by
      simp [xs,fieldAll,costCode,node,PR.eval,cons,unpack_pack]
    unfold nextPR
    rw [dispatchRun,ht]
    simp only [Nat.zero_le,ite_true,Nat.sub_zero,List.map_cons,List.map_nil,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some]
    rw [runChoose,runAdd,hr1,hr2,runThree,he,hv]
    rcases r with ⟨l,r⟩
    by_cases hz : l+r=0
    · have h1 : l=0 := by omega
      have h2 : r=0 := by omega
      subst l; subst r
      exact appChildParity e env i
    · have h : (⟨l,r⟩ : Receipt) ≠ emptyReceipt := by intro h; cases h; simp at hz
      change (if l+r=0 then _ else 0)=_
      split
      · contradiction
      simp [next,Receipt.empty,h,costOption]
  | family h x =>
    have ht : (field 0 (.proj 0 : PR 3)).eval xs=4 := by
      simp [xs,fieldAll,costCode,node,PR.eval,cons,unpack_pack]
    have hh : (field 1 (.proj 0 : PR 3)).eval xs=familyCode h := by
      simp [xs,fieldAll,costCode,node,PR.eval,cons,unpack_pack]
    have hv : (field 2 (.proj 0 : PR 3)).eval xs=valueCode x := by
      simp [xs,fieldAll,costCode,node,PR.eval,cons,unpack_pack]
    unfold nextPR
    rw [dispatchRun,ht]
    simp only [Nat.zero_le,ite_true,Nat.sub_zero,List.map_cons,List.map_nil,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some]
    rw [runChoose,runAdd,hr1,hr2]
    simp only [callCostPR,runInc,mkPRRun,List.map_cons,List.map_nil,hh,hv]
    rcases r with ⟨l,r⟩
    by_cases hz : l+r=0
    · have h1 : l=0 := by omega
      have h2 : r=0 := by omega
      subst l; subst r
      rfl
    · have h' : (⟨l,r⟩ : Receipt) ≠ emptyReceipt := by intro h'; cases h'; simp at hz
      change (if l+r=0 then _ else 0)=_
      split
      · contradiction
      simp [next,Receipt.empty,h',costOption]

def checkedLeafPR : PR 4 :=
  let f : PR 4 := .proj 0
  let x : PR 4 := .proj 1
  let vf := two verifyPR (.proj 2) f
  let vx := two verifyPR (.proj 3) x
  chooseZero vf .zero (chooseZero vx .zero
    (eqIf (field 0 (one pred vf)) (numPR 1) (numPR 1) .zero))

def boolNat (b : Bool) : Nat := if b then 1 else 0

theorem checkedLeafParity (f x : ExprD) (r : Receipt) :
    checkedLeafPR.eval (cons (descriptorCode f) (cons (descriptorCode x) (cons r.left (cons r.right Fin.elim0)))) =
      boolNat (leaf (.call f x) r) := by
  simp only [checkedLeafPR,runChoose,runEq,runTwo,runOne,runPred,numPRRun,fieldAll,PR.eval,cons]
  change (if test verifyPR r.left (descriptorCode f)=0 then 0 else
    if test verifyPR r.right (descriptorCode x)=0 then 0 else
      if ((unpack (test verifyPR r.left (descriptorCode f)-1))[0]?).getD 0=1 then 1 else 0) = _
  simp only [verifyPRParity]
  cases hf : verify r.left f with
  | none => simp [valueOptionCode,leaf,heads,hf,boolNat]
  | some fv =>
    cases hx : verify r.right x with
    | none => simp [valueOptionCode,leaf,heads,hf,hx,boolNat]
    | some xv =>
      cases fv <;> simp [valueOptionCode,leaf,heads,hf,hx,boolNat,valueCode,node,unpack_pack]

def leafPR : PR 2 :=
  let c : PR 2 := .proj 0
  let r : PR 2 := .proj 1
  let z := chooseZero (add (field 1 r) (field 2 r)) (numPR 1) .zero
  dispatch (field 0 c) 0 [
    z,.zero,
    eqIf (field 0 (field 1 c)) (numPR 2) .zero z,
    four checkedLeafPR (field 1 c) (field 2 c) (field 1 r) (field 2 r),
    .zero]

theorem leafParity (c : CostD) (r : Receipt) :
    test leafPR (costCode c) (receiptCode r)=boolNat (leaf c r) := by
  let xs := cons (costCode c) (cons (receiptCode r) Fin.elim0)
  have hr1 : (field 1 (.proj 1 : PR 2)).eval xs=r.left := by
    rw [fieldAll]; change ((unpack (receiptCode r))[1]?).getD 0 = _
    simp [receiptCode,node,unpack_pack]
  have hr2 : (field 2 (.proj 1 : PR 2)).eval xs=r.right := by
    rw [fieldAll]; change ((unpack (receiptCode r))[2]?).getD 0 = _
    simp [receiptCode,node,unpack_pack]
  have hz : (r.left=0 ∧ r.right=0) ↔ r=emptyReceipt := by
    cases r
    simp [emptyReceipt]
  change leafPR.eval xs = _
  cases c with
  | one =>
    have ht : (field 0 (.proj 0 : PR 2)).eval xs=0 := by
      simp [xs,fieldAll,costCode,node,PR.eval,cons,unpack_pack]
    unfold leafPR
    rw [dispatchRun,ht]
    simp only [Nat.zero_le,ite_true,Nat.sub_zero,List.map_cons,List.map_nil,List.getElem?_cons_zero,Option.getD_some]
    rw [runChoose,runAdd,hr1,hr2,numPRRun]
    simp [hz,PR.eval,leaf,Receipt.empty,boolNat]
  | root e =>
    have ht : (field 0 (.proj 0 : PR 2)).eval xs=1 := by
      simp [xs,fieldAll,costCode,node,PR.eval,cons,unpack_pack]
    unfold leafPR
    rw [dispatchRun,ht]
    simp [leaf,boolNat,PR.eval]
  | family h x =>
    have ht : (field 0 (.proj 0 : PR 2)).eval xs=4 := by
      simp [xs,fieldAll,costCode,node,PR.eval,cons,unpack_pack]
    unfold leafPR
    rw [dispatchRun,ht]
    simp [leaf,boolNat,PR.eval]
  | eval e env =>
    have ht : (field 0 (.proj 0 : PR 2)).eval xs=2 := by
      simp [xs,fieldAll,costCode,node,PR.eval,cons,unpack_pack]
    have he : (field 1 (.proj 0 : PR 2)).eval xs=exprCode e := by
      simp [xs,fieldAll,costCode,node,PR.eval,cons,unpack_pack]
    unfold leafPR
    rw [dispatchRun,ht]
    simp only [Nat.zero_le,ite_true,Nat.sub_zero,List.map_cons,List.map_nil,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some]
    rw [runEq,runChoose,runAdd,hr1,hr2,numPRRun,numPRRun,fieldAll,he]
    cases e <;> simp [hz,exprCode,node,unpack_pack,PR.eval,leaf,Receipt.empty,boolNat]
  | call f x =>
    have ht : (field 0 (.proj 0 : PR 2)).eval xs=3 := by
      simp [xs,fieldAll,costCode,node,PR.eval,cons,unpack_pack]
    have hf : (field 1 (.proj 0 : PR 2)).eval xs=descriptorCode f := by
      simp [xs,fieldAll,costCode,node,PR.eval,cons,unpack_pack]
    have hx : (field 2 (.proj 0 : PR 2)).eval xs=descriptorCode x := by
      simp [xs,fieldAll,costCode,node,PR.eval,cons,unpack_pack]
    unfold leafPR
    rw [dispatchRun,ht]
    simp only [Nat.zero_le,ite_true,Nat.sub_zero,List.map_cons,List.map_nil,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some]
    rw [runFour,hf,hx,hr1,hr2]
    exact checkedLeafParity f x r

def followStepPR : PR 1 :=
  let p := one first (.proj 0)
  let c := one second (.proj 0)
  let mark := hd p
  chooseZero p (.proj 0)
    (pair (tl p) (chooseZero c .zero (three nextPR (one pred c) (field 1 mark) (field 2 mark))))

def follow (c : Option CostD) : Prefix → Option CostD
  | [] => c
  | (i,r)::p => follow (c.bind (fun d => next d i r)) p

theorem followStepEquation (p c : Nat) :
    unary followStepPR (encode p c) =
      if p=0 then encode p c else
        encode ((decode (p-1)).2)
          (if c=0 then 0 else nextPR.eval
            (cons (c-1) (cons ((unpack ((decode (p-1)).1))[1]?.getD 0)
              (cons ((unpack ((decode (p-1)).1))[2]?.getD 0) Fin.elim0)))) := by
  let xs := cons (encode p c) Fin.elim0
  have h1 : (one first (.proj 0 : PR 1)).eval xs=p := by
    rw [runOne,runFirst]; change (decode (encode p c)).1=_
    rw [decoded]
  have h2 : (one second (.proj 0 : PR 1)).eval xs=c := by
    rw [runOne,runSecond]; change (decode (encode p c)).2=_
    rw [decoded]
  change followStepPR.eval xs = _
  unfold followStepPR
  rw [runChoose,h1,runPair,runChoose,h2,runThree,runOne,runPred,h2,fieldAll,fieldAll,runHd,h1,runTl,h1]
  rfl

theorem followStepParity (c : Option CostD) (p : Prefix) :
    unary followStepPR (encode (prefixCode p) (costOption c)) =
      match p with
      | [] => encode 0 (costOption c)
      | (i,r)::p => encode (prefixCode p) (costOption (c.bind (fun d => next d i r))) := by
  rw [followStepEquation]
  cases p with
  | nil => rfl
  | cons mark p =>
    rcases mark with ⟨i,r⟩
    have hp : prefixCode ((i,r)::p)=pack (node 0 [i,receiptCode r]::p.map (fun a => node 0 [a.1,receiptCode a.2])) := rfl
    rw [hp]
    simp only [packedPositive,ite_false,packedHead,packedTail,node,unpack_pack,List.getElem?_cons_succ,List.getElem?_cons_zero,Option.getD_some]
    cases c with
    | none => rfl
    | some d =>
      have hc : costOption (some d)=costCode d+1 := rfl
      rw [hc]
      simp only [Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel]
      rw [nextParity]
      rfl

theorem prefixLengthLe (p : Prefix) : p.length≤prefixCode p := by
  unfold prefixCode
  simpa using lengthPackLe (p.map fun a => node 0 [a.1,receiptCode a.2])

def followPR : PR 2 :=
  let p : PR 2 := .proj 1
  one second (two (iterate followStepPR) p (pair p (.proj 0)))

theorem followLoop (c : Option CostD) (p : Prefix) (fuel : Nat) (h : p.length≤fuel) :
    loop (unary followStepPR) fuel (encode (prefixCode p) (costOption c)) =
      encode 0 (costOption (follow c p)) := by
  induction p generalizing c fuel with
  | nil => exact frozen (followStepParity c []) fuel
  | cons mark p ih =>
    cases fuel with
    | zero => simp at h
    | succ fuel =>
      rcases mark with ⟨i,r⟩
      rw [loopStep,followStepParity]
      exact ih _ _ (by simp at h; omega)

theorem followParity (c : Option CostD) (p : Prefix) :
    test followPR (costOption c) (prefixCode p)=costOption (follow c p) := by
  unfold followPR test
  rw [runOne,runTwo,runPair]
  change unary second (Aperture.Bridge.test (iterate followStepPR) (prefixCode p)
    (encode (prefixCode p) (costOption c))) = _
  rw [runIterate,followLoop _ _ _ (prefixLengthLe p),runSecond,decoded]

theorem followNone (p : Prefix) : follow none p = none := by
  induction p with
  | nil => rfl
  | cons a p ih => rcases a with ⟨i,r⟩; exact ih

theorem followCheck (c : CostD) (p : Prefix) (r : Receipt) :
    (follow (some c) p).elim false (fun d => leaf d r) = check c p r := by
  induction p generalizing c with
  | nil => rfl
  | cons mark p ih =>
    rcases mark with ⟨i,s⟩
    cases h : next c i s with
    | none => simp [follow,check,h,followNone]
    | some d => simpa [follow,check,h] using ih d

def checkPR : PR 3 :=
  let c := two followPR (inc (.proj 0 : PR 3)) (.proj 1)
  chooseZero c .zero (two leafPR (one pred c) (.proj 2))

theorem checkParity (c : CostD) (p : Prefix) (r : Receipt) :
    checkPR.eval (cons (costCode c) (cons (prefixCode p) (cons (receiptCode r) Fin.elim0))) =
      boolNat (check c p r) := by
  unfold checkPR
  rw [runChoose,runTwo,runInc]
  simp only [PR.eval,cons,Fin.cases_zero]
  have hh : test followPR (costCode c+1) (prefixCode p)=costOption (follow (some c) p) := followParity (some c) p
  change (if test followPR (costCode c+1) (prefixCode p)=0 then 0 else _) = _
  have h := followCheck c p r
  rw [←h]
  simp only [runTwo,runOne,runPred,runInc]
  change (if test followPR (costCode c+1) (prefixCode p)=0 then 0 else
    test leafPR (test followPR (costCode c+1) (prefixCode p)-1) (receiptCode r)) = _
  rw [hh]
  cases h' : follow (some c) p with
  | none => rfl
  | some d => simp [costOption, boolNat, leafParity] <;> rfl

def markerLegalPR : PR 2 :=
  let e : PR 2 := .proj 0
  let p : PR 2 := .proj 1
  three checkPR (mkPR 1 [e]) (field 1 p) (field 2 p)

theorem markerLegalParity (e : Expr) (p : Position) :
    test markerLegalPR (exprCode e) (positionCode p) =
      boolNat (check (.root e) p.1 p.2) := by
  unfold markerLegalPR test
  rw [runThree,mkPRRun]
  simp only [List.map_cons,List.map_nil,PR.eval,cons,Fin.cases_zero]
  have h1 : (field 1 (.proj 1 : PR 2)).eval (cons (exprCode e) (cons (positionCode p) Fin.elim0))=prefixCode p.1 := by
    rw [fieldAll]; change ((unpack (positionCode p))[1]?).getD 0 = _
    simp [positionCode,node,unpack_pack]
  have h2 : (field 2 (.proj 1 : PR 2)).eval (cons (exprCode e) (cons (positionCode p) Fin.elim0))=receiptCode p.2 := by
    rw [fieldAll]; change ((unpack (positionCode p))[2]?).getD 0 = _
    simp [positionCode,node,unpack_pack]
  -- Avoid reducing PR.eval inside the large composite verifier.
  change checkPR.eval (cons (costCode (.root e))
    (cons ((field 1 (.proj 1 : PR 2)).eval (cons (exprCode e) (cons (positionCode p) Fin.elim0)))
      (cons ((field 2 (.proj 1 : PR 2)).eval (cons (exprCode e) (cons (positionCode p) Fin.elim0))) Fin.elim0)))=_
  rw [h1,h2]
  exact checkParity (.root e) p.1 p.2

theorem numericMarkerLegal {e : Aperture.Pure.S} (closed : StructuralMajorant.width (StructuralMajorant.emit e)=0)
    {s : Shadow} (hr : Trace e s) :
    test markerLegalPR (exprCode (StructuralMajorant.emit e)) (unary literalMarkerPR (shadowCode s))=1 := by
  rw [literalMarkerParity,markerLegalParity,(traceInvariant closed hr).2.2]
  rfl

def legalityMonitorPR : PR 2 :=
  let s := two replyPrefixPR (.proj 0) (.proj 1)
  chooseZero s (numPR 1) (two markerLegalPR (.proj 0) (one literalMarkerPR (one pred s)))

theorem legalityMonitorCorrect (e : Aperture.Pure.S)
    (closed : StructuralMajorant.width (StructuralMajorant.emit e)=0) (rs : Word) :
    test legalityMonitorPR (exprCode (StructuralMajorant.emit e)) (pack rs)=1 := by
  unfold legalityMonitorPR test
  rw [runChoose,runTwo,runTwo,runOne,runOne,runPred,numPRRun,runTwo]
  change (if Aperture.Bridge.test replyPrefixPR (exprCode (StructuralMajorant.emit e)) (pack rs)=0 then 1 else
    Aperture.Bridge.test markerLegalPR (exprCode (StructuralMajorant.emit e))
      (unary literalMarkerPR (Aperture.Bridge.test replyPrefixPR (exprCode (StructuralMajorant.emit e)) (pack rs)-1)))=_
  rw [replyPrefixParity]
  cases hs : runReplies rs (some (Shadow.start e)) with
  | none => rfl
  | some s =>
    have hc : shadowOption (some s)=shadowCode s+1 := rfl
    rw [hc]
    simp only [Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel]
    exact numericMarkerLegal closed (replyTrace .start hs)

#print axioms legalityMonitorCorrect
#print axioms numericMarkerLegal
#print axioms markerLegalParity
#print axioms checkParity
#print axioms followParity
#print axioms leafParity
#print axioms checkedLeafParity
#print axioms nextParity
#print axioms nextCallParity
end FiniteTrace.LazyNumeric

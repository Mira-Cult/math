import FiniteOrderCollapsing.Numeric.LazyContinuationNumeric
import FiniteOrderCollapsing.Numeric.LazyClosedSource
namespace FiniteTrace.LazyNumeric
open Aperture.Bridge Aperture.Code Aperture.KB Aperture.Batch
open LazyMajorant
open StructuralMajorant (Expr Value Family)

def rootPR {k : Nat} (e : PR k) := mkPR 1 [e]
def basePR {k : Nat} (e : PR k) := mkPR 1 [e,.zero]
def expectedPR {k : Nat} (e kcode : PR k) := three kExpectedPR (rootPR e) kcode (basePR e)

theorem expectedRun {k : Nat} (e kcode : PR k) (xs : Fin k → Nat) {m : Expr} {cont : K} {d : ExprD}
    (he : e.eval xs=exprCode m) (hk : kcode.eval xs=kCode cont)
    (h : K.FixedCert (.root m) (.eval m []) cont d) :
    (expectedPR e kcode).eval xs=descOption (some d) := by
  rw [expectedPR,runThree,rootPR,basePR,mkPRRun,mkPRRun]
  simp only [List.map_cons,List.map_nil,he,hk,zeroEval]
  simpa only [descriptorCode,valuesCode,costCode] using kExpectedValid h

def shadowCheckEvalPR : PR 2 :=
  let m : PR 2 := .proj 0
  let s : PR 2 := .proj 1
  let e := field 1 s
  let env := field 2 s
  let p := field 3 s
  let post := field 4 s
  let k := field 5 s
  let ev := one majorPR env
  let d := expectedPR m k
  guardAll [
    bitEq (getCostPR (rootPR m) p) (evalCostPR e ev),
    one witnessValidPR env,bitLe (one widthPR e) (one lengthPR ev),d,
    bitEq (two backwardChainPR post (one pred d)) (descPR 1 [e,ev])]
    (numPR 1)

def shadowCheckCallPR : PR 2 :=
  let m : PR 2 := .proj 0
  let s : PR 2 := .proj 1
  let f := field 1 s
  let x := field 2 s
  let p := field 3 s
  let r := field 4 s
  let post := field 5 s
  let k := field 6 s
  let c := one pred (getCostPR (rootPR m) p)
  let fv := one majorPR f
  let xv := one majorPR x
  let d := expectedPR m k
  guardAll [
    bitEq (field 0 c) (numPR 3),
    bitEq (two verifyPR (field 1 r) (field 1 c)) (inc fv),
    bitEq (two verifyPR (field 2 r) (field 2 c)) (inc xv),
    one witnessValidPR f,one witnessValidPR x,d,
    bitEq (two backwardChainPR post (one pred d)) (descPR 3 [fv,xv])]
    (numPR 1)

def shadowCheckRetPR : PR 2 :=
  let m : PR 2 := .proj 0
  let s : PR 2 := .proj 1
  let a := field 1 s
  let d := expectedPR m (field 2 s)
  guardAll [d,two answerOKPR a (one pred d)] (numPR 1)

def shadowInvariantPR : PR 2 :=
  dispatch (field 0 (.proj 1 : PR 2)) 0 [shadowCheckEvalPR,shadowCheckCallPR,shadowCheckRetPR]

theorem evalInvariantAccept {m : Expr} {e : Aperture.Pure.S} {env : EnvW} {p : Prefix} {post : List Finish} {k : K}
    (hp : LazyMajorant.follow (.root m) p=some (.eval (StructuralMajorant.emit e) env.majors))
    (hv : env.valid) (hw : StructuralMajorant.width (StructuralMajorant.emit e) ≤ env.majors.length)
    {out : ExprD} (hc : FinishChain post (.eval (StructuralMajorant.emit e) env.majors) out)
    (hk : K.FixedCert (.root m) (.eval m []) k out) :
    test shadowCheckEvalPR (exprCode m) (shadowCode (.eval e env p post k))=1 := by
  let xs := cons (exprCode m) (cons (shadowCode (.eval e env p post k)) Fin.elim0)
  have hfield (i c : Nat) (hh : ([0,exprCode (StructuralMajorant.emit e),envCode env,prefixCode p,postCode post,kCode k] : Word)[i]?=some c) :
      (field i (.proj 1 : PR 2)).eval xs=c := by
    rw [fieldAll,proj1Eval]
    change ((unpack (shadowCode (.eval e env p post k)))[i]?).getD 0=_
    simp [shadowCode,node,unpack_pack,hh]
  have hroot : (rootPR (.proj 0 : PR 2)).eval xs=costCode (.root m) := by rw [rootPR,mkPRRun,List.map_cons,List.map_nil];rfl
  have hp' := getCostRun (rootPR (.proj 0)) (field 3 (.proj 1)) xs (.root m) p hroot (hfield 3 _ rfl)
  rw [hp] at hp'
  have hp'' : (getCostPR (rootPR (.proj 0 : PR 2)) (field 3 (.proj 1))).eval xs=pack [2,exprCode (StructuralMajorant.emit e),valuesCode env.majors]+1 := hp'
  have hd := expectedRun (.proj 0) (field 5 (.proj 1)) xs rfl (hfield 5 _ rfl) hk
  have hd' : (expectedPR (.proj 0 : PR 2) (field 5 (.proj 1))).eval xs=descriptorCode out+1 := hd
  have henv := envValidAccept env hv
  have hlen : unary lengthPR (valuesCode env.majors)=env.majors.length := by rw [valuesPack,lengthParity,List.length_map]
  have hb : test backwardChainPR (postCode post) (descriptorCode out)=pack [1,exprCode (StructuralMajorant.emit e),valuesCode env.majors]+1 := backwardChainValid hc
  change shadowCheckEvalPR.eval xs=_
  unfold shadowCheckEvalPR
  rw [guardAllRun,numPRRun]
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl
  all_goals
    simp only [hp'',hd',bitEqRun,bitLeRun,evalCostPR,descPRRun,runInc,mkPRRun,List.map_cons,List.map_nil,
      runOne,runTwo,runPred,hfield 1 _ rfl,hfield 2 _ rfl,hfield 4 _ rfl,majorEnvParity,henv,hlen,widthParity,hw,hb,
      node,Nat.add_sub_cancel,ite_true]
  all_goals first | exact Nat.one_ne_zero | exact Nat.add_one_ne_zero _

theorem callInvariantAccept {m : Expr} {f x : Witness} {p : Prefix} {r : Receipt} {post : List Finish} {k : K}
    {fd xd out : ExprD}
    (hp : LazyMajorant.follow (.root m) p=some (.call fd xd))
    (hf : verify r.left fd=some f.major) (hx : verify r.right xd=some x.major)
    (hv : f.valid) (hw : x.valid)
    (hc : FinishChain post (.invoke f.major x.major) out)
    (hk : K.FixedCert (.root m) (.eval m []) k out) :
    test shadowCheckCallPR (exprCode m) (shadowCode (.call f x p r post k))=1 := by
  let xs := cons (exprCode m) (cons (shadowCode (.call f x p r post k)) Fin.elim0)
  have hfield (i c : Nat) (hh : ([1,witnessCode f,witnessCode x,prefixCode p,receiptCode r,postCode post,kCode k] : Word)[i]?=some c) :
      (field i (.proj 1 : PR 2)).eval xs=c := by
    rw [fieldAll,proj1Eval]
    change ((unpack (shadowCode (.call f x p r post k)))[i]?).getD 0=_
    simp [shadowCode,node,unpack_pack,hh]
  have hroot : (rootPR (.proj 0 : PR 2)).eval xs=costCode (.root m) := by rw [rootPR,mkPRRun,List.map_cons,List.map_nil];rfl
  have hp' := getCostRun (rootPR (.proj 0)) (field 3 (.proj 1)) xs (.root m) p hroot (hfield 3 _ rfl)
  rw [hp] at hp'
  have hcode : (one pred (getCostPR (rootPR (.proj 0 : PR 2)) (field 3 (.proj 1)))).eval xs=costCode (.call fd xd) := by rw [runOne,runPred,hp'];rfl
  have hfa : test verifyPR r.left (descriptorCode fd)=valueCode f.major+1 := (verifyPRParity r.left fd).trans (congrArg valueOptionCode hf)
  have hxa : test verifyPR r.right (descriptorCode xd)=valueCode x.major+1 := (verifyPRParity r.right xd).trans (congrArg valueOptionCode hx)
  have hd := expectedRun (.proj 0) (field 6 (.proj 1)) xs rfl (hfield 6 _ rfl) hk
  have hd' : (expectedPR (.proj 0 : PR 2) (field 6 (.proj 1))).eval xs=descriptorCode out+1 := hd
  have hfv := witnessValidAccept f hv
  have hxv := witnessValidAccept x hw
  have hb : test backwardChainPR (postCode post) (descriptorCode out)=pack [3,valueCode f.major,valueCode x.major]+1 := backwardChainValid hc
  change shadowCheckCallPR.eval xs=_
  unfold shadowCheckCallPR
  rw [guardAllRun,numPRRun]
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals
    simp only [hd',bitEqRun,descPRRun,runInc,List.map_cons,List.map_nil,
      runOne,runTwo,runPred,fieldAll,hcode,costCode,receiptCode,node,unpack_pack,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,
      hfield 1 _ rfl,hfield 2 _ rfl,hfield 4 _ rfl,hfield 5 _ rfl,majorParity,hfv,hxv,hfa,hxa,hb,
      numPRRun,Nat.add_sub_cancel,ite_true]
  all_goals first | exact Nat.one_ne_zero | exact Nat.add_one_ne_zero _

theorem retInvariantAccept {m : Expr} {a : Answer} {k : K} {d : ExprD}
    (ha : a.OK d) (hk : K.FixedCert (.root m) (.eval m []) k d) :
    test shadowCheckRetPR (exprCode m) (shadowCode (.ret a k))=1 := by
  let xs := cons (exprCode m) (cons (shadowCode (.ret a k)) Fin.elim0)
  have hk' : (field 2 (.proj 1 : PR 2)).eval xs=kCode k := by simp [xs,fieldAll,proj1Eval,shadowCode,node,unpack_pack]
  have ha' : (field 1 (.proj 1 : PR 2)).eval xs=answerCode a := by simp [xs,fieldAll,proj1Eval,shadowCode,node,unpack_pack]
  have hd := expectedRun (.proj 0) (field 2 (.proj 1)) xs rfl hk' hk
  have hd' : (expectedPR (.proj 0 : PR 2) (field 2 (.proj 1))).eval xs=descriptorCode d+1 := hd
  change shadowCheckRetPR.eval xs=_
  unfold shadowCheckRetPR
  rw [guardAllRun,numPRRun]
  intro q hq
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
  rcases hq with rfl|rfl
  · rw [hd'];exact Nat.add_one_ne_zero _
  · rw [runTwo,ha',runOne,runPred,hd',Nat.add_sub_cancel,answerOKAccept ha]
    exact Nat.one_ne_zero

theorem shadowCheckSelect (m : Expr) (s : Shadow) :
    test shadowInvariantPR (exprCode m) (shadowCode s) =
      test (match s with | .eval .. => shadowCheckEvalPR | .call .. => shadowCheckCallPR | .ret .. => shadowCheckRetPR) (exprCode m) (shadowCode s) := by
  cases s <;> simp only [test,shadowInvariantPR,dispatchRun,fieldAll,proj1Eval,shadowCode,node,unpack_pack,Nat.zero_le,ite_true,Nat.sub_zero,
    List.map_cons,List.map_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]

theorem invariantAccept {m : Expr} {s : Shadow}
    (h : s.fixedCert (.root m) (.eval m [])) :
    test shadowInvariantPR (exprCode m) (shadowCode s)=1 := by
  rw [shadowCheckSelect]
  cases s with
  | eval e env p post k =>
    obtain ⟨hp,hv,hw,out,hc,hk⟩ := h
    exact evalInvariantAccept hp hv hw hc hk
  | call f x p r post k =>
    obtain ⟨fd,xd,out,hp,hf,hx,hv,hw,hc,hk⟩ := h
    exact callInvariantAccept hp hf hx hv hw hc hk
  | ret a k =>
    obtain ⟨d,ha,hk⟩ := h
    exact retInvariantAccept ha hk

def certificateMonitorPR : PR 2 :=
  let s := two replyPrefixPR (.proj 0) (.proj 1)
  chooseZero s (numPR 1) (two shadowInvariantPR (.proj 0) (one pred s))

theorem invariantStart (e : Aperture.Pure.S) (h : StructuralMajorant.width (StructuralMajorant.emit e)=0) :
    test shadowInvariantPR (exprCode (StructuralMajorant.emit e)) (unary initialShadowPR (exprCode (StructuralMajorant.emit e))-1)=1 := by
  rw [initialShadowParity]
  change test shadowInvariantPR (exprCode (StructuralMajorant.emit e)) (shadowCode (Shadow.start e)+1-1)=1
  rw [Nat.add_sub_cancel]
  exact invariantAccept (startFixed h)

theorem invariantStep {m : Expr} {s t : Shadow} {n : Nat}
    (h : s.fixedCert (.root m) (.eval m [])) (hs : sourceStep n s=some t) :
    test shadowInvariantPR (exprCode m) (test shadowStepPR n (shadowCode s)-1)=1 := by
  rw [shadowStepParity,hs]
  change test shadowInvariantPR (exprCode m) (shadowCode t+1-1)=1
  rw [Nat.add_sub_cancel]
  exact invariantAccept (stepFixed h hs)

theorem certificateMonitorCorrect (e : Aperture.Pure.S) (h : StructuralMajorant.width (StructuralMajorant.emit e)=0) (r : Word) :
    test certificateMonitorPR (exprCode (StructuralMajorant.emit e)) (pack r)=1 := by
  unfold certificateMonitorPR test
  rw [runChoose,runTwo,runTwo,runOne,runPred,numPRRun,runTwo]
  change (if Aperture.Bridge.test replyPrefixPR (exprCode (StructuralMajorant.emit e)) (pack r)=0 then 1 else
    Aperture.Bridge.test shadowInvariantPR (exprCode (StructuralMajorant.emit e))
      (Aperture.Bridge.test replyPrefixPR (exprCode (StructuralMajorant.emit e)) (pack r)-1))=1
  rw [replyPrefixParity]
  cases hs : runReplies r (some (Shadow.start e)) with
  | none => rfl
  | some s =>
    have he : shadowOption (some s)=shadowCode s+1 := rfl
    rw [he]
    simp only [Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel]
    exact invariantAccept (traceFixed h (replyTrace .start hs))

theorem certificateAllCodes (m r : Nat) (h : unary closedSourcePR m=1) :
    test certificateMonitorPR m r=1 := by
  obtain ⟨e,rfl,hw⟩ := (closedSourcePure m).mp h
  obtain ⟨w,rfl⟩ := everyWord r
  exact certificateMonitorCorrect e hw w

#print axioms invariantStart
#print axioms invariantStep
#print axioms certificateAllCodes
#print axioms invariantAccept
end FiniteTrace.LazyNumeric


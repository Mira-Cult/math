import FiniteOrderCollapsing.Numeric.LazyWitnessNumeric
namespace FiniteTrace.LazyNumeric
open Aperture.Bridge Aperture.Code Aperture.KB Aperture.Batch
open LazyMajorant
open StructuralMajorant (Expr Value Family)

def getCostPR {k : Nat} (root p : PR k) := two followPR (inc root) p
theorem costFollowEq (c : CostD) (p : Prefix) :
    LazyNumeric.follow (some c) p = LazyMajorant.follow c p := by
  induction p generalizing c with
  | nil => rfl
  | cons a p ih =>
    rcases a with ⟨i,r⟩
    cases h : next c i r with
    | none => simp [LazyNumeric.follow,LazyMajorant.follow,h,followNone]
    | some d => simpa [LazyNumeric.follow,LazyMajorant.follow,h] using ih d

theorem getCostRun {k : Nat} (root p : PR k) (xs : Fin k → Nat) (c : CostD) (ps : Prefix)
    (hr : root.eval xs=costCode c) (hp : p.eval xs=prefixCode ps) :
    (getCostPR root p).eval xs=costOption (LazyMajorant.follow c ps) := by
  rw [getCostPR,runTwo,runInc,hr,hp]
  have h := followParity (some c) ps
  rw [costFollowEq] at h
  exact h

def answerOKPR : PR 2 :=
  let a : PR 2 := .proj 0
  let d : PR 2 := .proj 1
  let w := field 1 a
  bitAnd (one witnessValidPR w) (bitEq (two verifyPR (field 2 a) d) (inc (one majorPR w)))

theorem answerOKAccept {a : Answer} {d : ExprD} (h : a.OK d) :
    test answerOKPR (answerCode a) (descriptorCode d)=1 := by
  have hv := witnessValidAccept a.wit h.1
  have hr := (verifyPRParity a.steps d).trans (congrArg valueOptionCode h.2)
  unfold answerOKPR test
  simp only [bitAndRun,bitEqRun,runTwo,runInc,runOne,fieldAll,proj0Eval,proj1Eval,answerCode,node,unpack_pack,
    List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]
  rw [hv,hr,majorParity]
  simp [valueOptionCode]

def guardAll {k : Nat} (checks : List (PR k)) (out : PR k) : PR k :=
  checks.foldr (fun a r => chooseZero a .zero r) out
theorem guardAllRun {k : Nat} (checks : List (PR k)) (out : PR k) (xs : Fin k → Nat)
    (h : ∀ p ∈ checks, p.eval xs≠0) :
    (guardAll checks out).eval xs=out.eval xs := by
  induction checks with
  | nil => rfl
  | cons a p ih =>
    unfold guardAll at ⊢
    rw [List.foldr_cons,runChoose]
    simp only [h a (by simp),ite_false]
    exact ih (fun q hq => h q (by simp [hq]))

def appFrameCheckPR (isArg : Bool) : PR 3 :=
  let root : PR 3 := .proj 0
  let k : PR 3 := .proj 1
  let out : PR 3 := .proj 2
  let p := field (if isArg then 3 else 2) k
  let post := field (if isArg then 4 else 3) k
  let c0 := getCostPR root p
  let c := one pred c0
  let e := field 1 c
  let env := field 2 c
  let f := field 1 e
  let x := field 2 e
  let wanted := if isArg then mkPR 1 [f,env] else mkPR 1 [x,env]
  let checks :=
    if isArg then [bitEq x (field 1 k),bitEq env (one majorPR (field 2 k)),
      one witnessValidPR (field 2 k),bitLe (one widthPR x) (one lengthPR env)]
    else [two answerOKPR (field 1 k) (mkPR 1 [f,env])]
  guardAll ([
    bitEq (field 0 c) (numPR 2),bitEq (field 0 e) (numPR 2),
    bitEq (two backwardChainPR post out) (descPR 1 [e,env])] ++ checks) (inc wanted)

def moreFrameCheckPR : PR 3 :=
  let root : PR 3 := .proj 0
  let k : PR 3 := .proj 1
  let out : PR 3 := .proj 2
  let total := field 1 k
  let j := field 2 k
  let f := field 3 k
  let p := field 4 k
  let r := field 5 k
  let post := field 6 k
  let c := one pred (getCostPR root p)
  let fd := field 1 c
  let xd := field 2 c
  let fw := one majorPR f
  let fx := mkPR 2 [total,fw]
  let x0 := two verifyPR (field 2 r) xd
  guardAll [
    bitEq (field 0 c) (numPR 3),
    bitEq (two verifyPR (field 1 r) fd) (inc fx),
    x0,one witnessValidPR f,bitLe j total,
    bitEq (two backwardChainPR post out) (descPR 3 [fx,one pred x0])]
    (descPR 4 [j,fw,mkPR 0 [one pred x0]])

def frameCheckPR : PR 3 :=
  dispatch (field 0 (.proj 1 : PR 3)) 0 [.zero,appFrameCheckPR true,appFrameCheckPR false,moreFrameCheckPR]

theorem appFrameArgAccept {root : CostD} {x : Aperture.Pure.S} {env : EnvW} {p : Prefix}
    {post : List Finish} {k : K} {f : Expr} {out : ExprD}
    (hp : LazyMajorant.follow root p=some (.eval (.app f (StructuralMajorant.emit x)) env.majors))
    (hv : env.valid) (hw : StructuralMajorant.width (StructuralMajorant.emit x) ≤ env.majors.length)
    (hc : FinishChain post (.eval (.app f (StructuralMajorant.emit x)) env.majors) out) :
    (appFrameCheckPR true).eval (cons (costCode root) (cons (kCode (.arg x env p post k)) (cons (descriptorCode out) Fin.elim0))) =
      descOption (some (.eval f env.majors)) := by
  let xs := cons (costCode root) (cons (kCode (.arg x env p post k)) (cons (descriptorCode out) Fin.elim0))
  have hp' : (field 3 (.proj 1 : PR 3)).eval xs=prefixCode p := by simp [xs,fieldAll,proj1Eval,kCode,node,unpack_pack]
  have hcost := getCostRun (.proj 0) (field 3 (.proj 1)) xs root p rfl hp'
  rw [hp] at hcost
  have hcode : (one pred (getCostPR (.proj 0) (field 3 (.proj 1))) : PR 3).eval xs =
      costCode (.eval (.app f (StructuralMajorant.emit x)) env.majors) := by
    rw [runOne,runPred,hcost]; rfl
  have henv := envValidAccept env hv
  have hlen : unary lengthPR (valuesCode env.majors)=env.majors.length := by rw [valuesPack,lengthParity,List.length_map]
  have hb : test backwardChainPR (postCode post) (descriptorCode out)=pack [1,pack [2,exprCode f,exprCode (StructuralMajorant.emit x)],valuesCode env.majors]+1 := backwardChainValid hc
  have hout : (PR.proj 2 : PR 3).eval xs=descriptorCode out := rfl
  have hfield (i c : Nat) (hh : ([1,exprCode (StructuralMajorant.emit x),envCode env,prefixCode p,postCode post,kCode k] : Word)[i]?=some c) :
      (field i (.proj 1 : PR 3)).eval xs=c := by
    rw [fieldAll,proj1Eval]
    change ((unpack (kCode (.arg x env p post k)))[i]?).getD 0=_
    simp [kCode,node,unpack_pack,hh]
  change (appFrameCheckPR true).eval xs = _
  unfold appFrameCheckPR
  simp only [ite_true,List.cons_append,List.nil_append]
  rw [guardAllRun]
  · simp only [runInc,mkPRRun,List.map_cons,List.map_nil,fieldAll,hcode,costCode,exprCode,node,unpack_pack,List.getElem?_cons_zero,
      List.getElem?_cons_succ,Option.getD_some]
    rfl
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals
      simp only [bitEqRun,bitLeRun,runTwo,runOne,descPRRun,List.map_cons,List.map_nil,fieldAll,hcode,
        costCode,exprCode,node,unpack_pack,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,hout,numPRRun,hb,hw,
        hfield 1 _ rfl,hfield 2 _ rfl,hfield 4 _ rfl,majorEnvParity,henv,hlen,widthParity,ite_true]
    all_goals exact Nat.one_ne_zero


theorem appFrameFnAccept {root : CostD} {f : Answer} {p : Prefix}
    {post : List Finish} {k : K} {fe xe : Expr} {env : List Value} {out : ExprD}
    (hp : LazyMajorant.follow root p=some (.eval (.app fe xe) env))
    (hv : f.OK (.eval fe env))
    (hc : FinishChain post (.eval (.app fe xe) env) out) :
    (appFrameCheckPR false).eval (cons (costCode root) (cons (kCode (.fn f p post k)) (cons (descriptorCode out) Fin.elim0))) =
      descOption (some (.eval xe env)) := by
  let xs := cons (costCode root) (cons (kCode (.fn f p post k)) (cons (descriptorCode out) Fin.elim0))
  have hp' : (field 2 (.proj 1 : PR 3)).eval xs=prefixCode p := by simp [xs,fieldAll,proj1Eval,kCode,node,unpack_pack]
  have hcost := getCostRun (.proj 0) (field 2 (.proj 1)) xs root p rfl hp'
  rw [hp] at hcost
  have hcode : (one pred (getCostPR (.proj 0) (field 2 (.proj 1))) : PR 3).eval xs =
      costCode (.eval (.app fe xe) env) := by rw [runOne,runPred,hcost]; rfl
  have hfa : test answerOKPR (answerCode f) (pack [1,exprCode fe,valuesCode env])=1 := by simpa only [descriptorCode,node] using answerOKAccept hv
  have hb : test backwardChainPR (postCode post) (descriptorCode out)=pack [1,pack [2,exprCode fe,exprCode xe],valuesCode env]+1 := backwardChainValid hc
  have hout : (PR.proj 2 : PR 3).eval xs=descriptorCode out := rfl
  have hfield (i c : Nat) (hh : ([2,answerCode f,prefixCode p,postCode post,kCode k] : Word)[i]?=some c) :
      (field i (.proj 1 : PR 3)).eval xs=c := by
    rw [fieldAll,proj1Eval]
    change ((unpack (kCode (.fn f p post k)))[i]?).getD 0=_
    simp [kCode,node,unpack_pack,hh]
  change (appFrameCheckPR false).eval xs = _
  unfold appFrameCheckPR
  simp only [Bool.false_eq_true,ite_false,List.cons_append,List.nil_append]
  rw [guardAllRun]
  · simp only [runInc,mkPRRun,List.map_cons,List.map_nil,fieldAll,hcode,costCode,exprCode,node,unpack_pack,List.getElem?_cons_zero,
      List.getElem?_cons_succ,Option.getD_some]
    rfl
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl
    all_goals
      simp only [bitEqRun,runTwo,descPRRun,mkPRRun,List.map_cons,List.map_nil,fieldAll,hcode,
        costCode,exprCode,node,unpack_pack,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,hout,numPRRun,hb,
        hfield 1 _ rfl,hfield 3 _ rfl,hfa,ite_true]
    all_goals exact Nat.one_ne_zero

theorem moreFrameAccept {root : CostD} {total j : Nat} {f : Witness} {p : Prefix} {r : Receipt}
    {post : List Finish} {k : K} {fd xd : ExprD} {x0 : Value} {out : ExprD}
    (hp : LazyMajorant.follow root p=some (.call fd xd))
    (hf : verify r.left fd=some (.iter total f.major))
    (hx : verify r.right xd=some x0)
    (hv : f.valid) (hj : j≤total)
    (hc : FinishChain post (.invoke (.iter total f.major) x0) out) :
    moreFrameCheckPR.eval (cons (costCode root) (cons (kCode (.more total j f p r post k)) (cons (descriptorCode out) Fin.elim0))) =
      descOption (some (.iter j f.major (.head x0))) := by
  let xs := cons (costCode root) (cons (kCode (.more total j f p r post k)) (cons (descriptorCode out) Fin.elim0))
  have hp' : (field 4 (.proj 1 : PR 3)).eval xs=prefixCode p := by simp [xs,fieldAll,proj1Eval,kCode,node,unpack_pack]
  have hcost := getCostRun (.proj 0) (field 4 (.proj 1)) xs root p rfl hp'
  rw [hp] at hcost
  have hcode : (one pred (getCostPR (.proj 0) (field 4 (.proj 1))) : PR 3).eval xs =
      costCode (.call fd xd) := by rw [runOne,runPred,hcost];rfl
  have hfa : test verifyPR r.left (descriptorCode fd)=pack [2,total,valueCode f.major]+1 :=
    by simpa only [valueOptionCode,Option.elim,valueCode,node] using (verifyPRParity r.left fd).trans (congrArg valueOptionCode hf)
  have hxa : test verifyPR r.right (descriptorCode xd)=valueCode x0+1 :=
    (verifyPRParity r.right xd).trans (congrArg valueOptionCode hx)
  have hb : test backwardChainPR (postCode post) (descriptorCode out)=pack [3,pack [2,total,valueCode f.major],valueCode x0]+1 := by
    simpa only [descOption,Option.elim,descriptorCode,valueCode,node] using backwardChainValid hc
  have hw := witnessValidAccept f hv
  have hout : (PR.proj 2 : PR 3).eval xs=descriptorCode out := rfl
  have hfield (i c : Nat) (hh : ([3,total,j,witnessCode f,prefixCode p,receiptCode r,postCode post,kCode k] : Word)[i]?=some c) :
      (field i (.proj 1)).eval xs=c := by
    rw [fieldAll,proj1Eval]
    change ((unpack (kCode (.more total j f p r post k)))[i]?).getD 0=_
    simp [kCode,node,unpack_pack,hh]
  change moreFrameCheckPR.eval xs = _
  unfold moreFrameCheckPR
  rw [guardAllRun]
  · simp only [descPRRun,mkPRRun,List.map_cons,List.map_nil,runOne,runPred,runTwo,fieldAll,hcode,costCode,node,unpack_pack,
      List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,hfield 2 _ rfl,hfield 3 _ rfl,hfield 5 _ rfl,
      majorParity,receiptCode,hxa,Nat.add_sub_cancel]
    rfl
  · intro q hq
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
    rcases hq with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals
      simp only [bitEqRun,bitLeRun,descPRRun,mkPRRun,List.map_cons,List.map_nil,runOne,runInc,runPred,runTwo,fieldAll,hcode,costCode,node,unpack_pack,
        List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,hfield 1 _ rfl,hfield 2 _ rfl,hfield 3 _ rfl,
        hfield 5 _ rfl,hfield 6 _ rfl,hout,majorParity,numPRRun,receiptCode,hfa,hxa,hb,hw,hj,Nat.add_sub_cancel,ite_true]
    all_goals first | exact Nat.one_ne_zero | exact Nat.add_one_ne_zero _

theorem frameCheckSelect (root : CostD) (k : K) (out : ExprD) :
    frameCheckPR.eval (cons (costCode root) (cons (kCode k) (cons (descriptorCode out) Fin.elim0))) =
    (match k with | .done => (PR.zero : PR 3) | .arg .. => appFrameCheckPR true | .fn .. => appFrameCheckPR false | .more .. => moreFrameCheckPR).eval
      (cons (costCode root) (cons (kCode k) (cons (descriptorCode out) Fin.elim0))) := by
  cases k <;> simp only [frameCheckPR,dispatchRun,fieldAll,proj1Eval,kCode,node,unpack_pack,Nat.zero_le,ite_true,Nat.sub_zero,
    List.map_cons,List.map_nil,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some]

def parentKPR : PR 1 :=
  dispatch (field 0 (.proj 0 : PR 1)) 0 [.proj 0,field 5 (.proj 0),field 4 (.proj 0),field 7 (.proj 0)]
def Kparent : K → K
  | .done => .done
  | .arg _ _ _ _ k | .fn _ _ _ k | .more _ _ _ _ _ _ k => k
def Ktag : K → Nat
  | .done => 0
  | .arg .. => 1
  | .fn .. => 2
  | .more .. => 3

theorem parentKParity (k : K) : unary parentKPR (kCode k)=kCode (Kparent k) := by
  cases k <;> simp [parentKPR,unary,dispatchRun,fieldAll,proj0Eval,kCode,node,unpack_pack,Kparent]
theorem kTagParity (k : K) : unary (field 0 (.proj 0)) (kCode k)=Ktag k := by
  cases k <;> simp [unary,fieldAll,proj0Eval,kCode,node,unpack_pack,Ktag]

def collectKStepPR : PR 1 :=
  let k := one first (.proj 0)
  let p := one second (.proj 0)
  chooseZero (field 0 k) (.proj 0) (pair (one parentKPR k) (consPR k p))

theorem collectKStepParity (k : K) (p : Word) :
    unary collectKStepPR (encode (kCode k) (pack p)) =
      match k with
      | .done => encode (kCode k) (pack p)
      | _ => encode (kCode (Kparent k)) (pack (kCode k::p)) := by
  let xs := cons (encode (kCode k) (pack p)) Fin.elim0
  have hk : (one first (.proj 0 : PR 1)).eval xs=kCode k := by rw [runOne,runFirst,proj0Eval,decoded]
  have hp : (one second (.proj 0 : PR 1)).eval xs=pack p := by rw [runOne,runSecond,proj0Eval,decoded]
  have ht : (field 0 (one first (.proj 0 : PR 1))).eval xs=Ktag k := by
    rw [fieldAll,hk]
    exact (by rw [←kTagParity]; simp [unary,fieldAll,proj0Eval])
  change collectKStepPR.eval xs=_
  unfold collectKStepPR
  rw [runChoose,ht,runPair,runOne,hk,parentKParity,consPRRun _ _ _ _ hp,hk]
  cases k <;> simp [Ktag,proj0Eval,xs]

def Kdepth : K → Nat
  | .done => 0
  | .arg _ _ _ _ k | .fn _ _ _ k | .more _ _ _ _ _ _ k => Kdepth k+1

def Kframes : K → List K
  | .done => []
  | .arg x env p post k => Kframes k ++ [.arg x env p post k]
  | .fn f p post k => Kframes k ++ [.fn f p post k]
  | .more n j f p r post k => Kframes k ++ [.more n j f p r post k]

theorem kDepthLe (k : K) : Kdepth k≤kCode k := by
  induction k with
  | done => simp [Kdepth]
  | arg x env p post k ih =>
    have h : kCode k < kCode (.arg x env p post k) := packChild _ _ (by simp)
    simp only [Kdepth];omega
  | fn f p post k ih =>
    have h : kCode k < kCode (.fn f p post k) := packChild _ _ (by simp)
    simp only [Kdepth];omega
  | more n j f p r post k ih =>
    have h : kCode k < kCode (.more n j f p r post k) := packChild _ _ (by simp)
    simp only [Kdepth];omega

theorem collectKLoop (k : K) (p : Word) (fuel : Nat) (h : Kdepth k≤fuel) :
    loop (unary collectKStepPR) fuel (encode (kCode k) (pack p)) =
      encode (kCode .done) (pack ((Kframes k).map kCode++p)) := by
  induction k generalizing p fuel with
  | done => simpa [Kframes] using frozen (collectKStepParity .done p) fuel
  | arg x env q post k ih =>
    cases fuel with
    | zero => simp [Kdepth] at h
    | succ fuel =>
      rw [loopStep,collectKStepParity]
      have hh : Kdepth k≤fuel := by simp [Kdepth] at h;omega
      simpa [Kparent,Kframes,List.map_append,List.append_assoc] using ih (kCode (.arg x env q post k)::p) fuel hh
  | fn f q post k ih =>
    cases fuel with
    | zero => simp [Kdepth] at h
    | succ fuel =>
      rw [loopStep,collectKStepParity]
      have hh : Kdepth k≤fuel := by simp [Kdepth] at h;omega
      simpa [Kparent,Kframes,List.map_append,List.append_assoc] using ih (kCode (.fn f q post k)::p) fuel hh
  | more n j f q r post k ih =>
    cases fuel with
    | zero => simp [Kdepth] at h
    | succ fuel =>
      rw [loopStep,collectKStepParity]
      have hh : Kdepth k≤fuel := by simp [Kdepth] at h;omega
      simpa [Kparent,Kframes,List.map_append,List.append_assoc] using ih (kCode (.more n j f q r post k)::p) fuel hh

def collectKPR : PR 1 :=
  let k : PR 1 := .proj 0
  one second (two (iterate collectKStepPR) k (pair k .zero))

theorem collectKParity (k : K) :
    unary collectKPR (kCode k)=pack ((Kframes k).map kCode) := by
  unfold unary collectKPR
  rw [runOne,runTwo,runPair]
  change unary second (Aperture.Bridge.test (iterate collectKStepPR) (kCode k) (encode (kCode k) (pack [])))=_
  rw [runIterate,collectKLoop _ _ _ (kDepthLe k),runSecond,decoded,List.append_nil]

inductive FrameChain (root : CostD) : List K → ExprD → ExprD → Prop where
  | nil (d : ExprD) : FrameChain root [] d d
  | cons {k : K} {ks : List K} {d e f : ExprD} :
      frameCheckPR.eval (cons (costCode root) (cons (kCode k) (cons (descriptorCode d) Fin.elim0)))=descOption (some e) →
      FrameChain root ks e f → FrameChain root (k::ks) d f
theorem FrameChain.append {root : CostD} {ks ls : List K} {d e f : ExprD}
    (h : FrameChain root ks d e) (g : FrameChain root ls e f) : FrameChain root (ks++ls) d f := by
  induction h with
  | nil => exact g
  | cons h _ ih => exact .cons h (ih g)

theorem fixedFrameChain {root : CostD} {base d : ExprD} {k : K} (h : K.FixedCert root base k d) :
    FrameChain root (Kframes k) base d := by
  induction h with
  | done => exact .nil _
  | arg hp hv hs hc hk ih =>
    apply ih.append
    refine .cons ?_ (.nil _)
    rw [frameCheckSelect]
    exact appFrameArgAccept hp hv hs hc
  | fn hp hf hc hk ih =>
    apply ih.append
    refine .cons ?_ (.nil _)
    rw [frameCheckSelect]
    exact appFrameFnAccept hp hf hc
  | more hp hf hx hv hj hc hk ih =>
    apply ih.append
    refine .cons ?_ (.nil _)
    rw [frameCheckSelect]
    exact moreFrameAccept hp hf hx hv hj hc

def frameLoopState (root p d : Nat) := encode root (encode p d)
def frameLoopStepPR : PR 1 :=
  let root := one first (.proj 0)
  let fields := one second (.proj 0)
  let p := one first fields
  let d := one second fields
  chooseZero p (.proj 0)
    (pair root (pair (tl p) (chooseZero d .zero (three frameCheckPR root (hd p) (one pred d)))))

theorem frameLoopEquation (root p d : Nat) :
    unary frameLoopStepPR (frameLoopState root p d) =
      if p=0 then frameLoopState root p d else frameLoopState root ((decode (p-1)).2)
        (if d=0 then 0 else frameCheckPR.eval (cons root (cons ((decode (p-1)).1) (cons (d-1) Fin.elim0)))) := by
  let xs := cons (frameLoopState root p d) Fin.elim0
  have hr : (one first (.proj 0 : PR 1)).eval xs=root := by rw [runOne,runFirst,proj0Eval]; simp [frameLoopState,decoded]
  have hf : (one second (.proj 0 : PR 1)).eval xs=encode p d := by rw [runOne,runSecond,proj0Eval]; simp [frameLoopState,decoded]
  have hp : (one first (one second (.proj 0 : PR 1))).eval xs=p := by rw [runOne,runFirst,hf,decoded]
  have hd' : (one second (one second (.proj 0 : PR 1))).eval xs=d := by rw [runOne,runSecond,hf,decoded]
  change frameLoopStepPR.eval xs=_
  unfold frameLoopStepPR
  rw [runChoose,hp,runPair,hr,runPair,runTl,hp,runChoose,hd',runThree,hr,runHd,hp,runOne,runPred,hd']
  rfl

theorem frameLoopValid {root : CostD} {ks : List K} {d e : ExprD}
    (h : FrameChain root ks d e) (fuel : Nat) (hn : ks.length≤fuel) :
    loop (unary frameLoopStepPR) fuel (frameLoopState (costCode root) (pack (ks.map kCode)) (descOption (some d))) =
      frameLoopState (costCode root) 0 (descOption (some e)) := by
  induction h generalizing fuel with
  | nil => exact frozen (by simp [frameLoopEquation]) fuel
  | cons h _ ih =>
    cases fuel with
    | zero => simp at hn
    | succ n =>
      rw [loopStep,frameLoopEquation]
      simp only [List.map_cons,packedPositive,ite_false,packedTail,packedHead,descOption,Option.elim,Nat.add_one_ne_zero,Nat.add_sub_cancel]
      rw [h]
      exact ih n (by simp at hn;omega)

def kExpectedPR : PR 3 :=
  let root : PR 3 := .proj 0
  let p := one collectKPR (.proj 1)
  let base := .proj 2
  let state := pair root (pair p (inc base))
  one second (one second (two (iterate frameLoopStepPR) p state))

theorem kExpectedValid {root : CostD} {base d : ExprD} {k : K} (h : K.FixedCert root base k d) :
    kExpectedPR.eval (cons (costCode root) (cons (kCode k) (cons (descriptorCode base) Fin.elim0))) =
      descOption (some d) := by
  unfold kExpectedPR
  rw [runOne,runOne,runTwo,runPair,runPair,runInc,runOne]
  change unary second (unary second (Aperture.Bridge.test (iterate frameLoopStepPR)
    (unary collectKPR (kCode k)) (frameLoopState (costCode root) (unary collectKPR (kCode k)) (descOption (some base)))))=_
  rw [collectKParity,runIterate,frameLoopValid (fixedFrameChain h) _ (by simpa using lengthPackLe ((Kframes k).map kCode))]
  simp [frameLoopState,runSecond,decoded]

#print axioms kExpectedValid
#print axioms collectKParity
#print axioms frameCheckSelect
#print axioms moreFrameAccept
#print axioms appFrameFnAccept
#print axioms appFrameArgAccept
#print axioms answerOKAccept
end FiniteTrace.LazyNumeric


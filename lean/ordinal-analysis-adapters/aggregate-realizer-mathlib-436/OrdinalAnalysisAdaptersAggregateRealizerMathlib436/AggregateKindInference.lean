import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.AggregateTypeFields
import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.AggregateStageComputability

/-! Computability of the actual finite-kind checker via structurally
decreasing type codes. This is the original syntax checker, not a
semantic type-equality oracle. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.OrderSemantic.ErasedSynthesis
open NativeLongAsk OrderFormation OrdinalAnalysis
open NativeLongAsk.ReceiptProofPlan.Numeric
open NativeQuery.NativeSyntaxPrimcodable
open scoped NativeQuery.NativeSyntaxPrimcodable

theorem oneListPrim {C : Type} [Primcodable C] :
    Primrec (fun x : C=>[x]) := Primrec.list_cons.comp Primrec.id (Primrec.const [])
theorem twoListPrim {C : Type} [Primcodable C] :
    Primrec₂ (fun a b : C=>[a,b]) :=
  Primrec.list_cons.comp Primrec.fst (oneListPrim.comp Primrec.snd)

theorem allowedPrim : Primrec₂ allowed := by
  unfold allowed
  exact Primrec.list_any (Primrec.list_range.comp (Primrec.succ.comp Primrec.fst))
    (Primrec.beq.comp (Primrec.snd.comp Primrec.fst) (levelKindPR.comp Primrec.snd))

def kindArg (k : Kind) : Kind := decodeKind (leftNat (kindCode k))
def kindRes (k : Kind) : Kind := decodeKind (rightNat (kindCode k))
theorem kindCodeArr (a b : Kind) : kindCode (.arr a b)=rawBin (kindCode a) (kindCode b) 1 := by
  simp [kindCode,encKind,treeCode_fork_tag,treeCode_atom_tag,rawBin]
theorem kindArgExact (a b : Kind) : kindArg (.arr a b)=a := by simp [kindArg,kindCodeArr,decodeKindExact]
theorem kindResExact (a b : Kind) : kindRes (.arr a b)=b := by simp [kindRes,kindCodeArr,decodeKindExact]

def applyKind (k : Kind) (b : Option Kind) : Option Kind :=
  if k=.star then none else if b=some (kindArg k) then some (kindRes k) else none

theorem applyKindExact (k : Kind) (b : Option Kind) :
    applyKind k b=(match k with | .star=>none | .arr a z=>if b==some a then some z else none) := by
  cases k <;> simp [applyKind,kindArgExact,kindResExact]

theorem applyKindPrim : Primrec₂ applyKind := by
  have a : Primrec kindArg := decodeKindPrim.comp (leftPrim.comp Primrec.encode)
  have b : Primrec kindRes := decodeKindPrim.comp (rightPrim.comp Primrec.encode)
  unfold applyKind
  exact Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const Kind.star)) (Primrec.const none)
    (Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.option_some.comp (a.comp Primrec.fst)))
      (Primrec.option_some.comp (b.comp Primrec.fst)) (Primrec.const none))

def filterKind (g : Nat) (v : Option Kind) : Option Kind :=
  v.bind fun k=>bif allowed g k then some k else none

theorem filterKindExact (g : Nat) (v : Option Kind) :
    filterKind g v=v.filter (allowed g) := by cases v <;> simp [filterKind,Option.filter,Bool.cond_eq_ite]

theorem filterKindPrim : Primrec₂ filterKind := by
  unfold filterKind
  exact Primrec.option_bind Primrec.snd
    (Primrec.cond (allowedPrim.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      (Primrec.option_some.comp Primrec.snd) (Primrec.const none)).to₂

abbrev KInput := Nat × List Kind × Ty

def kDeps (i : KInput) : List KInput :=
  let (g,ctx,a):=i
  let (tag,_,k,x,y):=fields a
  if tag=0 then [] else
  if tag=1∨tag=4 then [(g,ctx,x),(g,ctx,y)] else [(g,k::ctx,y)]

def getKind (xs : List (Option Kind)) (n : Nat) : Option Kind :=
  (xs[n]?).getD none

def kJoin (i : KInput) (xs : List (Option Kind)) : Option Kind :=
  let (g,ctx,a):=i
  let (tag,idx,k,_,_):=fields a
  let v:=getKind xs 0
  let w:=getKind xs 1
  if tag=0 then filterKind g ctx[idx]? else
  if tag=1 then (bif decide (v=some Kind.star) && decide (w=some Kind.star) then some .star else none) else
  if tag=2 then (bif allowed g k && decide (v=some Kind.star) then some .star else none) else
  if tag=3 then filterKind g (v.map (Kind.arr k)) else
    v.bind (fun k=>applyKind k w)

theorem kDepsDecrease (a b : KInput) (h : b ∈ kDeps a) : tyCode b.2.2 < tyCode a.2.2 := by
  rcases a with ⟨g,ctx,t⟩
  have H:=childCodesLt t
  cases t <;> simp [kDeps,fields,tyTag] at h H ⊢
  all_goals rcases h with rfl|rfl <;> tauto

theorem kJoinExact (a : KInput) :
    infer a.1 a.2.1 a.2.2 = kJoin a ((kDeps a).map (fun b=>infer b.1 b.2.1 b.2.2)) := by
  rcases a with ⟨g,ctx,t⟩
  cases t with
  | var i=>simp [infer,kJoin,kDeps,fields,filterKindExact,getKind]
  | arr a b=>simp [infer,kJoin,kDeps,fields,getKind,Bool.cond_eq_ite,beq_iff_eq]
  | all k b=>simp [infer,kJoin,kDeps,fields,getKind,Bool.cond_eq_ite,beq_iff_eq]
  | lam k b=>
    simp only [infer,kJoin,kDeps,fields,getKind,List.map_cons,List.map_nil,List.getElem?_cons_zero,
      Option.getD_some,reduceCtorEq,↓reduceIte,or_false]
    cases e : infer g (k::ctx) b <;> simp [filterKind,e,Bool.cond_eq_ite]
  | app a b=>
    simp only [infer,kJoin,kDeps,fields,getKind,List.map_cons,List.map_nil,List.getElem?_cons_zero,
      List.getElem?_cons_succ,Option.getD_some,reduceCtorEq,↓reduceIte,or_true]
    cases e : infer g ctx a <;> simp [applyKindExact,e]; rfl

theorem kDepsPrim : Primrec kDeps := by
  let tag : KInput → Nat := fun x=>(fields x.2.2).1
  let k : KInput → Kind := fun x=>(fields x.2.2).2.2.1
  let a : KInput → Ty := fun x=>(fields x.2.2).2.2.2.1
  let b : KInput → Ty := fun x=>(fields x.2.2).2.2.2.2
  have F := fieldsPrim.comp (Primrec.snd.comp Primrec.snd : Primrec (fun x : KInput=>x.2.2))
  have ht : Primrec tag := Primrec.fst.comp F
  have hk : Primrec k := (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).comp F
  have ha : Primrec a := (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).comp F
  have hb : Primrec b := (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).comp F
  have hc : Primrec (fun x : KInput=>x.2.1) := Primrec.fst.comp Primrec.snd
  exact Primrec.ite (Primrec.eq.comp ht (Primrec.const 0)) (Primrec.const [])
    (Primrec.ite ((Primrec.eq.comp ht (Primrec.const 1)).or (Primrec.eq.comp ht (Primrec.const 4)))
      (twoListPrim.comp (Primrec.fst.pair (hc.pair ha)) (Primrec.fst.pair (hc.pair hb)))
      (oneListPrim.comp (Primrec.fst.pair ((Primrec.list_cons.comp hk hc).pair hb))))

theorem getKindPrim : Primrec₂ getKind :=
  Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.fst Primrec.snd) (Primrec.const none)

theorem kJoinPrim : Primrec₂ kJoin := by
  let T := KInput × List (Option Kind)
  let tag : T → Nat := fun x=>(fields x.1.2.2).1
  let idx : T → Nat := fun x=>(fields x.1.2.2).2.1
  let k : T → Kind := fun x=>(fields x.1.2.2).2.2.1
  have F := fieldsPrim.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst) : Primrec (fun x : T=>x.1.2.2))
  have ht : Primrec tag := Primrec.fst.comp F
  have hi : Primrec idx := (Primrec.fst.comp Primrec.snd).comp F
  have hk : Primrec k := (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).comp F
  have hg : Primrec (fun x : T=>x.1.1) := Primrec.fst.comp Primrec.fst
  have hc : Primrec (fun x : T=>x.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hv : Primrec (fun x : T=>getKind x.2 0) := getKindPrim.comp Primrec.snd (Primrec.const 0)
  have hw : Primrec (fun x : T=>getKind x.2 1) := getKindPrim.comp Primrec.snd (Primrec.const 1)
  exact Primrec.ite (Primrec.eq.comp ht (Primrec.const 0))
    (filterKindPrim.comp hg (Primrec.list_getElem?.comp hc hi))
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 1))
      (Primrec.cond (Primrec.and.comp (Primrec.eq.decide.comp hv (Primrec.const (some Kind.star))) (Primrec.eq.decide.comp hw (Primrec.const (some Kind.star))))
        (Primrec.const (some Kind.star)) (Primrec.const none))
      (Primrec.ite (Primrec.eq.comp ht (Primrec.const 2))
        (Primrec.cond (Primrec.and.comp (allowedPrim.comp hg hk) (Primrec.eq.decide.comp hv (Primrec.const (some Kind.star))))
          (Primrec.const (some Kind.star)) (Primrec.const none))
        (Primrec.ite (Primrec.eq.comp ht (Primrec.const 3))
          (filterKindPrim.comp hg (Primrec.option_map hv (kindArrPR.comp (hk.comp Primrec.fst) Primrec.snd)))
          (Primrec.option_bind hv (applyKindPrim.comp Primrec.snd (hw.comp Primrec.fst))))))

theorem inferComputable : Computable (fun a : KInput=>infer a.1 a.2.1 a.2.2) :=
  FiniteBranchingFold.structuralComputable kDeps (fun _=>none) kJoin kDepsPrim.to_comp
    (Computable.const none) kJoinPrim.to_comp (fun a=>tyCode a.2.2)
    (tyCodePrim.to_comp.comp (Computable.snd.comp Computable.snd)) _
    kDepsDecrease kJoinExact

#print axioms inferComputable
end NativeLongAsk.OrderSemantic.ErasedSynthesis

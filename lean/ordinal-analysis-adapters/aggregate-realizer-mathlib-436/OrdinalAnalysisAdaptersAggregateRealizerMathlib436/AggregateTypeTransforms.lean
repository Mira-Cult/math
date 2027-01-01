import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.AggregateKindInference

/-! Structural transformation of the original native type syntax.
The finite context parameter may change across binders; recursive
calls nevertheless decrease the actual type code. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.OrderSemantic.ErasedSynthesis
open NativeLongAsk OrderFormation
open NativeLongAsk.ReceiptProofPlan.Numeric
open NativeQuery.NativeSyntaxPrimcodable NativeQuery.NativeSyntaxNumbers
open scoped NativeQuery.NativeSyntaxPrimcodable

theorem tyVarPrim : Primrec Ty.var := Primrec.encode_iff.mp (varPR.of_eq fun n=>by
  change var n=tyCode (.var n)
  unfold var unNode atom fork
  rw [tyCode_var,rawVar,atomPR_correct,atomPR_correct])

theorem tyLamPrim : Primrec₂ Ty.lam :=
  Primrec₂.encode_iff.mp (Primrec₂.mk <|
    (tyLamPR.comp (Primrec.encode.comp Primrec.fst) (Primrec.encode.comp Primrec.snd)).of_eq fun p=>by
      change tyLam (kindCode p.1) (tyCode p.2)=tyCode (.lam p.1 p.2)
      unfold tyLam binNode atom fork
      rw [tyCode_lam,rawBin,atomPR_correct])

theorem tyAppPrim : Primrec₂ Ty.app :=
  Primrec₂.encode_iff.mp (Primrec₂.mk <|
    (tyAppPR.comp (Primrec.encode.comp Primrec.fst) (Primrec.encode.comp Primrec.snd)).of_eq fun p=>by
      change tyApp (tyCode p.1) (tyCode p.2)=tyCode (.app p.1 p.2)
      unfold tyApp binNode atom fork
      rw [tyCode_app,rawBin,atomPR_correct])

theorem computableIte {A B : Type} [Primcodable A] [Primcodable B]
    {p : A→Prop} [DecidablePred p] {f g : A→B}
    (hp : Computable (fun a=>decide (p a))) (hf : Computable f) (hg : Computable g) :
    Computable (fun a=>if p a then f a else g a) :=
  (Computable.cond hp hf hg).of_eq fun a=>by simp [Bool.cond_eq_ite]

def tyDeps {P : Type} (binder : P→P) (x : P×Ty) : List (P×Ty) :=
  let (tag,_,_,a,b):=fields x.2
  if tag=0 then [] else
    if tag=1∨tag=4 then [(x.1,a),(x.1,b)] else [(binder x.1,b)]

theorem tyDepsDecrease {P : Type} (binder : P→P) (x y : P×Ty)
    (h : y∈tyDeps binder x) : tyCode y.2 < tyCode x.2 := by
  rcases x with ⟨c,t⟩
  have H:=childCodesLt t
  cases t <;> simp [tyDeps,fields,tyTag] at h H ⊢
  all_goals rcases h with rfl|rfl <;> tauto

theorem tyDepsComputable {P : Type} [Primcodable P] {binder : P→P}
    (h : Computable binder) : Computable (tyDeps binder) := by
  let F := fieldsPrim.comp (Primrec.snd : Primrec (fun x : P×Ty=>x.2))
  have ht := Primrec.fst.comp F
  have ha := (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).comp F
  have hb := (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).comp F
  exact computableIte (Primrec.eq.comp ht (Primrec.const 0)).decide.to_comp
    (Computable.const [])
    (computableIte ((Primrec.eq.comp ht (Primrec.const 1)).or (Primrec.eq.comp ht (Primrec.const 4))).decide.to_comp
      (twoListPrim.to_comp.comp (Computable.fst.pair ha.to_comp) (Computable.fst.pair hb.to_comp))
      (oneListPrim.to_comp.comp ((h.comp Computable.fst).pair hb.to_comp)))

theorem typeStructuralComputable {P B : Type} [Primcodable P] [Primcodable B]
    {binder : P→P} (hb : Computable binder) (base : B)
    (join : (P×Ty)→List B→B) (hj : Computable₂ join) (f : P×Ty→B)
    (step : ∀ a,f a=join a ((tyDeps binder a).map f)) : Computable f :=
  FiniteBranchingFold.structuralComputable (tyDeps binder) (fun _=>base) join
    (tyDepsComputable hb) (Computable.const base) hj (fun a=>tyCode a.2)
    (tyCodePrim.to_comp.comp Computable.snd) f (tyDepsDecrease binder) step

def tySlot (xs : List Ty) (n : Nat) : Ty := (xs[n]?).getD (.var 0)
theorem tySlotPrim : Primrec₂ tySlot :=
  Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.fst Primrec.snd) (Primrec.const _)

def rebuild {P : Type} (v : P→Nat→Ty) (a : P×Ty) (xs : List Ty) : Ty :=
  let (tag,i,k,_,_):=fields a.2
  let x:=tySlot xs 0
  let y:=tySlot xs 1
  if tag=0 then v a.1 i else
    if tag=1 then .arr x y else
    if tag=2 then .all k x else
    if tag=3 then .lam k x else .app x y

theorem rebuildComputable {P : Type} [Primcodable P] {v : P→Nat→Ty}
    (hv : Computable₂ v) : Computable₂ (rebuild v) := by
  let T := (P×Ty)×List Ty
  let F := fieldsPrim.comp (Primrec.snd.comp Primrec.fst : Primrec (fun p:T=>p.1.2))
  have ht := Primrec.fst.comp F
  have hi := (Primrec.fst.comp Primrec.snd).comp F
  have hk := (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).comp F
  have hx : Primrec (fun p:T=>tySlot p.2 0) := tySlotPrim.comp Primrec.snd (Primrec.const 0)
  have hy : Primrec (fun p:T=>tySlot p.2 1) := tySlotPrim.comp Primrec.snd (Primrec.const 1)
  exact computableIte (Primrec.eq.comp ht (Primrec.const 0)).decide.to_comp
    (hv.comp (Computable.fst.comp Computable.fst) hi.to_comp)
    (computableIte (Primrec.eq.comp ht (Primrec.const 1)).decide.to_comp (arrPR.to_comp.comp hx.to_comp hy.to_comp)
      (computableIte (Primrec.eq.comp ht (Primrec.const 2)).decide.to_comp (allPR.to_comp.comp hk.to_comp hx.to_comp)
        (computableIte (Primrec.eq.comp ht (Primrec.const 3)).decide.to_comp (tyLamPrim.to_comp.comp hk.to_comp hx.to_comp)
          (tyAppPrim.to_comp.comp hx.to_comp hy.to_comp))))

def renVar (p : Nat×Nat) (i : Nat) : Ty := .var (shiftCut p.1 p.2 i)
def binderShift (p : Nat×Nat) : Nat×Nat := (p.1+1,p.2)

theorem renVarPrim : Primrec₂ renVar := by
  unfold renVar shiftCut
  exact tyVarPrim.comp (Primrec.ite
    (Primrec.nat_lt.comp Primrec.snd (Primrec.fst.comp Primrec.fst))
    Primrec.snd (Primrec.nat_add.comp Primrec.snd (Primrec.snd.comp Primrec.fst)))

theorem binderShiftPrim : Primrec binderShift := (Primrec.succ.comp Primrec.fst).pair Primrec.snd

theorem renStep (a : (Nat×Nat)×Ty) :
    a.2.ren (shiftCut a.1.1 a.1.2) =
      rebuild renVar a ((tyDeps binderShift a).map (fun b=>b.2.ren (shiftCut b.1.1 b.1.2))) := by
  rcases a with ⟨⟨d,s⟩,t⟩
  cases t <;> simp [Ty.ren,rebuild,renVar,tyDeps,fields,tySlot,binderShift,upRen_shiftCut]

theorem renComputable : Computable (fun a : (Nat×Nat)×Ty=>a.2.ren (shiftCut a.1.1 a.1.2)) :=
  typeStructuralComputable binderShiftPrim.to_comp (.var 0) (rebuild renVar)
    (rebuildComputable renVarPrim.to_comp) _ renStep

theorem liftTyComputable : Computable (fun a : Nat×Ty=>a.2.ren (·+a.1)) :=
  (renComputable.comp ((Computable.const 0).pair Computable.fst |>.pair Computable.snd)).of_eq fun a=>by
    congr

def plugVar (p : Nat×Ty) (i : Nat) : Ty :=
  if i<p.1 then .var i else if i=p.1 then p.2.ren (·+p.1) else .var (i-1)

def binderPlug (p : Nat×Ty) : Nat×Ty := (p.1+1,p.2)

theorem plugVarPrimBody : Computable₂ plugVar := by
  unfold plugVar
  exact computableIte (Primrec.nat_lt.comp Primrec.snd (Primrec.fst.comp Primrec.fst)).decide.to_comp
    (tyVarPrim.to_comp.comp Computable.snd)
    (computableIte (Primrec.eq.comp Primrec.snd (Primrec.fst.comp Primrec.fst)).decide.to_comp
      (liftTyComputable.comp Computable.fst)
      (tyVarPrim.to_comp.comp (Primrec.pred.comp Primrec.snd).to_comp))

theorem plugVarUnder (p : Nat×Ty) : Ty.upSub (plugVar p)=plugVar (binderPlug p) := by
  funext i
  cases i with
  | zero=>simp [Ty.upSub,plugVar,binderPlug]
  | succ i=>
    unfold Ty.upSub plugVar binderPlug
    simp only [Nat.succ_lt_succ_iff,Nat.succ.injEq]
    by_cases h:i<p.1
    · simp [h,Ty.ren]
    · by_cases e:i=p.1
      · subst i
        simp [h,Ty.ren_comp,Nat.add_assoc,Nat.add_comm]
      · simp [h,e,Ty.ren]
        omega

theorem plugStep (a : (Nat×Ty)×Ty) :
    a.2.sub (plugVar a.1) =
      rebuild plugVar a ((tyDeps binderPlug a).map (fun b=>b.2.sub (plugVar b.1))) := by
  rcases a with ⟨p,t⟩
  cases t <;> simp [Ty.sub,rebuild,tyDeps,fields,tySlot,plugVarUnder]

theorem plugFamilyComputable : Computable (fun a : (Nat×Ty)×Ty=>a.2.sub (plugVar a.1)) :=
  typeStructuralComputable ((Primrec.succ.comp Primrec.fst).pair Primrec.snd).to_comp (.var 0)
    (rebuild plugVar) (rebuildComputable plugVarPrimBody) _ plugStep

theorem plugComputable : Computable₂ Ty.plug := by
  have H := plugFamilyComputable.comp (((Computable.const 0).pair Computable.snd).pair Computable.fst)
  refine H.of_eq fun p=>?_
  unfold Ty.plug
  congr
  funext i
  cases i with
  | zero=>simp [plugVar]; exact Ty.ren_id _
  | succ i=>simp [plugVar]

#print axioms renComputable
#print axioms plugComputable
end NativeLongAsk.OrderSemantic.ErasedSynthesis

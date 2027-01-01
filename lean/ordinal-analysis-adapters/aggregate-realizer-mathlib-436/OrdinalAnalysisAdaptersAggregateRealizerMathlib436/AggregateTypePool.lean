import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.AggregateTypeTransforms

/-! The actual finite type pool and immediate beta-conversion edges
are total recursive in the same canonical syntax code. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.OrderSemantic.ErasedSynthesis
open NativeLongAsk OrderFormation
open NativeQuery.NativeSyntaxPrimcodable
open scoped NativeQuery.NativeSyntaxPrimcodable

def poolStep (g : Nat) (p : List Ty) : List Ty :=
  let ks := (List.range (g+1)).map levelKind
  p ++ (p.flatMap fun a=>p.map fun z=>Ty.arr a z) ++
    (ks.flatMap fun k=>p.map fun z=>Ty.all k z) ++
    (ks.flatMap fun k=>p.map fun z=>Ty.lam k z) ++
    (p.flatMap fun a=>p.map fun z=>Ty.app a z)

theorem poolStepPrim : Primrec₂ poolStep := by
  have ks : Primrec (fun a : Nat×List Ty=>(List.range (a.1+1)).map levelKind) :=
    Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp Primrec.fst))
      (levelKindPR.comp Primrec.snd).to₂
  have arrs : Primrec (fun a : Nat×List Ty=>a.2.flatMap fun x=>a.2.map fun y=>Ty.arr x y) :=
    Primrec.list_flatMap Primrec.snd
      (Primrec.list_map (Primrec.snd.comp Primrec.fst)
        (arrPR.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂
  have alls : Primrec (fun a : Nat×List Ty=>(List.range (a.1+1)).map levelKind |>.flatMap (fun x=>a.2.map fun y=>Ty.all x y)) :=
    Primrec.list_flatMap ks
      (Primrec.list_map (Primrec.snd.comp Primrec.fst)
        (allPR.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂
  have lams : Primrec (fun a : Nat×List Ty=>(List.range (a.1+1)).map levelKind |>.flatMap (fun x=>a.2.map fun y=>Ty.lam x y)) :=
    Primrec.list_flatMap ks
      (Primrec.list_map (Primrec.snd.comp Primrec.fst)
        (tyLamPrim.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂
  have apps : Primrec (fun a : Nat×List Ty=>a.2.flatMap fun x=>a.2.map fun y=>Ty.app x y) :=
    Primrec.list_flatMap Primrec.snd
      (Primrec.list_map (Primrec.snd.comp Primrec.fst)
        (tyAppPrim.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).to₂).to₂
  exact Primrec.list_append.comp (Primrec.list_append.comp
    (Primrec.list_append.comp (Primrec.list_append.comp Primrec.snd arrs) alls) lams) apps

theorem typesPrim : Primrec (fun p : Nat×Nat×Nat=>types p.1 p.2.1 p.2.2) := by
  have H : Primrec₂ (fun (a : Nat×Nat) n=>types a.1 a.2 n) := by
    have base : Primrec (fun a : Nat×Nat=>(List.range (a.2+1)).map Ty.var) :=
      Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd))
        (tyVarPrim.comp Primrec.snd).to₂
    have E := Primrec.nat_rec base
      (poolStepPrim.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)).to₂
    refine E.of_eq fun a n=>?_
    induction n with
    | zero=>rfl
    | succ n ih=>change poolStep a.1 _=poolStep a.1 _; rw [ih]
  exact H.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)

theorem headRedComputable : Computable₂ headRed := by
  have F := fieldsPrim.comp (Primrec.fst : Primrec (fun p:Ty×Ty=>p.1))
  have ht := Primrec.fst.comp F
  have hb := (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).comp F
  have H := computableIte (Primrec.eq.comp ht (Primrec.const 3)).decide.to_comp
    (oneListPrim.to_comp.comp (plugComputable.comp hb.to_comp Computable.snd))
    (Computable.const [])
  exact H.of_eq fun p=>by cases p.1 <;> rfl

def redSlot (xs : List (List Ty)) (n : Nat) : List Ty := (xs[n]?).getD []
theorem redSlotPrim : Primrec₂ redSlot :=
  Primrec.option_getD.comp (Primrec.list_getElem?.comp Primrec.fst Primrec.snd) (Primrec.const [])

def redJoin (p : _root_.Unit × Ty) (xs : List (List Ty)) : List Ty :=
  let (tag,_,k,a,b):=fields p.2
  let x:=redSlot xs 0
  let y:=redSlot xs 1
  if tag=0 then [] else
    if tag=1 then x.map (fun a'=>Ty.arr a' b) ++ y.map (Ty.arr a) else
    if tag=2 then x.map (Ty.all k) else
    if tag=3 then x.map (Ty.lam k) else
      headRed a b ++ x.map (fun a'=>Ty.app a' b) ++ y.map (Ty.app a)

theorem redJoinExact (a : _root_.Unit×Ty) :
    reductions a.2=redJoin a ((tyDeps id a).map (fun b=>reductions b.2)) := by
  rcases a with ⟨_,t⟩
  cases t <;> simp [reductions,redJoin,redSlot,tyDeps,fields]

theorem redJoinComputable : Computable₂ redJoin := by
  let T := (_root_.Unit×Ty)×List (List Ty)
  have F := fieldsPrim.comp (Primrec.snd.comp Primrec.fst : Primrec (fun p:T=>p.1.2))
  have ht := Primrec.fst.comp F
  have hk := (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).comp F
  have ha := (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).comp F
  have hb := (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).comp F
  have hx : Primrec (fun p : T=>redSlot p.2 0) := redSlotPrim.comp Primrec.snd (Primrec.const 0)
  have hy : Primrec (fun p : T=>redSlot p.2 1) := redSlotPrim.comp Primrec.snd (Primrec.const 1)
  have arrL := Primrec.list_map hx (arrPR.comp Primrec.snd (hb.comp Primrec.fst)).to₂
  have arrR := Primrec.list_map hy (arrPR.comp (ha.comp Primrec.fst) Primrec.snd).to₂
  have appL := Primrec.list_map hx (tyAppPrim.comp Primrec.snd (hb.comp Primrec.fst)).to₂
  have appR := Primrec.list_map hy (tyAppPrim.comp (ha.comp Primrec.fst) Primrec.snd).to₂
  exact computableIte (Primrec.eq.comp ht (Primrec.const 0)).decide.to_comp (Computable.const [])
    (computableIte (Primrec.eq.comp ht (Primrec.const 1)).decide.to_comp
      (Primrec.list_append.comp arrL arrR).to_comp
      (computableIte (Primrec.eq.comp ht (Primrec.const 2)).decide.to_comp
        (Primrec.list_map hx (allPR.comp (hk.comp Primrec.fst) Primrec.snd).to₂).to_comp
        (computableIte (Primrec.eq.comp ht (Primrec.const 3)).decide.to_comp
          (Primrec.list_map hx (tyLamPrim.comp (hk.comp Primrec.fst) Primrec.snd).to₂).to_comp
          (Primrec.list_append.to_comp.comp (Primrec.list_append.to_comp.comp
            (headRedComputable.comp ha.to_comp hb.to_comp) appL.to_comp) appR.to_comp))))

theorem reductionsComputable : Computable reductions :=
  (typeStructuralComputable (binder:=id) Computable.id [] redJoin redJoinComputable _
    redJoinExact).comp ((Computable.const ()).pair Computable.id)

#print axioms typesPrim
#print axioms reductionsComputable
end NativeLongAsk.OrderSemantic.ErasedSynthesis

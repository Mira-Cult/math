import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.ErasedFiniteChoices
import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.AggregateFormationRoster
import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.AggregateTermTransforms
import OrdinalAnalysisAdaptersAggregate436.PureFormationTree

/-! Finite placement enumeration is kept separate from the
independent aggregate-stage synthesis. This module erases the
original dependent derivations to their actual terms, in order. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
namespace NativeLongAsk.OrderSemantic.ErasedSynthesis
open NativeLongAsk OrderFormation OrdinalAnalysis
open scoped NativeQuery.NativeSyntaxPrimcodable
open NativeQuery.NativeSyntaxPrimcodable

def sourceAssemble (p : Shape×List Term) : Term :=
  let (r,xs):=p
  let (tag,i,k,a,b):=ruleFields r
  let x:=xs[0]?.getD (.var 0)
  let y:=xs[1]?.getD (.var 0)
  if tag=0 then .var i else if tag=1 then .lam a x else
  if tag=2 then .app x y else if tag=3 then .gen k x else
  if tag=4 then .spec x b else x

theorem sourceAssembleExact (s : Signature) (r : Shape)
    (cs : Fin (premises s r).length→Term) :
    sourceAssemble (r,List.ofFn cs)=assemble s r cs := by
  cases r <;> simp [sourceAssemble,ruleFields,assemble,premises]

theorem sourceAssemblePrim : Primrec sourceAssemble := by
  let T := Shape×List Term
  have F := ruleFieldsPrim.comp (Primrec.fst : Primrec (fun p:T=>p.1))
  have ht := Primrec.fst.comp F
  have hi := (Primrec.fst.comp Primrec.snd).comp F
  have hk := (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).comp F
  have ha := (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).comp F
  have hb := (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).comp F
  have hx := Primrec.option_getD.comp (Primrec.list_getElem?.comp
    (Primrec.snd : Primrec (fun p:T=>p.2)) (Primrec.const 0)) (Primrec.const (Term.var 0))
  have hy := Primrec.option_getD.comp (Primrec.list_getElem?.comp
    (Primrec.snd : Primrec (fun p:T=>p.2)) (Primrec.const 1)) (Primrec.const (Term.var 0))
  exact Primrec.ite (Primrec.eq.comp ht (Primrec.const 0)) (termVarPR.comp hi)
    (Primrec.ite (Primrec.eq.comp ht (Primrec.const 1)) (termLamPR.comp ha hx)
      (Primrec.ite (Primrec.eq.comp ht (Primrec.const 2)) (termAppPR.comp hx hy)
        (Primrec.ite (Primrec.eq.comp ht (Primrec.const 3)) (termGenPR.comp hk hx)
          (Primrec.ite (Primrec.eq.comp ht (Primrec.const 4)) (termSpecPR.comp hx hb) hx))))

def combineTerms (s : Signature) : List Shape→List (List Term)→List Term
  | [],_=>[]
  | r::rs,xs=>
    let m:=(premises s r).length
    (Aggregate.listChoices (xs.take m)).map (fun cs=>sourceAssemble (r,cs)) ++
      combineTerms s rs (xs.drop m)

def termRosterStep (p : Input) (xs : List (List Term)) : List Term :=
  combineTerms p.2.2 (roster p.1 p.2.1 p.2.2) xs

def termRoster (g b n : Nat) (s : Signature) : List Term :=
  FiniteBranchingFold.evaluate dependencies (fun _=>[]) termRosterStep n (g,b,s)

def derivTerms (g b n : Nat) (s : Signature) : List Term :=
  (Aggregate.derivationChoices (formation g) b n s).map (fun d=>treeTerm d.tree)

theorem deriveTermRule (g b n : Nat) (s : Signature) (r : Rule g s) :
    (Aggregate.finiteChoices (fun i:Fin (premises s r.val).length=>
      Aggregate.derivationChoices (formation g) b n ((premises s r.val).get i))).map
      (fun a=>assemble s r.val (fun i=>treeTerm (a i).tree))
    = (Aggregate.listChoices ((premises s r.val).map (derivTerms g b n))).map
      (fun cs=>sourceAssemble (r.val,cs)) := by
  unfold derivTerms
  have H := Aggregate.finiteChoicesMap (fun i:Fin (premises s r.val).length=>
      Aggregate.derivationChoices (formation g) b n ((premises s r.val).get i))
    (fun _ d=>treeTerm d.tree)
  have E : List.ofFn (fun i:Fin (premises s r.val).length=>
      ((Aggregate.derivationChoices (formation g) b n ((premises s r.val).get i)).map
        (fun d=>treeTerm d.tree))) =
      (premises s r.val).map (fun q=>(Aggregate.derivationChoices (formation g) b n q).map (fun d=>treeTerm d.tree)) := by
    rw [List.ofFn_eq_map]
    conv_rhs => rw [←List.map_get_finRange (premises s r.val),List.map_map]
    rfl
  rw [←E,←H,List.map_map]
  apply List.map_congr_left
  intro a _
  exact (sourceAssembleExact s r.val (fun i=>treeTerm (a i).tree)).symm

theorem combineTermsExact {g : Nat} (b n : Nat) (s : Signature) (rs : List (Rule g s)) :
    combineTerms s (rs.map Subtype.val)
      (rs.flatMap fun r=>(premises s r.val).map (derivTerms g b n)) =
    rs.flatMap (fun r=>(Aggregate.finiteChoices (fun i:Fin (premises s r.val).length=>
      Aggregate.derivationChoices (formation g) b n ((premises s r.val).get i))).map
      (fun a=>assemble s r.val (fun i=>treeTerm (a i).tree))) := by
  induction rs with
  | nil=>rfl
  | cons r rs ih=>
    simp only [List.map_cons,List.flatMap_cons,combineTerms]
    have he : (premises s r.val).length = ((premises s r.val).map (derivTerms g b n)).length := by simp
    rw [List.take_left' he.symm,List.drop_left' he.symm,ih,deriveTermRule]

theorem termRosterExact (g b n : Nat) (s : Signature) : termRoster g b n s=derivTerms g b n s := by
  induction n generalizing s with
  | zero=>rfl
  | succ n ih=>
    unfold termRoster
    rw [FiniteBranchingFold.evaluate]
    change termRosterStep (g,b,s) ((dependencies (g,b,s)).map (fun i=>termRoster i.1 i.2.1 n i.2.2)) = _
    unfold termRosterStep dependencies roster
    have E : ((alternatives g b s).map Subtype.val |>.flatMap fun r=>(premises s r).map fun q=>(g,b,q)).map
      (fun i=>termRoster i.1 i.2.1 n i.2.2) =
      (alternatives g b s).flatMap (fun r=>(premises s r.val).map (derivTerms g b n)) := by
      simp only [List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def]
      congr 1
      funext r
      apply List.map_congr_left
      intro q _
      exact ih q
    rw [E,combineTermsExact]
    unfold derivTerms
    rw [Aggregate.derivationChoices]
    simp only [List.map_flatMap,List.map_map,Function.comp_def]
    conv_lhs => rw [←List.map_get_finRange (alternatives g b s),List.flatMap_map]
    rfl

#print axioms sourceAssembleExact
#print axioms sourceAssemblePrim
#print axioms termRosterExact
end NativeLongAsk.OrderSemantic.ErasedSynthesis

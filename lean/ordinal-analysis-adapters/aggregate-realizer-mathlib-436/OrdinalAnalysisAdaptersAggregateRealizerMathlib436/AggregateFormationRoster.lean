import OrdinalAnalysisAdaptersAggregateRealizerMathlib436.AggregateFormationChecks

/-! Computable enumeration of exactly the original formation roster,
with its order and repeated alternatives retained. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false
namespace NativeLongAsk.OrderSemantic.ErasedSynthesis
open NativeLongAsk OrderFormation
open NativeQuery.NativeSyntaxPrimcodable
open scoped NativeQuery.NativeSyntaxPrimcodable

def lamAlternative (t : Ty) : List Shape :=
  if (fields t).1=1 then [.lam (fields t).2.2.2.1 (fields t).2.2.2.2] else []
def genAlternative (t : Ty) : List Shape :=
  if (fields t).1=2 then [.gen (fields t).2.2.1 (fields t).2.2.2.2] else []

theorem lamAlternativeExact (t : Ty) :
    lamAlternative t=(match t with | .arr a b=>[.lam a b] | _=>[]) := by cases t <;> rfl
theorem genAlternativeExact (t : Ty) :
    genAlternative t=(match t with | .all k b=>[.gen k b] | _=>[]) := by cases t <;> rfl

theorem lamAlternativePrim : Primrec lamAlternative := by
  unfold lamAlternative
  have h := fieldsPrim
  exact Primrec.ite (Primrec.eq.comp (Primrec.fst.comp h) (Primrec.const 1))
    (oneListPrim.comp (shapeLamPrim.comp
      ((Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).comp h)
      ((Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).comp h)))
    (Primrec.const [])
theorem genAlternativePrim : Primrec genAlternative := by
  unfold genAlternative
  have h := fieldsPrim
  exact Primrec.ite (Primrec.eq.comp (Primrec.fst.comp h) (Primrec.const 2))
    (oneListPrim.comp (shapeGenPrim.comp
      ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).comp h)
      ((Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))).comp h)))
    (Primrec.const [])

def pool (p : Input) : List Ty := types p.1 p.2.1 p.2.1
theorem poolPrim : Primrec pool :=
  typesPrim.comp (Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair (Primrec.fst.comp Primrec.snd)))

def rawRoster (p : Input) : List Shape :=
  let s:=p.2.2
  let t:=pool p
  let ks:=(List.range (p.1+1)).map levelKind
  (List.range s.context.length).map Shape.var ++ lamAlternative s.result ++
    t.map Shape.app ++ genAlternative s.result ++
    (ks.flatMap fun k=>t.flatMap fun b=>t.map fun a=>Shape.spec k b a) ++ t.map Shape.conv

theorem rawRosterExact (p : Input) :
    rawRoster p=rawAlternatives p.1 p.2.1 p.2.2 := by
  simp only [rawRoster,rawAlternatives,pool,lamAlternativeExact,genAlternativeExact]
  rfl

theorem rawRosterPrim : Primrec rawRoster := by
  have C := signatureContextPrim.comp (Primrec.snd.comp Primrec.snd : Primrec (fun x:Input=>x.2.2))
  have R := signatureResultPrim.comp (Primrec.snd.comp Primrec.snd : Primrec (fun x:Input=>x.2.2))
  have vars := Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp C)) (shapeVarPrim.comp Primrec.snd).to₂
  have apps := Primrec.list_map poolPrim (shapeAppPrim.comp Primrec.snd).to₂
  have convs := Primrec.list_map poolPrim (shapeConvPrim.comp Primrec.snd).to₂
  have ks : Primrec (fun p : Input=>(List.range (p.1+1)).map levelKind) :=
    Primrec.list_map (Primrec.list_range.comp (Primrec.succ.comp Primrec.fst)) (levelKindPR.comp Primrec.snd).to₂
  have specs : Primrec (fun p : Input=>((List.range (p.1+1)).map levelKind).flatMap
      fun k=>(pool p).flatMap fun b=>(pool p).map fun a=>Shape.spec k b a) :=
    Primrec.list_flatMap ks
      (Primrec.list_flatMap (poolPrim.comp Primrec.fst)
        (Primrec.list_map (poolPrim.comp (Primrec.fst.comp Primrec.fst))
          (shapeSpecPrim.comp ((Primrec.snd.comp (Primrec.fst.comp Primrec.fst)).pair
            ((Primrec.snd.comp Primrec.fst).pair Primrec.snd))).to₂).to₂).to₂
  exact Primrec.list_append.comp (Primrec.list_append.comp (Primrec.list_append.comp
    (Primrec.list_append.comp (Primrec.list_append.comp vars (lamAlternativePrim.comp R)) apps)
    (genAlternativePrim.comp R)) specs) convs

theorem fitsComputable : Computable (fun p : Input=>fits p.1 p.2.1 p.2.2) := by
  unfold fits
  have C := signatureContextPrim.comp (Primrec.snd.comp Primrec.snd : Primrec (fun x:Input=>x.2.2))
  have D := signatureKindsPrim.comp (Primrec.snd.comp Primrec.snd : Primrec (fun x:Input=>x.2.2))
  have R := signatureResultPrim.comp (Primrec.snd.comp Primrec.snd : Primrec (fun x:Input=>x.2.2))
  have b : Primrec (fun p:Input=>p.2.1) := Primrec.fst.comp Primrec.snd
  have ok : Computable (fun p:Input=>signatureOK p.1 p.2.2) := signatureOKComputable.comp Computable.fst (Computable.snd.comp Computable.snd)
  have lenC := (Primrec.nat_le.comp (Primrec.list_length.comp C) b).decide.to_comp
  have lenD := (Primrec.nat_le.comp (Primrec.list_length.comp D) b).decide.to_comp
  have all := (Primrec.list_all C (containsPrim.comp (poolPrim.comp Primrec.fst) Primrec.snd).to₂).to_comp
  have r := (containsPrim.comp poolPrim R).to_comp
  exact Primrec.and.to_comp.comp (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp
    (Primrec.and.to_comp.comp ok lenC) lenD) all) r

private theorem filterComputable {A B : Type} [Primcodable A] [Primcodable B]
    {f : A→List B} {p : A→B→Bool} (hf : Computable f) (hp : Computable₂ p) :
    Computable (fun a=>(f a).filter (p a)) := by
  have H : Computable (fun a=>(f a).foldl (fun ys x=>bif p a x then ys++[x] else ys) ([] : List B)) :=
    Computable.listFoldl f _ _ hf (Computable.const [])
      (Computable.cond (hp.comp Computable.fst (Computable.snd.comp Computable.snd))
        (Primrec.list_append.to_comp.comp (Computable.fst.comp Computable.snd)
          (oneListPrim.to_comp.comp (Computable.snd.comp Computable.snd)))
        (Computable.fst.comp Computable.snd))
  apply H.of_eq
  intro a
  have eq : ∀ (l : List B) (ys : List B),
      l.foldl (fun ys x=>bif p a x then ys++[x] else ys) ys=ys++l.filter (p a) := by
    intro l
    induction l with
    | nil=>intro ys; simp
    | cons x xs ih=>
      intro ys
      rw [List.foldl_cons,ih]
      cases h:p a x <;> simp [h,Bool.cond_eq_ite]
  simpa using eq (f a) []

def checkedRoster (p : Input) : List Shape :=
  if fits p.1 p.2.1 p.2.2 then
    (rawRoster p).filter (ruleCheck p.1 p.2.2)
  else []

theorem checkedRosterExact (p : Input) :
    checkedRoster p=roster p.1 p.2.1 p.2.2 := by
  unfold checkedRoster roster alternatives
  rw [rawRosterExact]
  split
  · induction rawAlternatives p.1 p.2.1 p.2.2 with
    | nil=>rfl
    | cons r rs ih=>
      by_cases h:ruleCheck p.1 p.2.2 r=true <;> simp [List.filter_cons,List.filterMap_cons,h,ih]
  · simp

attribute [local irreducible] fits rawRoster ruleCheck premises

attribute [local irreducible] roster checkedRoster

def ruleQuery (p : Input×Shape) : Nat×Signature×Shape :=
  (p.1.1,p.1.2.2,p.2)

theorem ruleQueryPrim : Primrec ruleQuery :=
  (Primrec.fst.comp Primrec.fst).pair
    ((Primrec.snd.comp (Primrec.snd.comp Primrec.fst)).pair Primrec.snd)

set_option backward.isDefEq.respectTransparency true in
theorem ruleQueryComputable :
    Computable (fun p=>ruleCheck (ruleQuery p).1 (ruleQuery p).2.1 (ruleQuery p).2.2) :=
  ruleCheckComputable.comp ruleQueryPrim.to_comp

theorem rosterRuleGuardComputable :
    Computable₂ (fun (p:Input) r=>ruleCheck p.1 p.2.2 r) :=
  ruleQueryComputable.of_eq fun _=>rfl


theorem checkedRosterComputable : Computable checkedRoster := by
  have Hf : Computable (fun p : Input=>(rawRoster p).filter (ruleCheck p.1 p.2.2)) :=
    filterComputable rawRosterPrim.to_comp rosterRuleGuardComputable
  have H := Computable.cond fitsComputable Hf (Computable.const ([] : List Shape))
  apply H.of_eq
  intro p
  unfold checkedRoster
  rw [Bool.cond_eq_ite]

theorem rosterComputable : Computable (fun p : Input=>roster p.1 p.2.1 p.2.2) :=
  checkedRosterComputable.of_eq checkedRosterExact

theorem dependenciesComputable : Computable dependencies := by
  unfold dependencies
  exact FiniteBranchingFold.flatMapComputable _ _ rosterComputable
    (FiniteBranchingFold.mapComputable
      (fun p : Input×Shape=>premises p.1.2.2 p.2)
      (fun p s=>(p.1.1,p.1.2.1,s))
      (premisesComputable.comp (Computable.snd.comp (Computable.snd.comp Computable.fst)) Computable.snd)
      ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
        ((Computable.fst.comp (Computable.snd.comp (Computable.fst.comp Computable.fst))).pair Computable.snd))).to₂

#print axioms dependenciesComputable
end NativeLongAsk.OrderSemantic.ErasedSynthesis

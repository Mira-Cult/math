import ParameterFreeReadersCoding.GroupedLeastProof
import ParameterFreeReaders.BuchholzIDSourceRowReplace
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open PRSource (GraphParity)
open _root_.ParameterFreeReaders.Buchholz.ID.ND (relAt relationOperator relationPersistent relationFailure accessibilityOperatorAt)

def groupedPhi (lev : Nat→Nat) : Nat→Formula
  | 0=>.row 0 (.var 0) true
  | i+1=>taggedMember (max 1 (lev (i+1))) (i+1) (.var 0)

theorem groupedPhiUnary (lev : Nat→Nat) : ∀ i,∀ n∈(groupedPhi lev i).free,n=0 := by
  intro i n hn
  cases i with
  | zero=>simpa [groupedPhi,Formula.free,NTerm.free] using hn
  | succ i=>exact taggedMemberUnary _ _ _ hn

theorem groupedPhiOthers (lev : Nat→Nat) (i : Nat) (hi : i≠0) (G : Formula) :
    (groupedPhi lev i).replace 0 G=groupedPhi lev i := by
  cases i with
  | zero=>contradiction
  | succ i=>
    simp [groupedPhi,taggedMember,tagGraph,PRSource.graphAtom,Formula.replace,
      Formula.neg,show max 1 (lev (i+1))≠0 by omega]

theorem groupedMapHistory (lev : Nat→Nat) : (accessibilityOperatorAt 0 0).mapRows (groupedPhi lev)=accessibilityOperatorAt 0 0 := rfl

/-- The exact finite old operator bank, with each binary predecessor
relation and its strictly lower interpreted row dependencies. -/
structure GroupPlan (B : Bank) (h : Nat) where
  edge : Nat→Formula
  level : Nat→Nat
  base : B.operator 0=accessibilityOperatorAt 0 0
  nonempty : 0<B.operators.length
  bounds : ∀ i,0<i→i<B.operators.length → 0<level i ∧ level i≤h
  edgeExact : ∀ i,0<i→i<B.operators.length → B.operator i=relationOperator i (edge i)
  edgeScope : ∀ i,0<i→i<B.operators.length → ∀ n∈(edge i).free,n<2
  edgeLower : ∀ i,0<i→i<B.operators.length → (edge i).lower i
  mappedLower : ∀ i,0<i→i<B.operators.length → ((edge i).mapRows (groupedPhi level)).lower (level i)

def GroupPlan.components {B h} (plan : GroupPlan B h) (level : Nat) : List (Nat×Formula) :=
  ((List.range B.operators.length).filter (fun i=>decide (0<i ∧ plan.level i=level))).map
    (fun i=>(i,(plan.edge i).mapRows (groupedPhi plan.level)))

theorem GroupPlan.componentMember {B h} (plan : GroupPlan B h) (level i : Nat)
    (R : Formula) (hm : (i,R)∈plan.components level) :
    0<i ∧ i<B.operators.length ∧ plan.level i=level ∧ R=(plan.edge i).mapRows (groupedPhi plan.level) := by
  obtain ⟨j,hj,he⟩:=List.mem_map.mp hm
  have e : j=i:=congrArg Prod.fst he
  subst j
  have hF:=List.mem_filter.mp hj
  have hL:=List.mem_range.mp hF.1
  have hI : 0<i ∧ plan.level i=level:=of_decide_eq_true hF.2
  exact ⟨hI.1,hL,hI.2,(congrArg Prod.snd he).symm⟩

theorem GroupPlan.componentIn {B h} (plan : GroupPlan B h) (i : Nat)
    (hi : 0<i) (hL : i<B.operators.length) :
    (i,(plan.edge i).mapRows (groupedPhi plan.level))∈plan.components (plan.level i) :=
  List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_range.mpr hL,by simp [hi]⟩,rfl⟩

theorem GroupPlan.componentsScope {B h} (plan : GroupPlan B h) (level : Nat) :
    EdgeScope (plan.components level) := by
  intro c hc n hn
  obtain he:=plan.componentMember level c.1 c.2 hc
  rw [he.2.2.2] at hn
  exact plan.edgeScope c.1 he.1 he.2.1 _ (Formula.mapRowsFree _ (groupedPhiUnary _) _ hn)

theorem GroupPlan.componentsLower {B h} (plan : GroupPlan B h) (level : Nat) :
    ∀ c∈plan.components level,c.2.lower level := by
  intro c hc
  obtain he:=plan.componentMember level c.1 c.2 hc
  rw [he.2.2.2,←he.2.2.1]
  exact plan.mappedLower _ he.1 he.2.1

def GroupPlan.operators {B h} (plan : GroupPlan B h) (eq : Nat) : List Formula :=
  List.ofFn (fun j : Fin (h+1)=> if j.val=0 then accessibilityOperatorAt 0 0
    else groupOperator eq j.val (plan.components j.val))

def GroupPlan.bank {B h} (plan : GroupPlan B h) (eq : Nat) : Bank where
  operators:=plan.operators eq
  positive:=by
    intro i F hi
    have hi':i<h+1:=by simpa [GroupPlan.operators] using List.getElem?_eq_some_iff.mp hi |>.1
    have he : F=if i=0 then accessibilityOperatorAt 0 0 else groupOperator eq i (plan.components i) := by
      have hget := List.getElem?_eq_some_iff.mp hi |>.2
      have he := List.getElem_ofFn (f:=fun j : Fin (h+1)=>
        if j.val=0 then accessibilityOperatorAt 0 0 else groupOperator eq j.val (plan.components j.val))
        (show i<(List.ofFn _).length from by simpa using hi')
      exact hget.symm.trans he
    by_cases h0:i=0
    · subst i; simp only [ite_true] at he; subst F
      simp [accessibilityOperatorAt,Formula.pos]
    · rw [he,ite_eq_right h0]
      exact groupOperatorPos _ _ _ (plan.componentsLower i)

theorem GroupPlan.bankLength {B h} (plan : GroupPlan B h) (eq : Nat) :
    (plan.bank eq).operators.length=h+1 := by simp [GroupPlan.bank,GroupPlan.operators]

theorem GroupPlan.bankOperator {B h} (plan : GroupPlan B h) (eq i : Nat) (hi:i<h+1) :
    (plan.bank eq).operator i=
      if i=0 then accessibilityOperatorAt 0 0 else groupOperator eq i (plan.components i) := by
  unfold Bank.operator GroupPlan.bank GroupPlan.operators
  rw [List.getElem?_ofFn]
  simp [hi]

theorem GroupPlan.bankScoped {B h} (plan : GroupPlan B h) (eq : Nat) :
    (plan.bank eq).scoped := by
  intro i A ha
  have hi : i<(plan.bank eq).operators.length:=List.getElem?_eq_some_iff.mp ha |>.1
  have hi':i<h+1:=by simpa [plan.bankLength] using hi
  have he : A=(plan.bank eq).operator i := by simp [Bank.operator,ha]
  rw [plan.bankOperator eq i hi'] at he
  by_cases h0:i=0
  · subst i; simp only [ite_true] at he; subst A
    simp [accessibilityOperatorAt,Formula.free,NTerm.free,bindFree]
  · rw [he,ite_eq_right h0]
    intro n hn
    unfold groupOperator relationOperator at hn
    simp only [Formula.free,Formula.free_neg,NTerm.free,mem_bindFree,List.mem_append,List.mem_singleton] at hn
    rcases hn with hn|hn
    · have hh:=groupEdgeScope eq (plan.components i) (plan.componentsScope i) _ hn
      omega
    · omega

#print axioms GroupPlan.bankScoped
end ParameterFreeReaders.Buchholz.ID.Candidates

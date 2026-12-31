import FiniteOrderCollapsing.Lazy.CostOuterOrder
set_option autoImplicit false
namespace FiniteTrace.LazyFlat
open StructuralMajorant OrdinalAnalysis
universe u
noncomputable section
open scoped Classical

/-- The endpoint is the final singleton of a cost block. -/
def topLT {α : Type u} (r : α→α→Prop) : Option α→Option α→Prop
  | some x,some y=>r x y
  | some _,none=>True
  | none,_=>False

theorem topLT_wf {α : Type u} {r : α→α→Prop} (h : WellFounded r) :
    WellFounded (topLT r) := by
  have acc (a : α) (ha : Acc r a) : Acc (topLT r) (some a) := by
    induction ha with
    | intro a _ ih =>
      constructor
      intro b hb
      cases b with
      | none=>contradiction
      | some b=>exact ih b hb
  constructor
  intro a
  cases a with
  | some a=>exact acc a (h.apply a)
  | none=>
    constructor
    intro b hb
    cases b with
    | none=>contradiction
    | some b=>exact acc b (h.apply b)

abbrev AdmittedOperator (g : Nat) := {e : OperatorCertificate.Cert // OperatorCertificate.admitted g (certWeight e) e=true}

def GradePosition (A : RelationalOrder.{u}) (g : Nat) :=
  PSigma fun e : AdmittedOperator g => Option (SupportedRawPosition A (.root (emit (OperatorCertificate.source e.val))))

def gradeLT {A : RelationalOrder.{u}} {g : Nat} (p q : GradePosition A g) : Prop :=
  PSigma.Lex (InvImage operatorLT Subtype.val)
    (fun e=>topLT (fun p q : SupportedRawPosition A (.root (emit (OperatorCertificate.source e.val)))=>p.lt q)) p q

theorem gradeLT_wf (A : RelationalOrder.{u}) (hA : WellFounded A.lt) (g : Nat) :
    WellFounded (gradeLT (A:=A) (g:=g)) := by
  exact (PSigma.lex ⟨_,InvImage.wf Subtype.val operatorLT_wf⟩
    (fun e=>⟨_,topLT_wf (admittedRawPositionWF A hA e.property)⟩)).wf

def GradePosition.label {A : RelationalOrder.{u}} {g : Nat} (p : GradePosition A g) : Label :=
  match p.2 with
  | none=>.endpoint p.1.val
  | some v=>.position ⟨p.1.val,v.path,v.terminal⟩

theorem GradePosition.operatorLabel {A : RelationalOrder.{u}} {g : Nat} (p : GradePosition A g) :
    operator p.label=p.1.val := by
  rcases p with ⟨e,p⟩
  cases p <;> rfl

theorem GradePosition.weightLabel {A : RelationalOrder.{u}} {g : Nat} (p : GradePosition A g) :
    weight p.label=certWeight p.1.val := by
  unfold weight certWeight
  rw [p.operatorLabel]

def GradePosition.cross {A : RelationalOrder.{u}} {g : Nat} (p q : GradePosition A g) :
    Nat→Nat→Ordering :=
  match p.2,q.2 with
  | some a,some b=>supportCompare a.support b.support
  | _,_=>fun _ _=>.eq

def actualGradeLT {A : RelationalOrder.{u}} {g : Nat} (p q : GradePosition A g) : Prop :=
  cmp p.label q.label (p.cross q)=.lt

theorem actualGradeStrict {A : RelationalOrder.{u}} {g : Nat} {p q : GradePosition A g}
    (h : actualGradeLT p q) : gradeLT p q := by
  unfold actualGradeLT cmp at h
  rw [p.weightLabel,q.weightLabel,p.operatorLabel,q.operatorLabel] at h
  rcases Nat.lt_trichotomy (certWeight p.1.val) (certWeight q.1.val) with w|w|w
  · exact PSigma.Lex.left _ _ (Or.inl w)
  · rw [w,StagedBH.natCmp_same] at h
    cases e : pathCmp (OperatorCertificate.tokens p.1.val) (OperatorCertificate.tokens q.1.val) with
    | lt=>exact PSigma.Lex.left _ _ (Or.inr ⟨w,e⟩)
    | gt=>simp [e] at h
    | eq=>
      have he:=OperatorCertificate.tokensInjective ((pathCmpEq _ _).mp e)
      have he' : p.1=q.1:=Subtype.ext he
      rcases p with ⟨ep,p⟩
      rcases q with ⟨eq,q⟩
      change ep=eq at he'
      subst eq
      have hs : pathCmp (OperatorCertificate.tokens ep.val) (OperatorCertificate.tokens ep.val)=.eq :=
        (pathCmpEq _ _).mpr rfl
      simp only [hs] at h
      change gradeLT ⟨ep,p⟩ ⟨ep,q⟩
      apply PSigma.Lex.right
      cases p <;> cases q <;> simp [GradePosition.label,GradePosition.cross,topLT,SupportedRawPosition.lt] at h ⊢
      exact h
  · rw [StagedBH.natCmp_gt w] at h
    contradiction

theorem actualGradeWF (A : RelationalOrder.{u}) (hA : WellFounded A.lt) (g : Nat) :
    WellFounded (actualGradeLT (A:=A) (g:=g)) :=
  Subrelation.wf actualGradeStrict (gradeLT_wf A hA g)

#print axioms actualGradeStrict
#print axioms actualGradeWF
end
end FiniteTrace.LazyFlat

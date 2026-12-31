import FiniteOrderCollapsing.Lazy.CostCut
set_option autoImplicit false
namespace FiniteTrace.LazyFlat
open StructuralMajorant OrdinalAnalysis
universe u
noncomputable section

/-- Add one dummy greatest point solely to make invalid/out-of-range
indices total. No valid incidence ever reads this point. This
also represents empty supports in the empty input order. -/
def supportOrder (A : RelationalOrder.{u}) : RelationalOrder.{u} where
  Carrier:=Option A.Carrier
  lt:=topLT A.lt
  irrefl:=by
    intro a h
    cases a with
    | none=>exact h
    | some a=>exact A.irrefl _ h
  trans:=by
    intro a b c h k
    cases a <;> cases b <;> cases c <;> simp [topLT] at h k ⊢
    exact A.trans _ _ _ h k
  total:=by
    intro a b
    cases a <;> cases b <;> simp [topLT]
    exact A.total _ _

def listSupport {A : RelationalOrder.{u}} (xs : List A.Carrier) (h : xs.Pairwise A.lt) :
    SupportAssignment (supportOrder A) xs.length where
  value i := xs[i]?
  strict i j hi hj hij := by
    change topLT A.lt xs[i]? xs[j]?
    rw [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj]
    exact (List.pairwise_iff_getElem.mp h) i j hi hj hij

/-- A label accepted by precisely the current LazyFlat legality test,
with its finite support instantiated in the given linear order.
Unlike the preceding convenient total-assignment grammar, this
covers the empty order and enforces exact support coverage. -/
structure CanonicalLabel (A : RelationalOrder.{u}) (g : Nat) where
  label : Label
  support : List A.Carrier
  increasing : support.Pairwise A.lt
  legalLabel : legal g 0 label support.length=true

def CanonicalLabel.toGrade {A : RelationalOrder.{u}} {g : Nat} (p : CanonicalLabel A g) :
    GradePosition (supportOrder A) g := by
  rcases p with ⟨l,xs,hxs,h⟩
  cases l with
  | endpoint e =>
    simp only [legal,Bool.and_eq_true] at h
    exact ⟨⟨e,OperatorCertificate.admittedLater h.1 (Nat.min_le_left _ _) (Nat.le_refl _)⟩,none⟩
  | position t =>
    simp only [legal,Bool.and_eq_true] at h
    exact ⟨⟨t.operator,OperatorCertificate.admittedLater h.1.1 (Nat.min_le_left _ _) (Nat.le_refl _)⟩,
      some ⟨xs.length,listSupport xs hxs,t.path,t.last,h.1.2⟩⟩

theorem CanonicalLabel.toGrade_label {A : RelationalOrder.{u}} {g : Nat} (p : CanonicalLabel A g) :
    p.toGrade.label=p.label := by
  rcases p with ⟨l,xs,hxs,h⟩
  cases l <;> rfl

def CanonicalLabel.cross {A : RelationalOrder.{u}} {g : Nat} (p q : CanonicalLabel A g) : Nat→Nat→Ordering :=
  supportCompare (listSupport p.support p.increasing) (listSupport q.support q.increasing)

/-- Exact equality with the original weighted label comparator. None
of the arbitrary total-assignment padding values can affect a legal
label comparison. -/
theorem CanonicalLabel.toGrade_cmp {A : RelationalOrder.{u}} {g : Nat} (p q : CanonicalLabel A g) :
    cmp p.toGrade.label q.toGrade.label (p.toGrade.cross q.toGrade)=cmp p.label q.label (p.cross q) := by
  rcases p with ⟨l,xs,hxs,h⟩
  rcases q with ⟨k,ys,hys,j⟩
  cases l <;> cases k <;> rfl

def canonicalLT {A : RelationalOrder.{u}} {g : Nat} (p q : CanonicalLabel A g) : Prop :=
  cmp p.label q.label (p.cross q)=.lt

theorem canonicalWF (A : RelationalOrder.{u}) (hA : WellFounded A.lt) (g : Nat) :
    WellFounded (canonicalLT (A:=A) (g:=g)) := by
  apply Subrelation.wf (r:=InvImage actualGradeLT CanonicalLabel.toGrade) ?_
    (InvImage.wf _ (actualGradeWF (supportOrder A) (topLT_wf hA) g))
  intro p q h
  change actualGradeLT p.toGrade q.toGrade
  unfold actualGradeLT canonicalLT at *
  rwa [CanonicalLabel.toGrade_cmp]

def CanonicalFull (A : RelationalOrder.{u}) (g : Nat) := Sum Nat (CanonicalLabel A g)
def canonicalFullLT {A : RelationalOrder.{u}} {g : Nat} : CanonicalFull A g→CanonicalFull A g→Prop
  | .inl a,.inl b=>a<b
  | .inl _,.inr _=>True
  | .inr _,.inl _=>False
  | .inr a,.inr b=>canonicalLT a b

def canonicalMap {A : RelationalOrder.{u}} {g : Nat} :
    CanonicalFull A g→Sum Nat (GradePosition (supportOrder A) g)
  | .inl n=>.inl n
  | .inr p=>.inr p.toGrade

theorem canonicalFullWF (A : RelationalOrder.{u}) (hA : WellFounded A.lt) (g : Nat) :
    WellFounded (canonicalFullLT (A:=A) (g:=g)) := by
  apply Subrelation.wf (r:=InvImage fullCostLT canonicalMap) ?_
    (InvImage.wf _ (fullCostWF (supportOrder A) (topLT_wf hA) g))
  intro p q h
  cases p <;> cases q
  · exact h
  · exact h
  · exact h
  · change actualGradeLT _ _
    unfold actualGradeLT canonicalFullLT canonicalLT at *
    rwa [CanonicalLabel.toGrade_cmp]

def canonicalCut {A : RelationalOrder.{u}} {g : Nat} (N : Nat) : CanonicalFull A g→Prop
  | .inl _=>True
  | .inr p=>weight p.label≤N

theorem canonicalFixedCutWF (A : RelationalOrder.{u}) (hA : WellFounded A.lt) (g N : Nat) :
    WellFounded (fun p q : {x : CanonicalFull A g // canonicalCut N x}=>canonicalFullLT p.val q.val) :=
  InvImage.wf Subtype.val (canonicalFullWF A hA g)

#print axioms CanonicalLabel.toGrade_cmp
#print axioms canonicalFixedCutWF
end
end FiniteTrace.LazyFlat

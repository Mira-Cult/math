import NativeKindGraphs
namespace NativeLongAsk.FinitePlan.Numeric
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.Bridge Aperture.Code Aperture.Formula
noncomputable section
variable {B : Base}

structure KindGraphFamily (B : Base) (n : Nat) where
  rel : Nat → Q B → Prop
  witness : ∀ {Y : Type} {a : Y → Assign.Map} {A : Y → Nat} {v : Y → Q B},
    Rich a → Atom a (kindSort n) A → Aperture.Names.Mixed.Numerics.Term a v →
      Form B.table a (fun y => rel (A y) (v y))

def kindGraphEntry (n : Nat) (R : KindGraphFamily B n) (z : Nat) :=
  ∃ A : Nat, kindValid B n A ∧ ∃ v : Q B, ClosedValue v ∧ R.rel A v ∧ tagV n A v z

theorem witnessKindGraphEntry (n : Nat) (h : Admitted B n) (R : KindGraphFamily B n)
    {Y : Type} {a : Y → Assign.Map} {z : Y → Nat} (rich : Rich a)
    (tz : Atom a (kindSort n) z) : Form B.table a (fun y => kindGraphEntry n R (z y)) := by
  apply Form.some (s:=kindSort n) h
  apply Form.conj
  · exact witnessKindValid n h (fun t n => (rich t n).old) (.fresh _ _)
  · apply someQ
    exact Form.conj (witnessClosedValue (fun t n => (rich t n).old.old) (Aperture.Names.Mixed.Numerics.Term.here B _))
      (Form.conj (R.witness (fun t n => (rich t n).old.old) (Atom.fresh (kindSort n) a).old
          (Aperture.Names.Mixed.Numerics.Term.here B _))
        (witnessTagV n h (fun t n => (rich t n).old.old) (Atom.fresh (kindSort n) a).old
          (Aperture.Names.Mixed.Numerics.Term.here B _) tz.old.old))

theorem kindGraphRelCongr (n : Nat) (h : Admitted B n) (R : KindGraphFamily B n)
    (A A' : Nat) (v : Q B) (ha : Same B.table (kindSort n) A A') :
    R.rel A v ↔ R.rel A' v := by
  have p : Test B.table (kindSort n) (fun t => R.rel t v) :=
    R.witness (root.next _) (.fresh _ _) (Aperture.Names.Mixed.Numerics.Term.fixed (root.next _) v)
  exact ⟨Test.subst h p ha,Test.subst h p (Same.symm h ha)⟩

theorem kindGraphExists (n : Nat) (h : Admitted B (n+1)) (R : KindGraphFamily B n) :
    ∃ F : Nat, kindValid B (n+1) F ∧
      ∀ A : Nat, kindValid B n A → ∀ v : Q B, kindLookup n F A v ↔ ClosedValue v ∧ R.rel A v := by
  have hp : Test B.table (kindSort n) (kindGraphEntry n R) :=
    witnessKindGraphEntry n (admittedPrev n h) R (root.next _) (.fresh _ _)
  obtain ⟨F,hF⟩ := hp.comprehension (admittedMember n h)
  refine ⟨F,?_,?_⟩
  · intro z hz
    obtain ⟨A,hA,v,hv,_,ht⟩ := (hF z).mp hz
    exact ⟨A,hA,v,hv,ht⟩
  · intro A hA v
    constructor
    · rintro ⟨z,hz,ht⟩
      obtain ⟨A',hA',w,hw,hr,ht'⟩ := (hF z).mp hz
      have he := Tag.inj B.enough (admittedPrev n h) ht' ht
      have eq : w=v := by simpa only [lit_raw] using (lit_eq.mpr he.2)
      subst w
      exact ⟨hw,(kindGraphRelCongr n (admittedPrev n h) R _ _ _ he.1).mp hr⟩
    · intro ⟨hv,hr⟩
      obtain ⟨z,ht⟩ := tagVExists n (admittedPrev n h) A v
      exact ⟨z,(hF z).mpr ⟨A,hA,v,hv,hr,ht⟩,ht⟩

theorem kindApplyExists (n : Nat) (h : Admitted B (n+1)) (F A : Nat)
    (hF : kindValid B (n+1) F) :
    ∃ D : Nat, ClosedCandidate (B:=B) D ∧ ∀ v : Q B, setMem B D v ↔ kindLookup n F A v := by
  have hp : Predicate B (kindLookup n F A) :=
    witnessKindLookup n h (root.next _) (Atom.fixed (kindSort (n+1)) F).old
      (Atom.fixed (kindSort n) A).old (Aperture.Names.Mixed.Numerics.Term.here B _)
  obtain ⟨D,hD⟩ := hp.comprehension B.enough
  have he (v : Q B) : setMem B D v ↔ kindLookup n F A v := by
    unfold setMem; simpa only [lit_raw] using hD (raw v)
  exact ⟨D,fun v hv => kindLookupValue n h F A hF v ((he v).mp hv),he⟩

theorem starSameOfMem (A D : Nat) (h : ∀ v : Q B, setMem B A v ↔ setMem B D v) :
    Same B.table (kindSort 0) A D := by
  change Same B.table (.set .nat) A D
  apply sameSets B.table (by exact B.enough : SortTy.nat.level+1 < B.level)
  intro v
  have h' := h (Numerics.lit B v)
  unfold setMem at h'
  -- set membership of the canonical representative is independent of the selected name
  constructor
  · intro hv
    have hv' := Member.change B.enough (Equal.symm B.enough (raw_lit B v)) hv
    exact Member.change B.enough (raw_lit B v) (h'.mp hv')
  · intro hv
    have hv' := Member.change B.enough (Equal.symm B.enough (raw_lit B v)) hv
    exact Member.change B.enough (raw_lit B v) (h'.mpr hv')

theorem starMemReplace (A D : Nat) (h : Same B.table (kindSort 0) A D) (v : Q B) :
    setMem B A v ↔ setMem B D v :=
  ⟨Member.replace B.enough h,Member.replace B.enough (Same.symm B.enough h)⟩

#print axioms kindGraphExists
#print axioms kindApplyExists
#print axioms starSameOfMem
end
end NativeLongAsk.FinitePlan.Numeric

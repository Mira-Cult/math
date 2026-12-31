import OrdinalAnalysisAdaptersBuchholzMathlib436.ClassicalPolynomialUpper
import OrdinalAnalysisAdaptersBuchholzMathlib436.HereditaryGoodsteinCore
set_option autoImplicit false
set_option maxHeartbeats 500000
universe u
namespace OrdinalAnalysis.HereditaryGoodstein
open Ordinal ClassicalPolynomial
open scoped Ordinal

inductive A4Label {X : Type u} (r : X→X→Prop)
  | poly (l : RawLabel X)
  | sep
  | good (g : G r)

def A4Label.support {X : Type u} {r : X→X→Prop} : A4Label r→List X
  | .poly l=>l.support
  | .sep=>[]
  | .good a=>HereditaryGoodstein.support a.val
def A4Label.before {X : Type u} {r : X→X→Prop} : A4Label r→A4Label r→Prop
  | .poly a,.poly b=>a.before r b
  | .poly _,.sep | .poly _,.good _ | .sep,.good _=>True
  | .good a,.good b=>Before r a.val b.val
  | _,_=>False

def headCoeff {X : Type u} (c : X) : RawLabel X→X
  | .unaryU x | .unaryV x=>x
  | .pair x _ | .vpair x _=>x
  | _=>c
def polyTail {X : Type u} (c : X) : RawLabel X→Tree X
  | .pair _ b=>.cons (q c 3) b .nil
  | .vpair _ b=>.cons (q c 5) b .nil
  | _=>.nil
def polyMap {X : Type u} (c : X) (l : RawLabel X) : Tree X :=
  match l with
  | .z=>.nil
  | _=>.cons (q c l.tag) (headCoeff c l) (polyTail c l)

theorem polyMapShape {X : Type u} (c : X) (l : RawLabel X) (h : 0<l.tag) :
    polyMap c l=.cons (q c l.tag) (headCoeff c l) (polyTail c l) := by
  cases l <;> first | rfl | simp [RawLabel.tag] at h
theorem polyMapLegal {X : Type u} {r : X→X→Prop} (c : X) (l : RawLabel X) : Legal r (polyMap c l) := by
  cases l with
  | z=>exact .nil
  | unaryU x | unaryV x | mω | mε=>exact .cons (qLegal _ _) .nil trivial
  | pair a b=>exact .cons (qLegal _ _) (.cons (qLegal _ _) .nil trivial) (qLt c (show 3<4 from by decide))
  | vpair a b=>exact .cons (qLegal _ _) (.cons (qLegal _ _) .nil trivial) (qLt c (show 5<6 from by decide))

theorem polyMapBefore {X : Type u} {r : X→X→Prop} (c : X) {l m : RawLabel X}
    (h : l.before r m) : Before r (polyMap c l) (polyMap c m) := by
  rcases h with h|h
  · by_cases hz:0<l.tag
    · rw [polyMapShape c l hz,polyMapShape c m (hz.trans h)]
      exact .exp (qLt c h)
    · have hl:l=.z:=by cases l <;> simp [RawLabel.tag] at hz ⊢
      subst l
      rw [polyMapShape c m h]
      exact .nil _ _ _
  · cases l <;> cases m <;> simp at h
    all_goals first
      | exact .coeff h
      | rcases h with h|⟨e,h⟩
        · exact .coeff h
        · subst e;exact .tail (.coeff h)

theorem polyMapSupport {X : Type u} (c x : X) (l : RawLabel X) :
    x∈support (polyMap c l) ↔ x∈l.support ∨ 0<l.tag ∧ x=c := by
  cases l <;> simp [polyMap,headCoeff,polyTail,RawLabel.tag,RawLabel.support,support,qSupport] <;> tauto

def A4Map {X : Type u} {r : X→X→Prop} (c : X) : A4Label r→Tree X
  | .poly l=>polyMap c l
  | .sep=>q c 8
  | .good g=>powers c 9 g.val
theorem A4MapLegal {X : Type u} {r : X→X→Prop} (c : X) (l : A4Label r) : Legal r (A4Map c l) := by
  cases l with
  | poly l=>exact polyMapLegal c l
  | sep=>exact qLegal c _
  | good a=>exact powersLegal c 9 a.property

theorem polyTagLe6 {X : Type u} (l : RawLabel X) : l.tag≤6 := by cases l <;> simp [RawLabel.tag]

theorem polyBeforeSep {X : Type u} {r : X→X→Prop} (c : X) (l : RawLabel X) :
    Before r (polyMap c l) (q c 8) := by
  by_cases h:0<l.tag
  · rw [polyMapShape c l h]
    exact .exp (qLt c (show l.tag<7 from (polyTagLe6 l).trans_lt (by decide)))
  · have e:l=.z:=by cases l <;> simp [RawLabel.tag] at h ⊢
    subst l
    exact .nil _ _ _
theorem polyBeforeGood {X : Type u} {r : X→X→Prop} (c : X) (l : RawLabel X) (g : Tree X) :
    Before r (polyMap c l) (powers c 9 g) := by
  by_cases h:0<l.tag
  · rw [polyMapShape c l h]
    exact .exp (qBeforePower c (show l.tag<8 from (polyTagLe6 l).trans_lt (by decide)) g)
  · have e:l=.z:=by cases l <;> simp [RawLabel.tag] at h ⊢
    subst l
    exact .nil _ _ _
theorem sepBeforeGood {X : Type u} {r : X→X→Prop} (c : X) (g : Tree X) :
    Before r (q c 8) (powers c 9 g) := .exp (qBeforePower c (show 7<8 from by decide) g)

theorem A4MapBefore {X : Type u} {r : X→X→Prop} (c : X) {l m : A4Label r} (h : l.before m) :
    Before r (A4Map c l) (A4Map c m) := by
  cases l <;> cases m <;> simp [A4Label.before] at h
  · exact polyMapBefore c h
  · exact polyBeforeSep c _
  · exact polyBeforeGood c _ _
  · exact sepBeforeGood c _
  · exact powerMono c 9 h

def A4Nonzero {X : Type u} {r : X→X→Prop} : A4Label r→Prop
  | .poly l=>0<l.tag
  | _=>True
theorem A4MapSupport {X : Type u} {r : X→X→Prop} (c x : X) (l : A4Label r) :
    x∈support (A4Map c l) ↔ x∈l.support ∨ A4Nonzero l ∧ x=c := by
  cases l with
  | poly l=>exact polyMapSupport c x l
  | sep=>simp [A4Map,A4Label.support,A4Nonzero,qSupport]
  | good g=>simp [A4Map,A4Label.support,A4Nonzero,powersSupport]
theorem laterNonzero {X : Type u} {r : X→X→Prop} {l m : A4Label r} (h : l.before m) : A4Nonzero m := by
  cases m with
  | sep | good=>trivial
  | poly m =>
    cases l with
    | poly l =>
      change 0<m.tag
      cases m <;> simp [RawLabel.tag]
      case z=>cases l <;> simp [A4Label.before,RawLabel.before,RawLabel.tag] at h
    | sep | good=>simp [A4Label.before] at h

structure GCollapse (o : Ordinal.{u}) where
  theta : G (fun x y : Set.Iio o=>x.val<y.val)→Set.Iio o
  support_lt : ∀ l x,x∈support l.val→x.val<(theta l).val
  comparison : ∀ l m,Before (fun x y : Set.Iio o=>x.val<y.val) l.val m.val →
    (∀ x∈support l.val,x.val<(theta m).val)→(theta l).val<(theta m).val
structure A4Collapse (o : Ordinal.{u}) where
  theta : A4Label (fun x y : Set.Iio o=>x.val<y.val)→Set.Iio o
  support_lt : ∀ l x,x∈l.support→x.val<(theta l).val
  comparison : ∀ l m,l.before m →
    (∀ x∈l.support,x.val<(theta m).val)→(theta l).val<(theta m).val

def GCollapse.toA4 {o : Ordinal.{u}} (C : GCollapse o) : A4Collapse o := by
  let c:=C.theta ⟨.nil,.nil⟩
  let J (l : A4Label (fun x y : Set.Iio o=>x.val<y.val)) : G (fun x y : Set.Iio o=>x.val<y.val) :=
    ⟨A4Map c l,A4MapLegal c l⟩
  refine ⟨fun l=>C.theta (J l),?_,?_⟩
  · intro l x hx
    exact C.support_lt (J l) x ((A4MapSupport c x l).mpr (.inl hx))
  · intro l m h hs
    apply C.comparison (J l) (J m) (A4MapBefore c h)
    intro x hx
    rcases (A4MapSupport c x l).mp hx with h|⟨_,e⟩
    · exact hs x h
    · subst x
      exact C.support_lt (J m) c ((A4MapSupport c c m).mpr (.inr ⟨laterNonzero h,rfl⟩))

def A4Collapse.toG {o : Ordinal.{u}} (C : A4Collapse o) : GCollapse o where
  theta g:=C.theta (.good g)
  support_lt g x h:=C.support_lt (.good g) x h
  comparison g h e hs:=C.comparison (.good g) (.good h) e hs

theorem a4CollapseIff (o : Ordinal.{u}) : Nonempty (A4Collapse o) ↔ Nonempty (GCollapse o) :=
  ⟨fun ⟨C⟩=>⟨C.toG⟩,fun ⟨C⟩=>⟨C.toA4⟩⟩

#print axioms a4CollapseIff
end OrdinalAnalysis.HereditaryGoodstein

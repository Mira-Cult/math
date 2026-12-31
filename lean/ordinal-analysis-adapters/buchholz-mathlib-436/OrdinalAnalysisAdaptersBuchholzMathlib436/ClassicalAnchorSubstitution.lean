import OrdinalAnalysisAdaptersBuchholzMathlib436.ClassicalAnchorComparison
set_option autoImplicit false
namespace OrdinalAnalysis.ClassicalAnchors
open HereditaryGoodstein ClassicalPolynomial
universe u v
theorem beforeMapLocal {X : Type u} {Y : Type v} {r : X→X→Prop} {s : Y→Y→Prop}
    (f : X→Y) {a b : Tree X} (h : Before r a b)
    (hf : ∀ x∈support a, ∀ y∈support b, r x y→s (f x) (f y)) :
    Before s (map f a) (map f b) := by
  induction h with
  | nil=>exact .nil _ _ _
  | exp _ ih=>exact .exp (ih (fun x hx y hy=>hf x (by simp [support,hx]) y (by simp [support,hy])))
  | coeff h=>exact .coeff (hf _ (by simp [support]) _ (by simp [support]) h)
  | tail _ ih=>exact .tail (ih (fun x hx y hy=>hf x (by simp [support,hx]) y (by simp [support,hy])))

theorem legalMapLocal {X : Type u} {Y : Type v} {r : X→X→Prop} {s : Y→Y→Prop}
    (f : X→Y) {a : Tree X} (h : Legal r a)
    (hf : ∀ x∈support a, ∀ y∈support a, r x y→s (f x) (f y)) :
    Legal s (map f a) := by
  induction h with
  | nil=>exact .nil
  | @cons a t c ha ht hb ia it=>
    refine .cons (ia (fun x hx y hy=>hf x (by simp [support,hx]) y (by simp [support,hy])))
      (it (fun x hx y hy=>hf x (by simp [support,hx]) y (by simp [support,hy]))) ?_
    cases t with
    | nil=>trivial
    | cons b d u=>
      exact beforeMapLocal f hb (fun x hx y hy=>hf x (by simp [support,hx]) y (by simp [support,hy]))

def mapPoly {X : Type u} (f : Nat→X) : RawLabel Nat→RawLabel X
  | .z=>.z
  | .unaryU i=>.unaryU (f i)
  | .unaryV i=>.unaryV (f i)
  | .mω=>.mω
  | .pair i j=>.pair (f i) (f j)
  | .mε=>.mε
  | .vpair i j=>.vpair (f i) (f j)
theorem mapPolySupport {X : Type u} (f : Nat→X) (l : RawLabel Nat) :
    (mapPoly f l).support=l.support.map f := by cases l <;> rfl
theorem mapPolyTag {X : Type u} (f : Nat→X) (l : RawLabel Nat) :
    (mapPoly f l).tag=l.tag := by cases l <;> rfl

def decode {X : Type u} (r : X→X→Prop) (f : Nat→X) (a : Trace)
    (h : a.shapeCheck=true)
    (hf : ∀ i∈a.indices,∀ j∈a.indices,i<j → r (f i) (f j)) : A4Label r :=
  match a with
  | .poly l=>.poly (mapPoly f l)
  | .separator=>.sep
  | .good t=>.good ⟨map f t,legalMapLocal f ((treeCheckExact t).mp h) hf⟩

theorem decodeSupport {X : Type u} {r : X→X→Prop} (f : Nat→X) (a : Trace)
    (h : a.shapeCheck=true)
    (hf : ∀ i∈a.indices,∀ j∈a.indices,i<j → r (f i) (f j)) :
    (decode r f a h hf).support=a.indices.map f := by
  cases a with
  | poly l=>exact mapPolySupport f l
  | separator=>rfl
  | good t=>exact mapSupport f t

set_option linter.unusedSimpArgs false in
theorem decodedTraceCmp {X : Type u} (r : X→X→Prop) (f g : Nat→X)
    (a b : Trace) (ha : a.shapeCheck=true) (hb : b.shapeCheck=true)
    (hf : ∀ i∈a.indices,∀ j∈a.indices,i<j → r (f i) (f j))
    (hg : ∀ i∈b.indices,∀ j∈b.indices,i<j → r (g i) (g j))
    (cross : Nat→Nat→Ordering)
    (h : ∀ i∈a.indices,∀ j∈b.indices,
      (cross i j=.lt ↔ r (f i) (g j)) ∧ (cross i j=.eq ↔ f i=g j)) :
    (config.traceCmp a b cross=.lt ↔ (decode r f a ha hf).before (decode r g b hb hg)) ∧
    (config.traceCmp a b cross=.eq ↔ decode r f a ha hf=decode r g b hb hg) := by
  cases a <;> cases b
  all_goals simp [config,SingleBH.Config.traceCmp,Trace.weight,Trace.cmp,decode,A4Label.before,mapPolyTag,
    StagedBH.natCmp,compareOfLessAndEq]
  case poly.poly l m=>
    -- same or distinct polynomial constructors
    cases l <;> cases m <;> simp [config,SingleBH.Config.traceCmp,Trace.weight,RawLabel.tag,
      Trace.cmp,polyCmp,decode,A4Label.before,RawLabel.before,mapPoly,StagedBH.natCmp,compareOfLessAndEq] at *
    case unaryU.unaryU x y=>exact h x (by simp [Trace.indices,RawLabel.support]) y (by simp [Trace.indices,RawLabel.support])
    case unaryV.unaryV x y=>exact h x (by simp [Trace.indices,RawLabel.support]) y (by simp [Trace.indices,RawLabel.support])
    case pair.pair a b c d=>
      have h1:=h a (by simp [Trace.indices,RawLabel.support]) c (by simp [Trace.indices,RawLabel.support])
      have h2:=h b (by simp [Trace.indices,RawLabel.support]) d (by simp [Trace.indices,RawLabel.support])
      rw [←h1.1,←h1.2,←h2.1,←h2.2]
      cases cross a c <;> cases cross b d <;> simp
    case vpair.vpair a b c d=>
      have h1:=h a (by simp [Trace.indices,RawLabel.support]) c (by simp [Trace.indices,RawLabel.support])
      have h2:=h b (by simp [Trace.indices,RawLabel.support]) d (by simp [Trace.indices,RawLabel.support])
      rw [←h1.1,←h1.2,←h2.1,←h2.2]
      cases cross a c <;> cases cross b d <;> simp
  case poly.separator l=>cases l <;> simp [RawLabel.tag]
  case poly.good l t=>cases l <;> simp [RawLabel.tag]
  case separator.poly l=>cases l <;> simp [RawLabel.tag]
  case good.poly t l=>cases l <;> simp [RawLabel.tag]
  case good.good t u=>
    have H:=treeCmpCross r f g cross t u h
    simpa [config,SingleBH.Config.traceCmp,Trace.weight,Trace.cmp,decode,A4Label.before] using H

#print axioms decodeSupport
#print axioms decodedTraceCmp
end OrdinalAnalysis.ClassicalAnchors

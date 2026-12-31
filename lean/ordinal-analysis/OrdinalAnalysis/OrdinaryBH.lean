import OrdinalAnalysis.OperatorClosure
import OrdinalAnalysis.Notation
set_option autoImplicit false
namespace OrdinalAnalysis.OrdinaryBH
universe u
variable {F : OrderFunctor.{u}} (S : Capability.Operator.FiniteSupport F)

/-- A finite-supported term order carrying the ordinary BH comparison
law and an external structural size. No well-foundedness of the term
order is assumed; only proper supports have smaller size. -/
structure Syntax (A : RelationalOrder.{u}) where
  label : A.Carrier → (F.obj A).Carrier
  size : A.Carrier → Nat
  smaller : ∀ a x, x ∈ S.support A (label a) → size x < size a
  law : ∀ a b, A.lt a b ↔
    ((F.obj A).lt (label a) (label b) ∧ ∀ x, x ∈ S.support A (label a) → A.lt x b) ∨
    ∃ x, x ∈ S.support A (label b) ∧ (a=x ∨ A.lt a x)

/-- A BH collapse of a functor in a target order, with the two usual
support and comparison inequalities. -/
structure Collapse (B : RelationalOrder.{u}) where
  theta : (F.obj B).Carrier → B.Carrier
  supportBelow : ∀ a x, x ∈ S.support B a → B.lt x (theta a)
  compareBelow : ∀ a b, (F.obj B).lt a b →
    (∀ x, x ∈ S.support B a → B.lt x (theta b)) → B.lt (theta a) (theta b)

namespace Syntax
variable {S}
variable {A B : RelationalOrder.{u}} (T : Syntax S A) (C : Collapse S B)

def cut (n : Nat) := A.suborder (fun a=>T.size a<n)
def inc (n : Nat) : RelationalEmbedding (T.cut n) A := A.subembed _
def stepInc (n : Nat) : RelationalEmbedding (T.cut n) (T.cut (n+1)) where
  embed a := ⟨a.val,Nat.lt_succ_of_lt a.property⟩
  injective := fun _ _ h=>Subtype.ext (congrArg (fun z : (T.cut (n+1)).Carrier => z.val) h)
  exact := fun _ _=>Iff.rfl

theorem stepIncComp (n : Nat) :
    RelationalEmbedding.comp (T.stepInc n) (T.inc (n+1))=T.inc n :=
  RelationalEmbedding.extensional (fun _=>rfl)

theorem preExists (n : Nat) (a : (T.cut (n+1)).Carrier) :
    ∃ t, (F.map (T.inc n)).embed t=T.label a.val := by
  apply (S.range (T.inc n) _).mpr
  intro x hx
  exact ⟨⟨x,Nat.lt_of_lt_of_le (T.smaller _ _ hx) (Nat.lt_succ_iff.mp a.property)⟩,rfl⟩

noncomputable def pre (n : Nat) (a : (T.cut (n+1)).Carrier) : (F.obj (T.cut n)).Carrier :=
  Classical.choose (T.preExists n a)
theorem preExact (n : Nat) (a : (T.cut (n+1)).Carrier) :
    (F.map (T.inc n)).embed (T.pre n a)=T.label a.val :=
  Classical.choose_spec (T.preExists n a)

theorem preSupport (n : Nat) (a : (T.cut (n+1)).Carrier) (x : (T.cut n).Carrier) :
    x ∈ S.support (T.cut n) (T.pre n a) ↔ x.val ∈ S.support A (T.label a.val) := by
  rw [←T.preExact n a,S.natural]
  constructor
  · exact fun h=>⟨x,h,rfl⟩
  · rintro ⟨y,hy,e⟩
    exact (Subtype.ext e : y=x) ▸ hy

structure Stage (n : Nat) where
  embedding : RelationalEmbedding (T.cut n) B
  evaluates : ∀ (a : (T.cut n).Carrier) (arg : (F.obj (T.cut n)).Carrier),
    (F.map (T.inc n)).embed arg=T.label a.val →
    embedding.embed a=C.theta ((F.map embedding).embed arg)

def zeroStage : Stage T C 0 where
  embedding :=
    { embed := fun a=>(Nat.not_lt_zero _ a.property).elim
      injective := fun a _ _=>(Nat.not_lt_zero _ a.property).elim
      exact := fun a _=>(Nat.not_lt_zero _ a.property).elim }
  evaluates := fun a _ _=>(Nat.not_lt_zero _ a.property).elim

noncomputable def nextValue {n : Nat} (E : Stage T C n) (a : (T.cut (n+1)).Carrier) : B.Carrier :=
  C.theta ((F.map E.embedding).embed (T.pre n a))

theorem nextOld {n : Nat} (E : Stage T C n) (a : (T.cut n).Carrier) :
    T.nextValue C E (T.stepInc n |>.embed a)=E.embedding.embed a :=
  (E.evaluates a _ (T.preExact n _)).symm

theorem nextArgExact {n : Nat} (E : Stage T C n) (a b : (T.cut (n+1)).Carrier) :
    (F.obj B).lt ((F.map E.embedding).embed (T.pre n a)) ((F.map E.embedding).embed (T.pre n b)) ↔
    (F.obj A).lt (T.label a.val) (T.label b.val) := by
  rw [(F.map E.embedding).exact,←T.preExact n a,←T.preExact n b,(F.map (T.inc n)).exact]

theorem nextSupport {n : Nat} (E : Stage T C n) (a : (T.cut (n+1)).Carrier) (x : B.Carrier) :
    x ∈ S.support B ((F.map E.embedding).embed (T.pre n a)) ↔
    ∃ s : (T.cut n).Carrier, s.val ∈ S.support A (T.label a.val) ∧ E.embedding.embed s=x := by
  rw [S.natural]
  exact exists_congr (fun s=>and_congr_left fun _=>T.preSupport n a s)

theorem nextPreserves {n : Nat} (E : Stage T C n) :
    ∀ a b : (T.cut (n+1)).Carrier,A.lt a.val b.val→B.lt (T.nextValue C E a) (T.nextValue C E b) := by
  intro a b h
  generalize hm : T.size a.val+T.size b.val=m
  induction m using Nat.strongRecOn generalizing a b with
  | ind m ih =>
    rcases (T.law a.val b.val).mp h with ⟨harg,hsupp⟩|⟨s,hs,eq|lt⟩
    · apply C.compareBelow
      · exact (T.nextArgExact C E a b).mpr harg
      · intro x hx
        obtain ⟨s,hs,rfl⟩:=(T.nextSupport C E a x).mp hx
        let si:=(T.stepInc n).embed s
        rw [←T.nextOld C E s]
        have sl : T.size si.val+T.size b.val<m := by
          have e:=T.smaller a.val s.val hs
          change T.size s.val+T.size b.val<m
          omega
        exact ih _ sl si b (hsupp _ hs) rfl
    · let ss : (T.cut n).Carrier :=
        ⟨s,Nat.lt_of_lt_of_le (T.smaller _ _ hs) (Nat.lt_succ_iff.mp b.property)⟩
      have ae : a = (T.stepInc n).embed ss := Subtype.ext eq
      rw [ae,T.nextOld C E ss]
      apply C.supportBelow
      exact (T.nextSupport C E b _).mpr ⟨ss,hs,rfl⟩
    · let ss : (T.cut n).Carrier :=
        ⟨s,Nat.lt_of_lt_of_le (T.smaller _ _ hs) (Nat.lt_succ_iff.mp b.property)⟩
      let si := (T.stepInc n).embed ss
      have sl : T.size a.val+T.size si.val<m := by
        have e:=T.smaller b.val s hs
        change T.size a.val+T.size s<m
        omega
      have first := ih _ sl a si lt rfl
      have second : B.lt (E.embedding.embed ss) (T.nextValue C E b) :=
        C.supportBelow _ _ ((T.nextSupport C E b _).mpr ⟨ss,hs,rfl⟩)
      rw [T.nextOld C E ss] at first
      exact B.trans _ _ _ first second

noncomputable def nextEmbedding {n : Nat} (E : Stage T C n) :
    RelationalEmbedding (T.cut (n+1)) B where
  embed:=T.nextValue C E
  injective:=by
    intro a b e
    rcases A.total a.val b.val with h|h|h
    · exact Subtype.ext h
    · exact (B.irrefl _ (e ▸ T.nextPreserves C E a b h)).elim
    · exact (B.irrefl _ (e ▸ T.nextPreserves C E b a h)).elim
  exact:=by
    intro a b
    constructor
    · intro h
      rcases A.total a.val b.val with e|l|l
      · exact (B.irrefl _ ((Subtype.ext e : a=b) ▸ h)).elim
      · exact l
      · exact (B.irrefl _ (B.trans _ _ _ h (T.nextPreserves C E b a l))).elim
    · exact T.nextPreserves C E a b

noncomputable def nextStage {n : Nat} (E : Stage T C n) : Stage T C (n+1) where
  embedding:=T.nextEmbedding C E
  evaluates:=by
    intro a arg ha
    have eqArg : (F.map (T.stepInc n)).embed (T.pre n a)=arg := by
      apply (F.map (T.inc (n+1))).injective
      rw [←F.composition,T.stepIncComp,T.preExact,ha]
    have eqMap : RelationalEmbedding.comp (T.stepInc n) (T.nextEmbedding C E)=E.embedding :=
      RelationalEmbedding.extensional (T.nextOld C E)
    change T.nextValue C E a=C.theta ((F.map (T.nextEmbedding C E)).embed arg)
    rw [←eqArg,←F.composition,eqMap]
    rfl

noncomputable def stages : ∀ n,Stage T C n
  | 0=>T.zeroStage C
  | n+1=>T.nextStage C (stages n)

theorem stable {n m : Nat} (h : n≤m) (a : (T.cut n).Carrier) :
    (T.stages C m).embedding.embed ⟨a.val,Nat.lt_of_lt_of_le a.property h⟩ =
    (T.stages C n).embedding.embed a := by
  induction h with
  | refl=>rfl
  | @step m h ih=>
    rw [show (T.stages C (m+1)).embedding.embed ⟨a.val,Nat.lt_of_lt_of_le a.property (Nat.le.step h)⟩ =
      (T.stages C m).embedding.embed ⟨a.val,Nat.lt_of_lt_of_le a.property h⟩ from
      T.nextOld C (T.stages C m) ⟨a.val,Nat.lt_of_lt_of_le a.property h⟩]
    exact ih

noncomputable def embedValue (a : A.Carrier) : B.Carrier :=
  (T.stages C (T.size a+1)).embedding.embed ⟨a,Nat.lt_succ_self _⟩

theorem embedAt (n : Nat) (a : (T.cut n).Carrier) :
    T.embedValue C a.val=(T.stages C n).embedding.embed a := by
  unfold embedValue
  symm
  exact T.stable C (Nat.succ_le_of_lt a.property) ⟨a.val,Nat.lt_succ_self _⟩

theorem embedExact (a b : A.Carrier) :
    B.lt (T.embedValue C a) (T.embedValue C b)↔A.lt a b := by
  let n := max (T.size a+1) (T.size b+1)
  let x : (T.cut n).Carrier := ⟨a,Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_left _ _)⟩
  let y : (T.cut n).Carrier := ⟨b,Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Nat.le_max_right _ _)⟩
  rw [show T.embedValue C a=(T.stages C n).embedding.embed x from T.embedAt C n x,
    show T.embedValue C b=(T.stages C n).embedding.embed y from T.embedAt C n y,
    (T.stages C n).embedding.exact]
  rfl

noncomputable def embed : RelationalEmbedding A B where
  embed:=T.embedValue C
  exact:=T.embedExact C
  injective:=by
    intro a b h
    rcases A.total a b with e|e|e
    · exact e
    · exact (B.irrefl _ (h ▸ (T.embedExact C a b).mpr e)).elim
    · exact (B.irrefl _ (h ▸ (T.embedExact C b a).mpr e)).elim

/-- Evaluation is the original collapse applied to the relabelled
argument, rather than an order embedding assembled by choice alone. -/
theorem embedEval (a : A.Carrier) :
    (T.embed C).embed a=C.theta ((F.map (T.embed C)).embed (T.label a)) := by
  let n := T.size a
  let x : (T.cut (n+1)).Carrier := ⟨a,Nat.lt_succ_self _⟩
  have argEq : (F.map (T.inc n)).embed (T.pre n x)=T.label a :=
    T.preExact n x
  have mapEq : RelationalEmbedding.comp (T.inc n) (T.embed C)=(T.stages C n).embedding :=
    RelationalEmbedding.extensional (fun t=>T.embedAt C n t)
  rw [←argEq,←F.composition,mapEq]
  rfl

/-- Closure of a subset under all labels whose finite supports lie in
that subset. This definition is independent of the term syntax. -/
def Closed (P : B.Carrier→Prop) :=
  ∀ arg : (F.obj B).Carrier, (∀ x, x ∈ S.support B arg →P x) →P (C.theta arg)

theorem imageClosed (surj : ∀ x : (F.obj A).Carrier, ∃ a, T.label a=x) :
    Closed C (fun x=>∃ a, (T.embed C).embed a=x) := by
  intro arg supp
  obtain ⟨t,ht⟩ := (S.range (T.embed C) arg).mpr supp
  obtain ⟨a,ha⟩:=surj t
  exact ⟨a,by rw [T.embedEval C a,ha,ht]⟩

theorem imageLeast (P : B.Carrier→Prop) (hP : Closed C P) :
    ∀ a : A.Carrier,P ((T.embed C).embed a) := by
  intro a
  generalize h : T.size a=n
  induction n using Nat.strongRecOn generalizing a with
  | ind n ih=>
    rw [T.embedEval C a]
    apply hP
    intro x hx
    obtain ⟨y,hy,rfl⟩ := (S.natural (T.embed C) _ x).mp hx
    have lt := T.smaller a y hy
    exact ih _ (h ▸ lt) y rfl

/-- The image is exactly the least collapse-closed subset whenever
the term syntax contains a representative for every argument. -/
theorem imageExact (surj : ∀ x : (F.obj A).Carrier, ∃ a,T.label a=x) (x : B.Carrier) :
    (∃ a,(T.embed C).embed a=x) ↔ ∀ P : B.Carrier→Prop,Closed C P→P x := by
  constructor
  · rintro ⟨a,rfl⟩ P hP
    exact T.imageLeast C P hP a
  · intro h
    exact h _ (T.imageClosed C surj)

theorem supportBelow (a x : A.Carrier) (h : x ∈ S.support A (T.label a)) : A.lt x a :=
  (T.law x a).mpr (.inr ⟨x,h,.inl rfl⟩)

theorem labelInjective : Function.Injective T.label := by
  intro a b e
  rcases A.total a b with h|h|h
  · exact h
  · rcases (T.law a b).mp h with ⟨h,_⟩|⟨x,hx,hx'⟩
    · rw [e] at h
      exact ((F.obj A).irrefl _ h).elim
    · have below := T.supportBelow a x (e.symm ▸ hx)
      rcases hx' with rfl|h'
      · exact (A.irrefl _ below).elim
      · exact (A.irrefl _ (A.trans _ _ _ h' below)).elim
  · rcases (T.law b a).mp h with ⟨h,_⟩|⟨x,hx,hx'⟩
    · rw [e] at h
      exact ((F.obj A).irrefl _ h).elim
    · have below := T.supportBelow b x (e ▸ hx)
      rcases hx' with rfl|h'
      · exact (A.irrefl _ below).elim
      · exact (A.irrefl _ (A.trans _ _ _ h' below)).elim

noncomputable def asCollapse (surj : ∀ x : (F.obj A).Carrier, ∃ a,T.label a=x) : Collapse S A where
  theta x := Classical.choose (surj x)
  supportBelow := by
    intro a x h
    exact T.supportBelow _ _ ((Classical.choose_spec (surj a)).symm ▸ h)
  compareBelow := by
    intro a b h ha
    apply (T.law _ _).mpr
    left
    refine ⟨?_,?_⟩
    · simpa only [Classical.choose_spec (surj a),Classical.choose_spec (surj b)] using h
    · intro x hx
      exact ha x ((Classical.choose_spec (surj a)) ▸ hx)

theorem selfEval (surj : ∀ x : (F.obj A).Carrier, ∃ a,T.label a=x) (a : A.Carrier) :
    (T.asCollapse surj).theta (T.label a)=a :=
  T.labelInjective (Classical.choose_spec (surj (T.label a)))

/-- Any two exhaustive supported BH syntaxes for the same finite-support
functor are uniquely equivalent at the level of their generated order. -/
theorem ontoSyntax {X : RelationalOrder.{u}} (U : Syntax S X)
    (surjT : ∀ x : (F.obj A).Carrier, ∃ a,T.label a=x)
    (surjU : ∀ x : (F.obj X).Carrier, ∃ a,U.label a=x) :
    Function.Surjective (T.embed (U.asCollapse surjU)).embed := by
  intro x
  apply (T.imageExact (U.asCollapse surjU) surjT x).mpr
  intro P hP
  generalize h : U.size x=n
  induction n using Nat.strongRecOn generalizing x with
  | ind n ih=>
    rw [←U.selfEval surjU x]
    apply hP
    intro y hy
    have lt := U.smaller x y hy
    exact ih _ (h ▸ lt) y rfl

def totalOrder (A : RelationalOrder.{u}) : Order A.Carrier := ⟨fun _=>True,A.lt⟩

noncomputable def syntaxIsomorphism {X : RelationalOrder.{u}} (U : Syntax S X)
    (surjT : ∀ x : (F.obj A).Carrier, ∃ a,T.label a=x)
    (surjU : ∀ x : (F.obj X).Carrier, ∃ a,U.label a=x) :
    Capability.Notation.OrderIsomorphism (totalOrder A) (totalOrder X) where
  forward := {
    embed:=fun a=>⟨(T.embed (U.asCollapse surjU)).embed a.val,trivial⟩
    injective:=fun a b h=>Subtype.ext ((T.embed (U.asCollapse surjU)).injective _ _ (congrArg Subtype.val h))
    exact:=fun a b=>(T.embed (U.asCollapse surjU)).exact a.val b.val }
  inverse:=fun x=>⟨Classical.choose (T.ontoSyntax U surjT surjU x.val),trivial⟩
  leftInverse:=by
    intro a
    apply Subtype.ext
    apply (T.embed (U.asCollapse surjU)).injective
    exact Classical.choose_spec (T.ontoSyntax U surjT surjU ((T.embed (U.asCollapse surjU)).embed a.val))
  rightInverse:=fun x=>Subtype.ext (Classical.choose_spec (T.ontoSyntax U surjT surjU x.val))

#print axioms syntaxIsomorphism
#print axioms embedEval
#print axioms imageExact
#print axioms embed
end Syntax
end OrdinalAnalysis.OrdinaryBH

import NativeIntrinsicStairQuotient
import NativeAlgebraCountable
namespace NativeFiniteActorLD
open NativeLazyReceipt NativeLazyReceipt.Semantic NativeAlgebraLexScope
noncomputable section
open Classical
set_option maxHeartbeats 700000
set_option maxRecDepth 100000

def classOrder {M : Carrier} (G : Good M) (P : LocalStair G) : StairOrder (RankClass G P) where
  zero:=classZero G P
  lt:=classLt G P
  trans:=classLTTrans G P _ _ _
  irrefl:=classLTIrrefl G P
  tri:=classLTTri G P
  zeroLt:=classZeroLower G P
  wf:=classWF G P

theorem classOpExact {M : Carrier} (G : Good M) (P : LocalStair G) : classMul G P=op (classOrder G P) := by
  funext a b
  rw [classProductExact]
  unfold op
  by_cases h:a=classZero G P∨classLt G P b a
  · rw [ite_eq_left h,ite_eq_left (show a=(classOrder G P).zero∨(classOrder G P).lt b a from h)]
  · rw [ite_eq_right h,ite_eq_right (show ¬(a=(classOrder G P).zero∨(classOrder G P).lt b a) from h)]
    rfl

def classEnum {M : Carrier} (G : Good M) (P : LocalStair G) : Enum (RankClass G P) where
  read i:=rankMk G P ⟨fairOperand M i,fairOperand_member G i⟩
  onto:=by
    intro q
    obtain ⟨p,rfl⟩:=Quotient.exists_rep q
    obtain ⟨i,_,e⟩:=fairOperand_fair p.val p.property.1 p.property.2 0
    exact ⟨i,congrArg (rankMk G P) (Subtype.ext e)⟩

def intrinsicTree {M : Carrier} (G : Good M) (P : LocalStair G) (q : RankClass G P) :=
  fullTree (classOrder G P) (classEnum G P) q

theorem intrinsicTreeExact {M : Carrier} (G : Good M) (P : LocalStair G) (q : ActorQuotient M) :
    NativeRankFaithfulProductMap.Covers (mul G) (top G) q (intrinsicTree G P (classMap G P q)) ∧
    ∀ T,NativeRankFaithfulProductMap.Covers (mul G) (top G) q T→
      Aperture.Tree.Below T (intrinsicTree G P (classMap G P q)) := by
  refine ⟨?_,?_⟩
  · apply (classMapCovers G P _ q).mpr
    rw [classOpExact]
    exact fullTreeCovered _ _ _
  · intro T h
    have c:=(classMapCovers G P T q).mp h
    rw [classOpExact] at c
    exact fullTreeUpper _ _ T _ c

theorem intrinsicTreeStrict {M : Carrier} (G : Good M) (P : LocalStair G) (p q : RankClass G P)
    (lt : classLt G P p q) :
    Aperture.Tree.Below (intrinsicTree G P p) (intrinsicTree G P q) ∧
      ¬Aperture.Tree.Below (intrinsicTree G P q) (intrinsicTree G P p) := by
  have nz:q≠classZero G P:=fun e=>classLTZero G P p (e ▸ lt)
  obtain ⟨i,eq⟩:=(classEnum G P).onto p
  have child : op (classOrder G P) q ((classEnum G P).read i)=p:=by
    rw [eq,←classOpExact,classProductExact]
    exact ite_eq_left (Or.inr lt)
  have shape : intrinsicTree G P q=.node (fun i=>intrinsicTree G P (op (classOrder G P) q ((classEnum G P).read i))) := by
    unfold intrinsicTree
    rw [fullTreeEq]
    exact ite_eq_right nz
  rw [shape]
  have eq' : (fun i=>intrinsicTree G P (op (classOrder G P) q ((classEnum G P).read i))) i=intrinsicTree G P p :=
    congrArg (intrinsicTree G P) child
  constructor
  · rw [←eq'];exact Aperture.Tree.child (fun j=>intrinsicTree G P (op (classOrder G P) q ((classEnum G P).read j))) i
  · rw [←eq'];exact Aperture.Tree.strict (fun j=>intrinsicTree G P (op (classOrder G P) q ((classEnum G P).read j))) i

/-- Canonical class equality iff actual all-legal-move trees have
    the same exact rank. The reverse implication is proved, not
    an assertion that local labels happen to match. -/
theorem classEqIffAllCovers {M : Carrier} (G : Good M) (P : LocalStair G) (q s : ActorQuotient M) :
    classMap G P q=classMap G P s ↔
      ∀ T,NativeRankFaithfulProductMap.Covers (mul G) (top G) q T↔NativeRankFaithfulProductMap.Covers (mul G) (top G) s T := by
  constructor
  · intro e T
    rw [classMapCovers G P T q,classMapCovers G P T s,e]
  · intro h
    rcases classLTTri G P (classMap G P q) (classMap G P s) with lt|eq|lt
    · have st:=intrinsicTreeStrict G P _ _ lt
      have cov:=(intrinsicTreeExact G P s).1
      have covq:=(h _).mpr cov
      exact False.elim (st.2 ((intrinsicTreeExact G P q).2 _ covq))
    · exact eq
    · have st:=intrinsicTreeStrict G P _ _ lt
      have cov:=(intrinsicTreeExact G P q).1
      have covs:=(h _).mp cov
      exact False.elim (st.2 ((intrinsicTreeExact G P s).2 _ covs))

theorem classLtIffCoverProper {M : Carrier} (G : Good M) (P : LocalStair G) (q s : ActorQuotient M) :
    classLt G P (classMap G P q) (classMap G P s) ↔
      (∀ T,NativeRankFaithfulProductMap.Covers (mul G) (top G) q T→NativeRankFaithfulProductMap.Covers (mul G) (top G) s T) ∧
      ∃ T,NativeRankFaithfulProductMap.Covers (mul G) (top G) s T∧¬NativeRankFaithfulProductMap.Covers (mul G) (top G) q T := by
  -- A smaller actual class is an immediate child of the larger one;
  -- its legal trees transfer by the full lower-class staircase.
  constructor
  · intro h
    have st:=intrinsicTreeStrict G P _ _ h
    refine ⟨?_,⟨_,(intrinsicTreeExact G P s).1,fun c=>st.2 ((intrinsicTreeExact G P q).2 _ c)⟩⟩
    intro T cov
    have z : Aperture.Tree.Below T (intrinsicTree G P (classMap G P s)) :=
      Aperture.Tree.trans ((intrinsicTreeExact G P q).2 T cov) st.1
    -- Coverage is monotone downward along tree comparison.
    have down {A : Type} (m : A→A→A) (stop : A) (t u : Aperture.Tree Nat) (lt : Aperture.Tree.Below t u) :
        ∀ a,NativeRankFaithfulProductMap.Covers m stop a u→NativeRankFaithfulProductMap.Covers m stop a t := by
      induction t generalizing u with
      | leaf=>intro a h;exact True.intro
      | node f ih=>
        cases u with
        | leaf=>cases lt
        | node g=>
          intro a h i
          obtain ⟨j,hj⟩:=lt i
          obtain ⟨p,st,c⟩:=h j
          exact ⟨p,st,ih i (g j) hj p c⟩
    exact down _ _ T _ z s (intrinsicTreeExact G P s).1
  · rintro ⟨inc,w⟩
    rcases classLTTri G P (classMap G P q) (classMap G P s) with lt|e|lt
    · exact lt
    · obtain ⟨T,cs,notcq⟩:=w
      exact False.elim (notcq (((classEqIffAllCovers G P q s).mp e T).mpr cs))
    · have st:=intrinsicTreeStrict G P _ _ lt
      have cov:=inc _ (intrinsicTreeExact G P q).1
      exact False.elim (st.2 ((intrinsicTreeExact G P s).2 _ cov))

#print axioms intrinsicTreeExact
#print axioms classEqIffAllCovers
#print axioms classLtIffCoverProper
end
end NativeFiniteActorLD

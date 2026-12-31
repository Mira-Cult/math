import OrdinalAnalysisAdaptersGoodsteinMathlib436.NativeAlphabetRefinementModel

/-! Arithmetic of bounded prefix classes for the minimum-element
proof of finite lexicographic well-order preservation, in arbitrary
PRA models. The set parameter is deliberately not baked into these
numeric laws. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein.Model
open Aperture Bridge Code
open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows
open scoped Aperture.PRA.Packed
open BeeperPA.Ordinal.Coding.Model
variable {M:Type}[Ops M][Aperture.PRA.Model M]
attribute [local instance] Classical.propDecidable

def ClassCore (j k p e a:M):Prop :=
  domainM (S j) a=O ∧ prefixMTest k a p=O ∧
    (drop k a=Z∨lessM e (head (drop k a))=Z)

theorem classCut (j k p e f a b:M)(ac:ClassCore j k p e a)(bc:ClassCore j k p f b)
    (lt:lessM a b=O):ClassCore j k p f a:=by
  refine ⟨ac.1,ac.2.1,?_⟩
  by_cases az:drop k a=Z
  · exact Or.inl az
  · have pref:=prefixTrans _ _ _ _ ac.2.1 (prefixSymm _ _ _ bc.2.1)
    have l:lessM (drop k a) (drop k b)=O:=(prefixCut _ _ _ pref).symm ▸ lt
    have bz:drop k b≠Z:=by intro z;rw [z,lessZeroRight] at l;exact Equations.nz _ l.symm
    have h:=headLessOrEq _ _ az bz l
    have bound:=bc.2.2.resolve_left bz
    apply Or.inr
    rcases h with lt|eq
    · have p:=pairOrderM (head (drop k a)) (head (drop k b))
      have ne:head (drop k a)≠head (drop k b):=by intro h;rw [h,lessIrreflexive] at lt;exact Equations.nz _ lt.symm
      rw [PairOrder,ite_eq_right ne] at p
      rcases p with l|r
      · exact weakLessTrans _ _ _ l.2 bound
      · rw [lt] at r;exact False.elim (Equations.nz _ r.1)
    · rw [eq];exact bound

omit [Aperture.PRA.Model M] in
theorem classCutNonempty (j k p e f a:M)(ac:ClassCore j k p e a)
    (bound:drop k a=Z∨lessM f (head (drop k a))=Z):ClassCore j k p f a:=
  ⟨ac.1,ac.2.1,bound⟩

theorem classEmptySuffixMinimal (j k p e a b:M)(ac:ClassCore j k p e a)
    (bc:ClassCore j k p e b)(az:drop k a=Z):lessM b a=Z:=by
  have pref:=prefixTrans _ _ _ _ bc.2.1 (prefixSymm _ _ _ ac.2.1)
  rw [prefixCut _ _ _ pref,az,lessZeroRight]

theorem plusStrictOfNZ (k m:M)(nz:m≠Z):k<ₚk⊕ₚm:=by
  rw [←pos nz,addS]
  exact leSucc (leParts _ _)

theorem prefixRefinement (k m a b e:M)(pref:prefixMTest k a b=O)
    (ha:m≤ₚleadCount (drop k a) e)(hb:m≤ₚleadCount (drop k b) e):
    prefixMTest (k⊕ₚm) a b=O:=
  prefixExtend _ _ _ _ pref (leadingShared _ _ _ _ ha hb)

theorem prefixRefinedHead (k m a b:M)(h:prefixMTest (k⊕ₚm) a b=O)(nz:m≠Z):
    drop k a≠Z∧drop k b≠Z∧head (drop k a)=head (drop k b):=
  (prefixMTestIff _ _ _).mp h k (plusStrictOfNZ _ _ nz)

theorem prefixRefinedCount (k m a b e:M)
    (pref:prefixMTest (k⊕ₚm) a b=O)(bm:m=leadCount (drop k b) e):
    m≤ₚleadCount (drop k a) e:=by
  by_contra not
  have lt:leadCount (drop k a) e<ₚm:=(leOrLt _ _).resolve_left not
  let x:=leadCount (drop k a) e
  have t:k⊕ₚx<ₚk⊕ₚm:=by
    change S (k⊕ₚx)≤ₚk⊕ₚm
    rw [←addS];exact leAddLeft k lt
  have v:=(prefixMTestIff _ _ _).mp pref (k⊕ₚx) t
  have liveA:drop x (drop k a)≠Z:=by simpa only [dropPlus] using v.1
  have eq:slot x (drop k a)=slot x (drop k b):=by
    unfold slot
    rw [←dropPlus,←dropPlus];exact v.2.2
  have hb:x<ₚleadCount (drop k b) e:=bm ▸ lt
  exact (leadCountSpec (drop k a) e).2 ⟨liveA,eq.trans ((leadCountSpec (drop k b) e).1 x hb).2⟩

theorem classRepresentative (j k p e a:M)(ac:ClassCore j k p e a)
    (_live:drop k a≠Z)(_ae:head (drop k a)=e):
    let m:=leadCount (drop k a) e
    let f:=head (drop (k⊕ₚm) a)
    ClassCore j (k⊕ₚm) a f a:=by
  intro m f
  have old:=prefixTrans _ _ _ _ ac.2.1 (prefixSymm _ _ _ ac.2.1)
  have pref:=prefixRefinement k m a a e old (leR _) (leR _)
  exact ⟨ac.1,pref,Or.inr (lessIrreflexive _)⟩

theorem classSubsetRefined (j k p e q a f:M)
    (qc:ClassCore j k p e q)(qe:head (drop k q)=e)
    (m:M)(_mq:m=leadCount (drop k q) e)(mn:m≠Z)
    (ac:ClassCore j (k⊕ₚm) q f a):
    ClassCore j k p e a:=by
  have pref:=prefixRestrict a q k (k⊕ₚm) (leParts _ _) ac.2.1
  have heads:=prefixRefinedHead k m a q ac.2.1 mn
  refine ⟨ac.1,prefixTrans _ _ _ _ pref qc.2.1,Or.inr ?_⟩
  rw [heads.2.2,qe,lessIrreflexive]

theorem classExactRefinedCount (j k q a e f m:M)
    (mq:m=leadCount (drop k q) e)(small:lessM f e=O)
    (ac:ClassCore j (k⊕ₚm) q f a):
    leadCount (drop k a) e=m:=by
  have ge:=prefixRefinedCount k m a q e ac.2.1 mq
  rcases ltOrEq ge with lt|eq
  · have h:=(leadCountSpec (drop k a) e).1 m lt
    have nz:drop (k⊕ₚm) a≠Z:=by rw [dropPlus];exact h.1
    have bound:=ac.2.2.resolve_left nz
    have eq:head (drop (k⊕ₚm) a)=e:=by rw [dropPlus];exact h.2
    rw [eq,small] at bound
    exact False.elim (Equations.nz _ bound)
  · exact eq.symm

theorem classRefinedDown (j k p e q a b f m:M)
    (qc:ClassCore j k p e q)(qe:head (drop k q)=e)
    (mq:m=leadCount (drop k q) e)(mn:m≠Z)(small:lessM f e=O)
    (ac:ClassCore j k p e a)(_al:drop k a≠Z)(_ae:head (drop k a)=e)
    (amin:m≤ₚleadCount (drop k a) e)
    (bc:ClassCore j (k⊕ₚm) q f b)(lt:lessM a b=O):
    ClassCore j (k⊕ₚm) q f a:=by
  have bCount:=classExactRefinedCount j k q b e f m mq small bc
  have bs:=classSubsetRefined j k p e q b f qc qe m mq mn bc
  have pref:=prefixTrans _ _ _ _ ac.2.1 (prefixSymm _ _ _ bs.2.1)
  have cmp:lessM (drop k a) (drop k b)=O:=(prefixCut _ _ _ pref).symm ▸ lt
  have heads:=prefixRefinedHead k m b q bc.2.1 mn
  have be:head (drop k b)=e:=heads.2.2.trans qe
  have bLive:=heads.1
  have aeCount:leadCount (drop k a) e=m:=by
    rcases ltOrEq amin with l|eq
    · have rev:=shorterLeadLess (drop k b) (drop k a) e j (domainDrop _ _ _ bs.1) bLive be (bCount.symm ▸ l)
      have bad:=lessTrans _ _ _ cmp rev
      rw [lessIrreflexive] at bad
      exact False.elim (Equations.nz _ bad.symm)
    · exact eq.symm
  have qa:=prefixTrans _ _ _ _ ac.2.1 (prefixSymm _ _ _ qc.2.1)
  have ref:=prefixRefinement k m a q e qa (aeCount ▸ leR _) (mq ▸ leR _)
  refine ⟨ac.1,ref,?_⟩
  by_cases z:drop (k⊕ₚm) a=Z
  · exact Or.inl z
  · have both:=prefixTrans _ _ _ _ ref (prefixSymm _ _ _ bc.2.1)
    have l:lessM (drop (k⊕ₚm) a) (drop (k⊕ₚm) b)=O:=(prefixCut _ _ _ both).symm ▸ lt
    have live:drop (k⊕ₚm) b≠Z:=by intro e;rw [e,lessZeroRight] at l;exact Equations.nz _ l.symm
    have h:=headLessOrEq _ _ z live l
    have bound:=bc.2.2.resolve_left live
    apply Or.inr
    rcases h with lt|eq
    · have po:=pairOrderM (head (drop (k⊕ₚm) a)) (head (drop (k⊕ₚm) b))
      have ne:head (drop (k⊕ₚm) a)≠head (drop (k⊕ₚm) b):=by intro e;rw [e,lessIrreflexive] at lt;exact Equations.nz _ lt.symm
      rw [PairOrder,ite_eq_right ne] at po
      rcases po with l|r
      · exact weakLessTrans _ _ _ l.2 bound
      · rw [lt] at r;exact False.elim (Equations.nz _ r.1)
    · rw [eq];exact bound

#print axioms classCut
#print axioms classExactRefinedCount
#print axioms classRefinedDown
end OrdinalProperties.Goodstein.Model

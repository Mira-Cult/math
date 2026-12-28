import NativeFiniteActorLabels
namespace NativeFiniteActorLD
open NativeLazyReceipt NativeLazyReceipt.Semantic
noncomputable section
open Classical
set_option maxRecDepth 100000
set_option maxHeartbeats 500000

abbrev Marker (r : NTerm) := NTerm.pair r .leaf

def projPair {M : Carrier} (r : NTerm) (q : Paired (Lift M (Marker r))) : Paired M :=
  ⟨(project (Marker r) q.val.1,project (Marker r) q.val.2),q.property⟩

def sectPair {M : Carrier} (r : NTerm) (q : Paired M) : Paired (Lift M (Marker r)) :=
  ⟨(sectionMap (Marker r) q.val.1,sectionMap (Marker r) q.val.2),
   (section_member _ _).mpr q.property.1,(section_member _ _).mpr q.property.2⟩

theorem projSectPair {M : Carrier} (r : NTerm) (q : Paired M) : projPair r (sectPair r q)=q := by
  apply Subtype.ext; apply Prod.ext <;> exact project_section _ _

theorem projEquiv {M : Carrier} (G : Good M) (r : NTerm) {q s : Paired (Lift M (Marker r))} (h : equiv q s) :
    equiv (projPair r q) (projPair r s) := by
  rcases h with rfl|⟨hq,hs⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨inactive_project G.leaf hq,inactive_project G.leaf hs⟩

theorem sectEquiv {M : Carrier} (r : NTerm) {q s : Paired M} (h : equiv q s) :
    equiv (sectPair r q) (sectPair r s) := by
  rcases h with rfl|⟨hq,hs⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨fun h=>hq ((section_member _ (actorRoot q.val)).mp h), fun h=>hs ((section_member _ (actorRoot s.val)).mp h)⟩

def projQ {M : Carrier} (G : Good M) (r : NTerm) : ActorQuotient (Lift M (Marker r))→ActorQuotient M :=
  Quotient.lift (fun q=>Quotient.mk _ (projPair r q)) (fun _q _s h=>Quotient.sound (projEquiv G r h))

def sectQ {M : Carrier} (r : NTerm) : ActorQuotient M→ActorQuotient (Lift M (Marker r)) :=
  Quotient.lift (fun q=>Quotient.mk _ (sectPair r q)) (fun _q _s h=>Quotient.sound (sectEquiv r h))

theorem projSectQ {M : Carrier} (G : Good M) (r : NTerm) (q : ActorQuotient M) : projQ G r (sectQ r q)=q := by
  refine Quotient.inductionOn q ?_
  intro q
  change Quotient.mk _ (projPair r (sectPair r q))=Quotient.mk _ q
  rw [projSectPair]

theorem projQSurj {M : Carrier} (G : Good M) (r : NTerm) : Function.Surjective (projQ G r) :=
  fun q=>⟨sectQ r q,projSectQ G r q⟩

theorem sectQInj {M : Carrier} (G : Good M) (r : NTerm) : Function.Injective (sectQ (M:=M) r) := by
  intro q s h
  exact (projSectQ G r q).symm.trans ((congrArg (projQ G r) h).trans (projSectQ G r s))

theorem projAct {M : Carrier} (G : Good M) (r : NTerm) (hi : ¬M (Marker r)) (hr : M r)
    (q s : Paired (Lift M (Marker r))) :
    projPair r (act (G.lift hi hr) q s)=act G (projPair r q) (projPair r s) := by
  apply Subtype.ext;apply Prod.ext
  · exact F.det (F.project_lift G hi hr (evalFCert (G.lift hi hr) q.val s.val.1 s.property.1).1
      q.property.1 q.property.2 s.property.1) (evalFCert G (projPair r q).val (projPair r s).val.1 (projPair r s).property.1).1
  · exact F.det (F.project_lift G hi hr (evalFCert (G.lift hi hr) q.val s.val.2 s.property.2).1
      q.property.1 q.property.2 s.property.2) (evalFCert G (projPair r q).val (projPair r s).val.2 (projPair r s).property.2).1

theorem sectAct {M : Carrier} (G : Good M) (r : NTerm) (hi : ¬M (Marker r)) (hr : M r) (q s : Paired M) :
    sectPair r (act G q s)=act (G.lift hi hr) (sectPair r q) (sectPair r s) := by
  apply Subtype.ext;apply Prod.ext
  · exact F.det (F.section_lift G hi hr (evalFCert G q.val s.val.1 s.property.1).1)
      (evalFCert (G.lift hi hr) (sectPair r q).val (sectPair r s).val.1 (sectPair r s).property.1).1
  · exact F.det (F.section_lift G hi hr (evalFCert G q.val s.val.2 s.property.2).1)
      (evalFCert (G.lift hi hr) (sectPair r q).val (sectPair r s).val.2 (sectPair r s).property.2).1

theorem projHom {M : Carrier} (G : Good M) (r : NTerm) (hi : ¬M (Marker r)) (hr : M r)
    (q s : ActorQuotient (Lift M (Marker r))) :
    projQ G r (mul (G.lift hi hr) q s)=mul G (projQ G r q) (projQ G r s) := by
  refine Quotient.inductionOn q ?_
  intro q
  refine Quotient.inductionOn s ?_
  intro s
  change Quotient.mk _ (projPair r (act (G.lift hi hr) q s))=Quotient.mk _ (act G (projPair r q) (projPair r s))
  rw [projAct G r hi hr]

theorem sectHom {M : Carrier} (G : Good M) (r : NTerm) (hi : ¬M (Marker r)) (hr : M r)
    (q s : ActorQuotient M) : sectQ r (mul G q s)=mul (G.lift hi hr) (sectQ r q) (sectQ r s) := by
  refine Quotient.inductionOn q ?_
  intro q
  refine Quotient.inductionOn s ?_
  intro s
  change Quotient.mk _ (sectPair r (act G q s))=Quotient.mk _ (act (G.lift hi hr) (sectPair r q) (sectPair r s))
  rw [sectAct G r hi hr]

theorem projTop {M : Carrier} (G : Good M) (r : NTerm) (hi : ¬M (Marker r)) (hr : M r) :
    projQ G r (top (G.lift hi hr))=top G := by
  change Quotient.mk _ (projPair r (Classical.choose (inactiveExists (G.lift hi hr))))=Quotient.mk _ (Classical.choose (inactiveExists G))
  exact Quotient.sound (Or.inr ⟨inactive_project G.leaf (Classical.choose_spec (inactiveExists (G.lift hi hr))),Classical.choose_spec (inactiveExists G)⟩)

theorem sectTop {M : Carrier} (G : Good M) (r : NTerm) (hi : ¬M (Marker r)) (hr : M r) :
    sectQ r (top G)=top (G.lift hi hr) := by
  let q:=Classical.choose (inactiveExists G)
  have hq:=Classical.choose_spec (inactiveExists G)
  change Quotient.mk _ (sectPair r q)=Quotient.mk _ (Classical.choose (inactiveExists (G.lift hi hr)))
  exact Quotient.sound (Or.inr ⟨fun h=>hq ((section_member _ (actorRoot q.val)).mp h),Classical.choose_spec (inactiveExists (G.lift hi hr))⟩)

#print axioms projHom
#print axioms sectHom
#print axioms projSectQ
end
end NativeFiniteActorLD

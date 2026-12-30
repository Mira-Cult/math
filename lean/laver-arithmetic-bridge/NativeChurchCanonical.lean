import NativeCanonicalPoly
namespace NativeLongAsk.FinitePlan.Numeric
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.Bridge Aperture.Code Aperture.Formula
noncomputable section
set_option maxHeartbeats 500000
variable {B : Base}

theorem iterView (k a : Q B) (h : IterTask k a) :
    (k = Aperture.PRA.Z ∧ tagN a = Aperture.PRA.Z ∧ half (l a) = Aperture.PRA.Z) ∨
    (k ≠ Aperture.PRA.Z ∧ tagN a = Aperture.PRA.lit 2 ∧ tagN (l a) = Aperture.PRA.Z ∧
      half (l (l a)) = Aperture.PRA.lit 1 ∧ IterTask (Aperture.PRA.P k) (l (r a))) := by
  obtain ⟨c,hc,hg,he⟩ := taskInvert _ h
  have hm := caseGroup8 5 a Aperture.PRA.Z k Aperture.PRA.Z Aperture.PRA.Z Aperture.PRA.Z Aperture.PRA.Z c hc hg
  simp [relGroup,churchCases] at hm
  rcases hm with hmem|hmem|hmem
  · change c = iterBaseCase at hmem
    subst c
    have hk := hg (.eq sL zeroL) (by simp [iterBaseCase,RC,atVar])
    have ht := hg (tagEq aL 0) (by simp [iterBaseCase,RC,atVar])
    have hi := hg (.eq (.half (.left aL)) zeroL) (by simp [iterBaseCase,RC,atVar])
    task_guards
    exact .inl ⟨hk,ht,hi⟩
  · change c = iterNextCase at hmem
    subst c
    have hk := hg (.ne sL zeroL) (by simp [iterNextCase,RC,atVar])
    have ht := hg (tagEq aL 2) (by simp [iterNextCase,RC,atVar])
    have hv := hg (tagEq (.left aL) 0) (by simp [iterNextCase,RC,atVar])
    have hi := hg (.eq (.half (.left (.left aL))) (n 1)) (by simp [iterNextCase,RC,atVar])
    have hs := he _ List.mem_cons_self
    unfold childN at hs
    simp only [iterT,mk,List.map_cons,List.map_nil] at hs
    task_guards
    exact .inr ⟨hk,ht,hv,hi,hs⟩
  · change c = churchTopCase at hmem
    subst c
    have eq := hg (opEq 6) (by simp [churchTopCase,RC])
    task_guards
    have bad := litInj eq
    omega

theorem witnessIterUnique (B : Base) : Predicate B (fun k => ∀ a, Canon .term a → IterTask k a → a = iterBuild k) := by
  change Form B.table (ext .nat base) (fun y => ∀ a : Q B, Canon .term a → IterTask (Numerics.lit B y.1) a → a = iterBuild (Numerics.lit B y.1))
  refine allQ (B:=B) (a:=ext .nat base) (F := fun y a => Canon .term a → IterTask (Numerics.lit B y.1) a → a = iterBuild (Numerics.lit B y.1)) ?_
  apply Form.arr
  · exact witnessCanon ((root.next _).next _) .term (Term.here B _)
  · apply Form.arr
    · exact witnessTaskValid ((root.next _).next _) (termTask 5 ((root.next _).next _)
        (Term.here B _) (Term.fixed ((root.next _).next _) Aperture.PRA.Z)
        (Term.here B base).old (Term.fixed ((root.next _).next _) Aperture.PRA.Z))
    · exact same (Term.here B _) (termPRA1 iterBuildPR (Term.here B base).old)

theorem iterUniqueZero (a : Q B) (ha : Canon .term a) (h : IterTask Aperture.PRA.Z a) :
    a = iterBuild (Aperture.PRA.Z : Q B) := by
  rcases iterView _ _ h with ⟨_,ht,hi⟩|⟨bad,_⟩
  · exact (canonVarFields a ha ht).trans (by rw [hi,iterBuildZero])
  · exact False.elim (bad rfl)

theorem iterUniqueSucc (k a : Q B) (ha : Canon .term a) (h : IterTask (Aperture.PRA.S k) a)
    (ih : ∀ b : Q B, Canon .term b → IterTask k b → b = iterBuild k) :
    a = iterBuild (Aperture.PRA.S k) := by
  rcases iterView _ _ h with ⟨bad,_⟩|⟨_,ht,hv,hi,hh⟩
  · exact False.elim (Aperture.PRA.Equations.nz _ bad)
  · obtain ⟨hc,hc',eq⟩ := canonAppFields a ha ht
    rw [Aperture.PRA.predS] at hh
    have hh' := ih _ hc' hh
    calc
      a = appN (l a) (l (r a)) := eq
      _ = appN (varN (Aperture.PRA.lit 1)) (iterBuild k) := by rw [canonVarFields _ hc hv,hi,hh']
      _ = iterBuild (Aperture.PRA.S k) := (iterBuildNext _).symm

theorem iterCanonicalUnique (k a : Q B) (ha : Canon .term a) (h : IterTask k a) :
    a = iterBuild k := by
  have all := inductionQ (witnessIterUnique B) (by
      rw [← praZero]
      exact iterUniqueZero) (by
      intro k ih
      rw [← praSucc]
      intro a ha h
      exact iterUniqueSucc k a ha h ih) k
  exact all a ha h

theorem churchCanonicalUnique (k a : Q B) (ha : Canon .term a) (h : ChurchTask k a) :
    a = numN (iterBuild k) := by
  obtain ⟨c,hc,hg,he⟩ := taskInvert _ h
  rcases nonChurchTop c hc with e|⟨j,hj,h⟩
  · subst c
    simp only [churchTopCase,RC,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp] at hg
    obtain ⟨_,ht,h0,ht1,h275,ht2,h1⟩ := hg
    have h0' := h0
    have h275' := h275
    have h1' := h1 _ rfl
    task_guards
    have h1v := h1'
    have hs := he _ List.mem_cons_self
    unfold childN at hs
    simp only [iterT,mk,List.map_cons,List.map_nil] at hs
    task_guards
    obtain ⟨_,hc1,eq1⟩ := canonGenFields a ha ht
    obtain ⟨_,hc2,eq2⟩ := canonLamFields (l (r a)) hc1 ht1
    obtain ⟨_,hc3,eq3⟩ := canonLamFields (l (r (l (r a)))) hc2 ht2
    rw [eq1,h0',eq2,h275',eq3,h1v,iterCanonicalUnique _ _ hc3 hs]
    rfl
  · have e := hg _ h
    task_guards
    have eq := litInj e
    subst j
    simp at hj

#print axioms iterCanonicalUnique
#print axioms churchCanonicalUnique
end
end NativeLongAsk.FinitePlan.Numeric

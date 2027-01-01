import FirstNormalization
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
namespace ArithmeticCalculusL2
open Scoped Named Z3Source
theorem normalizeFlat {n r:Nat}(a:F n r):a.normalize.flat↔a.flat:=by
  induction a <;> simp only [F.normalize,flatImp,flatAnd,flatOr,flatNeg,flatAllN,flatExN,flatBot,flatEq,flatBit, *] <;> rfl
theorem firstNormalizeEquivalent : ∀ {n r:Nat}(a:F n r),a.flat→FirstEqv (normalizeEquivalent a)
 | _,_,.bot,_=>by
   unfold normalizeEquivalent FirstEqv
   constructor
   · apply (firstIntroImp _).mpr
     simp
   · apply (firstIntroImp _).mpr
     simp
 | _,_,.eq _ _,_=>firstEqvId _
 | _,_,.same _ _,_=>firstEqvId _
 | _,_,.bit _ _,_=>firstEqvId _
 | _,_,.neg a,h=>firstEqvNeg _ h ((normalizeFlat a).mpr h) (firstNormalizeEquivalent a h)
 | _,_,.imp a b,h=>by
   have ha:=(flatImp.mp h).1
   have hb:=(flatImp.mp h).2
   exact firstEqvImp _ _ ha ((normalizeFlat a).mpr ha) hb ((normalizeFlat b).mpr hb)
     (firstNormalizeEquivalent a ha) (firstNormalizeEquivalent b hb)
 | _,_,.and a b,h=>by
   have ha:=(flatAnd.mp h).1
   have hb:=(flatAnd.mp h).2
   have han:=(normalizeFlat a).mpr ha
   have hbn:=(normalizeFlat b).mpr hb
   unfold normalizeEquivalent
   have hc:(F.neg (F.imp a.normalize (F.neg b.normalize))).flat := flatNeg.mpr (flatImp.mpr ⟨han,flatNeg.mpr hbn⟩)
   refine firstEqvTrans (eqvAnd (normalizeEquivalent a) (normalizeEquivalent b)) _ h (flatAnd.mpr ⟨han,hbn⟩) hc ?_ ?_
   · exact firstEqvAnd _ _ ha han hb hbn (firstNormalizeEquivalent a ha) (firstNormalizeEquivalent b hb)
   · constructor
     · apply (firstIntroImp _).mpr
       exact (firstAndNegative _ han hbn).mpr (firstAssumption _)
     · apply (firstIntroImp _).mpr
       exact (firstNegativeAndBack _ han hbn).mpr (firstAssumption _)
 | _,_,.or a b,h=>by
   have ha:=(flatOr.mp h).1
   have hb:=(flatOr.mp h).2
   have han:=(normalizeFlat a).mpr ha
   have hbn:=(normalizeFlat b).mpr hb
   unfold normalizeEquivalent
   have hc:(F.imp (F.neg a.normalize) b.normalize).flat:=flatImp.mpr ⟨flatNeg.mpr han,hbn⟩
   refine firstEqvTrans (eqvOr (normalizeEquivalent a) (normalizeEquivalent b)) _ h (flatOr.mpr ⟨han,hbn⟩) hc ?_ ?_
   · exact firstEqvOr _ _ ha han hb hbn (firstNormalizeEquivalent a ha) (firstNormalizeEquivalent b hb)
   · constructor
     · apply (firstIntroImp _).mpr
       exact (firstNegativeOr _ han hbn).mpr (firstAssumption _)
     · apply (firstIntroImp _).mpr
       exact (firstNegativeOrBack _ han hbn).mpr (firstAssumption _)
 | _,_,.allN a,h=>firstEqvAllN _ h ((normalizeFlat a).mpr h) (firstNormalizeEquivalent a h)
 | _,_,.allR _,h=>by contradiction
 | _,_,.exN a,h=>by
   have han:=(normalizeFlat a).mpr h
   unfold normalizeEquivalent
   have hc:(F.neg (F.allN (F.neg a.normalize))).flat:=flatNeg.mpr ((flatAllN _).mpr (flatNeg.mpr han))
   refine firstEqvTrans (eqvExN (normalizeEquivalent a)) _ h ((flatExN _).mpr han) hc ?_ ?_
   · exact firstEqvExN _ h han (firstNormalizeEquivalent a h)
   · constructor
     · apply (firstIntroImp _).mpr
       exact (firstExNegN _ han).mpr (firstAssumption _)
     · apply (firstIntroImp _).mpr
       exact (firstExNegBackN _ han).mpr (firstAssumption _)
 | _,_,.exR _,h=>by contradiction
namespace Named
open L2Logic.L2 L2Logic.ACA0.FirstOrder
variable {n r:Nat}
noncomputable def peelNormalizedClose (G H:List (F n r))(p:F n r)
    (sub:∀ f∈G,f∈H)(flat:∀ f∈G,f.flat)(hp:p.flat)
    (d:OpenFirstCertificate H (typedClose (G.map F.normalize) p.normalize)):OpenFirstCertificate H p:=by
  induction G with
  | nil=>
    exact ⟨eqvApply (eqvSym (normalizeEquivalent p)) d.val,
      firstEqvApply _ _ ((normalizeFlat p).mpr hp) hp (firstEqvSym _ (firstNormalizeEquivalent p hp)) d.property⟩
  | cons a G ih=>
    have ha:a.flat:=flat a (.head _)
    have han:= (normalizeFlat a).mpr ha
    have ht:(typedClose (G.map F.normalize) p.normalize).flat:= by
      apply typedCloseFlat
      · intro f hf
        obtain ⟨b,hb,rfl⟩:=List.mem_map.mp hf
        exact (normalizeFlat b).mpr (flat b (.tail _ hb))
      · exact (normalizeFlat p).mpr hp
    let q:Typed H a:=assumption (sub a (.head _))
    have qFirst:FirstTyped q:=firstAssumption _
    let qn:Typed H a.normalize:=eqvApply (normalizeEquivalent a) q
    have qnFirst:FirstTyped qn:=firstEqvApply _ _ ha han (firstNormalizeEquivalent a ha) qFirst
    let step:OpenFirstCertificate H (typedClose (G.map F.normalize) p.normalize):=⟨applyImp d.val qn,
      (firstApplyImp _ _).mpr ⟨⟨han,ht⟩,d.property,qnFirst⟩⟩
    exact ih (fun f hf=>sub f (.tail _ hf)) (fun f hf=>flat f (.tail _ hf)) step
theorem firstNormalizedOpenDerives (Γ:List Form)(p:Form)(G:List (F n r))(a:F n r)
    (h:L2Logic.ACA0.FirstOrder.D (fun _=>False) Γ p)
    (ha:∀ f∈Γ,IsArith f)(hp:IsArith p)
    (ρ:Nat→N n)(σ:Nat→Fin r)
    (hg:Γ.map (formula ρ σ)=G.map F.normalize)(ht:formula ρ σ p=a.normalize)
    (hG:∀ f∈G,f.flat)(hA:a.flat):Nonempty (OpenFirstCertificate G a):=by
  obtain ⟨d⟩:=firstDerives h (contextArith Γ p ha hp) ρ σ
  rw [formulaClose,hg,ht] at d
  let q:OpenFirstCertificate G (typedClose (G.map F.normalize) a.normalize):=
    ⟨closedHyp d.val G,(firstClosedHyp _ _).mpr d.property⟩
  exact ⟨peelNormalizedClose G G a (fun _ h=>h) hG hA q⟩
#print axioms firstNormalizedOpenDerives
end Named
end ArithmeticCalculusL2

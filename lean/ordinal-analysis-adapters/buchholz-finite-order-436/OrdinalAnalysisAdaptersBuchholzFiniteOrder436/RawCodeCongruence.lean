import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.RawAtomTransport
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option linter.unusedSimpArgs false
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
open Aperture.Bridge Aperture.PRA Aperture.Batch
open scoped Classical

structure CodeCongruence (K : Codes) : Prop where
  valid : ∀ r s p q t,BaseLT r p → BaseLT s q → RawAgrees K r s p q id t t →
    (at2 (K.valid s) q t=1  ↔  at2 (K.valid r) p t=1)
  before : ∀ r s p q t u,BaseLT r p → BaseLT s q → RawAgrees K r s p q id t u →
    (at3 (K.before s) q t u=1  ↔  at3 (K.before r) p t u=1)

theorem AtomTransport.congruence {K : Codes} (T : AtomTransport K) : CodeCongruence K where
  valid:=by
    intro r s p q t hr hs ag
    have h:=T.validExact r s p q id id t hr hs (fun _ _=>rfl) ag
    rw [T.idExact] at h
    exact h
  before:=by
    intro r s p q t u hr hs ag
    have h:=T.beforeExact r s p q id id t u hr hs (fun _ _=>rfl) (fun _ _=>rfl) ag
    rw [T.idExact,T.idExact] at h
    exact h

theorem prefValidCongrEnc {A C : Codes} (T : CodeCongruence A) (U : CodeCongruence C)
    (r s : PR 3) (p q i w : Nat) (hR : BaseLT r p) (hS : BaseLT s q)
    (ag : RawAgrees (Codes.prefixed A C) r s p q id (encode i w) (encode i w)) :
    at2 ((Codes.prefixed A C).valid s) q (encode i w)=1 ↔ at2 ((Codes.prefixed A C).valid r) p (encode i w)=1 := by
  rw [prefValidEval,prefValidEval]
  by_cases h0:i=0
  · simp only [h0,ite_true]
    exact T.valid r s p q w hR hS (fun a b ha hb=>ag a b ((prefSupportEval A C a i w).mpr (.inl ⟨h0,ha⟩)) ((prefSupportEval A C b i w).mpr (.inl ⟨h0,hb⟩)))
  · by_cases h1:i=1
    · simp only [h0,h1,ite_false,ite_true,Nat.reduceEqDiff]
    · by_cases h2:i=2
      · simp only [h0,h1,h2,ite_false,ite_true,Nat.reduceEqDiff]
        exact U.valid r s p q w hR hS (fun a b ha hb=>ag a b ((prefSupportEval A C a i w).mpr (.inr ⟨h2,ha⟩)) ((prefSupportEval A C b i w).mpr (.inr ⟨h2,hb⟩)))
      · simp only [h0,h1,h2,ite_false]

theorem prefBeforeCongrEnc {A C : Codes} (T : CodeCongruence A) (U : CodeCongruence C)
    (r s : PR 3) (p q i j w v : Nat) (hR : BaseLT r p) (hS : BaseLT s q)
    (ag : RawAgrees (Codes.prefixed A C) r s p q id (encode i w) (encode j v)) :
    at3 ((Codes.prefixed A C).before s) q (encode i w) (encode j v)=1 ↔ 
    at3 ((Codes.prefixed A C).before r) p (encode i w) (encode j v)=1 := by
  rw [prefBeforeEval,prefBeforeEval]
  by_cases lt:i < j
  · simp only [lt,ite_true]
  · by_cases e:i=j
    · subst j
      by_cases h0:i=0
      · simp only [Nat.lt_irrefl,ite_false,ite_true,h0,eq_self]
        exact T.before r s p q w v hR hS (fun a b ha hb=>ag a b ((prefSupportEval A C a i w).mpr (.inl ⟨h0,ha⟩)) ((prefSupportEval A C b i v).mpr (.inl ⟨h0,hb⟩)))
      · by_cases h2:i=2
        · simp only [Nat.lt_irrefl,ite_false,ite_true,h0,h2,eq_self,Nat.reduceEqDiff]
          exact U.before r s p q w v hR hS (fun a b ha hb=>ag a b ((prefSupportEval A C a i w).mpr (.inr ⟨h2,ha⟩)) ((prefSupportEval A C b i v).mpr (.inr ⟨h2,hb⟩)))
        · simp only [Nat.lt_irrefl,ite_false,ite_true,h0,h2,eq_self]
    · simp only [lt,e,ite_false]

theorem prefCongruence {A C : Codes} (T : CodeCongruence A) (U : CodeCongruence C) : CodeCongruence (Codes.prefixed A C) where
  valid:=by
    intro r s p q t hR hS ag
    rw [←encoded t] at ag ⊢
    exact prefValidCongrEnc T U r s p q _ _ hR hS ag
  before:=by
    intro r s p q t u hR hS ag
    rw [←encoded t,←encoded u] at ag ⊢
    exact prefBeforeCongrEnc T U r s p q _ _ _ _ hR hS ag

theorem sumCongruence {A C : Codes} (T : CodeCongruence A) (U : CodeCongruence C) : CodeCongruence (Codes.sum A C) where
  valid:=by
    intro r s p q t hR hS ag
    rw [←encoded t] at ag ⊢
    change at2 (cutValid noSeparator (validSum (A.valid s) (C.valid s))) q _=1 ↔ 
      at2 (cutValid noSeparator (validSum (A.valid r) (C.valid r))) p _=1
    rw [cutValidNat,cutValidNat]
    by_cases h:(decode t).1=1
    · simp only [h,ite_true]
    · simp only [h,ite_false]
      exact prefValidCongrEnc T U r s p q _ _ hR hS ag
  before:=(prefCongruence T U).before

#print axioms sumCongruence
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host


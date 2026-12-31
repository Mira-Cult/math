import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.RelativeLabelLocal
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.ClockHistoryLocal
set_option autoImplicit false
set_option maxHeartbeats 150000
set_option linter.unusedSimpArgs false
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host
open Aperture.Bridge Aperture.PRA Aperture.Batch Aperture.KB
open ClassicalBuchholz.RelativeWordHost
open FiniteOrderAnalysis.HenkinDecoratedWords
open ClassicalBuchholz.DecoratedWordNumeric.Host
open scoped Classical

abbrev RawSupport (K : Codes) (a t : Nat) := at2 K.support a t=1
def RawAgrees (K : Codes) (r s : PR 3) (p q : Nat) (f : Nat   →   Nat) (t u : Nat) :=
  ∀ a b,RawSupport K a t   →   RawSupport K b u   →   (at3 r p a b=1   ↔   at3 s q (f a) (f b)=1)
def RawInverse (K : Codes) (f g : Nat   →   Nat) (t : Nat) :=
  ∀ a,RawSupport K a t   →   g (f a)=a
structure BaseLT (r : PR 3) (p : Nat) : Prop where
  trans : ∀ a b c,at3 r p a b=1   →   at3 r p b c=1   →   at3 r p a c=1
  irrefl : ∀ a,at3 r p a a≠1

/-- Actual numerical atom substitution for one raw label grammar. Relation
transport is restricted to supports; inverse only on those atoms. -/
structure AtomTransport (K : Codes) where
  recode : (Nat   →   Nat)   →   Nat   →   Nat
  idExact : ∀ t,recode id t=t
  supportExact : ∀ f t a,RawSupport K a (recode f t)   ↔   ∃ b,RawSupport K b t∧f b=a
  inverseExact : ∀ f g t,RawInverse K f g t   →   recode g (recode f t)=t
  validExact : ∀ r s p q f g t,BaseLT r p   →   BaseLT s q   →   RawInverse K f g t   →   RawAgrees K r s p q f t t   →   
    (at2 (K.valid s) q (recode f t)=1   ↔   at2 (K.valid r) p t=1)
  beforeExact : ∀ r s p q f g t u,BaseLT r p   →   BaseLT s q   →   RawInverse K f g t   →   RawInverse K f g u   →   RawAgrees K r s p q f t u   →   
    (at3 (K.before s) q (recode f t) (recode f u)=1   ↔   at3 (K.before r) p t u=1)

theorem uMapId (t : Nat) : mapUCode id t=t := by
  have e:=codeLabelDecode t
  cases h:decodeLabel t with
  | mk i o=>
    rw [h] at e
    unfold mapUCode
    rw [h]
    cases o with
    | none=>exact e
    | some w=>change labelCode i (some (ParameterFreeReaders.Buchholz.Relative.map id w))=t
              rw [ParameterFreeReaders.Buchholz.Relative.map_id];exact e

def uTransport : AtomTransport Codes.U where
  recode:=mapUCode
  idExact:=uMapId
  supportExact:=mapUCodeSupport
  inverseExact:=mapUCodeLeftInverse
  validExact:=fun r s p q f g t hR hS inv h=>mapUCodeValidExact r s p q f g t hR.irrefl hS.irrefl inv h
  beforeExact:=fun r s p q f g t u hR hS invT invU h=>mapUCodeBeforeExact r s p q f g t u hR.irrefl hS.irrefl invT invU h

theorem historyMapId (t : Nat) : historyMapCode id t=t := by
  rw [←rawHistoryPack t,historyMapPack]
  simp only [List.map_id_fun,List.map_id]

def historyTransport (k d : Nat) : AtomTransport (Codes.history k d) where
  recode:=historyMapCode
  idExact:=historyMapId
  supportExact:=fun f t a=>historyMapSupport f a t
  inverseExact:=historyMapInverse
  validExact:=fun r s p q f g t hR hS inv h=>historyMapValidExact k d r s p q f g t hR.trans hS.trans inv h
  beforeExact:=fun r s p q f g t u hR hS invT invU h=>historyMapBeforeExact r s p q f g t u hR.irrefl hS.irrefl invT invU h

def emptyTransport : AtomTransport Codes.empty where
  recode:=fun _ t=>t
  idExact:=fun _=>rfl
  supportExact:=by intro f t a;change (0:Nat)=1   ↔   ∃ b,(0:Nat)=1∧f b=a;simp
  inverseExact:=fun _ _ _ _=>rfl
  validExact:=fun _ _ _ _ _ _ _ _ _ _ _=>Iff.rfl
  beforeExact:=fun _ _ _ _ _ _ _ _ _ _ _ _ _=>Iff.rfl

def omegaTransport : AtomTransport Codes.omega where
  recode:=fun _ t=>t
  idExact:=fun _=>rfl
  supportExact:=by intro f t a;change (0:Nat)=1  ↔  ∃ b,(0:Nat)=1∧f b=a;simp
  inverseExact:=fun _ _ _ _=>rfl
  validExact:=fun _ _ _ _ _ _ _ _ _ _ _=>Iff.rfl
  beforeExact:=fun _ _ _ _ _ _ _ _ _ _ _ _ _=>Iff.rfl

def sumRecode {A C : Codes} (T : AtomTransport A) (U : AtomTransport C) (f : Nat  →  Nat) (t : Nat) : Nat :=
  let i:=(decode t).1
  let w:=(decode t).2
  encode i (if i=0 then T.recode f w else if i=2 then U.recode f w else w)

theorem sumRecodeEncode {A C : Codes} (T : AtomTransport A) (U : AtomTransport C) (f : Nat  →  Nat) (i w : Nat) :
    sumRecode T U f (encode i w)=encode i (if i=0 then T.recode f w else if i=2 then U.recode f w else w) := by
  unfold sumRecode
  rw [decoded]

theorem prefSupportEval (A C : Codes) (a i w : Nat) :
    RawSupport (Codes.prefixed A C) a (encode i w)  ↔  
      (i=0∧RawSupport A a w)∨(i=2∧RawSupport C a w) := by
  change at2 (supportSum A.support C.support) a (encode i w)=1  ↔  _
  rw [supportSumNat]
  by_cases h0:i=0 <;> by_cases h2:i=2 <;> simp [h0,h2,RawSupport] at *

theorem prefSumSupportEnc {A C : Codes} (T : AtomTransport A) (U : AtomTransport C) (f : Nat → Nat) (i w a : Nat) :
    RawSupport (Codes.prefixed A C) a (sumRecode T U f (encode i w)) ↔  ∃ b,RawSupport (Codes.prefixed A C) b (encode i w)∧f b=a := by
  rw [sumRecodeEncode,prefSupportEval]
  by_cases h0:i=0
  · have ne:i≠2:=by omega
    simp only [h0,ite_true,ite_false,true_and,false_and,or_false,prefSupportEval,Nat.reduceEqDiff]
    exact T.supportExact f w a
  · by_cases h2:i=2
    · simp only [h0,h2,ite_true,ite_false,true_and,false_and,false_or,prefSupportEval,Nat.reduceEqDiff]
      exact U.supportExact f w a
    · simp only [h0,h2,ite_false,false_and,false_or,prefSupportEval,exists_false]

theorem prefSumSupport {A C : Codes} (T : AtomTransport A) (U : AtomTransport C) (f : Nat → Nat) (t a : Nat) :
    RawSupport (Codes.prefixed A C) a (sumRecode T U f t) ↔  ∃ b,RawSupport (Codes.prefixed A C) b t∧f b=a := by
  rw [←encoded t]
  exact prefSumSupportEnc T U f _ _ a

theorem prefValidEval (A C : Codes) (r : PR 3) (p i w : Nat) :
    at2 ((Codes.prefixed A C).valid r) p (encode i w)=
      if i=0 then at2 (A.valid r) p w else if i=1 then (if w=0 then 1 else 0) else if i=2 then at2 (C.valid r) p w else 0 :=
  validSumNat (A.valid r) (C.valid r) p i w

theorem prefBeforeEval (A C : Codes) (r : PR 3) (p i j w v : Nat) :
    at3 ((Codes.prefixed A C).before r) p (encode i w) (encode j v)=
      if i < j then 1 else if i=j then if i=0 then at3 (A.before r) p w v else if i=2 then at3 (C.before r) p w v else 0 else 0 :=
  beforeSumNat (A.before r) (C.before r) p i j w v

theorem prefSumId {A C : Codes} (T : AtomTransport A) (U : AtomTransport C) (t : Nat) :
    sumRecode T U id t=t := by
  rw [←encoded t,sumRecodeEncode,T.idExact,U.idExact]
  split <;> simp

theorem prefSumInverseEnc {A C : Codes} (T : AtomTransport A) (U : AtomTransport C) (f g : Nat → Nat) (i w : Nat)
    (inv : RawInverse (Codes.prefixed A C) f g (encode i w)) :
    sumRecode T U g (sumRecode T U f (encode i w))=encode i w := by
  rw [sumRecodeEncode]
  by_cases h0:i=0
  · rw [ite_eq_left h0,sumRecodeEncode,ite_eq_left h0,T.inverseExact f g w]
    intro a ha
    exact inv a ((prefSupportEval A C a i w).mpr (.inl ⟨h0,ha⟩))
  · by_cases h2:i=2
    · rw [ite_eq_right h0,ite_eq_left h2,sumRecodeEncode,ite_eq_right h0,ite_eq_left h2,U.inverseExact f g w]
      intro a ha
      exact inv a ((prefSupportEval A C a i w).mpr (.inr ⟨h2,ha⟩))
    · rw [ite_eq_right h0,ite_eq_right h2,sumRecodeEncode,ite_eq_right h0,ite_eq_right h2]

theorem prefSumValidEnc {A C : Codes} (T : AtomTransport A) (U : AtomTransport C)
    (r s : PR 3) (p q : Nat) (f g : Nat → Nat) (i w : Nat)
    (hR : BaseLT r p) (hS : BaseLT s q) (inv : RawInverse (Codes.prefixed A C) f g (encode i w))
    (ag : RawAgrees (Codes.prefixed A C) r s p q f (encode i w) (encode i w)) :
    at2 ((Codes.prefixed A C).valid s) q (sumRecode T U f (encode i w))=1 ↔ 
    at2 ((Codes.prefixed A C).valid r) p (encode i w)=1 := by
  rw [sumRecodeEncode,prefValidEval,prefValidEval]
  by_cases h0:i=0
  · simp only [h0,ite_true]
    exact T.validExact r s p q f g w hR hS
      (fun a h=>inv a ((prefSupportEval A C a i w).mpr (.inl ⟨h0,h⟩)))
      (fun a b ha hb=>ag a b ((prefSupportEval A C a i w).mpr (.inl ⟨h0,ha⟩))
        ((prefSupportEval A C b i w).mpr (.inl ⟨h0,hb⟩)))
  · by_cases h1:i=1
    · simp only [h0,h1,ite_false,ite_true,Nat.reduceEqDiff]
    · by_cases h2:i=2
      · simp only [h0,h1,h2,ite_false,ite_true,Nat.reduceEqDiff]
        exact U.validExact r s p q f g w hR hS
          (fun a h=>inv a ((prefSupportEval A C a i w).mpr (.inr ⟨h2,h⟩)))
          (fun a b ha hb=>ag a b ((prefSupportEval A C a i w).mpr (.inr ⟨h2,ha⟩))
            ((prefSupportEval A C b i w).mpr (.inr ⟨h2,hb⟩)))
      · simp only [h0,h1,h2,ite_false]

theorem prefSumBeforeEnc {A C : Codes} (T : AtomTransport A) (U : AtomTransport C)
    (r s : PR 3) (p q : Nat) (f g : Nat → Nat) (i j w v : Nat)
    (hR : BaseLT r p) (hS : BaseLT s q)
    (iw : RawInverse (Codes.prefixed A C) f g (encode i w)) (iv : RawInverse (Codes.prefixed A C) f g (encode j v))
    (ag : RawAgrees (Codes.prefixed A C) r s p q f (encode i w) (encode j v)) :
    at3 ((Codes.prefixed A C).before s) q (sumRecode T U f (encode i w)) (sumRecode T U f (encode j v))=1 ↔ 
    at3 ((Codes.prefixed A C).before r) p (encode i w) (encode j v)=1 := by
  rw [sumRecodeEncode,sumRecodeEncode,prefBeforeEval,prefBeforeEval]
  by_cases lt:i < j
  · simp only [lt,ite_true]
  · by_cases e:i=j
    · subst j
      by_cases h0:i=0
      · simp only [Nat.lt_irrefl,ite_false,ite_true,h0,eq_self]
        exact T.beforeExact r s p q f g w v hR hS
          (fun a ha=>iw a ((prefSupportEval A C a i w).mpr (.inl ⟨h0,ha⟩)))
          (fun a ha=>iv a ((prefSupportEval A C a i v).mpr (.inl ⟨h0,ha⟩)))
          (fun a b ha hb=>ag a b ((prefSupportEval A C a i w).mpr (.inl ⟨h0,ha⟩))
            ((prefSupportEval A C b i v).mpr (.inl ⟨h0,hb⟩)))
      · by_cases h2:i=2
        · simp only [Nat.lt_irrefl,ite_false,ite_true,h0,h2,eq_self,Nat.reduceEqDiff]
          exact U.beforeExact r s p q f g w v hR hS
            (fun a ha=>iw a ((prefSupportEval A C a i w).mpr (.inr ⟨h2,ha⟩)))
            (fun a ha=>iv a ((prefSupportEval A C a i v).mpr (.inr ⟨h2,ha⟩)))
            (fun a b ha hb=>ag a b ((prefSupportEval A C a i w).mpr (.inr ⟨h2,ha⟩))
              ((prefSupportEval A C b i v).mpr (.inr ⟨h2,hb⟩)))
        · simp only [Nat.lt_irrefl,ite_false,ite_true,h0,h2,eq_self]
    · simp only [lt,e,ite_false]

def prefTransport {A C : Codes} (T : AtomTransport A) (U : AtomTransport C) : AtomTransport (Codes.prefixed A C) where
  recode:=sumRecode T U
  idExact:=prefSumId T U
  supportExact:=prefSumSupport T U
  inverseExact:=by
    intro f g t inv
    rw [←encoded t] at inv ⊢
    exact prefSumInverseEnc T U f g _ _ inv
  validExact:=by
    intro r s p q f g t hR hS inv ag
    rw [←encoded t] at inv ag ⊢
    exact prefSumValidEnc T U r s p q f g _ _ hR hS inv ag
  beforeExact:=by
    intro r s p q f g t u hR hS iw iv ag
    rw [←encoded t,←encoded u] at ag ⊢
    rw [←encoded t] at iw
    rw [←encoded u] at iv
    exact prefSumBeforeEnc T U r s p q f g _ _ _ _ hR hS iw iv ag

#print axioms prefTransport
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation.Host


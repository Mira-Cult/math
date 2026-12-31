import OrdinalAnalysisAdaptersBuchholzPi11Proof436.UObjectProof

/-! Exact semantics of the literal U_N sentence, independently of its
derivation. The declared PR image, not an arbitrary set restriction,
is the order whose transfinite induction is asserted. -/
set_option autoImplicit false
set_option maxHeartbeats 50000
namespace ParameterFreeReaders.ObjectID.Named
open L2Logic.L2 L2Logic.Indexed
open PALogic.Spec.PA (Env)
open Aperture.KB Aperture.Bridge Aperture.Code
open ParameterFreeReaders.Buchholz ParameterFreeReaders.Buchholz.Relative
attribute [local irreducible] PALogic.PRRepresentation.compile imagePR canonical

private theorem indexedAnd {U : Type} (M : U→Nat→Prop) (a : Env) (s : IndexEnv U) (p q : F) :
    (p.and q).holdsIndexed M a s ↔ p.holdsIndexed M a s ∧ q.holdsIndexed M a s := by
  classical
  simp only [Form.and,Form.holdsIndexed]
  exact ⟨fun h=>⟨Classical.byContradiction (fun hn=>h (fun hp=>False.elim (hn hp))),Classical.byContradiction (fun hn=>h (fun _=>hn))⟩,fun ⟨hp,hq⟩ h=>h hp hq⟩

private theorem indexedIff {U : Type} (M : U→Nat→Prop) (a : Env) (s : IndexEnv U) (p q : F) :
    (p.iff q).holdsIndexed M a s ↔ (p.holdsIndexed M a s ↔ q.holdsIndexed M a s) := by
  rw [Form.iff,indexedAnd]
  exact ⟨fun ⟨h,g⟩=>⟨h,g⟩,fun h=>⟨h.mp,h.mpr⟩⟩

theorem imageDefinitionExact {U : Type} (M : U→Nat→Prop) (a : Env) (s : IndexEnv U) (N : Nat) :
    (imageDefinition N).holdsIndexed M a s ↔
      ∀ t,M (s (imageIndex N+1)) t ↔ test imagePR N t=1 := by
  unfold imageDefinition
  change (∀ t,(Form.iff (.mem (.var 0) (imageIndex N+1)) (imageGraph N)).holdsIndexed M (a.update 0 t) s) ↔ _
  apply forall_congr' fun t=>?_
  rw [indexedIff,imageGraphExact]
  simp [Form.holdsIndexed,PALogic.Spec.PA.Term.eval,PALogic.Spec.PA.Env.update]

private theorem coreRenameU (p : Formula) (r : Nat→Nat) (h : Core p) :
    Core (p.rename r) := by
  induction p generalizing r with
  | atom i xs =>
    unfold Core at h
    split at h <;> try contradiction
    all_goals simp_all only [Formula.atom.injEq]
    all_goals trivial
  | bot=>trivial
  | imp p q ih jh=>exact ⟨ih r h.1,jh r h.2⟩
  | all p ih=>exact ih (liftRen r) h

private theorem coreConjU {p q : Formula} (hp : Core p) (hq : Core q) : Core (p.conj q) :=
  ⟨⟨hp,⟨hq,trivial⟩⟩,trivial⟩

private theorem imageCore (m : Nat) :
    Core (transfinite ((finiteCutFormula m 1).conj (rowAtom m (.var 0)))
      orderTemplate (rowAtom (m+1) (.var 0))) := by
  have hm : Core ((finiteCutFormula m 1).conj (rowAtom m (.var 0))) :=
    coreConjU (coreConjU (by trivial) (by trivial)) (by trivial)
  have hl : Core orderTemplate := by trivial
  have hp : Core (rowAtom (m+1) (.var 0)) := by trivial
  exact ⟨⟨hm,⟨⟨hl,coreRenameU _ _ hm,coreRenameU _ _ hp⟩,hp⟩⟩,hm,hp⟩

def sourceRestriction (m : Nat) : Formula :=
  (finiteCutFormula m 1).conj (rowAtom m (.var 0))

theorem imageTISource {U : Type} (M : U→Nat→Prop) (a : Env) (s : IndexEnv U)
    (m : Nat) (P : U) :
    Holds (arithmeticModel (sourceSets M (s.update (m+2) P))) (sourceEnv [] a)
      (transfinite (sourceRestriction m) orderTemplate (rowAtom (m+1) (.var 0))) ↔
      TI (fun t=>cutDomain m 1 (code t) ∧ M (s (m+1)) (code t)) LT (fun t=>M P (code t)) := by
  rw [transfiniteFormulaExact]
  have eM : encodedPredicate (sourceSets M (s.update (m+2) P)) (sourceEnv [] a) (sourceRestriction m) =
      (fun t=>cutDomain m 1 (code t) ∧ M (s (m+1)) (code t)) := by
    funext t
    apply propext
    unfold encodedPredicate sourceRestriction
    let V := sourceSets M (s.update (m+2) P)
    let ν := extend (code t) (sourceEnv [] a)
    change ¬(Holds (arithmeticModel V) ν (finiteCutFormula m 1) →
      ¬Holds (arithmeticModel V) ν (rowAtom m (.var 0))) ↔
      cutDomain m 1 (code t) ∧ M (s (m+1)) (code t)
    rw [finiteCutFormulaExact,holdsRow]
    change ¬((Buchholz.Legal (uncode (code t)) ∧ LT (uncode (code t)) (D 0 (B m 1))) →
          ¬M ((s.update (m+2) P) (m+1)) (code (uncode (code t)))) ↔ _
    rw [uncode_code,show (s.update (m+2) P) (m+1)=s (m+1) by
      simp [IndexEnv.update]]
    change ¬(_→¬_) ↔ (Buchholz.Legal (uncode (code t)) ∧ LT (uncode (code t)) (D 0 (B m 1))) ∧ _
    rw [uncode_code]
    classical
    exact ⟨fun h=>⟨Classical.byContradiction (fun hn=>h (fun hp=>False.elim (hn hp))),Classical.byContradiction (fun hn=>h (fun _=>hn))⟩,fun ⟨hp,hq⟩ h=>h hp hq⟩
  have eP : encodedPredicate (sourceSets M (s.update (m+2) P)) (sourceEnv [] a) (rowAtom (m+1) (.var 0)) =
      (fun t=>M P (code t)) := by
    funext t
    apply propext
    unfold encodedPredicate
    rw [holdsRow]
    change M ((s.update (m+2) P) (m+2)) (code (uncode (code t))) ↔ M P (code t)
    simp only [IndexEnv.update,ite_true,uncode_code]
  rw [eM,eP]

theorem imageTIExact {U : Type} (M : U→Nat→Prop) (a : Env) (s : IndexEnv U) (N : Nat) :
    (imageTI N).holdsIndexed M a s ↔
      ∀ P : U, TI (fun t=>cutDomain (imageIndex N) 1 (code t) ∧ M (s (imageIndex N+1)) (code t))
        LT (fun t=>M P (code t)) := by
  unfold imageTI
  simp only [Form.holdsIndexed]
  apply forall_congr' fun P=>?_
  let p := transfinite ((finiteCutFormula (imageIndex N) 1).conj (rowAtom (imageIndex N) (.var 0)))
      orderTemplate (rowAtom (imageIndex N+1) (.var 0))
  have tr : Tr actualAtoms [] p (canonical actualAtoms [] [] p) :=
    (canonicalSpec actualAtoms [] [] p (by simp)).1
  exact (tr.coreHolds M _ (by simp [good]) (imageCore (imageIndex N)) a).trans
    (imageTISource M a s (imageIndex N) P)

def ImageDomain (N : Nat) (t : Buchholz.Term) : Prop := ∃ a, RawGenerated N a ∧ t=D 0 a

theorem imageDomainExact (N : Nat) (t : Buchholz.Term) :
    ImageDomain N t ↔ test imagePR N (code t)=1 := by
  rw [imagePRExact]
  constructor
  · rintro ⟨a,h,rfl⟩; exact ⟨a,h,rfl⟩
  · rintro ⟨a,h,e⟩; exact ⟨a,h,code_injective e⟩

theorem imageDomainInCut (N : Nat) (t : Buchholz.Term) (h : ImageDomain N t) :
    cutDomain (imageIndex N) 1 (code t) := by
  obtain ⟨a,ha,rfl⟩:=h
  obtain ⟨x,hx⟩:=(rawGeneratedExact N a).mp ha
  rw [←hx]
  unfold cutDomain
  rw [uncode_code]
  refine ⟨x.val.property.1,LT.arg ?_⟩
  cases e:x.val.val with
  | zero=>exact LT.zero
  | cons i b c=>
    have hb:=x.val.property.2
    rw [e] at hb
    exact LT.index (by unfold imageIndex; have := hb.1; omega)

theorem generatedUSemantics {U : Type} (M : U→Nat→Prop) (a : Env) (s : IndexEnv U) (N : Nat) :
    (generatedUFormula N).holdsIndexed M a s ↔
      (∃ S : U,∀ t,M S t ↔ test imagePR N t=1) ∧
      (∀ P : U, TI (ImageDomain N) LT (fun t=>M P (code t))) := by
  classical
  unfold generatedUFormula Form.ex1
  change (¬∀ S : U, ¬(Form.and (imageDefinition N) (imageTI N)).holdsIndexed M a (s.update (imageIndex N+1) S)) ↔ _
  have ex : (¬∀ S : U, ¬(Form.and (imageDefinition N) (imageTI N)).holdsIndexed M a (s.update (imageIndex N+1) S)) ↔
      ∃ S : U,(Form.and (imageDefinition N) (imageTI N)).holdsIndexed M a (s.update (imageIndex N+1) S) :=
    ⟨fun h=>Classical.byContradiction (fun hn=>h (fun S hs=>hn ⟨S,hs⟩)),fun ⟨S,hS⟩ h=>h S hS⟩
  rw [ex]
  constructor
  · rintro ⟨S,h⟩
    have h':=(indexedAnd M a _ _ _).mp h
    have hS:∀ t,M S t ↔ test imagePR N t=1 := by
      simpa [IndexEnv.update] using (imageDefinitionExact M a _ N).mp h'.1
    refine ⟨⟨S,hS⟩,?_⟩
    have hT:= (imageTIExact M a _ N).mp h'.2
    have hm : (fun t=>cutDomain (imageIndex N) 1 (code t) ∧
          M ((s.update (imageIndex N+1) S) (imageIndex N+1)) (code t)) = ImageDomain N := by
      funext t
      apply propext
      rw [show (s.update (imageIndex N+1) S) (imageIndex N+1)=S by simp [IndexEnv.update],hS,←imageDomainExact]
      exact ⟨And.right,fun h=>⟨imageDomainInCut N t h,h⟩⟩
    rwa [hm] at hT
  · rintro ⟨⟨S,hS⟩,hT⟩
    refine ⟨S,(indexedAnd M a _ _ _).mpr ⟨?_,?_⟩⟩
    · apply (imageDefinitionExact M a _ N).mpr
      simpa [IndexEnv.update] using hS
    · apply (imageTIExact M a _ N).mpr
      have hm : (fun t=>cutDomain (imageIndex N) 1 (code t) ∧
          M ((s.update (imageIndex N+1) S) (imageIndex N+1)) (code t)) = ImageDomain N := by
        funext t
        apply propext
        rw [show (s.update (imageIndex N+1) S) (imageIndex N+1)=S by simp [IndexEnv.update],hS,←imageDomainExact]
        exact ⟨And.right,fun h=>⟨imageDomainInCut N t h,h⟩⟩
      rwa [hm]

#print axioms generatedUSemantics
end ParameterFreeReaders.ObjectID.Named

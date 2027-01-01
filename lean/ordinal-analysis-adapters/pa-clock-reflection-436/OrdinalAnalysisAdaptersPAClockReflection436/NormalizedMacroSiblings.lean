import OrdinalAnalysisAdaptersPAClockReflection436.NormalizedMacroPadding
import OrdinalAnalysisAdaptersPAClockReflection436.NormalizedMacroRule
import OrdinalAnalysisAdaptersPAClockReflection436.RawMacroQuantifiers
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 16000000
set_option linter.unusedSimpArgs false
namespace PALogic.Spec.PA.Signed.MacroPrefix.RawFamily
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed
open PALogic.Spec.PA.Signed.MacroPrefix
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
/-- True binary source arity: selected branches agree on the actual
rule tag and, for existential introduction, the same retained witness. -/
structure Stable (f:RawFamily)(M:Type)[Ops M][Model M]:Prop where
  tag : ∀ p i j:M,f.valid p→f.tagM p i=f.tagM p j
  witness : ∀ p i j:M,f.valid p→f.tagM p i=lit 4→f.witnessM p i=f.witnessM p j

theorem k2Stable :Stable k2 M where
  tag:=by intro p i j h;obtain ⟨n,hn,hs⟩:=belowLit 6 _ ((K2.guardExact p).mp h).1;rw [k2Tag p i n hn hs,k2Tag p j n hn hs]
  witness:=by intro p i j h t;change at2 PR.zero p i=at2 PR.zero p j;unfold at2;rw [Equations.zero,Equations.zero]
theorem k3Stable :Stable k3 M where
  tag:=by intro p i j h;obtain ⟨n,hn,hs⟩:=belowLit 4 _ ((K3.guardExact p).mp h).1;rw [k3Tag p i n hn hs,k3Tag p j n hn hs]
  witness:=by intro p i j h t;change at2 PR.zero p i=at2 PR.zero p j;unfold at2;rw [Equations.zero,Equations.zero]
theorem allDistStable :Stable allDist M where
  tag:=by intro p i j h;obtain ⟨n,hn,hs⟩:=belowLit 6 _ ((AllDist.guardExact p).mp h).1;rw [allDistTag p i n hn hs,allDistTag p j n hn hs]
  witness:=by
    intro p i j h t
    obtain ⟨n,hn,hs⟩:=belowLit 6 _ ((AllDist.guardExact p).mp h).1
    have H:n=0∨n=1∨n=2∨n=3∨n=4∨n=5:=by omega
    rcases H with rfl|rfl|rfl|rfl|rfl|rfl
    · exact False.elim (litNe 8 4 (by decide) ((allDistTag p i 0 (by decide) hs).symm.trans t))
    · exact False.elim (litNe 8 4 (by decide) ((allDistTag p i 1 (by decide) hs).symm.trans t))
    · exact False.elim (litNe 3 4 (by decide) ((allDistTag p i 2 (by decide) hs).symm.trans t))
    · exact (AllDist.witnessRead p i 3 (by decide) hs).trans (AllDist.witnessRead p j 3 (by decide) hs).symm
    · exact (AllDist.witnessRead p i 4 (by decide) hs).trans (AllDist.witnessRead p j 4 (by decide) hs).symm
    · exact False.elim (litNe 1 4 (by decide) ((allDistTag p i 5 (by decide) hs).symm.trans t))
theorem allVacuousStable :Stable allVacuous M where
  tag:=by intro p i j h;obtain ⟨n,hn,hs⟩:=belowLit 2 _ ((AllVacuous.guardExact p).mp h).1;rw [allVacuousTag p i n hn hs,allVacuousTag p j n hn hs]
  witness:=by
    intro p i j h t
    obtain ⟨n,hn,hs⟩:=belowLit 2 _ ((AllVacuous.guardExact p).mp h).1
    have H:n=0∨n=1:=by omega
    rcases H with rfl|rfl
    · exact False.elim (litNe 8 4 (by decide) ((allVacuousTag p i 0 (by decide) hs).symm.trans t))
    · exact False.elim (litNe 3 4 (by decide) ((allVacuousTag p i 1 (by decide) hs).symm.trans t))
end PALogic.Spec.PA.Signed.MacroPrefix.RawFamily

namespace PALogic.Spec.PA.Signed.NormalizedMacro
open Aperture.Bridge Aperture.Code Aperture.PRA Aperture.PRA.Packed
open PALogic.Spec.PA.Signed PALogic.Spec.PA.Signed.MacroPrefix
open PALogic.Spec.PA.Signed.MacroPrefix.RawFamily
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Model M]
attribute [local instance] Classical.propDecidable
theorem tagStable (f:RawFamily)(S:Stable f M)(s i j:M)(h:Valid f s):tagM f s i=tagM f s j:=by
  rcases casesValid f s h with ⟨p,r,hp,hm,rfl⟩|⟨p,r,k,hp,hm,t,rfl⟩
  · rw [normalTag,normalTag,S.tag p i j hp]
  · rw [pendingTag,pendingTag]
theorem binaryRankEqual (f:RawFamily)(S:Stable f M)(s i j:M)(h:Valid f s)
    (t:tagM f s i=lit 1∨tagM f s i=lit 4):equalRank f s i=equalRank f s j:=by
  rw [equalRankExact,equalRankExact,commonTailExact,commonTailExact,tagStable f S s i j h]
  rcases t with t|t
  · have q:tagM f s j=lit 1:=(tagStable f S s i j h).symm.trans t
    rw [q,ite_eq_left rfl,ite_eq_left rfl]
  · have q:tagM f s j=lit 4:=(tagStable f S s i j h).symm.trans t
    rw [q,ite_eq_right (litNe 4 1 (by decide)),ite_eq_right (litNe 4 1 (by decide)),ite_eq_left rfl,ite_eq_left rfl]
theorem existWitnessStable (f:RawFamily)(L:Law f M)(S:Stable f M)(s i j:M)(h:Valid f s)(t:tagM f s i=lit 4):
    F (G (G (ruleM f s i)))=F (G (G (ruleM f s j))):=by
  rcases casesValid f s h with ⟨p,r,hp,hm,rfl⟩|⟨p,r,k,hp,hm,e,rfl⟩
  · have ni:f.tagM p i≠lit 8:=by intro e;rw [normalTag,ite_eq_left e] at t;exact litNe 2 4 (by decide) t
    have ti:f.tagM p i=lit 4:=by rwa [normalTag,ite_eq_right ni] at t
    have tj:f.tagM p j=lit 4:=(S.tag p i j hp).symm.trans ti
    have nj:f.tagM p j≠lit 8:=by rw [tj];exact litNe 4 8 (by decide)
    rw [ruleNormal,ruleNormal,ite_eq_right ni,ite_eq_right nj,ti,tj]
    by_cases iz:i=Z <;> by_cases jz:j=Z <;> simp only [iz,jz,true_and,not_false_eq_true,and_false,ite_eq_left rfl,ite_true,ite_false,NormalizedIdentity.viewM,sndPair,fstPair]
    all_goals try rw [rawWitness f L p i hp]
    all_goals try rw [rawWitness f L p j hp]
    all_goals simpa only [iz,jz] using S.witness p i j hp ti
  · rw [pendingTag] at t;exact False.elim (litNe 2 4 (by decide) t)
#print axioms binaryRankEqual
#print axioms existWitnessStable
end PALogic.Spec.PA.Signed.NormalizedMacro

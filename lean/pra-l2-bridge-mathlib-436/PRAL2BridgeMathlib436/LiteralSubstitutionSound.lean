import PRAL2BridgeMathlib436.LiteralSubstitutionConnectives
import PRAL2BridgeMathlib436.LiteralSubstitutionBinder

/-! Full internal capture-safe semantic substitution for the actual
raw formula language, by original object arithmetic strong induction. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge Aperture.Code LogicCommon.Hilbert
open ModelArithmetic
open Aperture.PRA Aperture.PRA.Packed
open scoped Aperture.PRA.Packed
variable {T : L2.Form→Prop} {Γ : List L2.Form}

theorem subTagSplit (num : Bool) (ts : Fin 5→Term)
    (ok:D T Γ (graph (subGuard num subP subX subT) ts (.num 1))) (goal:L2.Form)
    (cases:∀ tag<7,D T (Γ++[graph (formTagTest subP tag) ts (.num 1)]) goal) : D T Γ goal := by
  let ps := (List.range 7).map (formTagTest subP)
  refine graphFiniteCaseSplit (subGuard num subP subX subT) ps ?_ ts ok goal ?_
  · intro M _ _ xs hh
    have hv:formHeightM (xs 4)≠Z:=by
      have e:=(subGuardIff num subP subX subT xs).mp hh
      simpa only [subP,Equations.proj] using e.1
    obtain ⟨i,hi,ht⟩:=validTagFinite _ hv
    refine ⟨formTagTest subP i,List.mem_map.mpr ⟨i,List.mem_range.mpr hi,rfl⟩,?_⟩
    apply (formTagTestIff subP i xs).mpr
    rw [subP,Equations.proj];exact ht
  · intro f hf
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hf
    exact cases i (List.mem_range.mp hi)

theorem iffFromDerivability (p q : L2.Form)
    (rule:∀ Δ,(∀ f∈Γ,f∈Δ)→(D T Δ p↔D T Δ q)) : D T Γ (.iff p q) := by
  apply (under T Γ).and_intro
  · apply introImp
    let Δ:=Γ++[p]
    exact (rule Δ (fun f h=>List.mem_append_left _ h)).mp (hyp (List.mem_append_right _ (List.mem_singleton_self _)))
  · apply introImp
    let Δ:=Γ++[q]
    exact (rule Δ (fun f h=>List.mem_append_left _ h)).mpr (hyp (List.mem_append_right _ (List.mem_singleton_self _)))

theorem subProofStep {R S : Nat} (h:InstanceRules T Γ R S) (num : Bool) (X Y : Nat) (xy:X≠Y) :
    D T (Γ++[indPrefix X Y ((subPredicate S num).compile (scopeOne (.var X)))])
      ((subPredicate S num).compile (scopeOne (.var Y))) := by
  let P:=indPrefix X Y ((subPredicate S num).compile (scopeOne (.var X)))
  let Δ:=Γ++[P]
  apply subPredicateIntro S num (.var Y)
  intro x t a b
  let ts:=subArgs (.var Y) x t a b
  let E:=Δ++[graph (subGuard num subP subX subT) ts (.num 1)]
  have ok:D T E (graph (subGuard num subP subX subT) ts (.num 1)):=hyp (List.mem_append_right _ (List.mem_singleton_self _))
  refine subTagSplit num ts ok _ ?_
  intro tag ht
  let F:=E++[graph (formTagTest subP tag) ts (.num 1)]
  have te:D T F (graph (formTagTest subP tag) ts (.num 1)):=hyp (List.mem_append_right _ (List.mem_singleton_self _))
  have ok':D T F (graph (subGuard num subP subX subT) ts (.num 1)):=weaken ok (fun q h=>List.mem_append_left _ h)
  have pr:D T F P:=hyp (by simp [F,E,Δ])
  have ext : ∀ f∈Γ,f∈F:=fun f hf=>List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hf))
  let L:=(satCode S (subResult num subP subX subT) subA subB).compile ts
  let R':=(satCode S subP (subAProg num subX subT subA) (subBProg num subX subT subB)).compile ts
  change D T F (.iff L R')
  have binder (tag : Nat) (ht:tag=5∨tag=6)
      (te:D T F (graph (formTagTest subP tag) ts (.num 1))) : D T F (.iff L R') := by
    have g:=subTagGuardProof num tag ts ok' te
    refine subShadowSplit num tag ts g _ ?_
    intro shadow
    let J:=F++[graph (shadowBranch num tag shadow) ts (.num 1)]
    have js : ∀ f∈F,f∈J:=fun f h=>List.mem_append_left _ h
    have b0:D T J (graph (shadowBranch num tag shadow) ts (.num 1)):=hyp (List.mem_append_right _ (List.mem_singleton_self _))
    have bg:=binderSubGuardProof num tag shadow ts (weaken g js) b0
    apply iffFromDerivability L R'
    intro K ks
    exact subBinderTruth (h.weaken (fun f h=>ks _ (js _ (ext _ h)))) num tag ht shadow X Y xy (weaken pr (fun f h=>ks _ (js _ h))) x t a b (weaken bg ks)
  have e:tag=0∨tag=1∨tag=2∨tag=3∨tag=4∨tag=5∨tag=6:=by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · apply iffFromDerivability L R'
    intro J js
    exact subAtomicTruth (h.weaken (fun f h=>js _ (ext _ h))) num 0 (Or.inl rfl) ts (weaken ok' js) (weaken te js)
  · apply iffFromDerivability L R'
    intro J js
    exact subAtomicTruth (h.weaken (fun f h=>js _ (ext _ h))) num 1 (Or.inr rfl) ts (weaken ok' js) (weaken te js)
  · apply iffFromDerivability L R'
    intro J js
    exact subMembershipTruth (h.weaken (fun f h=>js _ (ext _ h))) num ts (weaken ok' js) (weaken te js)
  · apply iffFromDerivability L R'
    intro J js
    exact subImpTruth (h.weaken (fun f h=>js _ (ext _ h))) num X Y xy (weaken pr js) x t a b (weaken ok' js) (weaken te js)
  · apply iffFromDerivability L R'
    intro J js
    exact subNegTruth (h.weaken (fun f h=>js _ (ext _ h))) num X Y xy (weaken pr js) x t a b (weaken ok' js) (weaken te js)
  · exact binder 5 (Or.inl rfl) te
  · exact binder 6 (Or.inr rfl) te

theorem formulaSubstitutionSound {R S : Nat} (h:InstanceRules T Γ R S) (num : Bool) :
    D T Γ ((Relation.all (subPredicate S num)).compile Fin.elim0) := by
  apply Relation.compileStrongInduction _ _ []
  intro X Y xy _ _ _ _ _ _
  exact subProofStep h num X Y xy

theorem formulaSubstitutionApply {R S : Nat} (h:InstanceRules T Γ R S) (num : Bool) (p x t a b : Term)
    (ok:D T Γ (graph (subGuard num subP subX subT) (subArgs p x t a b) (.num 1))) :
    D T Γ (.iff ((satCode S (subResult num subP subX subT) subA subB).compile (subArgs p x t a b))
      ((satCode S subP (subAProg num subX subT subA) (subBProg num subX subT subB)).compile (subArgs p x t a b))) := by
  have q:=Relation.allCompileElim (T:=T) (Γ:=Γ) (m:=0) (subPredicate S num) Fin.elim0 p (formulaSubstitutionSound h num)
  exact subPredicateElim S num p x t a b q ok

theorem computedSubstitutionIff {m : Nat} {R S : Nat} (h:InstanceRules T Γ R S) (num : Bool)
    (p x t a b : PR m) (ts : Fin m→Term) (ok:D T Γ (graph (subGuard num p x t) ts (.num 1))) :
    D T Γ ((satCode S (subResult num p x t) a b).compile ts) ↔
      D T Γ ((satCode S p (subAProg num x t a) (subBProg num x t b)).compile ts) := by
  let gs:=subPrograms p x t a b
  have branch {Δ : List L2.Form} (ext:∀ f∈Γ,f∈Δ) (zs:Fin 5→Term)
      (ds:∀ i,D T Δ (graph (gs i) ts (zs i))) :
    D T Δ ((satCode S (subResult num p x t) a b).compile ts) ↔
      D T Δ ((satCode S p (subAProg num x t a) (subBProg num x t b)).compile ts) := by
    let pv:=zs 4;let xv:=zs 3;let tv:=zs 2;let av:=zs 1;let bv:=zs 0
    have dg:= (subGuardValue num p x t a b ts pv xv tv av bv (ds 4) (ds 3) (ds 2) (ds 1) (ds 0)).mp (weaken ok ext)
    have zseq:subArgs pv xv tv av bv=zs:=by
      funext i
      refine Fin.cases rfl (fun j=>Fin.cases rfl (fun k=>Fin.cases rfl (fun l=>Fin.cases rfl (fun n=>Fin.cases rfl (fun v=>Fin.elim0 v) n) l) k) j) i
    have res:=formulaSubstitutionApply (h.weaken ext) num pv xv tv av bv dg
    rw [zseq] at res
    have l:=subReadLeft S num p x t a b ts zs ds
    have r:=subReadRight S num p x t a b ts zs ds
    let H:=under T Δ
    exact ⟨fun q=>r.mpr (mp (H.iff_mp res) (l.mp q)),fun q=>l.mpr (mp (H.iff_mpr res) (r.mp q))⟩
  constructor
  · intro q
    apply withGraphValues gs ts _
    intro Δ zs ext ds
    exact (branch ext zs ds).mp (weaken q ext)
  · intro q
    apply withGraphValues gs ts _
    intro Δ zs ext ds
    exact (branch ext zs ds).mpr (weaken q ext)

#print axioms formulaSubstitutionSound
#print axioms formulaSubstitutionApply
#print axioms computedSubstitutionIff
end L2Logic.CodedOmega.Literal.L2Transfer

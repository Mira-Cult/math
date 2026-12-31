import PRAL2BridgeMathlib436.LiteralFormulaScopeConnectives
import PRAL2BridgeMathlib436.LiteralFormulaScopeQuantifier

/-! Exact internal free-variable satisfaction invariance for the original
raw formula checker and coded-model satisfaction relation. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.CodedOmega.Literal.L2Transfer
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge Aperture.Code LogicCommon.Hilbert
open ModelArithmetic
variable {T : L2.Form→Prop} {Γ : List L2.Form}

theorem scopeBranch {R S : Nat} (h:InstanceRules T Γ R S)
    (x y : Nat) (xy:x≠y) (tag : Nat) (ht:tag<7)
    (pref:D T Γ (indPrefix x y ((scopePredicate S).compile (scopeOne (.var x)))))
    (a b c d : Term) (ok:D T Γ (graph scopeMain (scopeArgs (.var y) a b c d) (.num 1)))
    (te:D T Γ (graph (formTagTest scopeP tag) (scopeArgs (.var y) a b c d) (.num 1))) :
    D T Γ (satAt S (.var y) a b) ↔ D T Γ (satAt S (.var y) c d) := by
  have e:tag=0∨tag=1∨tag=2∨tag=3∨tag=4∨tag=5∨tag=6:=by omega
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact scopeAtomicTruth h 0 (Or.inl rfl) _ _ _ _ _ ok te
  · exact scopeAtomicTruth h 1 (Or.inr rfl) _ _ _ _ _ ok te
  · exact scopeMemTruth h _ _ _ _ _ ok te
  · exact ⟨scopeImpForward h x y xy pref a b c d ok te,scopeImpBackward h x y xy pref a b c d ok te⟩
  · exact scopeNegTruth h x y xy pref a b c d ok te
  · exact scopeAllTruth h x y xy 5 (Or.inl rfl) pref a b c d ok te
  · exact scopeAllTruth h x y xy 6 (Or.inr rfl) pref a b c d ok te

theorem scopeProofStep {R S : Nat} (h:InstanceRules T Γ R S) (x y : Nat) (xy:x≠y) :
    D T (Γ++[indPrefix x y ((scopePredicate S).compile (scopeOne (.var x)))]) ((scopePredicate S).compile (scopeOne (.var y))) := by
  let P:=indPrefix x y ((scopePredicate S).compile (scopeOne (.var x)))
  let Δ:=Γ++[P]
  apply scopePredicateIntro S (.var y)
  intro a b c d
  let E:=Δ++[graph scopeMain (scopeArgs (.var y) a b c d) (.num 1)]
  have ok:D T E (graph scopeMain (scopeArgs (.var y) a b c d) (.num 1)):=hyp (by simp [E])
  apply scopeTagSplit (scopeArgs (.var y) a b c d) ok _
  intro t ht
  let F:=E++[graph (formTagTest scopeP t) (scopeArgs (.var y) a b c d) (.num 1)]
  have te:D T F (graph (formTagTest scopeP t) (scopeArgs (.var y) a b c d) (.num 1)):=hyp (by simp [F])
  have ok':D T F (graph scopeMain (scopeArgs (.var y) a b c d) (.num 1)):=weaken ok (fun q h=>List.mem_append_left _ h)
  have pr:D T F P:=hyp (by simp [F,E,Δ])
  have ext : ∀ f∈Γ,f∈F:=fun f h=>List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h))
  let L:=satAt S (.var y) a b
  let R':=satAt S (.var y) c d
  apply (under T F).and_intro
  · apply introImp
    let J:=F++[L]
    have ex:∀ q∈F,q∈J:=fun q h=>List.mem_append_left _ h
    exact (scopeBranch (h.weaken (fun q h=>ex _ (ext _ h))) x y xy t ht (weaken pr ex) a b c d (weaken ok' ex) (weaken te ex)).mp (hyp (List.mem_append_right _ (List.mem_singleton_self _)))
  · apply introImp
    let J:=F++[R']
    have ex:∀ q∈F,q∈J:=fun q h=>List.mem_append_left _ h
    exact (scopeBranch (h.weaken (fun q h=>ex _ (ext _ h))) x y xy t ht (weaken pr ex) a b c d (weaken ok' ex) (weaken te ex)).mpr (hyp (List.mem_append_right _ (List.mem_singleton_self _)))

theorem formulaScopeSound {R S : Nat} (h:InstanceRules T Γ R S) :
    D T Γ ((Relation.all (scopePredicate S)).compile Fin.elim0) := by
  apply Relation.compileStrongInduction _ _ []
  intro x y xy _ _ _ _ _ _
  have eq (z : Nat) : Fin.cases (.var z) (Fin.elim0 : Fin 0→Term)=scopeOne (.var z):=by
    funext i;exact Fin.cases rfl (fun j=>Fin.elim0 j) i
  rw [eq x,eq y]
  exact scopeProofStep h x y xy

theorem formulaScopeApply {R S : Nat} (h:InstanceRules T Γ R S) (p a b c d : Term)
    (ok:D T Γ (graph scopeMain (scopeArgs p a b c d) (.num 1))) :
    D T Γ (.iff (satAt S p a b) (satAt S p c d)) := by
  have r:=Relation.allCompileElim (T:=T) (Γ:=Γ) (m:=0) (scopePredicate S) Fin.elim0 p (formulaScopeSound h)
  have eq : Fin.cases p (Fin.elim0 : Fin 0→Term)=scopeOne p:=by
    funext i;exact Fin.cases rfl (fun j=>Fin.elim0 j) i
  rw [eq] at r
  exact scopePredicateElim S p a b c d r ok

#print axioms formulaScopeSound
#print axioms formulaScopeApply
end L2Logic.CodedOmega.Literal.L2Transfer

import ArithmeticHenkin.DefinableSubstitution

/-! Actual original ACA0 axiom/rule soundness on the arithmetic
definable-set expansion of a PA model with two predicate constants. -/
set_option autoImplicit false
namespace L2Logic.ACA0.DefinableSets
open L2Logic.L2
universe u
variable {M : Type u} (A : Arithmetic M) {P Q : M→Prop}

structure PAWithPredicates (A : Arithmetic M) (P Q : M→Prop) : Prop where
  succNeZero : ∀ v,A.succ v≠A.zero
  succInject : ∀ {v w},A.succ v=A.succ w→v=w
  addZero : ∀ v,A.add v A.zero=v
  addSucc : ∀ v w,A.add v (A.succ w)=A.succ (A.add v w)
  mulZero : ∀ v,A.mul v A.zero=A.zero
  mulSucc : ∀ v w,A.mul v (A.succ w)=A.add (A.mul v w) v
  lessZero : ∀ v,¬A.less v A.zero
  lessSucc : ∀ v w,A.less v (A.succ w)↔A.less v w∨v=w
  induction : ∀ (q : M→Prop),Def A P Q 1 (fun a=>q (a 0))→
    q A.zero→(∀ v,q v→q (A.succ v))→∀ v,q v

theorem holdOr (a : NEnv M) (s : SEnv A P Q) (p q : Form) :
    holds A (.or p q) a s↔holds A p a s∨holds A q a s := by
  change (¬holds A p a s→holds A q a s)↔_
  classical
  exact ⟨fun h=>if hp:holds A p a s then .inl hp else .inr (h hp),fun h hn=>h.elim (fun hp=>False.elim (hn hp)) id⟩
theorem holdAnd (a : NEnv M) (s : SEnv A P Q) (p q : Form) :
    holds A (.and p q) a s↔holds A p a s∧holds A q a s := by
  change ¬(holds A p a s→¬holds A q a s)↔_
  classical
  exact ⟨fun h=>⟨Classical.byContradiction fun np=>h (fun hp=>False.elim (np hp)),
    Classical.byContradiction fun nq=>h (fun _=>nq)⟩,fun h i=>i h.1 h.2⟩
theorem holdIff (a : NEnv M) (s : SEnv A P Q) (p q : Form) :
    holds A (.iff p q) a s↔(holds A p a s↔holds A q a s) := by
  rw [Form.iff,holdAnd]
  exact ⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩
theorem holdEx1 (a : NEnv M) (s : SEnv A P Q) (X : Nat) (p : Form) :
    holds A (.ex1 X p) a s↔∃ S,holds A p a (upd s X S) := by
  change (¬∀ S,¬holds A p a (upd s X S))↔_
  classical
  exact ⟨fun h=>Classical.byContradiction fun n=>h (fun S hs=>n ⟨S,hs⟩),
    fun ⟨S,hS⟩ h=>h S hS⟩

def Valid (A : Arithmetic M) (P Q : M→Prop) (p : Form) : Prop :=
  ∀ a : NEnv M,∀ s : SEnv A P Q,holds A p a s

theorem actualComprehension (p : Form) (x X : Nat) (h : IsArith p) (fresh:X∉p.freeSetVars) :
    Valid A P Q (CodedOmega.arithCA x X p) := by
  intro a s
  rw [CodedOmega.arithCA,holdEx1]
  obtain ⟨S,hS⟩:=comprehension A P Q p h a s x
  refine ⟨S,?_⟩
  intro v
  rw [holdIff]
  change (upd s X S X).val (upd a x v x)↔holds A p (upd a x v) (upd s X S)
  simp only [upd,ite_true]
  exact (hS v).trans (holds_update1_of_not_mem A p X S fresh _ _).symm

theorem actualInduction (H : PAWithPredicates A P Q) (p : Form) (hp : IsArith p)
    (x : Nat) (h0 : SafeSubst0 x .zero p) (hs : SafeSubst0 x (.succ (.var x)) p) :
    Valid A P Q (inductionAx x p) := by
  intro a s base step v
  let q : M→Prop:=fun w=>holds A p (upd a x w) s
  obtain ⟨S,e⟩:=comprehension A P Q p hp a s x
  have hq : Def A P Q 1 (fun z=>q (z 0)) := by
    have eq : (fun z : Fin 1→M=>S.val (z 0))=fun z=>q (z 0) := by
      funext z; exact propext (e (z 0))
    exact eq ▸ S.property
  apply H.induction q hq
  · exact (holds_subst0 A p x .zero h0 a s).mp base
  · intro w hw
    have h:=(holds_subst0 A p x (.succ (.var x)) hs (upd a x w) s).mp (step w hw)
    simp only [termEval,upd_idem] at h
    have eq:upd a x w x=w:=by simp [upd]
    rw [eq] at h
    exact h

theorem axiomSound (H : PAWithPredicates A P Q) {p : Form} (d : L2Logic.ACA0.Axiom p) :
    Valid A P Q p := by
  cases d with
  | k1 _ _=>exact fun _ _ hp _=>hp
  | k2 _ _ _=>exact fun _ _ h g v=>h v (g v)
  | k3 _ _=>exact fun _ _ h p=>Classical.byContradiction fun n=>h n p
  | all0Dist _ _ _=>exact fun _ _ h g v=>h v (g v)
  | all0Vacuous x p hx=>exact fun a s h v=>(holds_update0_of_not_mem A p x v hx a s).mpr h
  | all0Elim x t p hs=>exact fun a s h=>(holds_subst0 A p x t hs a s).mpr (h (termEval A a t))
  | all1Dist _ _ _=>exact fun _ _ h g v=>h v (g v)
  | all1Vacuous X p hx=>exact fun a s h S=>(holds_update1_of_not_mem A p X S hx a s).mpr h
  | all1Elim X Y p hs=>exact fun a s h=>(holds_subst1 A p X Y hs a s).mpr (h (s Y))
  | eqRefl _=>exact fun _ _=>rfl
  | eqSubst x t u p ht hu=>
    intro a s h d
    have e:=(holds_subst0 A p x t ht a s).mp d
    change termEval A a t=termEval A a u at h
    rw [h] at e
    exact (holds_subst0 A p x u hu a s).mpr e
  | pa1 t=>exact fun a _=>H.succNeZero (termEval A a t)
  | pa2 t u=>exact fun _ _=>H.succInject
  | pa3 t=>exact fun a _=>H.addZero (termEval A a t)
  | pa4 t u=>exact fun a _=>H.addSucc (termEval A a t) (termEval A a u)
  | pa5 t=>exact fun a _=>H.mulZero (termEval A a t)
  | pa6 t u=>exact fun a _=>H.mulSucc (termEval A a t) (termEval A a u)
  | ltZero t=>exact fun a _=>H.lessZero (termEval A a t)
  | ltSucc t u=>
    intro a s
    rw [holdIff,holdOr]
    exact H.lessSucc (termEval A a t) (termEval A a u)
  | ind x p hp h0 hs=>exact actualInduction A H p hp x h0 hs
  | arithComp x X p hp fresh=>exact actualComprehension A p x X hp fresh

theorem sourceSound (H : PAWithPredicates A P Q) {T : Form→Prop}
    (hT : ∀ p,T p→Valid A P Q p) {p : Form} (d : L2Logic.ACA0.Derives T p) :
    Valid A P Q p := by
  induction d with
  | ax h=>exact axiomSound A H h
  | extra h=>exact hT _ h
  | mp _ _ ih jh=>exact fun a s=>ih a s (jh a s)
  | gen0 x _ ih=>exact fun a s v=>ih (upd a x v) s
  | gen1 X _ ih=>exact fun a s S=>ih a (upd s X S)

#print axioms actualComprehension
#print axioms actualInduction
#print axioms sourceSound
end L2Logic.ACA0.DefinableSets

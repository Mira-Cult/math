import L2Logic.IndexedSemantics

/-! Satisfaction depends only on a formula's free variables. This
allows the same indexed-model semantics to use finite literal
assignment codes or ordinary total valuation functions. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.Indexed
open PALogic.Spec.PA L2Logic.L2

theorem evalAgree (t : Term) (a b : Env)
    (h : ∀ x∈t.vars, a x=b x) : t.eval a=t.eval b := by
  induction t with
  | var x => exact h x (by simp [Term.vars])
  | zero => rfl
  | succ t ih => simp only [Term.vars] at h; simp [Term.eval,ih h]
  | add t u ih jh =>
    simp only [Term.vars,List.mem_append] at h
    simp [Term.eval,ih (fun x hx=>h x (.inl hx)),jh (fun x hx=>h x (.inr hx))]
  | mul t u ih jh =>
    simp only [Term.vars,List.mem_append] at h
    simp [Term.eval,ih (fun x hx=>h x (.inl hx)),jh (fun x hx=>h x (.inr hx))]

theorem agrees {U : Type} (M : U→Nat→Prop) (p : L2.Form) :
    ∀ a b : Env, ∀ A B : IndexEnv U,
      (∀ x∈p.freeNumVars, a x=b x) →
      (∀ X∈p.freeSetVars, A X=B X) →
      (p.holdsIndexed M a A ↔ p.holdsIndexed M b B) := by
  induction p with
  | eq t u =>
    intro a b A B h _
    simp only [L2.Form.freeNumVars,List.mem_append] at h
    simp [L2.Form.holdsIndexed,evalAgree t a b (fun x hx=>h x (.inl hx)),
      evalAgree u a b (fun x hx=>h x (.inr hx))]
  | lt t u =>
    intro a b A B h _
    simp only [L2.Form.freeNumVars,List.mem_append] at h
    simp [L2.Form.holdsIndexed,evalAgree t a b (fun x hx=>h x (.inl hx)),
      evalAgree u a b (fun x hx=>h x (.inr hx))]
  | mem t X =>
    intro a b A B h g
    have e := evalAgree t a b h
    simp [L2.Form.holdsIndexed,e,g X (by simp [L2.Form.freeSetVars])]
  | imp p q ih jh =>
    intro a b A B h g
    simp only [L2.Form.freeNumVars,L2.Form.freeSetVars,List.mem_append] at h g
    simp only [L2.Form.holdsIndexed,ih a b A B (fun x hx=>h x (.inl hx)) (fun x hx=>g x (.inl hx)),
      jh a b A B (fun x hx=>h x (.inr hx)) (fun x hx=>g x (.inr hx))]
  | neg p ih =>
    intro a b A B h g
    simp only [L2.Form.holdsIndexed,ih a b A B h g]
  | all0 x p ih =>
    intro a b A B h g
    apply forall_congr' fun v=>ih _ _ A B ?_ g
    intro y hy
    by_cases e : y=x
    · simp [Env.update,e]
    · simp only [Env.update,e,ite_false]
      apply h y
      simp [L2.Form.freeNumVars,List.mem_filter,hy,e]
  | all1 X p ih =>
    intro a b A B h g
    apply forall_congr' fun i=>ih a b _ _ h ?_
    intro Y hY
    by_cases e : Y=X
    · simp [IndexEnv.update,e]
    · simp only [IndexEnv.update,e,ite_false]
      apply g Y
      simp [L2.Form.freeSetVars,List.mem_filter,hY,e]

def restrict (e : Nat→Nat) (vs : List Nat) : CodedOmega.Assignment :=
  vs.map fun v=>(v,e v)

theorem restrict_agrees (e : Nat→Nat) (vs : List Nat) (x : Nat) (h : x∈vs) :
    CodedOmega.lookup (restrict e vs) x=e x := by
  induction vs with
  | nil => simp at h
  | cons v vs ih =>
    by_cases ne : x=v
    · subst x; simp [restrict,CodedOmega.lookup]
    · have hm := (List.mem_cons.mp h).resolve_left ne
      simpa [restrict,CodedOmega.lookup,ne] using ih hm

theorem indexedValid_of_coded {R S : CodedOmega.Real} (h : CodedOmega.Compositional R S)
    {p : L2.Form} (valid : ∀ a b, CodedOmega.Sat S a b p) :
    ∀ (a b : Nat→Nat), p.holdsIndexed (CodedOmega.member R) a b := by
  intro a b
  let a' := restrict a p.freeNumVars
  let b' := restrict b p.freeSetVars
  have truth := (codedEquivalent R p a' b').mp ((CodedOmega.adequacy h p a' b').mp (valid a' b'))
  exact (agrees (CodedOmega.member R) p _ _ _ _
    (fun x hx=>restrict_agrees a p.freeNumVars x hx)
    (fun x hx=>restrict_agrees b p.freeSetVars x hx)).mp truth

#print axioms agrees
#print axioms indexedValid_of_coded
end L2Logic.Indexed

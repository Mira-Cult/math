import ArithmeticHenkin.FirstOrderTruth

/-! The term model validates the actual PA formula induction schema
with exactly the two fixed predicates. External full induction on all
subsets of the nonstandard number carrier is not assumed. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace L2Logic.ACA0.FirstOrder
open L2Logic.L2
open PALogic.Spec.PA (Term)
open L2Logic.ACA0.DefinableSets
variable {T : Form→Prop} (s : Seed T)
noncomputable section

theorem evalAgree {M : Type} (A : Arithmetic M) (t:Term)(a b:Nat→M)
    (h:∀ x∈t.vars,a x=b x):termEval A a t=termEval A b t:=by
  induction t with
  | var x=>exact h x (by simp [Term.vars])
  | zero=>rfl
  | succ t ih=>simp [termEval,ih h]
  | add t u ih jh | mul t u ih jh =>
    simp only [Term.vars,List.mem_append] at h
    simp [termEval,ih (fun x hx=>h x (.inl hx)),jh (fun x hx=>h x (.inr hx))]

theorem holdsAgree {M : Type} (A : Arithmetic M) {P Q : M→Prop} (p:Form)
    (a b:Nat→M)(z:SEnv A P Q)(h:∀ x∈p.freeNumVars,a x=b x):
    holds A p a z↔holds A p b z:=by
  induction p generalizing a b z with
  | eq t u | lt t u=>
    simp only [Form.freeNumVars,List.mem_append] at h
    simp only [holds,evalAgree A t a b (fun x hx=>h x (.inl hx)),evalAgree A u a b (fun x hx=>h x (.inr hx))]
  | mem t X=>simp only [holds,evalAgree A t a b h]
  | imp p q ih jh=>
    simp only [Form.freeNumVars,List.mem_append] at h
    simp only [holds,ih a b z (fun x hx=>h x (.inl hx)),jh a b z (fun x hx=>h x (.inr hx))]
  | neg p ih=>simp only [holds,ih a b z h]
  | all0 x p ih=>
    simp only [holds]
    apply forall_congr'
    intro v
    apply ih _ _ z
    intro y hy
    by_cases e:y=x
    · simp [upd,e]
    · simp only [upd,e,ite_false]
      apply h
      simp [Form.freeNumVars,hy,e]
  | all1 X p ih=>
    simp only [holds]
    exact forall_congr' fun v=>ih a b (upd z X v) h

def closeNum : List Nat→Form→Form
  | [],p=>p
  | x::xs,p=>.all0 x (closeNum xs p)
theorem closeNumArith (xs:List Nat)(p:Form)(h:IsArith p):IsArith (closeNum xs p):=by
  induction xs with
  | nil=>exact h
  | cons x xs ih=>exact ih
theorem closeNumNames (xs:List Nat)(p:Form)(h:twoNames p):twoNames (closeNum xs p):=by
  induction xs with
  | nil=>exact h
  | cons x xs ih=>exact ih
theorem closeNumProof (xs:List Nat)(p:Form)(d:Derives T p):Derives T (closeNum xs p):=by
  induction xs with
  | nil=>exact d
  | cons x xs ih=>exact .gen0 x ih

def fillEnv {M:Type}(xs:List Nat)(a b:Nat→M):Nat→M:=
  match xs with
  | []=>a
  | x::xs=>fillEnv xs (upd a x (b x)) b
theorem fillEnvDone {M:Type}(xs:List Nat)(a b:Nat→M)(x:Nat)(h:x∈xs∨a x=b x):
    fillEnv xs a b x=b x:=by
  induction xs generalizing a with
  | nil=>exact h.resolve_left (by simp)
  | cons y xs ih=>
    apply ih
    rcases h with h|h
    · rcases List.mem_cons.mp h with rfl|h
      · exact .inr (by simp [upd])
      · exact .inl h
    · exact .inr (by by_cases he:x=y <;> simp [upd,he,h])
theorem closeNumSpecialize {M:Type}(A:Arithmetic M){P Q:M→Prop}
    (xs:List Nat)(p:Form)(a b:Nat→M)(z:SEnv A P Q):
    holds A (closeNum xs p) a z→holds A p (fillEnv xs a b) z:=by
  induction xs generalizing a with
  | nil=>exact id
  | cons x xs ih=>exact fun h=>ih (upd a x (b x)) (h (b x))

theorem validProof {p:Form}(hp:IsArith p)(hs:twoNames p)(d:Derives T p)
    (a:Nat→Number s):holds (arithmetic s) p a (canonSets s):=by
  let xs:=p.freeNumVars
  have dc:=closeNumProof xs p d
  have h:holds (arithmetic s) (closeNum xs p) (canonEnv s) (canonSets s):=
    (truthCanonical s _ (closeNumArith xs p hp) (closeNumNames xs p hs)).mpr (s.hasProof dc)
  have v:=closeNumSpecialize (arithmetic s) xs p (canonEnv s) a (canonSets s) h
  exact (holdsAgree (arithmetic s) p _ _ (canonSets s)
    (fun x hx=>fillEnvDone xs _ _ x (.inl hx))).mp v

theorem zeroSafe (p:Form)(x:Nat):SafeSubst0 x .zero p:=by
  induction p <;> simp_all [SafeSubst0,Term.vars]
theorem succSelfSafe (p:Form)(x:Nat):SafeSubst0 x (.succ (.var x)) p:=by
  induction p <;> simp_all [SafeSubst0,Term.vars]
  all_goals exact Decidable.em _

theorem sourceInduction (p:Form)(hp:IsArith p)(hs:twoNames p)
    (a:Nat→Number s)(x:Nat)
    (base:holds (arithmetic s) p (upd a x (arithmetic s).zero) (canonSets s))
    (step:∀ v,holds (arithmetic s) p (upd a x v) (canonSets s)→
      holds (arithmetic s) p (upd a x ((arithmetic s).succ v)) (canonSets s)):
    ∀ v,holds (arithmetic s) p (upd a x v) (canonSets s):=by
  let h0:=zeroSafe p x
  let h1:=succSelfSafe p x
  have H:=validProof s (p:=inductionAx x p)
    (by exact ⟨L2Logic.ACA0.Context.arithSubstitution p x .zero hp,⟨⟨hp,L2Logic.ACA0.Context.arithSubstitution p x (.succ (.var x)) hp⟩,hp⟩⟩)
    (by unfold twoNames inductionAx; simp only [Form.freeSetVars,List.mem_append,setNamesSubst]; exact fun X h=>hs X (by simpa only [or_self] using h))
    (.ax (.ind x p hp h0 h1)) a
  apply H
  · exact (holds_subst0 (arithmetic s) p x .zero h0 a (canonSets s)).mpr base
  · intro v h
    apply (holds_subst0 (arithmetic s) p x (.succ (.var x)) h1 (upd a x v) (canonSets s)).mpr
    simp only [termEval,upd_idem]
    have e:upd a x v x=v:=by simp [upd]
    rw [e]
    exact step v h

theorem modelAxioms : PAFormulaModel (arithmetic s) (predicate s 0) (predicate s 1) := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,sourceInduction s⟩
  · intro v
    obtain ⟨t,rfl⟩:=Quotient.exists_rep v
    change mkNumber s (.succ t)≠mkNumber s .zero
    intro h
    exact (s.hasNeg _).mp (s.hasAx (.pa1 t)) ((numberEqual s _ _).mp h)
  · intro v w
    obtain ⟨t,rfl⟩:=Quotient.exists_rep v
    obtain ⟨u,rfl⟩:=Quotient.exists_rep w
    change mkNumber s (.succ t)=mkNumber s (.succ u)→mkNumber s t=mkNumber s u
    rw [numberEqual,numberEqual]
    exact s.hasMp (s.hasAx (.pa2 t u))
  · intro v
    obtain ⟨t,rfl⟩:=Quotient.exists_rep v
    change mkNumber s (.add t .zero)=mkNumber s t
    exact (numberEqual s _ _).mpr (s.hasAx (.pa3 t))
  · intro v w
    obtain ⟨t,rfl⟩:=Quotient.exists_rep v
    obtain ⟨u,rfl⟩:=Quotient.exists_rep w
    change mkNumber s (.add t (.succ u))=mkNumber s (.succ (.add t u))
    exact (numberEqual s _ _).mpr (s.hasAx (.pa4 t u))
  · intro v
    obtain ⟨t,rfl⟩:=Quotient.exists_rep v
    change mkNumber s (.mul t .zero)=mkNumber s .zero
    exact (numberEqual s _ _).mpr (s.hasAx (.pa5 t))
  · intro v w
    obtain ⟨t,rfl⟩:=Quotient.exists_rep v
    obtain ⟨u,rfl⟩:=Quotient.exists_rep w
    change mkNumber s (.mul t (.succ u))=mkNumber s (.add (.mul t u) t)
    exact (numberEqual s _ _).mpr (s.hasAx (.pa6 t u))
  · intro v
    obtain ⟨t,rfl⟩:=Quotient.exists_rep v
    change ¬s.Has (.lt t .zero)
    exact (s.hasNeg _).mp (s.hasAx (.ltZero t))
  · intro v w
    obtain ⟨t,rfl⟩:=Quotient.exists_rep v
    obtain ⟨u,rfl⟩:=Quotient.exists_rep w
    change s.Has (.lt t (.succ u))↔s.Has (.lt t u)∨mkNumber s t=mkNumber s u
    rw [numberEqual,←s.hasOr]
    have e: s.Has (.iff (.lt t (.succ u)) (.or (.lt t u) (.eq t u))):=s.hasAx (.ltSucc t u)
    obtain ⟨l,r⟩:=(s.hasAnd _ _).mp e
    exact ⟨s.hasMp l,s.hasMp r⟩

/-- First-order model completeness for arithmetical sentences with
the two original free predicates. No second-order derivability appears. -/
theorem complete (p:Form)(hp:IsArith p)(hs:twoNames p)
    (valid:∀ (M:Type)(A:Arithmetic M)(P Q:M→Prop),PAFormulaModel A P Q→
      ∀ a,holds A p a (baseSets A P Q)) :
    Derives (fun _=>False) p := by
  apply Classical.byContradiction
  intro no
  have c:Cons (fun _=>False) [.neg p]:=by
    intro d
    apply no
    exact fromDeny (Γ:=[]) d
  let s : Seed (fun _=>False):=⟨[.neg p],c⟩
  have h:=valid (Number s) (arithmetic s) (predicate s 0) (predicate s 1) (modelAxioms s) (canonEnv s)
  have yes: s.Has p:=(truthCanonical s p hp hs).mp h
  exact s.hasClash yes (s.hasHyp (n:=0) (by simp [s,Seed.stage]))

#print axioms modelAxioms
#print axioms complete
end
end L2Logic.ACA0.FirstOrder

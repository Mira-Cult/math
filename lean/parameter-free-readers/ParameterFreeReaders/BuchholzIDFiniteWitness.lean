import ParameterFreeReaders.BuchholzIDSequent

namespace ParameterFreeReaders.Buchholz.ID
open ParameterFreeReaders.Buchholz

def Proof.simple : Proof → Prop
  | .ax _ => True
  | .conj _ _ x y => x.simple ∧ y.simple
  | .disj _ _ _ h | .all _ h | .ex _ _ h | .closure _ _ h => h.simple
  | _ => False

def Proof.depth : Proof → Nat
  | .ax _ | .ind .. | .least .. => 0
  | .conj _ _ x y | .R _ x y => max x.depth y.depth+1
  | .disj _ _ _ h | .all _ h | .ex _ _ h | .closure _ _ h
  | .J _ _ h | .S _ _ _ h | .E h | .D _ h => h.depth+1

theorem Proof.simpleSubst (h : Proof) (f : Nat → NTerm) (hs : h.simple) :
    (h.subst f).simple := by
  induction h generalizing f with
  | ax => trivial
  | conj A B x y ix iy => exact ⟨ix _ hs.1,iy _ hs.2⟩
  | disj A B r h ih | all A h ih | ex A t h ih | closure i t h ih => exact ih _ hs
  | _ => cases hs

theorem Proof.depthSubst (h : Proof) (f : Nat → NTerm) :
    (h.subst f).depth=h.depth := by
  induction h generalizing f <;> simp [Proof.subst,depth, *]

theorem Proof.identitySimple (p : Formula) : (Proof.identity p).simple := by
  induction p <;> simp [Proof.identity,Proof.simple, *]

theorem Proof.inductionSimple (F : Formula) (n : Nat) : (Proof.inductionProof F n).simple := by
  induction n with
  | zero => exact identitySimple _
  | succ n ih => exact ⟨ih,identitySimple _⟩

theorem numeralSucc (k : Nat) : numeralWord (k+1)=successorTerm (numeralWord k) :=
  (rawRepeatAppendOne 0 .zero k).symm

theorem numeralNonzero (k : Nat) : numeralWord (k+1)≠.zero := by
  intro h; cases h

/-- Uniform finite witness for the actual ordinary cut-free source
fragment. The fuel is a bound on stored finite depth, not on any
ordinal rank or number of numerical premise instances. -/
def simpleWitness (B : Bank) (truth : Nat → List Nat → Bool) :
    (k : Nat) → (h : Proof) → h.simple → h.depth≤k →
      Majorizer Proof (Proof.head B truth) (numeralWord (k+1)) h
  | 0,.ax Γ,_,_ => majorizerBuild (.axiom _ rfl (numeralNonzero 0))
  | 0,.conj A C x y,_,hd => False.elim (by change max x.depth y.depth+1≤0 at hd; omega)
  | 0,.disj A C r h,_,hd | 0,.all A h,_,hd | 0,.ex A t h,_,hd | 0,.closure i t h,_,hd =>
      False.elim (by change h.depth+1≤0 at hd; omega)
  | 0,.ind ..,hs,_ | 0,.least ..,hs,_ | 0,.J ..,hs,_ | 0,.R ..,hs,_
  | 0,.S ..,hs,_ | 0,.E ..,hs,_ | 0,.D ..,hs,_ => False.elim hs
  | k+1,.ax Γ,_,_ => majorizerBuild (.axiom _ rfl (numeralNonzero (k+1)))
  | k+1,.conj A C x y,hs,hd => by
      have hdx : x.depth≤k := by change max x.depth y.depth+1≤k+1 at hd; omega
      have hdy : y.depth≤k := by change max x.depth y.depth+1≤k+1 at hd; omega
      refine majorizerBuild (.ordinary _ (twoChildren x y) rfl _ (numeralNonzero k)
        (numeralSucc (k+1)) ⟨0,x,rfl⟩ ?_)
      intro n q hq
      cases n with
      | zero =>
        have e : x=q := Option.some.inj hq
        subst q; exact simpleWitness B truth k x hs.1 hdx
      | succ n =>
        cases n with
        | zero =>
          have e : y=q := Option.some.inj hq
          subst q; exact simpleWitness B truth k y hs.2 hdy
        | succ n => cases hq
  | k+1,.disj A C r h,hs,hd => by
      have hd' : h.depth≤k := by change h.depth+1≤k+1 at hd; omega
      refine majorizerBuild (.ordinary _ (oneChild h) rfl _ (numeralNonzero k)
        (numeralSucc (k+1)) ⟨0,h,rfl⟩ ?_)
      intro n q hq
      cases n with
      | zero =>
        have e : h=q := Option.some.inj hq
        subst q; exact simpleWitness B truth k h hs hd'
      | succ n => cases hq
  | k+1,.all A h,hs,hd => by
      have hd' : h.depth≤k := by change h.depth+1≤k+1 at hd; omega
      refine majorizerBuild (.ordinary _ (fun n=>some (h.subst (argSub (.num n)))) rfl _
        (numeralNonzero k) (numeralSucc (k+1)) ⟨0,_,rfl⟩ ?_)
      intro n q hq
      have e : h.subst (argSub (.num n))=q := Option.some.inj hq
      subst q
      exact simpleWitness B truth k _ (Proof.simpleSubst _ _ hs) (by rw [Proof.depthSubst]; exact hd')
  | k+1,.ex A t h,hs,hd => by
      have hd' : h.depth≤k := by change h.depth+1≤k+1 at hd; omega
      refine majorizerBuild (.ordinary _ (oneChild h) rfl _ (numeralNonzero k)
        (numeralSucc (k+1)) ⟨0,h,rfl⟩ ?_)
      intro n q hq
      cases n with
      | zero =>
        have e : h=q := Option.some.inj hq
        subst q; exact simpleWitness B truth k h hs hd'
      | succ n => cases hq
  | k+1,.closure i t h,hs,hd => by
      have hd' : h.depth≤k := by change h.depth+1≤k+1 at hd; omega
      refine majorizerBuild (.ordinary _ (oneChild h) rfl _ (numeralNonzero k)
        (numeralSucc (k+1)) ⟨0,h,rfl⟩ ?_)
      intro n q hq
      cases n with
      | zero =>
        have e : h=q := Option.some.inj hq
        subst q; exact simpleWitness B truth k h hs hd'
      | succ n => cases hq
  | _+1,.ind ..,hs,_ | _+1,.least ..,hs,_ | _+1,.J ..,hs,_ | _+1,.R ..,hs,_
  | _+1,.S ..,hs,_ | _+1,.E ..,hs,_ | _+1,.D ..,hs,_ => False.elim hs
termination_by k _ _ _ => k

def identityWitness (B : Bank) (truth : Nat → List Nat → Bool) (F : Formula) :
    (n : Nat) × Majorizer Proof (Proof.head B truth) (numeralWord n) (Proof.identity F) :=
  ⟨(Proof.identity F).depth+1,simpleWitness B truth _ _ (Proof.identitySimple F) (Nat.le_refl _)⟩

def inductionWitness (B : Bank) (truth : Nat → List Nat → Bool) (F : Formula) (n : Nat) :
    (k : Nat) × Majorizer Proof (Proof.head B truth) (numeralWord k) (Proof.inductionProof F n) :=
  ⟨(Proof.inductionProof F n).depth+1,
    simpleWitness B truth _ _ (Proof.inductionSimple F n) (Nat.le_refl _)⟩

#print axioms identityWitness
#print axioms inductionWitness

end ParameterFreeReaders.Buchholz.ID

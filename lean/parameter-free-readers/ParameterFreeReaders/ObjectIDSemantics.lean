
import ParameterFreeReaders.ObjectID

namespace ParameterFreeReaders.ObjectID

/-- Model of the relational first-order vocabulary; numeral constants
need not denote the standard naturals. The logical soundness proof
therefore also covers nonstandard arithmetic models. -/
structure Model (A : Type) where
  numeral : Nat → A
  atom : Nat → List A → Prop

def argValue {A : Type} (M : Model A) (ν : Nat → A) : Argument → A
  | .var i => ν i
  | .lit n => M.numeral n

def envExtend {A : Type} (x : A) (ν : Nat → A) : Nat → A
  | 0 => x
  | i+1 => ν i

def holds {A : Type} (M : Model A) (ν : Nat → A) : Formula → Prop
  | .atom i xs => M.atom i (xs.map (argValue M ν))
  | .bot => False
  | .imp p q => holds M ν p → holds M ν q
  | .all p => ∀ x, holds M (envExtend x ν) p

def holdsContext {A : Type} (M : Model A) (ν : Nat → A) (Γ : List Formula) : Prop :=
  ∀ p∈Γ, holds M ν p

theorem argRename {A : Type} (M : Model A) (ν : Nat → A) (r : Nat → Nat) (a : Argument) :
    argValue M ν (a.rename r)=argValue M (ν ∘ r) a := by cases a <;> rfl

theorem holdsRenameGeneric {A : Type} (M : Model A) (ν : Nat → A) (r : Nat → Nat) (p : Formula) :
    holds M ν (p.rename r) ↔ holds M (ν ∘ r) p := by
  induction p generalizing ν r with
  | atom s xs =>
    simp [holds,Formula.rename,List.map_map,Function.comp_def,argRename]
  | bot => rfl
  | imp p q ip iq => simp [holds,Formula.rename,ip,iq]
  | all p ih =>
    simp only [holds,Formula.rename]
    apply forall_congr'
    intro x
    rw [ih]
    have eq : envExtend x ν ∘ liftRen r=envExtend x (ν ∘ r) := by
      funext i; cases i <;> rfl
    rw [eq]

theorem argValueSubst {A : Type} (M : Model A) (ν : Nat → A)
    (s : Nat → Argument) (a : Argument) :
    argValue M ν (a.subst s)=argValue M (fun i => argValue M ν (s i)) a := by cases a <;> rfl

theorem holdsSubstGeneric {A : Type} (M : Model A) (ν : Nat → A)
    (s : Nat → Argument) (p : Formula) :
    holds M ν (p.subst s) ↔ holds M (fun i => argValue M ν (s i)) p := by
  induction p generalizing ν s with
  | atom j xs => simp [holds,Formula.subst,List.map_map,Function.comp_def,argValueSubst]
  | bot => rfl
  | imp p q ip iq => simp [holds,Formula.subst,ip,iq]
  | all p ih =>
    simp only [holds,Formula.subst]
    apply forall_congr'
    intro x
    rw [ih]
    have he : (fun i => argValue M (envExtend x ν) (liftArgSub s i)) =
        envExtend x (fun i => argValue M ν (s i)) := by
      funext i
      cases i with
      | zero => rfl
      | succ i =>
        change argValue M (envExtend x ν) ((s i).rename Nat.succ)=argValue M ν (s i)
        rw [argRename]
        rfl
    rw [he]

theorem derivesSound {Γ p} (d : Derives Γ p) {A : Type} (M : Model A) :
    ∀ ν, holdsContext M ν Γ → holds M ν p := by
  induction d with
  | hyp h => intro ν hg; exact hg _ h
  | impI d ih => intro ν hg h; exact ih ν (fun p hp => by
      rcases List.mem_cons.mp hp with he|hp
      · subst p; exact h
      · exact hg p hp)
  | impE d e ih ie => intro ν hg; exact ih ν hg (ie ν hg)
  | allI d ih =>
    intro ν hg x
    apply ih
    intro f hf
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hf
    apply (holdsRenameGeneric M (envExtend x ν) Nat.succ p).mpr
    exact hg p hp
  | allE v d ih =>
    intro ν hg
    apply (holdsRenameGeneric M ν (instRen v) _).mpr
    have eq : ν ∘ instRen v = envExtend (ν v) ν := by funext i; cases i <;> rfl
    rw [eq]
    exact ih ν hg (ν v)
  | allENum n d ih =>
    intro ν hg
    apply (holdsSubstGeneric M ν (numeralSub n) _).mpr
    have he : (fun i => argValue M ν (numeralSub n i))=envExtend (M.numeral n) ν := by
      funext i; cases i <;> rfl
    rw [he]
    exact ih ν hg (M.numeral n)
  | shiftVars d ih =>
    intro ν hg
    apply (holdsRenameGeneric M ν Nat.succ _).mpr
    apply ih
    intro p hp
    exact (holdsRenameGeneric M ν Nat.succ p).mp (hg _ (List.mem_map_of_mem (f := Formula.shift) hp))
  | weaken h d ih =>
    intro ν hg
    exact ih ν (fun p hp => hg p (h p hp))

#print axioms derivesSound

end ParameterFreeReaders.ObjectID


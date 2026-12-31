import OrdinalAnalysis.Aggregate
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace OrdinalAnalysis.Aggregate
universe u v
/-- Finite product enumeration of admitted dependent slots. This is used
only to locate an input expression in a finite cut, not to generate
the cut's aggregate target operator. -/
def finiteChoices : {n : Nat} → {A : Fin n→Type u} → ((i : Fin n)→List (A i)) → List ((i : Fin n)→A i)
  | 0,_,_ => [fun i=>Fin.elim0 i]
  | n+1,_,xs => (xs 0).flatMap fun a=>(finiteChoices (fun i : Fin n=>xs i.succ)).map (Fin.cases a)

theorem finiteChoicesMem {n : Nat} {A : Fin n→Type u} (xs : (i : Fin n)→List (A i))
    (a : (i : Fin n)→A i) (h : ∀ i,a i∈xs i) : a∈finiteChoices xs := by
  induction n with
  | zero=>
    simp [finiteChoices]
    funext i
    exact Fin.elim0 i
  | succ n ih =>
    rw [finiteChoices,List.mem_flatMap]
    refine ⟨a 0,h 0,?_⟩
    rw [List.mem_map]
    refine ⟨fun i=>a i.succ,ih _ _ (fun i=>h i.succ),?_⟩
    funext i
    exact Fin.cases rfl (fun _=>rfl) i

def derivationChoices {S : Type u} (F : Formation.{u,v} S) (b : Nat) :
    (n : Nat) → (s : S) → List (Derivation F b n s)
  | 0,_ => []
  | n+1,s =>
    (List.finRange (F.alternatives b s).length).flatMap fun i=>
      (finiteChoices (fun j : Fin (F.arity ((F.alternatives b s).get i))=>
        derivationChoices F b n (F.premise ((F.alternatives b s).get i) j))).map
      (fun cs=>⟨i,cs⟩)

theorem derivationChoicesMem {S : Type u} (F : Formation.{u,v} S) (b : Nat)
    (n : Nat) (s : S) (d : Derivation F b n s) : d∈derivationChoices F b n s := by
  induction n generalizing s with
  | zero=>exact PEmpty.elim d
  | succ n ih =>
    obtain ⟨i,cs⟩ := d
    rw [derivationChoices,List.mem_flatMap]
    refine ⟨i,by simp,?_⟩
    rw [List.mem_map]
    exact ⟨cs,finiteChoicesMem _ _ (fun j=>ih _ _),rfl⟩

#print axioms finiteChoicesMem
#print axioms derivationChoicesMem
end OrdinalAnalysis.Aggregate

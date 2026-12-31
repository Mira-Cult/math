import ParameterFreeReaders.BuchholzCollapseTransform

namespace ParameterFreeReaders.Buchholz.CollapseExample

inductive Proof where
  | ax
  | high
  | D (σ : Nat) (h : Proof)

def head : Proof → SourceHead Proof
  | .ax => .axiom
  | .high => .high 0 .ax (fun _ => True) (fun _ => .ax)
  | .D σ h => collapseHead Proof.D σ (head h)

theorem eligibleAll {h : Proof} {μ : Nat} {s : Proof} {E : Proof → Prop}
    {p : Proof → Proof} (heq : head h=.high μ s E p) : ∀ q,E q := by
  induction h generalizing μ s E p with
  | ax => cases heq
  | high =>
    cases heq
    intro q; trivial
  | D i h ih =>
    simp only [head] at heq
    cases hh : head h with
    | «axiom» => simp [hh,collapseHead] at heq
    | repetition q => simp [hh,collapseHead] at heq
    | ordinary p' => simp [hh,collapseHead] at heq
    | high m s' E' p' =>
      by_cases hi : m<i
      · simp [hh,collapseHead,hi] at heq
        obtain ⟨_,_,he,_⟩ := heq
        subst E
        exact ih hh
      · simp [hh,collapseHead,hi] at heq

def source : CollapseSource Proof head where
  Dsrc := Proof.D
  valid := fun _ _ => True
  headEq := fun _ _ _ => rfl
  repValid := fun _ _ => trivial
  ordValid := fun _ _ _ => trivial
  highSpecialValid := fun _ _ => trivial
  highGenuineValid := fun _ _ _ => trivial
  collapseEligible := fun _ heq _ => eligibleAll heq _

def highWitness : Majorizer Proof head (D 1 .zero) .high :=
  majorizerBuild (.high _ 0 .ax (fun _ => True) (fun _ => .ax) rfl rfl
    (fun u hu => by
      have eq : fundBranch (D 1 .zero) (.high u)=u := by simp [D,fundBranch,FundIndex.principal]
      rw [eq]
      exact majorizerBuild (head:=head) (.axiom Proof.ax rfl (by obtain ⟨c,rfl⟩ := hu; intro h; cases h)))
    (fun u hu _ _ _ => by
      have eq : fundBranch (D 1 .zero) (.high u)=u := by simp [D,fundBranch,FundIndex.principal]
      rw [eq]
      exact majorizerBuild (head:=head) (.axiom Proof.ax rfl (by obtain ⟨c,rfl⟩ := hu; intro h; cases h))))

def collapsed : Majorizer Proof head (D 0 (D 1 .zero)) (.D 0 .high) :=
  collapseMajorizer source _ 0 .high trivial highWitness

def actualChild : ActualMajorizerChild Proof head (D 0 (D 1 .zero)) (.D 0 .ax) :=
  repetitionChild rfl collapsed

#eval actualChild.b
#eval actualChild.path.indices

#print axioms actualChild

end ParameterFreeReaders.Buchholz.CollapseExample

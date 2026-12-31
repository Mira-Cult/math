import OrdinalAnalysis
import Init.Omega

set_option autoImplicit false
set_option warningAsError true
namespace OrdinalAnalysis.Transport.Examples
open Operational Capability.Reduction

abbrev S : Signature := ⟨Nat, Unit, Nat, Nat, Nat, Unit, Unit, Nat⟩

def enabled (x : S.State) (l : Label S) : Bool :=
  match l with
  | .quiet _ => decide (0 < x)
  | .answer _ _ => decide (x = 1)

abbrev T : Target S where
  source := fun _ => True
  contradiction := fun _ => False
  infer := fun _ => some ()
  ordinaryWitness := ⟨0,(),trivial,rfl⟩
  typed := fun p w => p = w
  enters := fun w x => x = w+1
  step := fun x l y => enabled x l = true ∧ y = x-1
  waiting := fun x _ => x = 1
  owns := fun _ _ _ => True
  legalReply := fun x _ _ => x = 1
  finished := fun x p => x = 0 ∧ p = 0
  belongs := fun _ _ => True
  consumed := fun x _ => x = 0
  edit := fun _ _ _ => False
  owed := fun _ _ _ => False
  normal := fun _ q => q = 0
  observeEdit := fun _ _ _ _ _ _ _ => False

abbrev M : Machine S where
  compile := id
  init := fun p => p+1
  view := id
  update := fun x l => if enabled x l then some (x-1) else none
  valid := fun _ => True
  invariant := fun _ _ => True

theorem strongCompiler : CompilationSpec T M :=
  ⟨fun _ _ => ⟨rfl,rfl⟩⟩

theorem actualUpdate (x : S.State) (l : Label S) (y : S.State) :
    M.update x l = some y ↔ T.step x l y := by
  change (if enabled x l then some (x-1) else none) = some y ↔
    enabled x l = true ∧ y = x-1
  cases enabled x l <;> simp [eq_comm]

theorem strongCorrespondence : CorrespondenceSpec T M := by
  constructor
  · intros; trivial
  · intro p x l y _ h
    exact (actualUpdate x l y).mp h
  · intro p x l y _ h
    exact ⟨y,(actualUpdate x l y).mpr h,trivial,trivial,rfl⟩
  · intro p x port n y _ h
    change decide (x = 1) = true ∧ y = x-1 at h
    have hx := of_decide_eq_true h.1
    have hy : y = 0 := by rw [h.2,hx]
    exact ⟨hx,trivial,hx,by simp [hx],hy⟩
  · intro p x l y port _ h hzero
    exact False.elim (by
      change x = 0 at hzero
      change enabled x l = true ∧ y = x-1 at h
      rw [hzero] at h
      cases l <;> simp [enabled] at h)
  · intro p x port n _ hw _
    exact ⟨x-1, by change decide (x = 1) = true ∧ x-1 = x-1; simp [show x = 1 from hw]⟩

theorem strongProgress : ProgressSpec T M := by
  constructor
  · intro p x _
    by_cases hx : x = 0
    · exact Or.inr (Or.inr ⟨0,hx,rfl⟩)
    · apply Or.inl
      refine ⟨(), x-1, ?_⟩
      change decide (0 < x) = true ∧ x-1 = x-1
      exact ⟨decide_eq_true (Nat.pos_of_ne_zero hx),rfl⟩
  · intro p x q _ h
    exact ⟨h.2,rfl⟩
  · intro p x q h
    exact False.elim h

theorem strongCertificate : CertificateSpec T M :=
  ⟨fun _ _ => ⟨trivial,trivial⟩,fun _ _ _ _ _ _ => ⟨trivial,trivial⟩⟩

theorem strongOperational : OperationalSpec T M :=
  ⟨strongCompiler,strongCorrespondence,strongProgress,strongCertificate,fun _ h => h.elim⟩

def O : Order Nat := ⟨fun _ => True, Nat.lt⟩

def strongRank : RankSpec M O where
  quote := id
  legal := fun _ _ => trivial
  strict := by
    intro p x l y _ hu
    have hs := (actualUpdate x l y).mp hu
    change y < x
    rw [hs.2]
    have hx : 0 < x := by
      cases l with
      | quiet _ => exact of_decide_eq_true hs.1
      | answer _ _ => have h : x = 1 := of_decide_eq_true hs.1; exact h.symm ▸ Nat.zero_lt_succ 0
    exact Nat.sub_lt hx (Nat.zero_lt_succ 0)

-- First profile: numerical proofs select even programs, all replies admitted.
abbrev N : TransportSource S where
  Proof := Nat
  Judgment := Unit
  admitted := fun _ => True
  contradiction := fun _ => False
  infer := fun _ => some ()
  normal := fun _ q => q = 0
  ordinaryWitness := ⟨0,(),trivial,rfl⟩

abbrev nMap : SourceTranslation N := ⟨fun p => 2*p,id⟩

def nFrag (_ : N.Proof) (w : S.Program) : Prop := w % 2 = 0

abbrev nSelection : Selection := ⟨S,N,T,M,nMap,RuntimePolicy.all S,nFrag⟩

theorem nAdm : SourceAdmissionPreserved N T nMap := fun _ _ => trivial
theorem nFragLaw : FragmentPreservingCompilation N M nMap nFrag := by
  intro p _
  change (2*p)%2=0
  exact Nat.mul_mod_right 2 p

theorem nCompiler : CompilerDictionary nSelection :=
  compilation strongCompiler nAdm nFragLaw

theorem nRuntime : RuntimeDictionary nSelection :=
  correspondence strongCorrespondence

theorem nOperational : OperationalSpec nSelection.weakTarget nSelection.weakMachine := by
  refine operational strongOperational nAdm nFragLaw ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro p x _ _ hs
    obtain ⟨arm,y,h⟩ := hs
    exact ⟨arm,y,h,rfl⟩
  · intro p x q _ _ h
    exact ⟨0,h.1,rfl⟩
  · intro p q _ h
    change q = 0
    change 2*q = 0 at h
    exact (Nat.mul_eq_zero.mp h).resolve_left (by decide)
  · intro; rfl
  · intro j k _
    cases j; cases k; rfl
  · intro p h; exact h
  · intro p h; exact h.elim

def nRank : RankSpec nSelection.weakMachine O := rank strongRank

theorem nKeep : PolicyReplyRetention N T M nMap (RuntimePolicy.all S) :=
  fun _ _ _ _ _ _ _ _ => rfl

abbrev nProfile : Adapters.Profile ⟨"toy numerical source","all-reply countdown",none⟩ Selection :=
  ⟨nSelection⟩

-- Second profile: boolean proofs select programs 0 and 2, quiet-only policy.
abbrev B : TransportSource S where
  Proof := Bool
  Judgment := Unit
  admitted := fun _ => True
  contradiction := fun _ => False
  infer := fun _ => some ()
  normal := fun _ q => q = false
  ordinaryWitness := ⟨false,(),trivial,rfl⟩

abbrev bMap : SourceTranslation B := ⟨fun p => if p then 2 else 0,id⟩

def bFrag (_ : B.Proof) (w : S.Program) : Prop := w = 0 ∨ w = 2

abbrev quietOnly : RuntimePolicy S :=
  ⟨fun _ l => match l with | .quiet _ => true | .answer _ _ => false⟩

abbrev bSelection : Selection := ⟨S,B,T,M,bMap,quietOnly,bFrag⟩

theorem bAdm : SourceAdmissionPreserved B T bMap := fun _ _ => trivial
theorem bFragLaw : FragmentPreservingCompilation B M bMap bFrag := by
  intro p _
  cases p
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem bCompiler : CompilerDictionary bSelection :=
  compilation strongCompiler bAdm bFragLaw

theorem bRuntime : RuntimeDictionary bSelection := correspondence strongCorrespondence

theorem bOperational : OperationalSpec bSelection.weakTarget bSelection.weakMachine := by
  refine operational strongOperational bAdm bFragLaw ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro p x _ _ hs
    obtain ⟨arm,y,h⟩ := hs
    exact ⟨arm,y,h,rfl⟩
  · intro p x q _ _ h
    exact ⟨false,h.1,rfl⟩
  · intro p q _ h
    cases q
    · rfl
    · contradiction
  · intro; rfl
  · intro j k _
    cases j; cases k; rfl
  · intro p h; exact h
  · intro p h; exact h.elim

def bRank : RankSpec bSelection.weakMachine O := rank strongRank

abbrev bProfile : Adapters.Profile ⟨"toy Boolean source","quiet-only countdown",none⟩ Selection :=
  ⟨bSelection⟩

-- Actual executable uses of explicit dictionaries and selected local instances.
#eval compileExplicit nSelection nCompiler 4
#eval updateExplicit nSelection nRuntime 1 (.answer () 37)
#eval compileExplicit bSelection bCompiler true
#eval updateExplicit bSelection bRuntime 1 (.answer () 37)
#eval updateExplicit bSelection bRuntime 3 (.quiet ())

local instance : Adapters.Provides nProfile CompilerDictionary := Adapters.provide _ _ nCompiler
local instance : Adapters.Provides nProfile RuntimeDictionary := Adapters.provide _ _ nRuntime
local instance : Adapters.Provides bProfile CompilerDictionary := Adapters.provide _ _ bCompiler
local instance : Adapters.Provides bProfile RuntimeDictionary := Adapters.provide _ _ bRuntime

#eval compile nProfile 4
#eval compile bProfile true
#eval update nProfile 1 (.answer () 37)
#eval update bProfile 1 (.answer () 37)

example : compile nProfile 4 = 8 := rfl
example : compile bProfile true = 2 := rfl
example : update nProfile 1 (.answer () 37) = some 0 := rfl
example : update bProfile 1 (.answer () 37) = none := rfl

-- The same pullback works directly on a source-indexed partial compiler.
def directChecked : CheckedCompiler Nat (fun _ => Nat) (fun _ => True)
    (fun x y => y = 2*x) where
  compile := fun x => some (2*x)
  exact := fun _ => ⟨fun _ => trivial,fun _ => rfl⟩
  sound := fun _ _ h => (Option.some.inj h).symm

def guardedPartial : CheckedCompiler Nat (fun _ => Nat) (fun n => n % 2 = 0)
    (fun x y => y = 2*x) :=
  guardedCheckedCompiler directChecked id (fun x y => y = 2*x)
    (fun n => decide (n%2=0)) (fun _ => decide_eq_true_iff)
    (fun _ _ => trivial) (fun _ _ _ h => h)

#eval guardedPartial.compile 4
#eval guardedPartial.compile 5
example : guardedPartial.compile 5 = none := rfl

-- Stronger reply completeness is not inherited when its gate drops that reply.
example : ¬ PolicyReplyRetention B T M bMap quietOnly := by
  intro H
  have h := H false 1 () 37 trivial trivial rfl rfl
  contradiction

-- Exact cofinal calibration cannot be constructed merely from the compiler.
abbrev emptyAttainment (s : Selection) : CalibrationTarget (S := s.D.signature) Nat :=
  ⟨Nat.lt,1,fun _ _ => False⟩

abbrev ExactDictionary (s : Selection) :=
  ExactCalibration s.weakTarget O (emptyAttainment s)

example (D : ExactDictionary nSelection) : False := by
  obtain ⟨b,p,hp,h,hle⟩ := D.cofinal 0 (show 0 < 1 by decide)
  exact h

example : True := by
  fail_if_success let _ := inferInstanceAs (Adapters.Provides nProfile ExactDictionary)
  trivial

#print axioms nOperational
#print axioms bOperational
#print axioms nRank
#print axioms bRank
#print axioms OrdinalAnalysis.Transport.checkedCompiler
#print axioms OrdinalAnalysis.Transport.guardedCheckedCompiler
#print axioms OrdinalAnalysis.Transport.compilation
#print axioms OrdinalAnalysis.Transport.sourceCheck
#print axioms OrdinalAnalysis.Transport.certificate
#print axioms OrdinalAnalysis.Transport.correspondence
#print axioms OrdinalAnalysis.Transport.progress
#print axioms OrdinalAnalysis.Transport.operational
#print axioms OrdinalAnalysis.Transport.driver
#print axioms OrdinalAnalysis.Transport.rank
#print axioms OrdinalAnalysis.Transport.staticWidth
#print axioms OrdinalAnalysis.Transport.resourceReduction
#print axioms OrdinalAnalysis.Transport.limits
#print axioms OrdinalAnalysis.Transport.exactOfCofinality
#print axioms OrdinalAnalysis.Transport.legalReply_iff

end OrdinalAnalysis.Transport.Examples

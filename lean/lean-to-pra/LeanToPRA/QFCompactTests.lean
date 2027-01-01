import LeanToPRA.NatCertificate
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 10000000
namespace LeanToPRA.QFCompactTests
@[calculus_source] theorem equalityPair (x y:Nat)(h:x=y) : y=x ∧ x+1=y+1 :=
  ⟨h.symm,congrArg (fun n=>n+1) h⟩
theorem usePair (x y:Nat)(h:x=y) : x+1=y+1 := (equalityPair x y h).2
pra_compile_nat usePair
theorem disjCases (x y:Nat) : (x=y ∨ y=x) → x=y := fun h=>
  Or.elim h (fun p=>p) (fun p=>p.symm)
pra_compile_nat disjCases
theorem disjIntro (x y:Nat) (h:x=y): y=x ∨ y+1=x := Or.inl h.symm
pra_compile_nat disjIntro
theorem absurd (x y:Nat)(h:x=y)(hn:¬x=y): x+2=y+3 := False.elim (hn h)
pra_compile_nat absurd
theorem negation (x y:Nat) (h:x=y) : ¬ (¬y=x) := fun hn=>hn h.symm
pra_compile_nat negation
#print axioms equalityPair_nat_pra
#print axioms usePair_nat_pra
#print axioms disjCases_nat_pra
#print axioms disjIntro_nat_pra
#print axioms absurd_nat_pra
#print axioms negation_nat_pra
theorem useLe (x y z:Nat)(h:x≤y)(k:y≤z) : x≤z ∧ 0≤x :=
  ⟨Nat.le_trans h k,Nat.zero_le x⟩
pra_compile_nat useLe
theorem irreflexive (x:Nat):¬x<x := Nat.lt_irrefl x
pra_compile_nat irreflexive
theorem useNe (x y:Nat)(h:x≠y):¬x=y:=h
pra_compile_nat useNe
#print axioms useLe_nat_pra
#print axioms irreflexive_nat_pra
#print axioms useNe_nat_pra
@[calculus_source] theorem symmIff (x y:Nat):x=y ↔ y=x :=
  ⟨fun h=>h.symm,fun h=>h.symm⟩
theorem fromIff (x y:Nat)(h:x=y):y=x:=(symmIff x y).mp h
pra_compile_nat fromIff
theorem trueAndEq (x:Nat):True ∧ x=x := ⟨True.intro,rfl⟩
pra_compile_nat trueAndEq
#print axioms symmIff_nat_pra
#print axioms fromIff_nat_pra
#print axioms trueAndEq_nat_pra
theorem tacticCases (x y:Nat) (h:x=y∨y=x): x+1=y+1 := by
  rcases h with a|b
  · exact congrArg (fun n=>n+1) a
  · exact congrArg (fun n=>n+1) b.symm
pra_compile_nat_certificate tacticCases

theorem tacticConj (x y:Nat) (h:x=y ∧ y=x):x+1=y+1 := by
  rcases h with ⟨a,b⟩
  exact congrArg (fun n=>n+1) a
pra_compile_nat_certificate tacticConj
#print axioms tacticCases_nat_certificate
#print axioms tacticConj_nat_certificate
pra_compile_nat_certificate usePair
pra_compile_nat_certificate disjCases
pra_compile_nat_certificate disjIntro
pra_compile_nat_certificate absurd
pra_compile_nat_certificate negation
pra_compile_nat_certificate fromIff
pra_compile_nat_certificate trueAndEq
pra_compile_nat_certificate useNe
#print axioms usePair_nat_certificate
#print axioms disjCases_nat_certificate
#print axioms disjIntro_nat_certificate
#print axioms absurd_nat_certificate
#print axioms negation_nat_certificate
#print axioms fromIff_nat_certificate
#print axioms trueAndEq_nat_certificate
#print axioms useNe_nat_certificate
open Lean Elab Command
theorem unsupportedExists (x:Nat) : ∃ y:Nat,y=x := ⟨x,rfl⟩
run_cmd do
  let decl:=`LeanToPRA.QFCompactTests.unsupportedExists
  let ok←try
    let _←LeanToCalculus.run LeanToPRA.NatProof.backend decl
    pure true
  catch _=>pure false
  if ok then throwError "Unsupported existential admitted by the QF compiler"
  unless (LeanToCalculus.cached (←getEnv) `PRA.NatProof decl).isNone do
    throwError "Unsupported existential acquired a checked artifact"
end LeanToPRA.QFCompactTests

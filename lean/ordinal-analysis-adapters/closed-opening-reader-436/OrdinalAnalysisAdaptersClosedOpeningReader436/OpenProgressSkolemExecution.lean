import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressSkolemSyntax
import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressSequenceCollection
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
namespace ParameterFreeReaders.Buchholz.ID.OpenProgress.Skolem
open Aperture.Bridge Aperture.Code Aperture.PRA UniformHenkin PRSource
open Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.PRA.ParameterFreePathModel
open scoped Aperture.PRA.Packed
noncomputable section
variable {R : Nat→Nat→Prop} {base : Nat→List Nat→Bool} {B : Bank}
variable (parity : GraphParity base) (s : Seed B (thresholdTruth R base 1))
local notation "M" => ModelNumber parity s
local notation "HE" => eqGraphParity (R:=R) parity
local notation "ES" => eqGraphSymbol
local instance instOpsOpenProgressSkolemExecution : Ops M := modelOps parity s
local instance instModelOpenProgressSkolemExecution : Model M := modelPRA parity s
local notation "D" => s.Definable ES HE
local notation "E" => Aperture.PRA.eval

/-- The finite external prenex prefix, evaluated on a total sequence F
of assignment cells, and an arbitrary complete tuple of universals. -/
structure SemState where
  position : Nat
  universals : Nat
  uPrefix : M
  env : M
  addresses : List M

def semInit (z : M) : SemState parity s := ⟨0,0,Z,consN z Z,[]⟩

def semStep (F : M→M) (U : Nat→M) (q : Bool) (a : SemState parity s) : SemState parity s :=
  if q then
    let v := U a.universals
    ⟨a.position+1,a.universals+1,pathPush parity s a.uPrefix v,consN v a.env,a.addresses⟩
  else
    let j := pairN (lit (a.position+1)) a.uPrefix
    ⟨a.position+1,a.universals,a.uPrefix,consN (F j) a.env,a.addresses++[j]⟩

def semRun (F : M→M) (U : Nat→M) : List Bool→SemState parity s→SemState parity s
  | [],a=>a
  | q::qs,a=>semRun F U qs (semStep parity s F U q a)

theorem semAddresses (F : M→M) (U : Nat→M) (qs : List Bool) (a : SemState parity s) :
    ∀ j∈a.addresses,j∈(semRun parity s F U qs a).addresses := by
  induction qs generalizing a with
  | nil=>exact fun _ h=>h
  | cons q qs ih =>
    intro j hj
    apply ih (semStep parity s F U q a)
    cases q with
    | true=>exact hj
    | false=>exact List.mem_append_left _ hj

theorem planAddresses (qs : List Bool) (a : AssignmentPlan) :
    ∀ j∈a.addresses,j∈(qs.foldl (fun a q=>assignmentStep q a) a).addresses := by
  induction qs generalizing a with
  | nil=>exact fun _ h=>h
  | cons q qs ih =>
    intro j hj
    apply ih (assignmentStep q a)
    cases q with
    | true=>exact hj
    | false=>exact List.mem_append_left _ hj

def planVec (g u z : M) : Fin 3→M := Aperture.PRA.push g (Aperture.PRA.push u (Aperture.PRA.push z Fin.elim0))

def readPlan (a : AssignmentPlan) (g u z : M) : SemState parity s :=
  ⟨a.position,a.universals,E a.uPrefix (planVec parity s g u z),E a.env (planVec parity s g u z),
    a.addresses.map (fun j=>E j (planVec parity s g u z))⟩

theorem lookupEval {k : Nat} (g j : PR k) (xs : Fin k→M) :
    E (lookup g j) xs=slot (E j xs) (E g xs) := by
  rw [lookup,twoE]
  exact pathLookupM _ _

theorem appendOneEval {k : Nat} (g a : PR k) (xs : Fin k→M) :
    E (appendOne g a) xs=pathPush parity s (E g xs) (E a xs) := by
  rw [appendOne,twoE]
  rfl

theorem pushEval {k : Nat} (a b : PR k) (xs : Fin k→M) :
    E (Skolem.push a b) xs=consN (E a xs) (E b xs) := by
  rw [Skolem.push,incE,pairE]
  rfl

theorem readInit (g u z : M) :
    readPlan parity s initialPlan g u z=semInit parity s z := by
  simp only [readPlan,initialPlan,semInit,Equations.zero,pushEval,Equations.proj,List.map_nil]
  rfl

theorem readStep (F : M→M) (g u z : M) (q : Bool) (a : AssignmentPlan)
    (hslot : ∀ j,j<ₚ width g→slot j g=F j)
    (due : q=false→pairN (lit (a.position+1)) (E a.uPrefix (planVec parity s g u z))<ₚ width g) :
    readPlan parity s (assignmentStep q a) g u z=
      semStep parity s F (fun j=>slot (lit j) u) q (readPlan parity s a g u z) := by
  cases q with
  | true=>
    simp only [assignmentStep,semStep,readPlan,Bool.false_eq_true,ite_true,appendOneEval,pushEval,lookupEval,constE,Equations.proj]
    rfl
  | false=>
    simp only [assignmentStep,semStep,readPlan,Bool.false_eq_true,ite_false,ite_true,pushEval,lookupEval,pairE,constE,Equations.proj,List.map_append,List.map_cons,List.map_nil]
    have eg : planVec parity s g u z 0=g := rfl
    rw [eg]
    rw [hslot _ (due rfl)]

/-- The actual finite PR plan agrees with the unbounded assignment
whenever all addresses on either corresponding prefix are present.
This disjunctive coverage is useful in the two directions separately:
forward from the actual ready guard, backward from a chosen large
enough internal length. -/
theorem readRun (F : M→M) (g u z : M) (qs : List Bool) (a : AssignmentPlan)
    (hslot : ∀ j,j<ₚ width g→slot j g=F j)
    (due : (∀ j∈(readPlan parity s (qs.foldl (fun a q=>assignmentStep q a) a) g u z).addresses,j<ₚ width g) ∨
      (∀ j∈(semRun parity s F (fun j=>slot (lit j) u) qs (readPlan parity s a g u z)).addresses,j<ₚ width g)) :
    readPlan parity s (qs.foldl (fun a q=>assignmentStep q a) a) g u z=
      semRun parity s F (fun j=>slot (lit j) u) qs (readPlan parity s a g u z) := by
  induction qs generalizing a with
  | nil=>rfl
  | cons q qs ih=>
    have hstep : readPlan parity s (assignmentStep q a) g u z=
        semStep parity s F (fun j=>slot (lit j) u) q (readPlan parity s a g u z) := by
      apply readStep parity s F g u z q a hslot
      intro hq
      subst q
      rcases due with h|h
      · apply h
        unfold readPlan
        apply List.mem_map.mpr
        refine ⟨pair (constant (a.position+1)) a.uPrefix,?_,?_⟩
        · exact planAddresses qs (assignmentStep false a) _ (List.mem_append_right _ (by simp))
        · rw [pairE,constE]
      · apply h
        exact semAddresses parity s F _ qs (semStep parity s F _ false (readPlan parity s a g u z)) _
          (List.mem_append_right _ (by simp [readPlan]))
    change readPlan parity s (qs.foldl (fun a q=>assignmentStep q a) (assignmentStep q a)) g u z=
      semRun parity s F _ qs (semStep parity s F _ q (readPlan parity s a g u z))
    rw [←hstep]
    apply ih
    rcases due with h|h
    · exact Or.inl h
    · exact Or.inr (by rw [hstep];exact h)

theorem semRunAgreement (F : M→M) (U V : Nat→M) (qs : List Bool)
    (a : SemState parity s) (h : ∀ j,a.universals≤j→U j=V j) :
    semRun parity s F U qs a=semRun parity s F V qs a := by
  induction qs generalizing a with
  | nil=>rfl
  | cons q qs ih=>
    cases q with
    | false=>exact ih _ h
    | true=>
      change semRun parity s F U qs ⟨a.position+1,a.universals+1,pathPush parity s a.uPrefix (U a.universals),
        consN (U a.universals) a.env,a.addresses⟩ =
        semRun parity s F V qs ⟨a.position+1,a.universals+1,pathPush parity s a.uPrefix (V a.universals),
        consN (V a.universals) a.env,a.addresses⟩
      rw [h a.universals (Nat.le_refl _)]
      exact ih _ (fun j hj=>h j (Nat.le_trans (Nat.le_succ _) hj))

#print axioms readRun
#print axioms semRunAgreement
end
end ParameterFreeReaders.Buchholz.ID.OpenProgress.Skolem

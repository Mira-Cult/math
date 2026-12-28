import ArithmeticCoding.SummaryFusion

namespace ArithmeticCoding.Tests.SummaryFusion
open ArithmeticCoding.SummaryFusion

inductive Tiny where
  | leaf (x : Nat)
  | branch (l r : Tiny)

def rank : Tiny → Nat
  | .leaf _ => 1
  | .branch l r => 1+rank l+rank r

def row : Tiny → Row Nat Nat Tiny
  | .leaf n => ⟨[n],[1],[]⟩
  | .branch l r => ⟨[],[1],[l,r]⟩

def plan : Plan Nat Nat Tiny where
  row := row
  rank := rank
  below := by
    intro t u h
    cases t with
    | leaf n => simp [row] at h
    | branch l r =>
      simp [row] at h
      rcases h with rfl|rfl <;> simp [rank] <;> omega

-- Maximum actual leaf, sum of all leaves plus each constructor's local 1.
def desc : Descriptor Nat Nat (Nat×Nat) :=
  ⟨Algebra.maxNat.prod Algebra.addNat, fun n => (n,n), fun n => (0,n)⟩

def direct : Tiny → Nat×Nat
  | .leaf n => (n,n+1)
  | .branch l r => let a := direct l; let b := direct r; (max a.1 b.1,1+a.2+b.2)

theorem localEquation : plan.Equation desc direct := by
  intro t
  cases t <;> simp [plan,row,desc,direct,Algebra.foldMap,Algebra.prod,Algebra.maxNat,Algebra.addNat,Nat.add_assoc]

theorem actualExact (t : Tiny) : direct t = plan.fused desc t := plan.directExact desc direct localEquation t

def sample : Tiny := .branch (.leaf 2) (.leaf 5)
theorem sampleValue : plan.fused desc sample = (5,10) := (actualExact sample).symm.trans rfl

theorem sampleReference : plan.fused desc sample =
    desc.alg.merge (desc.alg.foldMap desc.payload (plan.payloads sample))
      (desc.alg.foldMap desc.extra (plan.extras sample)) := plan.exactFold desc sample

theorem pairListExact (xs : List Nat) :
    (Algebra.maxNat.prod Algebra.addNat).foldMap (fun x => (x,x)) xs =
      (Algebra.maxNat.foldMap id xs, Algebra.addNat.foldMap id xs) :=
  Algebra.productFold Algebra.maxNat Algebra.addNat id id xs

#print axioms Algebra.productFold
#print axioms Plan.exactFold
#print axioms Plan.directExact
#print axioms Plan.unique
#print axioms actualExact
#print axioms sampleValue
#print axioms sampleReference
#print axioms pairListExact
end ArithmeticCoding.Tests.SummaryFusion

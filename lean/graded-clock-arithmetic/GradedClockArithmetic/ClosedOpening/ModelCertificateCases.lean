import GradedClockArithmetic.ClosedOpening.ModelClosureCertificate
import GradedClockArithmetic.ClosedOpening.ModelPairCertificate

/-! Exhaustive local case analysis of the original raw fold certificate.
This supplies genuine earlier proof-table codes for each live premise.
Malformed caches on number, guard and pair rows remain explicit. -/
set_option autoImplicit false
namespace Aperture.Graded.Port.Numerical.FoldModel
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open Aperture.Graded.ArrowFloor.Arithmetic
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Model M]

inductive LocalCase (n d : Nat) (a : Form) (r x t : M) : Prop where
  | number (v cache : M) (body : a = Fold.numberBody)
      (shape : x = frame 7 (pairN v O) cache)
  | closure (q : Plan) (values prior : M)
      (shape : x = frame 4 (pairN (lit (planEncode q)) (pairN (lit q.pool.length) values)) Z)
      (valid : q.valid n d = true) (base : q.base = true)
      (age : lit q.depth = S r) (goal : q.goal = a)
      (small : prior <ₚ t) (cap : captures n d r prior q.pool values)
  | guard (height m direction age child cache prior : M)
      (shape : x = frame 9 (pairN height (pairN m (pairN direction child))) cache)
      (map : linkAt direction Z m age = S r)
      (small : prior <ₚ t) (ok : certified n d (row a age child) prior)
  | paired (w : Raw.Stencil 0) (j direction age child cache prior : M)
      (blank : w.u = a.blankTree) (budget : w.h ≤ d)
      (shape : x = frame 6 (pairN (lit (stencilEncode w)) (pairN j (pairN direction child))) cache)
      (map : linkAt (flip direction) Z (gapAt j) age = S r)
      (small : prior <ₚ t) (ok : certified n d (row a age child) prior)

theorem localCase (n d : Nat) (a : Form) (r x t : M) (body : Fold.bodyOK d a)
    (ok : certified n d (row a r x) t) : LocalCase n d a r x t := by
  obtain ⟨prior,rfl,hv⟩ := certificateRead n d _ _ ok
  by_cases num : at1 Fold.numberPR (row a r x) = O
  · obtain ⟨eq,v,cache,h⟩ := numberShape r x a num
    exact .number v cache eq h
  by_cases clos : at2 (Fold.closurePR n d) (row a r x) prior = O
  · obtain ⟨q,values,shape,valid,base,age,goal,cap⟩ :=
      closureShape n d r x prior a ((certificateCons n d _ _).mp ok).2 clos
    exact .closure q values prior shape valid base age goal (consGrows _ _) cap
  obtain ⟨u,c,small,hcert,guard|paired⟩ := unaryEarlier n d a r x prior ok num clos
  · obtain ⟨height,m,direction,age,child,cache,shape,rfl,map⟩ := guardShape r x c a guard
    exact .guard height m direction age child cache u shape map small hcert
  · obtain ⟨w,j,direction,age,child,cache,blank,budget,shape,rfl,map⟩ := pairShape d a r x c body paired
    exact .paired w j direction age child cache u blank budget shape map small hcert

#print axioms localCase
end Aperture.Graded.Port.Numerical.FoldModel

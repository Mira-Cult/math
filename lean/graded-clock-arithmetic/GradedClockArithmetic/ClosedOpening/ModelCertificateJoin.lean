import GradedClockArithmetic.ClosedOpening.ModelClosureMonotone
import GradedClockArithmetic.ClosedOpening.ModelPairCertificate

/-! Concatenation of arbitrary accepted model certificate tables and
actual closure/blank-pair introduction rules. No standard list of
numerical witness values is presumed. -/
set_option autoImplicit false
namespace Aperture.Graded.Port.Numerical.FoldModel
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open Aperture.Graded.ArrowFloor.Arithmetic Aperture.Graded.ArrowFloor.Model
open L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open scoped Aperture.PRA.Packed
variable {M : Type} [Ops M] [Model M] {B : Nat → M → Prop}

theorem ruleCat (I : FullInduction B) (n d : Nat) (p u v : M)
    (h : at2 (Fold.rulePR n d) p u = O) :
    at2 (Fold.rulePR n d) p (cat u v) = O := by
  rw [ruleEval,eqvOneAnd,eqvOneOr,eqvOneOr] at h ⊢
  refine ⟨h.1,?_⟩
  rcases h.2 with num|clos|unary
  · exact .inl num
  · exact .inr (.inl (closureMonotone n d _ _ _
      (fun q h => anyCatLeft I samePR q u v h) clos))
  · exact .inr (.inr (anyCatLeft I (unaryPremise d) p u v unary))

/-- Actual checker accepts a concatenated reverse proof-table word if
both components pass. This uses internal source arithmetic induction
on the numerical first table. -/
theorem verifyCat (I : FullInduction B) (n d : Nat) (u v : M)
    (hu : verify n d u = O) (hv : verify n d v = O) :
    verify n d (cat u v) = O := by
  let p : Relation 2 := .imp (.check (one (Fold.verifyPR n d) (.proj 0)))
    (.check (one (Fold.verifyPR n d) (prCat (.proj 0) (.proj 1))))
  have all := I.word p (fun _ => v) (p:=fun u => verify n d u = O → verify n d (cat u v) = O)
    (fun u => by
      simp only [p,Aperture.Graded.ArrowFloor.Candidate.modelHolds,oneE,prCatE,Equations.proj,verify,Fin.cases_zero]
      rfl) (by rw [catZero]; exact fun _ => hv)
    (fun p u ih h => by
      rw [verifyCons,eqvOneAnd] at h
      rw [catPush I,verifyCons,eqvOneAnd]
      exact ⟨ruleCat I n d p u v h.1,ih h.2⟩) u
  exact all hu

theorem certificateMember (n d : Nat) (p t : M) (h : certified n d p t) :
    verify n d t = O ∧ at2 Fold.memPR p t = O := by
  obtain ⟨u,rfl,hv⟩ := certificateRead n d p t h
  exact ⟨hv,anyHead samePR p p u ((sameRead _ _).mpr rfl)⟩

def PoolCertified (n d : Nat) (age : M) : List Entry → M → Prop
  | [], w => w = Z
  | .dead :: es, w => ∃ x t, w = consN x t ∧ PoolCertified n d age es t
  | .val (.fold b) :: es, w => ∃ x t, w = consN x t ∧
      (∃ u, certified n d (row b age x) u) ∧ PoolCertified n d age es t
  | _ :: _, _ => False

theorem poolAssemble (I : FullInduction B) (n d : Nat) (age : M) (es : List Entry) (w : M)
    (h : PoolCertified n d age es w) : ∃ t, verify n d t = O ∧ PoolMatches age t es w := by
  induction es generalizing w with
  | nil =>
    exact ⟨Z,verifyZero _ _,h⟩
  | cons e es ih =>
    cases e with
    | dead =>
      obtain ⟨x,v,rfl,ht⟩ := h
      obtain ⟨t,ok,cap⟩ := ih v ht
      exact ⟨t,ok,x,v,rfl,cap⟩
    | port => exact False.elim h
    | val a =>
      cases a with
      | fold b =>
        obtain ⟨x,v,rfl,⟨u,cert⟩,ht⟩ := h
        obtain ⟨t,ok,cap⟩ := ih v ht
        obtain ⟨hu,mem⟩ := certificateMember n d _ _ cert
        have m := poolMonotone (fun p h => anyCatRight I samePR p u t h) cap
        exact ⟨cat u t,verifyCat I n d u t hu ok,x,v,rfl,anyCatLeft I samePR _ _ _ mem,m⟩
      | _ => exact False.elim h

theorem closureCertificate (I : FullInduction B) (n d : Nat) (a : Form)
    (r values : M) (q : Plan) (body : Fold.bodyOK d a)
    (valid : q.valid n d = true) (base : q.base = true)
    (age : lit q.depth = S r) (goal : q.goal = a)
    (captured : PoolCertified n d r q.pool values) :
    ∃ t, certified n d (row a r (frame 4 (pairN (lit (planEncode q))
      (pairN (lit q.pool.length) values)))) t := by
  obtain ⟨t,hv,cap⟩ := poolAssemble I n d r q.pool values captured
  let x := row a r (frame 4 (pairN (lit (planEncode q)) (pairN (lit q.pool.length) values)))
  have hc : at2 (Fold.closurePR n d) x t = O := by
    apply (closureModel n d x t).mpr
    simp only [x,row,rowBox,poolData,frame,tag,args,fstPair,sndPair]
    refine ⟨True.intro,True.intro,q,(mem_roster q).mpr valid,rfl,rfl,base,age,?_,cap⟩
    rw [goal]
  refine ⟨consN x t,(certificateCons _ _ _ _).mpr ⟨?_,hv⟩⟩
  rw [ruleEval,eqvOneAnd,eqvOneOr,eqvOneOr]
  refine ⟨?_,.inr (.inl hc)⟩
  rw [show F (G x) = lit (formEncode a) by simp only [x,row,fstPair,sndPair],
    ModelBuild.unaryLit,(Fold.bodyPR_exact d a).mpr body]
  rfl

theorem unaryCertificate (n d : Nat) (a : Form) (r x c t : M)
    (body : Fold.bodyOK d a) (old : certified n d c t)
    (h : at2 Fold.guardPR (row a r x) c = O ∨ at2 (Fold.pairPR d) (row a r x) c = O) :
    certified n d (row a r x) (consN (row a r x) t) := by
  obtain ⟨prior,rfl,hv⟩ := certificateRead n d c t old
  have prem : at2 (unaryPremise d) (row a r x) c = O := by
    unfold at2 unaryPremise
    rw [eqvE,constE]
    change eqv (at2 Fold.guardPR (row a r x) c) O O
      (at2 (Fold.pairPR d) (row a r x) c) = O
    exact (eqvOneOr _ _ _).mpr h
  apply (certificateCons n d _ _).mpr
  refine ⟨?_,hv⟩
  rw [ruleEval,eqvOneAnd,eqvOneOr,eqvOneOr]
  refine ⟨?_,.inr (.inr (anyHead (unaryPremise d) _ _ _ prem))⟩
  rw [show F (G (row a r x)) = lit (formEncode a) by simp only [row,fstPair,sndPair],
    ModelBuild.unaryLit,(Fold.bodyPR_exact d a).mpr body]
  rfl

theorem pairCertificate (n d : Nat) (a : Form) (r age j direction x cache t : M)
    (w : Raw.Stencil 0) (body : Fold.bodyOK d a)
    (blank : w.u = a.blankTree) (budget : w.h ≤ d)
    (map : linkAt (flip direction) Z (gapAt j) age = S r)
    (old : certified n d (row a age x) t) :
    ∃ u, certified n d (row a r (frame 6
      (pairN (lit (stencilEncode w)) (pairN j (pairN direction x))) cache)) u := by
  refine ⟨_,unaryCertificate n d _ _ _ _ _ body old (.inr ?_)⟩
  apply (pairRead d a _ _ _ body).mpr
  have enc : (lit (stencilEncode w) : M) = pairN (lit w.h) (lit (treeEncode w.u)) := litPair _ _
  rw [enc]
  simp only [row,frame,tag,args,fstPair,sndPair]
  refine ⟨True.intro,True.intro,True.intro,map,congrArg (fun u => lit (treeEncode u)) blank,?_,?_⟩
  · rw [← blank]
    rcases Nat.eq_or_lt_of_le w.fits with eq|lt
    · rw [eq]; exact leR _
    · exact leTrans (leStep _) (ltLit lt)
  · rcases Nat.eq_or_lt_of_le budget with eq|lt
    · rw [eq]; exact leR _
    · exact leTrans (leStep _) (ltLit lt)

#print axioms verifyCat
#print axioms closureCertificate
#print axioms pairCertificate
end Aperture.Graded.Port.Numerical.FoldModel

import OrdinalAnalysisAdaptersSelectedArithmeticSource436.StreamBase
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace OrdinalAnalysisAdaptersSelectedArithmeticSource436.Stream
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.Arithmetized L2Logic.Arithmetized.Relation
open PALogic.Spec.PA (Term)
open PALogic.PRRepresentation
open Aperture.Bridge Aperture.Code
variable {T:Form→Prop}{Γ:List Form}
theorem oldRowRead (X:Nat)(q:PR 2)(i a b:Term):
 D T Γ ((oldRow X q).compile (p3 b a i))↔D T Γ ((row X q).compile (p2 i a)):=by
 have h:=projectRead (T:=T) (Γ:=Γ) (row X q) (p2 2 1) (p3 b a i)
 have e:(fun k=>p3 b a i (p2 (2:Fin 3) 1 k))=p2 i a:=by
   funext k;exact Fin.cases rfl (fun z=>Fin.cases rfl (fun y=>Fin.elim0 y) z) k
 rw [e] at h;exact h

theorem nextRowRead (X:Nat)(q:PR 2)(i a b:Term):
 D T Γ ((nextRow X q).compile (p3 b a i))↔D T Γ ((row X q).compile (p2 (.succ i) b)):=by
 apply memCompValues
 intro k
 refine Fin.cases ?_ (fun z=>Fin.cases (eqRefl _) (fun y=>Fin.elim0 y) z) k
 exact graphCompIntro .succ (fun _=>.proj 2) (p3 b a i) (singleton i) (.succ i) (fun _=>eqRefl _) (eqRefl _)

theorem descendingRead (X:Nat)(q p:PR 2)(i a b:Term)
 (d:D T Γ ((desc X q p).compile Fin.elim0))
 (h:D T Γ ((row X q).compile (p2 i a)))
 (k:D T Γ ((row X q).compile (p2 (.succ i) b))):
 D T Γ (graph p (p2 b a) (.num 1)):=by
 have d1:=allCompileElim (.all (.all (descentBody X q p))) Fin.elim0 i d
 have d2:=allCompileElim (.all (descentBody X q p)) (Fin.cases i Fin.elim0) a d1
 have d3:=allCompileElim (descentBody X q p) (Fin.cases a (Fin.cases i Fin.elim0)) b d2
 change D T Γ ((descentBody X q p).compile (p3 b a i)) at d3
 have e:=mp (mp d3 ((oldRowRead X q i a b).mpr h)) ((nextRowRead X q i a b).mpr k)
 have out: D T Γ (((Relation.check p).project (p2 0 1)).compile (p3 b a i)):=e
 have rd:= (projectRead (T:=T) (Γ:=Γ) (Relation.check p) (p2 0 1) (p3 b a i)).mp out
 have eq:(fun k=>p3 b a i (p2 (0:Fin 3) 1 k))=p2 b a:=by
   funext k;exact Fin.cases rfl (fun z=>Fin.cases rfl (fun y=>Fin.elim0 y) z) k
 rw [eq] at rd
 exact rd

theorem withNextLower (X:Nat)(q p:PR 2)(i a:Term)(goal:Form)(avoid:List Nat)
 (d:D T Γ ((total X q).compile Fin.elim0))
 (s:D T Γ ((desc X q p).compile Fin.elim0))
 (h:D T Γ ((row X q).compile (p2 i a)))
 (branch:∀ Δ b,b∉avoid→(∀ f∈Γ,f∈Δ)→D T Δ ((row X q).compile (p2 (.succ i) (.var b)))→D T Δ (graph p (p2 (.var b) a) (.num 1))→D T Δ goal):D T Γ goal:=by
 apply withRow X q (.succ i) goal avoid d
 intro Δ b hb ex row
 exact branch Δ b hb ex row (descendingRead X q p i a (.var b) (weaken s ex) (weaken h ex) row)

#print axioms withNextLower
end OrdinalAnalysisAdaptersSelectedArithmeticSource436.Stream

import L2Logic.RelationAlpha
import L2Logic.PRGraphCoherence

/-! Object-level introduction/elimination for the literal compiled
numeric quantifier and set-membership relations. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.Arithmetized.Relation
open L2Logic.L2 PALogic.Spec.PA PALogic.PRRepresentation PALogic.PAControls Aperture.Bridge
open L2Logic.ACA0.Context LogicCommon.Hilbert
variable {T : L2.Form→Prop} {Γ : List L2.Form}

theorem allCompileElim {m : Nat} (r : Relation (m+1)) (ts : Fin m→Term) (a : Term)
    (d : D T Γ ((Relation.all r).compile ts)) :
    D T Γ (r.compile (Fin.cases a ts)) := by
  let z:=bound ts .zero
  let args : Fin (m+1)→Term:=Fin.cases (.var z) ts
  let P:=r.compile args
  let A:=r.compile (Fin.cases a ts)
  let used:=z::(a.vars++P.freeNumVars++boundNums P++A.freeNumVars++boundNums A)
  let n:=freshVar used
  have low (v : Nat) (h : v∈used) : v<n:=by unfold n freshVar; have :=le_maxVar h; omega
  have zn : z<n:=low z (by simp [used])
  have an : ∀ v∈a.vars,v<n:=fun v hv=>low v (by simp [used,hv])
  have hp : NamesBelow P n:=by intro v h; apply low; rcases List.mem_append.mp h with h|h <;> simp [used,h]
  have ha : NamesBelow A n:=by intro v h; apply low; rcases List.mem_append.mp h with h|h <;> simp [used,h]
  have eq : (fun i=>(args i).subst z a)=Fin.cases a ts := by
    funext i
    refine Fin.cases ?_ (fun j=>?_) i
    · simp [args,Term.subst]
    · have hz : z∉(ts j).vars:=fun h=>Nat.lt_irrefl _ (boundArg ts .zero j z h)
      exact term_subst_of_not_mem _ _ _ hz
  have hp' : NamesBelow (r.compile (fun i=>(args i).subst z a)) n := by rw [eq]; exact ha
  have eqA := compileSubstNorm r args z a n zn hp hp'
  rw [eq] at eqA
  obtain ⟨_,pToQ,_⟩:=alphaSpec (T:=T) P n hp
  obtain ⟨_,_,aFromQ⟩:=alphaSpec (T:=T) A n ha
  let Q:=alphaNormalize P n
  have q : D T Γ (.all0 z Q) := by
    have imp : L2Logic.ACA0.Derives T (.all0 z (.imp P Q)):=.gen0 z pToQ
    have dist : D T Γ (.imp (.all0 z (.imp P Q)) (.imp (.all0 z P) (.all0 z Q))) :=
      lift (.ax (.all0Dist z P Q))
    exact mp (mp dist (lift imp)) d
  have result:=all0Elim q a (alphaSafeBelow P n z a an)
  rw [eqA] at result
  exact mp (weaken aFromQ (by simp)) result

theorem allCompileIntro {m : Nat} (r : Relation (m+1)) (ts : Fin m→Term)
    (fresh : ∀ f∈Γ,bound ts .zero∉f.freeNumVars)
    (d : D T Γ (r.compile (Fin.cases (.var (bound ts .zero)) ts))) :
    D T Γ ((Relation.all r).compile ts) := gen0 d fresh

#print axioms allCompileElim
#print axioms allCompileIntro
end L2Logic.Arithmetized.Relation

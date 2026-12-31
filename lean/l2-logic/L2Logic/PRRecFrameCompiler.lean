import L2Logic.PRGraphCongruence

/-! The fixed recursion trace frame used by the proof is literally
proof-equivalent to the original compiler at any allocated fresh
name block. No semantic representation is substituted. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge
variable {T : L2.Form→Prop} {Γ : List L2.Form}

def compileFrame {m : Nat} (lo : Nat) (b : PR m) (s : PR (m+2)) (ts : Fin m→Term) : RecFrame :=
  ⟨lo, graph b ts (.var (lo+3)), graph s (Fin.cases (.var (lo+3)) (Fin.cases (.var (lo+2)) ts)) (.var (lo+4))⟩

theorem compileFrameReady {m : Nat} (lo : Nat) (b : PR m) (s : PR (m+2)) (ts : Fin m→Term)
    (h11 : 11<lo) (ht : ∀ i,∀ x∈(ts i).vars,x<lo) :
    (compileFrame lo b s ts).Ready := by
  let F:=compileFrame lo b s ts
  let args : Fin (m+2)→Term:=Fin.cases (.var (lo+3)) (Fin.cases (.var (lo+2)) ts)
  have low (x : Nat) (h : lo≤x) (i : Fin m) : x∉(ts i).vars :=
    fun mem=>Nat.not_lt_of_ge h (ht i x mem)
  have inif (x : Nat) (h : lo≤x) (ne : x≠lo+3) : x∉F.initial.freeNumVars :=
    graphFreeFresh (compileScope b) ts (.var (lo+3)) x (low x h) (by simp [Term.vars,ne])
  have argf (x : Nat) (h : lo≤x) (ui : x≠lo+3) (ii : x≠lo+2) (i : Fin (m+2)) : x∉(args i).vars := by
    refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun k=>?_) j) i
    · simp [args,Term.vars,ui]
    · change x∉(Term.var (lo+2)).vars; simp [Term.vars,ii]
    · exact low x h k
  have stepf (x : Nat) (h : lo≤x) (ui : x≠lo+3) (ii : x≠lo+2) (vi : x≠lo+4) :
      x∉F.step.freeNumVars :=
    graphFreeFresh (compileScope s) args (.var (lo+4)) x (argf x h ui ii) (by simp [Term.vars,vi])
  exact ⟨h11,inif lo (by omega) (by omega),inif (lo+1) (by omega) (by omega),
    inif (lo+2) (by omega) (by omega),inif (lo+4) (by omega) (by omega),
    stepf lo (by omega) (by omega) (by omega) (by omega),
    stepf (lo+1) (by omega) (by omega) (by omega) (by omega),
    L2Logic.CodedOmega.Arithmetic.ofPA_arith _,L2Logic.CodedOmega.Arithmetic.ofPA_arith _⟩

theorem compileFrameFormula {m : Nat} (lo : Nat) (b : PR m) (s : PR (m+2)) (ts : Fin m→Term)
    (k out : Term) :
    (compileFrame lo b s ts).full k out =
      ofPA (recSyntaxAt lo (compile b) (compile s) (Fin.cases k ts) out) := rfl

theorem compileFrameEquivFresh {m : Nat} (lo : Nat) (b : PR m) (s : PR (m+2)) (ts : Fin m→Term)
    (k out : Term) (h11 : 11<lo) (ht : ∀ i,∀ x∈(ts i).vars,x<lo)
    (hk : ∀ x∈k.vars,x<lo ∨ lo+4<x) (ho : ∀ x∈out.vars,x<lo ∨ lo+4<x) :
    D T Γ ((compileFrame lo b s ts).full k out) ↔ D T Γ (graph (.recN b s) (Fin.cases k ts) out) := by
  let args : Fin (m+1)→Term:=Fin.cases k ts
  let P:=(compileFrame lo b s ts).full k out
  let Q:=graph (.recN b s) args out
  let used:=P.freeNumVars++boundNums P++Q.freeNumVars++boundNums Q
  let n:=freshVar used
  have f (v : Nat) (h : v∈used) : v<n:=by
    unfold n freshVar
    have :=le_maxVar h
    omega
  have hp : NamesBelow P n:=by
    intro v h; apply f; rcases List.mem_append.mp h with h|h <;> simp [used,h]
  have hq : NamesBelow Q n:=by
    intro v h; apply f; rcases List.mem_append.mp h with h|h <;> simp [used,h]
  have arg (i : Fin (m+1)) : ∀ x∈(args i).vars,x<lo ∨ lo+4<x := by
    refine Fin.cases ?_ (fun j=>?_) i
    · exact hk
    · exact fun x hx=>.inl (ht j x hx)
  have eq : alphaNormalize P n=alphaNormalize Q n := by
    rw [← alphaEnvIdentity P n hp,← alphaEnvIdentity Q n hq]
    change alphaEnv Term.var ((compileFrame lo b s ts).full k out) n =
      alphaEnv Term.var (ofPA (recSyntax (compile b) (compile s) args out)) n
    rw [compileFrameFormula]
    exact alphaRecFresh (compileAlpha b) (compileAlpha s) args args out out Term.var Term.var n lo (bound args out)
      h11 (boundEleven args out) arg (fun i x hx=>.inl (boundArg args out i x hx)) ho (fun x hx=>.inl (boundOut args out x hx)) (fun _=>rfl) rfl
  exact ⟨alphaTransport hp hq eq,alphaTransport hq hp eq.symm⟩

theorem compileFrameEquiv {m : Nat} (lo : Nat) (b : PR m) (s : PR (m+2)) (ts : Fin m→Term)
    (k out : Term) (h11 : 11<lo) (ht : ∀ i,∀ x∈(ts i).vars,x<lo)
    (hk : ∀ x∈k.vars,x<lo) (ho : ∀ x∈out.vars,x<lo) :
    D T Γ ((compileFrame lo b s ts).full k out) ↔ D T Γ (graph (.recN b s) (Fin.cases k ts) out) :=
  compileFrameEquivFresh lo b s ts k out h11 ht (fun x hx=>.inl (hk x hx)) (fun x hx=>.inl (ho x hx))

#print axioms compileFrameEquiv
end L2Logic.ACA0.Context

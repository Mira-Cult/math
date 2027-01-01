import OrdinalAnalysisAdaptersPAClockReflection436.PredicateMacroSubst

/-! A deterministic externally supplied macro binder allocator. With a
fixed fresh starting index, numerical argument substitution is literal
syntax equality, not just equivalence of PR graph predicates. -/
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 3000000
namespace L2Logic.PredicateMacro
open L2Logic.L2 PALogic.Spec.PA PALogic.PRRepresentation PALogic.PAControls Aperture.Bridge
open L2Logic.ACA0.Context

def compileAt : {n : Nat}→Macro n→(Fin n→Term)→Nat→L2Logic.L2.Form
  | _,.check p args,ts,_=>graph p (fun i=>(args i).term ts) (.num 1)
  | _,.mem a,ts,_=>.mem (a.term ts) 0
  | _,.imp p q,ts,k=>.imp (compileAt p ts k) (compileAt q ts k)
  | _,.neg p,ts,k=>.neg (compileAt p ts k)
  | _,.all p,ts,k=>.all0 k (compileAt p (Fin.cases (.var k) ts) (k+1))

theorem Arg.termSub {n m : Nat} (a : Arg n) (f : Fin n→Arg m) (ts : Fin m→Term) :
    (a.sub f).term ts=a.term (fun i=>(f i).term ts) := by
  induction a with
  | var=>rfl
  | zero=>rfl
  | succ a ih=>rw [Arg.sub,Arg.term,Arg.term,ih]

theorem Arg.termUp {n : Nat} (a : Arg n) (t : Term) (ts : Fin n→Term) :
    a.up.term (Fin.cases t ts)=a.term ts := by rw [Arg.up,Arg.termSub];rfl

theorem liftTerm {n m : Nat} (f : Fin n→Arg m) (t : Term) (ts : Fin m→Term) :
    (fun i=>(liftArgs f i).term (Fin.cases t ts))=Fin.cases t (fun i=>(f i).term ts) := by
  funext i;refine Fin.cases rfl (fun j=>?_) i
  change (f j).up.term (Fin.cases t ts)=(f j).term ts
  exact Arg.termUp _ _ _

theorem compileAtSub {n m : Nat} (r : Macro n) (f : Fin n→Arg m) (ts : Fin m→Term) (k : Nat) :
    compileAt (subst r f) ts k=compileAt r (fun i=>(f i).term ts) k := by
  induction r generalizing m k with
  | check p args=>simp only [subst,compileAt,Arg.termSub]
  | mem a=>simp only [subst,compileAt,Arg.termSub]
  | imp p q ih jh=>simp only [subst,compileAt,ih,jh]
  | neg p ih=>simp only [subst,compileAt,ih]
  | all p ih=>simp only [subst,compileAt,ih,liftTerm]

/-- Exact syntax tree traversal which inserts the compiled predicate at
every selected mem occurrence using the current macro allocator. -/
def insertCompile {p : Nat} (Q : Macro (p+1)) :
    {n : Nat}→Macro n→(Fin p→Arg n)→(Fin n→Term)→Nat→L2Logic.L2.Form
  | _,.check c a,_,ts,_=>graph c (fun i=>(a i).term ts) (.num 1)
  | _,.mem a,params,ts,k=>compileAt Q (Fin.cases (a.term ts) (fun i=>(params i).term ts)) k
  | _,.imp r s,params,ts,k=>.imp (insertCompile Q r params ts k) (insertCompile Q s params ts k)
  | _,.neg r,params,ts,k=>.neg (insertCompile Q r params ts k)
  | _,.all r,params,ts,k=>.all0 k (insertCompile Q r (fun i=>(params i).up) (Fin.cases (.var k) ts) (k+1))

theorem compileAtInsert {n p : Nat} (r : Macro n) (Q : Macro (p+1))
    (params : Fin p→Arg n) (ts : Fin n→Term) (k : Nat) :
    compileAt (insert Q r params) ts k=insertCompile Q r params ts k := by
  induction r generalizing k with
  | check=>rfl
  | mem a=>
    rw [insert,compileAtSub,insertCompile]
    have v : (fun i:Fin (p+1)=>(Fin.cases (motive:=fun _=>Arg _) a params i).term ts)=Fin.cases (a.term ts) (fun i=>(params i).term ts) := by
      funext i;exact Fin.cases rfl (fun _=>rfl) i
    rw [v]
  | imp r s ih jh=>simp only [insert,compileAt,insertCompile,ih,jh]
  | neg r ih=>simp only [insert,compileAt,insertCompile,ih]
  | all r ih=>simp only [insert,compileAt,insertCompile,ih]

#print axioms compileAtSub
#print axioms compileAtInsert
end L2Logic.PredicateMacro

namespace L2Logic.PredicateMacro
open L2Logic.L2 PALogic.Spec.PA PALogic.PRRepresentation PALogic.PAControls Aperture.Bridge
open L2Logic.ACA0.Context

theorem compileAtAlpha {m : Nat} (r : Macro m) (ts us : Fin m→Term)
    (k : Nat) (fresh : ∀ i x,x∈(ts i).vars→x<k)
    (e e' : Nat→Term) (n : Nat) (h : ∀ i,renameTerm e (ts i)=renameTerm e' (us i)) :
    alphaEnv e (compileAt r ts k) n=alphaEnv e' (compile r us) n := by
  induction r generalizing k n e e' with
  | check p args =>
    exact compileAlpha p _ _ (.num 1) (.num 1) e e' n (fun i=>(args i).rename _ _ _ _ h) rfl
  | mem a=>simp only [compileAt,compile,alphaEnv];rw [a.rename ts us e e' h]
  | imp p q ih jh=>simp only [compileAt,compile,alphaEnv,ih ts us k fresh e e' n h,jh ts us k fresh e e' n h]
  | neg p ih=>simp only [compileAt,compile,alphaEnv,ih ts us k fresh e e' n h]
  | all p ih=>
    let w:=bound us .zero
    have f (i : Fin (_+1)) (x : Nat) (hx : x∈(Fin.cases (motive:=fun _=>Term) (.var k) ts i).vars) : x<k+1 := by
      revert hx
      refine Fin.cases ?_ (fun j=>?_) i
      · simp [Term.vars];intro hx;subst x;omega
      · exact fun hx=>Nat.lt_succ_of_lt (fresh j _ hx)
    have eqs (i : Fin (_+1)) : renameTerm (updateEnv e k (.var n)) (Fin.cases (.var k) ts i)=
        renameTerm (updateEnv e' w (.var n)) (Fin.cases (.var w) us i) := by
      refine Fin.cases ?_ (fun j=>?_) i
      · simp [renameTerm,updateEnv]
      · simp only [Fin.cases_succ]
        have a : renameTerm (updateEnv e k (.var n)) (ts j)=renameTerm e (ts j) := by
          apply renameTermCongr
          intro x hx;simp [updateEnv,Nat.ne_of_lt (fresh j x hx)]
        have b : renameTerm (updateEnv e' w (.var n)) (us j)=renameTerm e' (us j) := by
          apply renameTermCongr
          intro x hx;simp [updateEnv,w,Nat.ne_of_lt (boundArg us .zero j x hx)]
        rw [a,b];exact h j
    simp only [compileAt,compile,alphaEnv]
    exact congrArg (L2Logic.L2.Form.all0 n) (ih _ _ _ f _ _ _ eqs)

theorem compileAtDerives {m : Nat} (r : Macro m) (ts : Fin m→Term)
    (k : Nat) (fresh : ∀ i x,x∈(ts i).vars→x<k)
    {T : L2Logic.L2.Form→Prop} {Γ : List L2Logic.L2.Form} :
    D T Γ (compileAt r ts k) ↔ D T Γ (compile r ts) := by
  let P:=compileAt r ts k
  let Q:=compile r ts
  let used:=P.freeNumVars++boundNums P++Q.freeNumVars++boundNums Q
  let n:=freshVar used
  have low (v : Nat) (h : v∈used) : v<n:=by unfold n freshVar;have :=le_maxVar h;omega
  have hp : NamesBelow P n:=by intro v h;apply low;rcases List.mem_append.mp h with h|h <;> simp [used,h]
  have hq : NamesBelow Q n:=by intro v h;apply low;rcases List.mem_append.mp h with h|h <;> simp [used,h]
  have eq : alphaNormalize P n=alphaNormalize Q n := by
    rw [←alphaEnvIdentity _ _ hp,←alphaEnvIdentity _ _ hq]
    exact compileAtAlpha r ts ts k fresh _ _ n (fun _=>rfl)
  exact ⟨alphaTransport hp hq eq,alphaTransport hq hp eq.symm⟩

#print axioms compileAtDerives
end L2Logic.PredicateMacro

import OrdinalAnalysisAdaptersPAClockReflection436.PredicateMacroRules
import OrdinalAnalysisAdaptersPAClockReflection436.SchemaHenkin
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 20000000
set_option maxRecDepth 10000

namespace L2Logic.PredicateMacro
open L2Logic.L2 PALogic.Spec.PA PALogic.PRRepresentation PALogic.PAControls Aperture.Bridge
open Aperture.PRA
variable {M : Type} [Ops M]

def Arg.val {n : Nat} (a : Arg n) (xs : Fin n→M) : M :=
  match a with
  | .var i=>xs i
  | .zero=>Z
  | .succ b=>S (b.val xs)

def holds (B : M→Prop) : {n : Nat}→Macro n→(Fin n→M)→Prop
  | _,.check p args,xs=>Aperture.PRA.eval p (fun i=>(args i).val xs)=O
  | _,.mem a,xs=>B (a.val xs)
  | _,.imp p q,xs=>holds B p xs→holds B q xs
  | _,.neg p,xs=>¬holds B p xs
  | _,.all p,xs=>∀ a,holds B p (Fin.cases a xs)

end L2Logic.PredicateMacro

namespace L2Logic.ACA0.ArithmeticHenkin
open L2Logic.L2 PALogic.PRRepresentation PALogic.PAControls
open PALogic.Spec.PA (Term Term.num)
open L2Logic.ACA0.Context
open L2Logic.PredicateMacro
variable {T:L2Logic.L2.Form→Prop}(Dg:LogicalDiagram T)

theorem allMacroHas {n:Nat}(r:Macro (n+1))(ts:Fin n→Term):
    Dg.Has (compile (.all r) ts)↔∀ t:Term,Dg.Has (compile r (Fin.cases t ts)):=by
  constructor
  · intro h t
    exact Dg.apply (allCompileElim r ts t (Γ:=[compile (.all r) ts]) (hyp (by simp)))
      (by intro p hp;have eq:p=compile (.all r) ts:=List.mem_singleton.mp hp;rw [eq];exact h)
  · intro h
    apply Classical.byContradiction
    intro e
    let x:=bound ts .zero
    let vs:Fin (n+1)→Term:=Fin.cases (.var x) ts
    let P:=compile r vs
    obtain ⟨y,xy,hy,hb,nq⟩:=Dg.counter (x:=x) (p:=P) e
    have subst:(fun i=>(vs i).subst x (.var y))=Fin.cases (.var y) ts:=by
      funext i
      refine Fin.cases ?_ (fun j=>?_) i
      · simp [vs,Term.subst]
      · exact term_subst_of_not_mem _ _ _ (fun q=>Nat.lt_irrefl _ (boundArg ts .zero j x q))
    apply nq
    apply (Dg.iffDerivation (p:=P.subst0 x (.var y)) (q:=compile r (Fin.cases (.var y) ts)) (fun Γ=>?_)).mpr
      (h (.var y))
    rw [← subst]
    exact compileSubstDerives r vs x (.var y) (safeVarOfNoBind _ _ _ hb)

theorem argValue (zero : letI := numberOps Dg; mkNumber Dg .zero=(Aperture.PRA.Z:Number Dg))
    (succ : letI := numberOps Dg; ∀ t:Term,mkNumber Dg (.succ t)=Aperture.PRA.S (mkNumber Dg t))
    {n:Nat} (a : Arg n) (ts : Fin n→Term) :
    letI := numberOps Dg
    (a.val (fun i=>mkNumber Dg (ts i)))=mkNumber Dg (a.term ts) := by
  letI:=numberOps Dg
  induction a with
  | var i=>rfl
  | zero=>exact zero.symm
  | succ a ih=>rw [Arg.val,Arg.term,ih,succ]

theorem macroTruth
    (zero : letI := numberOps Dg; mkNumber Dg .zero=(Aperture.PRA.Z:Number Dg))
    (succ : letI := numberOps Dg; ∀ t:Term,mkNumber Dg (.succ t)=Aperture.PRA.S (mkNumber Dg t))
    {n : Nat} (r : Macro n) (ts : Fin n→Term) :
    letI:=numberOps Dg
    Dg.Has (compile r ts) ↔ holds (predicateAssignment Dg 0) r (fun i=>mkNumber Dg (ts i)) := by
  letI:=numberOps Dg
  induction r with
  | check p args=>
    unfold L2Logic.PredicateMacro.compile holds
    rw [←evalGraphHas Dg]
    have eq : (fun i=>(args i).val (fun j=>mkNumber Dg (ts j)))=(fun i=>mkNumber Dg ((args i).term ts)) := by
      funext i;exact argValue Dg zero succ _ _
    rw [eq]
    change _ = mkNumber Dg (.succ .zero) ↔ _
    rw [succ,zero];rfl
  | mem a=>
    unfold L2Logic.PredicateMacro.compile holds
    rw [argValue Dg zero succ,memNumber]
  | imp p q ih jh=>
    exact (Dg.imp).trans (imp_congr (ih ts) (jh ts))
  | neg p ih=>exact (Dg.neg _).trans (not_congr (ih ts))
  | all p ih=>
    rw [allMacroHas Dg]
    constructor
    · intro h a
      let t:=representative Dg a
      have v:=ih (Fin.cases t ts)
      have eq:(fun i=>mkNumber Dg (Fin.cases t ts i))=Fin.cases a (fun i=>mkNumber Dg (ts i)):=by
        funext i;exact Fin.cases (representativeExact Dg a) (fun _=>rfl) i
      rw [eq] at v
      exact v.mp (h t)
    · intro h t
      have eq:(fun i=>mkNumber Dg (Fin.cases t ts i))=Fin.cases (mkNumber Dg t) (fun i=>mkNumber Dg (ts i)):=by funext i;exact Fin.cases rfl (fun _=>rfl) i
      apply (ih (Fin.cases t ts)).mpr
      rw [eq];exact h (mkNumber Dg t)

end L2Logic.ACA0.ArithmeticHenkin
schema_replay L2Logic.ACA0.ArithmeticHenkin.macroTruth
#print axioms SchemaProofReplay.L2Logic.ACA0.ArithmeticHenkin.macroTruth

import OrdinalAnalysisAdaptersPASchematic436.GraphRecCore
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
namespace PALogic.Schematic.Numeric
open Aperture.PRA Aperture.PRA.Packed Aperture.Bridge Aperture.Code
open PALogic.Spec.PA.NumericSyntax PALogic.Spec.PA.NumericSyntax.Model
open PALogic.Spec.PA.Certificate.NumericalCheck.Model
open PALogic.Spec.PA.Certificate.NumericalCheck
open PALogic.PRRepresentation
open scoped Aperture.PRA.Packed
variable {M:Type} [Ops M] [Aperture.PRA.Model M]

/-- Literal numerical proof-code compiler for each actual fixed PR
description, using its finite supplied source-law certificate data.
The result is an ordinary PR AST; recursion uses the actual PR recursor. -/
def GraphProofData.compile : {m:Nat}→{p:PR m}→GraphProofData p→
    (k:Nat)→PR k→(Fin m→PR k)→PR k
  | _,_,.zero,_k,_,_=>eqReflProof mkZero
  | _,_,.succ,_k,_,ts=>eqReflProof (mkSucc (numeralAt (ts 0)))
  | _,_,.proj i,_k,_,ts=>eqReflProof (numeralAt (ts i))
  | _m,_,.comp f gs df dgs cert,k,o,ts=>
    let zs:=fun i=>PR.comp (gs i) ts
    let out:=PR.comp f zs
    compGraphProof f gs cert o ts zs out (fun i=>(dgs i).compile k o ts) (df.compile k o zs)
  | _,_,@GraphProofData.recN m b s db ds cb cs,_k,o,ts=>
    let base:=db.compile (m+1) (.proj 0) recBaseArgs
    let step:=ds.compile (m+3) (.proj 2) (recStepInputs b s)
    let course:=recGraphCourse b s cb cs base step
    PR.comp course (Fin.cases (ts 0) (Fin.cases o (fun j=>ts j.succ)))

/-- Every actual raw output is accepted by the original PA checker
at the graph of the actual model value. Uniformity is over arbitrary
PRA models, not merely standard natural numeral evaluations. -/
theorem GraphProofData.compileValid {m:Nat}{p:PR m}(d:GraphProofData p)
    (h:d.Valid)(k:Nat)(o:PR k)(ts:Fin m→PR k)(v:Fin k→M)(bound:d.Bounded (eval o v)):
    VProof (eval (d.compile k o ts) v) (eval (graphValueCode p o ts) v) := by
  induction d generalizing k with
  | @zero m=>
    unfold GraphProofData.compile graphValueCode
    have h:=graphZeroProofValid o (fun i=>numeralAt (ts i)) v
    have e:eval (graphNumeral (.zero:PR m) o ts (.comp .zero ts)) v=
        eval (graphTemplate (.zero:PR m) o (fun i=>numeralAt (ts i)) (numeralAt .zero)) v:=by
      change eval (graphNumeral (.zero:PR m) o ts (.comp .zero ts)) v=
        eval (graphNumeral (.zero:PR m) o ts .zero) v
      apply graphNumeralCongr _ _ _ _ _ _ _ _
      · intro i;rfl
      · rw [Equations.comp,Equations.zero,Equations.zero]
      · rfl
    rw [e]
    exact h
  | succ=>
    unfold GraphProofData.compile graphValueCode
    have hn:=graphSuccProofValid o (ts 0) v
    have e:eval (graphNumeral PR.succ o ts (.comp PR.succ ts)) v=
        eval (graphNumeral PR.succ o (fun _=>ts 0) (inc (ts 0))) v:=by
      apply graphNumeralCongr _ _ _ _ _ _ _ _
      · intro i;have eq:i=0:=Fin.ext (by omega);rw [eq]
      · rw [Equations.comp,incE]
        change eval PR.succ (fun i=>eval (ts i) v)=eval PR.succ (push (eval (ts 0) v) (fun i:Fin 0=>i.elim0))
        congr 1
        funext i
        exact Fin.cases rfl (fun j=>j.elim0) i
      · rfl
    rw [e];exact hn
  | proj i=>
    unfold GraphProofData.compile graphValueCode
    have e:eval (graphNumeral (.proj i) o ts (.comp (.proj i) ts)) v=
        eval (graphNumeral (.proj i) o ts (ts i)) v:=by
      apply graphNumeralCongr _ _ _ _ _ _ _ _
      · intro j;rfl
      · rw [Equations.comp,Equations.proj]
      · rfl
    rw [e];exact graphProjProofValid o i ts v
  | @comp m n f gs df dgs cert ih jh=>
    obtain ⟨hf,hgs,hc⟩:=h
    let zs:=fun i=>PR.comp (gs i) ts
    let out:=PR.comp f zs
    have bf:df.Bounded (eval o v):=by
      intro i hi
      apply bound
      simp only [GraphProofData.laws,List.mem_cons,List.mem_append]
      exact .inr (.inl hi)
    have bgs (j:Fin n):(dgs j).Bounded (eval o v):=by
      intro i hi
      apply bound
      simp only [GraphProofData.laws,List.mem_cons,List.mem_append,List.mem_flatten]
      exact .inr (.inr ⟨(dgs j).laws,List.mem_ofFn.mpr ⟨j,rfl⟩,hi⟩)
    have bl:lit (formCode (graphCompLaw f gs))<ₚ eval o v:=bound _ (by simp [GraphProofData.laws])
    have hp:=compGraphProofValid f gs cert o ts zs out _ _ v hc bl
      (fun i=>jh i (hgs i) k o ts v (bgs i)) (ih hf k o zs v bf)
    unfold GraphProofData.compile graphValueCode
    have he:eval (graphNumeral (.comp f gs) o ts out) v=
      eval (graphNumeral (.comp f gs) o ts (.comp (.comp f gs) ts)) v:=by
      apply graphNumeralCongr _ _ _ _ _ _ _ _
      · intro i;rfl
      · unfold out zs
        rw [Equations.comp,Equations.comp,Equations.comp]
        congr 1
        funext i;rw [Equations.comp]
      · rfl
    rw [←he];exact hp
  | @recN m b s db ds cb cs ih jh=>
    obtain ⟨hb,hs,hcb,hcs⟩:=h
    have bb:db.Bounded (eval o v):=by
      intro i hi;apply bound;simp only [GraphProofData.laws,List.mem_cons,List.mem_append]
      exact .inr (.inr (.inl hi))
    have bs:ds.Bounded (eval o v):=by
      intro i hi;apply bound;simp only [GraphProofData.laws,List.mem_cons,List.mem_append]
      exact .inr (.inr (.inr hi))
    have bcb:lit (formCode (graphZeroLaw b s))<ₚ eval o v:=bound _ (by simp [GraphProofData.laws])
    have bcs:lit (formCode (graphSuccLaw b s))<ₚ eval o v:=bound _ (by simp [GraphProofData.laws])
    let rs:=fun i:Fin m=>eval (ts i.succ) v
    let oM:=eval o v
    let base:=db.compile (m+1) (.proj 0) recBaseArgs
    let step:=ds.compile (m+3) (.proj 2) (recStepInputs b s)
    have hbase:VProof (eval base (push oM rs)) (graphModelFormula b oM rs):=by
      have r:=ih hb (m+1) (.proj 0) recBaseArgs (push oM rs) (by rw [Equations.proj];exact bb)
      rw [graphValueRead,Equations.proj] at r
      have e:(fun i:Fin m=>eval (recBaseArgs i) (push oM rs))=rs:=by
        funext i;unfold recBaseArgs;rw [Equations.proj];rfl
      rw [e] at r;exact r
    have hstep:∀ i prev:M,VProof (eval step (push prev (push i (push oM rs))))
      (graphModelFormula s oM (push (eval (.recN b s) (push i rs)) (push i rs))) := by
      intro i prev
      let w:=push prev (push i (push oM rs))
      have r:=jh hs (m+3) (.proj 2) (recStepInputs b s) w (by rw [Equations.proj];exact bs)
      rw [graphValueRead,Equations.proj] at r
      have ers:(fun j:Fin m=>eval (recStepArgs j) w)=rs:=by funext j;unfold recStepArgs;rw [Equations.proj];rfl
      have ep:eval (recPrevValue b s) w=eval (.recN b s) (push i rs):=by
        unfold recPrevValue;rw [Equations.comp];congr 1;funext j
        refine Fin.cases ?_ (fun l=>?_) j
        · change eval (.proj (1:Fin (m+3))) w=i;rw [Equations.proj];rfl
        · exact congrFun ers _
      have e:(fun j=>eval (recStepInputs b s j) w)=push (eval (.recN b s) (push i rs)) (push i rs):=by
        funext j;refine Fin.cases ?_ (fun l=>Fin.cases ?_ (fun q=>?_) l) j
        · exact ep
        · change eval (.proj (1:Fin (m+3))) w=i;rw [Equations.proj];rfl
        · exact congrFun ers _
      rw [e] at r;exact r
    have h:=recGraphCourseValid b s cb cs base step oM rs (eval (ts 0) v) hcb hcs bcb bcs hbase hstep
    unfold GraphProofData.compile
    rw [Equations.comp,graphValueRead]
    have e:(fun i=>eval (Fin.cases (ts 0) (Fin.cases o (fun j=>ts j.succ)) i) v)=push (eval (ts 0) v) (push oM rs):=by
      funext i;refine Fin.cases rfl (fun j=>Fin.cases rfl (fun l=>rfl) j) i
    rw [e]
    have er:(fun i=>eval (ts i) v)=push (eval (ts 0) v) rs:=by funext i;exact Fin.cases rfl (fun j=>rfl) i
    rw [er];exact h

/-- One actual total PR proof transformer from numerical argument tuples,
with the common alpha offset selected effectively from the finite data. -/
def GraphProofData.fixedCompiler {m:Nat}{p:PR m}(d:GraphProofData p):PR m :=
  d.compile m (constant d.offset) (fun i=>.proj i)

theorem GraphProofData.fixedCompilerValid {m:Nat}{p:PR m}(d:GraphProofData p)(h:d.Valid)(v:Fin m→M):
    VProof (eval d.fixedCompiler v) (graphModelFormula p (lit d.offset) v) := by
  have h:=d.compileValid h m (constant d.offset) (fun i=>.proj i) v (by rw [constE];exact graphOffsetBounded d)
  rw [graphValueRead,constE] at h
  have eq:(fun i=>eval (.proj i) v)=v:=by funext i;rw [Equations.proj]
  rw [eq] at h;exact h
#print axioms GraphProofData.compileValid
#print axioms GraphProofData.fixedCompilerValid
end PALogic.Schematic.Numeric

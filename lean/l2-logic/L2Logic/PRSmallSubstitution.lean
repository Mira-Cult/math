import L2Logic.PRGraphTransport

/-! Literal syntactic substitution in the existing PR compiler at a
low numeric parameter name. The compiler reserves 11 as its minimum
fresh-name floor; replacing variable 2 by a low term does not shift
any generated arithmetic witnesses. -/
set_option autoImplicit false
set_option warningAsError true
namespace L2Logic.ACA0.Context
open L2Logic.L2 PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge
open PALogic.Spec.TraceEncoding

theorem smallSubstHighVars (s:Term)(hs:∀ v∈s.vars,v≤11)(t:Term)(v:Nat)(hv:11<v):
    v∈(t.subst 2 s).vars↔v∈t.vars:=by
  induction t with
  | var x=>
    by_cases h:x=2
    · subst x
      have ne:v≠2:=by omega
      have nv:v∉s.vars:=fun hm=>Nat.not_le_of_lt hv (hs v hm)
      simp [Term.subst,Term.vars,nv,ne]
    · simp [Term.subst,h]
  | zero=>rfl
  | succ t ih=>exact ih
  | add t u ih jh=>simp only [Term.subst,Term.vars,List.mem_append,ih,jh]
  | mul t u ih jh=>simp only [Term.subst,Term.vars,List.mem_append,ih,jh]

theorem maxVarUpper (vs:List Nat)(n:Nat)(h:∀ v∈vs,v≤n):maxVar vs≤n:=by
  induction vs with
  | nil=>exact Nat.zero_le _
  | cons v vs ih=>exact Nat.max_le.mpr ⟨h v (by simp),ih (fun u hu=>h u (by simp [hu]))⟩

theorem smallSubstBound {m:Nat}(ts:Fin m→Term)(o s:Term)(hs:∀ v∈s.vars,v≤11):
    bound (fun i=>(ts i).subst 2 s) (o.subst 2 s)=bound ts o:=by
  let A:=11::o.vars++(List.ofFn ts).flatMap Term.vars
  let B:=11::(o.subst 2 s).vars++(List.ofFn (fun i=>(ts i).subst 2 s)).flatMap Term.vars
  have high:∀ v,11<v→(v∈A↔v∈B):=by
    intro v hv
    have fo: v∈(List.ofFn ts).flatMap Term.vars↔∃ i,v∈(ts i).vars:=by
      simp only [List.mem_flatMap,List.mem_ofFn]
      exact ⟨fun ⟨a,⟨i,e⟩,h⟩=>⟨i,e ▸ h⟩,fun ⟨i,h⟩=>⟨ts i,⟨i,rfl⟩,h⟩⟩
    have fn: v∈(List.ofFn (fun i=>(ts i).subst 2 s)).flatMap Term.vars↔∃ i,v∈((ts i).subst 2 s).vars:=by
      simp only [List.mem_flatMap,List.mem_ofFn]
      exact ⟨fun ⟨a,⟨i,e⟩,h⟩=>⟨i,e ▸ h⟩,fun ⟨i,h⟩=>⟨_,⟨i,rfl⟩,h⟩⟩
    simp only [A,B,List.mem_cons,List.mem_append,fo,fn]
    simp only [smallSubstHighVars s hs _ v hv]
  have a11:11≤maxVar A:=le_maxVar (by simp [A])
  have b11:11≤maxVar B:=le_maxVar (by simp [B])
  have ab:maxVar A≤maxVar B:=maxVarUpper A _ (by
    intro v h
    by_cases hv:11<v
    · exact le_maxVar ((high v hv).mp h)
    · omega)
  have ba:maxVar B≤maxVar A:=maxVarUpper B _ (by
    intro v h
    by_cases hv:11<v
    · exact le_maxVar ((high v hv).mpr h)
    · omega)
  change maxVar B+1=maxVar A+1
  rw [Nat.le_antisymm ba ab]

theorem quantifySmallSubst (lo m:Nat)(p:PALogic.Spec.PA.Form)(s:Term)(h:2<lo):
    (quantify lo m p).subst 2 s=quantify lo m (p.subst 2 s):=by
  induction m generalizing lo with
  | zero=>rfl
  | succ m ih=>
    simp [quantify,PALogic.Spec.PA.Form.ex,PALogic.Spec.PA.Form.subst,show lo≠2 from by omega,ih (lo+1) (by omega)]

theorem conjListSubstSmall (ps:List PALogic.Spec.PA.Form)(s:Term):
    (PALogic.Spec.TraceEncoding.conjList ps).subst 2 s=PALogic.Spec.TraceEncoding.conjList (ps.map (fun p=>p.subst 2 s)):=by
  induction ps with
  | nil=>rfl
  | cons p ps ih=>cases ps <;> simp_all [PALogic.Spec.TraceEncoding.conjList,PALogic.Spec.PA.Form.and,PALogic.Spec.PA.Form.subst]

theorem compileSmallSubst {m:Nat}(p:PR m)(ts:Fin m→Term)(o s:Term)(hs:∀ v∈s.vars,v≤11):
    (compile p ts o).subst 2 s=compile p (fun i=>(ts i).subst 2 s) (o.subst 2 s):=by
  induction p generalizing o with
  | zero=>rfl
  | succ=>rfl
  | proj _=>rfl
  | @comp n m f gs ih jh=>
    let lo:=bound ts o
    have l:11<lo:=boundEleven _ _
    have loeq:=smallSubstBound ts o s hs
    have hz:(fun i : Fin m=>(Term.var (lo+i.val)).subst 2 s)=(fun i : Fin m=>Term.var (lo+i.val)):=by
      funext i
      simp [Term.subst,show lo+i.val≠2 from by omega]
    simp only [compile,compSyntax,loeq]
    rw [quantifySmallSubst _ _ _ _ (by omega)]
    simp only [PALogic.Spec.PA.Form.and,PALogic.Spec.PA.Form.subst,conjListSubstSmall,List.map_ofFn]
    rw [ih,hz]
    congr 3
    apply congrArg conjList
    apply congrArg List.ofFn
    funext i
    simp only [Function.comp_apply,jh]
    simp [Term.subst,show bound ts o+i.val≠2 from by change lo+i.val≠2;omega]
  | @recN n b r ih jh=>
    let lo:=bound ts o
    have l:11<lo:=boundEleven _ _
    have loeq:=smallSubstBound ts o s hs
    have neo (i:Nat):bound ts o+i≠2:=by change lo+i≠2;omega
    have nz:bound ts o≠0:=by change lo≠0;omega
    let args:Fin (n+2)→Term:=Fin.cases (Term.var (bound ts o+3))
      (Fin.cases (Term.var (bound ts o+2)) (fun i=>ts i.succ))
    let args':Fin (n+2)→Term:=Fin.cases (Term.var (bound ts o+3))
      (Fin.cases (Term.var (bound ts o+2)) (fun i=>(ts i.succ).subst 2 s))
    have stepEq:(fun i=>(args i).subst 2 s)=args':=by
      funext i
      refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun _=>rfl) j) i
      · change (Term.var (bound ts o+3)).subst 2 s=_
        rw [Term.subst,ite_eq_right (neo 3)]
        rfl
      · change (Term.var (bound ts o+2)).subst 2 s=_
        rw [Term.subst,ite_eq_right (neo 2)]
        rfl
    simp only [compile,recSyntax,loeq]
    simp [PALogic.Spec.PA.Form.ex,PALogic.Spec.PA.Form.and,PALogic.Spec.PA.Form.bAll,
      PALogic.Spec.PA.Form.bEx,PALogic.Spec.PA.Form.subst,neo,Term.subst,ih,jh,
      betaForm,show bound ts o≠2 from neo 0,nz]
    change compile r (fun i=>(args i).subst 2 s) (Term.var (bound ts o+4))=compile r args' (Term.var (bound ts o+4))
    rw [stepEq]

#print axioms compileSmallSubst
end L2Logic.ACA0.Context

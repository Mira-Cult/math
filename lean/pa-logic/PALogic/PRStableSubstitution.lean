import PALogic.PRPositiveComposition
/-! Literal substitution of a low argument relative to the current
fresh bound, for PR syntax with nonempty composition argument vectors.
The nonempty condition ensures every recursive compiler call has a
fresh high witness even if its output parameter is replaced. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false
namespace PALogic.PRRepresentation
open PALogic.Spec.PA PALogic.PAControls Aperture.Bridge
open PALogic.Spec.TraceEncoding


private theorem highVars (x : Nat) (s : Term) (hs : s.vars=[]) (t : Term)
    (v : Nat) (hv : x<v) : v∈(t.subst x s).vars ↔ v∈t.vars := by
  induction t with
  | var j => by_cases h:j=x <;> simp [Term.subst,Term.vars,h,hs] <;> omega
  | zero => rfl
  | succ t ih => exact ih
  | add t u ih jh => simp only [Term.subst,Term.vars,List.mem_append,ih,jh]
  | mul t u ih jh => simp only [Term.subst,Term.vars,List.mem_append,ih,jh]

private theorem maxMem (xs : List Nat) (h : 0<maxVar xs) : maxVar xs∈xs := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    change 0<max a (maxVar xs) at h
    change max a (maxVar xs)∈a::xs
    by_cases j : maxVar xs≤a
    · simp [Nat.max_eq_left j]
    · rw [Nat.max_eq_right (by omega)]
      exact List.mem_cons_of_mem _ (ih (by omega))

private theorem maxVarUpper (vs : List Nat) (n : Nat) (h : ∀ v∈vs,v≤n) : maxVar vs≤n := by
  induction vs with
  | nil => exact Nat.zero_le _
  | cons v vs ih => exact Nat.max_le.mpr ⟨h v (by simp),ih (fun u hu=>h u (by simp [hu]))⟩

private theorem stableBound {m : Nat} (ts : Fin m→Term) (o s : Term) (x : Nat)
    (hs : s.vars=[]) (hx : x+1<bound ts o) :
    bound (fun i=>(ts i).subst x s) (o.subst x s)=bound ts o := by
  let A:=11::o.vars++(List.ofFn ts).flatMap Term.vars
  let B:=11::(o.subst x s).vars++(List.ofFn (fun i=>(ts i).subst x s)).flatMap Term.vars
  have high : ∀ v,x<v→(v∈A↔v∈B) := by
    intro v hv
    have fo: v∈(List.ofFn ts).flatMap Term.vars↔∃ i,v∈(ts i).vars:=by
      simp only [List.mem_flatMap,List.mem_ofFn]
      exact ⟨fun ⟨a,⟨i,e⟩,h⟩=>⟨i,e ▸ h⟩,fun ⟨i,h⟩=>⟨ts i,⟨i,rfl⟩,h⟩⟩
    have fn: v∈(List.ofFn (fun i=>(ts i).subst x s)).flatMap Term.vars↔∃ i,v∈((ts i).subst x s).vars:=by
      simp only [List.mem_flatMap,List.mem_ofFn]
      exact ⟨fun ⟨a,⟨i,e⟩,h⟩=>⟨i,e ▸ h⟩,fun ⟨i,h⟩=>⟨_,⟨i,rfl⟩,h⟩⟩
    simp only [A,B,List.mem_cons,List.mem_append,fo,fn,highVars x s hs _ v hv]
  have ax : x<maxVar A := by change x+1<maxVar A+1 at hx; omega
  have bx : maxVar A≤maxVar B := le_maxVar ((high _ ax).mp (maxMem A (by omega)))
  have ab : maxVar B≤maxVar A := maxVarUpper B _ (by
    intro v h
    by_cases hv:x<v
    · exact le_maxVar ((high v hv).mpr h)
    · omega)
  change maxVar B+1=maxVar A+1
  rw [Nat.le_antisymm ab bx]

private theorem quantifySubst (lo m x : Nat) (p : PALogic.Spec.PA.Form) (s : Term) (h : x<lo) :
    (quantify lo m p).subst x s=quantify lo m (p.subst x s) := by
  induction m generalizing lo with
  | zero=>rfl
  | succ m ih=>
    simp [quantify,PALogic.Spec.PA.Form.ex,PALogic.Spec.PA.Form.subst,show lo≠x from by omega,ih (lo+1) (by omega)]
private theorem conjListSubst (ps : List PALogic.Spec.PA.Form) (s : Term) (x : Nat) :
    (conjList ps).subst x s=conjList (ps.map (fun p=>p.subst x s)) := by
  induction ps with
  | nil=>rfl
  | cons p ps ih=>cases ps <;> simp_all [conjList,PALogic.Spec.PA.Form.and,PALogic.Spec.PA.Form.subst]

theorem compileSubstBelow {m : Nat} (p : PR m) (hp : PositiveComp p)
    (ts : Fin m→Term) (o s : Term) (x : Nat) (hs : s.vars=[]) (h11 : x≠11) (hx : x+1<bound ts o) :
    (compile p ts o).subst x s=compile p (fun i=>(ts i).subst x s) (o.subst x s) := by
  induction p generalizing o with
  | zero=>rfl
  | succ=>rfl
  | proj _=>rfl
  | @comp n m f gs ih jh=>
    obtain ⟨hm,hf,hg⟩ := hp
    let lo:=bound ts o
    have loeq:=stableBound ts o s x hs hx
    have neo (i : Nat) : lo+i ≠ x := by change x+1<lo at hx; omega
    let zs : Fin m→Term := fun i=>.var (lo+i.val)
    have hz:(fun i : Fin m=>(zs i).subst x s)=zs:=by
      funext i
      simp [zs,Term.subst,neo] <;> rfl
    have hiF : x+1<bound zs o := by
      have high := boundArg zs o (⟨0,hm⟩ : Fin m) lo (by simp [zs,Term.vars])
      change x+1<lo at hx
      omega
    have hiG (i : Fin m) : x+1<bound ts (zs i) := by
      have high := boundOut ts (zs i) (lo+i.val) (by simp [zs,Term.vars])
      change x+1<lo at hx
      omega
    simp only [compile,compSyntax,loeq]
    rw [quantifySubst _ _ _ _ _ (by change x+1<lo at hx; omega)]
    simp only [PALogic.Spec.PA.Form.and,PALogic.Spec.PA.Form.subst,conjListSubst,List.map_ofFn]
    rw [ih hf zs o hiF,hz]
    congr 3
    apply congrArg conjList
    apply congrArg List.ofFn
    funext i
    simp only [Function.comp_apply]
    change (compile (gs i) ts (zs i)).subst x s = _
    rw [jh i (hg i) ts (zs i) (hiG i)]
    simp [zs,Term.subst,neo] <;> rfl
  | @recN n b r ih jh=>
    obtain ⟨hb,hr⟩ := hp
    let lo:=bound ts o
    have loeq:=stableBound ts o s x hs hx
    have neo (i:Nat):bound ts o+i≠x:=by change x+1<lo at hx;change lo+i≠x;omega
    have nz:bound ts o≠0:=by have l:=boundEleven ts o;omega
    let args:Fin (n+2)→Term:=Fin.cases (Term.var (bound ts o+3))
      (Fin.cases (Term.var (bound ts o+2)) (fun i=>ts i.succ))
    let args':Fin (n+2)→Term:=Fin.cases (Term.var (bound ts o+3))
      (Fin.cases (Term.var (bound ts o+2)) (fun i=>(ts i.succ).subst x s))
    have stepEq:(fun i=>(args i).subst x s)=args':=by
      funext i
      refine Fin.cases ?_ (fun j=>Fin.cases ?_ (fun _=>rfl) j) i
      · change (Term.var (bound ts o+3)).subst x s=_
        rw [Term.subst,ite_eq_right (neo 3)]
        rfl
      · change (Term.var (bound ts o+2)).subst x s=_
        rw [Term.subst,ite_eq_right (neo 2)]
        rfl
    have hiB : x+1<bound (fun i : Fin n=>ts i.succ) (.var (lo+3)) := by
      have z := boundOut (fun i : Fin n=>ts i.succ) (.var (lo+3)) (lo+3) (by simp [Term.vars])
      change x+1<lo at hx
      omega
    have hiR : x+1<bound args (.var (lo+4)) := by
      have z := boundOut args (.var (lo+4)) (lo+4) (by simp [Term.vars])
      change x+1<lo at hx
      omega
    simp only [compile,recSyntax,loeq]
    simp [PALogic.Spec.PA.Form.ex,PALogic.Spec.PA.Form.and,PALogic.Spec.PA.Form.bAll,
      PALogic.Spec.PA.Form.bEx,PALogic.Spec.PA.Form.subst,neo,Term.subst,
      betaForm,show bound ts o≠x from neo 0,Ne.symm h11,nz]
    constructor
    · have eq := ih hb (fun i : Fin n=>ts i.succ) (.var (lo+3)) hiB
      simpa [Term.subst,neo,lo] using eq
    · change (compile r args (Term.var (bound ts o+4))).subst x s = _
      rw [jh hr args (.var (lo+4)) hiR,stepEq]
      simp [Term.subst,neo,lo] <;> rfl

#print axioms compileSubstBelow
end PALogic.PRRepresentation

import OrdinalAnalysisAdaptersACA0WOP436.OmegaRawGraph

set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 500000
namespace L2Logic.OmegaExponent
open L2Logic.L2 L2Logic.ACA0.Context L2Logic.CodedOmega L2Logic.Arithmetized L2Logic.Arithmetized.Relation L2Logic.Arithmetized.Trajectory
open PALogic.Spec.PA PALogic.PAControls PALogic.PRRepresentation Aperture.Bridge
variable {T:L2Logic.L2.Form→Prop}{Γ:List L2.Form}

def rawAvoid : List Nat := [0,1,2,3] ++ boundNums powDom ++ boundNums powLess
def rawFresh (t:Term):Prop:=∀ v∈t.vars,v∉rawAvoid
theorem rawFreshVar (v:Nat)(h:v∉rawAvoid):rawFresh (.var v):=by simpa [rawFresh,Term.vars]
theorem rawFreshZero : rawFresh .zero := by simp [rawFresh,Term.vars]
theorem rawFreshSucc {t:Term}(h:rawFresh t):rawFresh (.succ t):=h
theorem rawFresh0123 {t:Term}(h:rawFresh t)(k:Nat)(hk:k<4):k∉t.vars:=by
  intro hv;apply h k hv
  have e:k=0∨k=1∨k=2∨k=3:=by omega
  rcases e with e|e|e|e <;> simp [rawAvoid,e]
theorem rawFreshDom {t:Term}(h:rawFresh t):∀ v∈t.vars,v∉boundNums powDom:=by
  intro v hv hm;exact h v hv (by simp [rawAvoid,hm])
theorem rawFreshLess {t:Term}(h:rawFresh t):∀ v∈t.vars,v∉boundNums powLess:=by
  intro v hv hm;exact h v hv (by simp [rawAvoid,hm])

theorem rawLegalRead (X:Nat)(i u:Term)(fi:rawFresh i)(fu:rawFresh u)
    (h:D T Γ (rawLegal X))(r:D T Γ ((graphRow X).compile (v2 i u))):
    D T Γ (validWord.compile (fun _=>u)):=by
  have s0:SafeSubst0 0 i (.all0 1 (.imp (rawG X 0 1) powDom)):=by
    apply safeTermOfNoBind
    intro v hv hm
    simp [rawG,graphMember,pairFormula,L2.Form.ex0,L2.Form.and,boundNums] at hm
    rcases hm with hm|hm|hm
    · exact rawFresh0123 fi 1 (by decide) (hm ▸ hv)
    · exact rawFresh0123 fi 3 (by decide) (hm ▸ hv)
    · exact rawFreshDom fi v hv hm
  have p0:=all0Elim h i s0
  have f0:powDom.subst0 0 i=powDom:=compile_substFresh validWord (fun _=>.var 1) 0 i (by intro;decide)
  have p1:D T Γ (.all0 1 (.imp (graphMember X 3 i (.var 1)) powDom)):=by
    simpa [rawG,graphMember,L2.Form.subst0,L2.Form.ex0,L2.Form.and,pairFormula,Term.subst,f0] using p0
  have s1:SafeSubst0 1 u (.imp (graphMember X 3 i (.var 1)) powDom):=by
    apply safeTermOfNoBind
    intro v hv hm
    simp [graphMember,L2.Form.ex0,L2.Form.and,pairFormula,boundNums] at hm
    rcases hm with hm|hm
    · exact rawFresh0123 fu 3 (by decide) (hm ▸ hv)
    · exact rawFreshDom fu v hv hm
  have p2:=all0Elim p1 u s1
  have p3:D T Γ (.imp (graphMember X 3 i u) (powDom.subst0 1 u)):=by
    simpa [graphMember,L2.Form.subst0,L2.Form.ex0,L2.Form.and,pairFormula,Term.subst,term_subst_of_not_mem i 1 u (rawFresh0123 fi 1 (by decide))] using p2
  have g:=(codedGraphRead X 3 i u (rawFresh0123 fi 3 (by decide)) (rawFresh0123 fu 3 (by decide))).mpr r
  have tr:=compileSubstDerives (T:=T) (Γ:=Γ) validWord (fun _=>.var 1) 1 u s1.2
  have e:(fun _ : Fin 1 => Term.subst (.var 1) 1 u)=(fun _=>u):=by simp [Term.subst]
  rw [e] at tr
  exact tr.mp (mp p3 g)

theorem compileDoubleSubstDerives {m:Nat}(r:Relation m)(ts:Fin m→Term)(x y:Nat)(u v:Term)
    (h1:SafeSubst0 x u (r.compile ts))(h2:SafeSubst0 y v ((r.compile ts).subst0 x u)):
    D T Γ (((r.compile ts).subst0 x u).subst0 y v) →
      D T Γ (r.compile (fun j=>((ts j).subst x u).subst y v)) := by
  intro d
  let P:=r.compile ts
  let Q:=r.compile (fun j=>(ts j).subst x u)
  let R:=P.subst0 x u
  let S:=R.subst0 y v
  let U:=r.compile (fun j=>((ts j).subst x u).subst y v)
  let used:=x::y::(u.vars++v.vars++P.freeNumVars++boundNums P++Q.freeNumVars++boundNums Q++R.freeNumVars++boundNums R++S.freeNumVars++boundNums S++U.freeNumVars++boundNums U)
  let n:=freshVar used
  have low (z:Nat)(h:z∈used):z<n:=by unfold n freshVar;have :=le_maxVar h;omega
  have xn:x<n:=low x (by simp [used])
  have yn:y<n:=low y (by simp [used])
  have un:∀ z∈u.vars,z<n:=fun z hz=>low z (by simp [used,hz])
  have vn:∀ z∈v.vars,z<n:=fun z hz=>low z (by simp [used,hz])
  have hp:NamesBelow P n:=by intro z hz;apply low;rcases List.mem_append.mp hz with h|h <;> simp [used,h]
  have hq:NamesBelow Q n:=by intro z hz;apply low;rcases List.mem_append.mp hz with h|h <;> simp [used,h]
  have hr:NamesBelow R n:=by intro z hz;apply low;rcases List.mem_append.mp hz with h|h <;> simp [used,h]
  have hs:NamesBelow S n:=by intro z hz;apply low;rcases List.mem_append.mp hz with h|h <;> simp [used,h]
  have hu:NamesBelow U n:=by intro z hz;apply low;rcases List.mem_append.mp hz with h|h <;> simp [used,h]
  have eq1:alphaNormalize R n=alphaNormalize Q n:=by
    change alphaNormalize (P.subst0 x u) n=_
    rw [alphaCommute P n x u xn un hp h1]
    exact compileSubstNorm r ts x u n xn hp hq
  have eq2:alphaNormalize S n=alphaNormalize U n:=by
    change alphaNormalize (R.subst0 y v) n=_
    rw [alphaCommute R n y v yn vn hr h2,eq1]
    exact compileSubstNorm r (fun j=>(ts j).subst x u) y v n yn hq hu
  exact alphaTransport hs hu eq2 d

theorem rawDescRead (X:Nat)(i u v:Term)(fi:rawFresh i)(fu:rawFresh u)(fv:rawFresh v)
    (h:D T Γ (rawDesc X))(r:D T Γ ((graphRow X).compile (v2 i u)))
    (s:D T Γ ((graphRow X).compile (v2 (.succ i) v))):
    D T Γ (wordLess.compile (v2 v u)):=by
  have s0:SafeSubst0 0 i (.all0 1 (.all0 2 (.imp (rawG X 0 1) (.imp (rawNext X) powLess)))):=by
    apply safeTermOfNoBind
    intro k hk hm
    simp [rawG,rawNext,graphMember,pairFormula,L2.Form.ex0,L2.Form.and,boundNums] at hm
    rcases hm with hm|hm|hm|hm
    · exact rawFresh0123 fi 1 (by decide) (hm ▸ hk)
    · exact rawFresh0123 fi 2 (by decide) (hm ▸ hk)
    · exact rawFresh0123 fi 3 (by decide) (hm ▸ hk)
    · exact rawFreshLess fi k hk hm
  have p0:=all0Elim h i s0
  have f0:powLess.subst0 0 i=powLess:=by
    unfold powLess
    exact compile_substFresh wordLess (Fin.cases (.var 2) (fun _=>.var 1)) 0 i (fun k=>Fin.cases (by decide) (fun _=>by simp [Term.vars]) k)
  have p1:D T Γ (.all0 1 (.all0 2 (.imp (graphMember X 3 i (.var 1)) (.imp (graphMember X 3 (.succ i) (.var 2)) powLess)))):=by
    simpa [rawG,rawNext,graphMember,L2.Form.subst0,L2.Form.ex0,L2.Form.and,pairFormula,Term.subst,f0] using p0
  have s1:SafeSubst0 1 u (.all0 2 (.imp (graphMember X 3 i (.var 1)) (.imp (graphMember X 3 (.succ i) (.var 2)) powLess))):=by
    apply safeTermOfNoBind
    intro k hk hm
    simp [graphMember,pairFormula,L2.Form.ex0,L2.Form.and,boundNums] at hm
    rcases hm with hm|hm|hm
    · exact rawFresh0123 fu 2 (by decide) (hm ▸ hk)
    · exact rawFresh0123 fu 3 (by decide) (hm ▸ hk)
    · exact rawFreshLess fu k hk hm
  have p2:=all0Elim p1 u s1
  have p3:D T Γ (.all0 2 (.imp (graphMember X 3 i u) (.imp (graphMember X 3 (.succ i) (.var 2)) (powLess.subst0 1 u)))):=by
    simpa [graphMember,L2.Form.subst0,L2.Form.ex0,L2.Form.and,pairFormula,Term.subst,term_subst_of_not_mem i 1 u (rawFresh0123 fi 1 (by decide))] using p2
  have s2:SafeSubst0 2 v (.imp (graphMember X 3 i u) (.imp (graphMember X 3 (.succ i) (.var 2)) (powLess.subst0 1 u))) := by
    apply safeTermOfNoBind
    intro k hk hm
    simp [graphMember,pairFormula,L2.Form.ex0,L2.Form.and,boundNums,boundNums_subst] at hm
    rcases hm with hm|hm
    · exact rawFresh0123 fv 3 (by decide) (hm ▸ hk)
    · exact rawFreshLess fv k hk hm
  have p4:=all0Elim p3 v s2
  have p5:D T Γ (.imp (graphMember X 3 i u) (.imp (graphMember X 3 (.succ i) v) ((powLess.subst0 1 u).subst0 2 v))):=by
    simpa [graphMember,L2.Form.subst0,L2.Form.ex0,L2.Form.and,pairFormula,Term.subst,
      term_subst_of_not_mem i 2 v (rawFresh0123 fi 2 (by decide)),term_subst_of_not_mem u 2 v (rawFresh0123 fu 2 (by decide))] using p4
  have a:=(codedGraphRead X 3 i u (rawFresh0123 fi 3 (by decide)) (rawFresh0123 fu 3 (by decide))).mpr r
  have b:=(codedGraphRead X 3 (.succ i) v (rawFresh0123 fi 3 (by decide)) (rawFresh0123 fv 3 (by decide))).mpr s
  let ts:Fin 2→Term:=Fin.cases (.var 2) (fun _=>.var 1)
  have h1:SafeSubst0 1 u powLess:=safeTermOfNoBind 1 u powLess (rawFreshLess fu)
  have h2:SafeSubst0 2 v (powLess.subst0 1 u):=safeTermOfNoBind 2 v _ (by rw [boundNums_subst];exact rawFreshLess fv)
  have tr:=compileDoubleSubstDerives (T:=T) (Γ:=Γ) wordLess ts 1 2 u v h1 h2 (mp (mp p5 a) b)
  have eq:(fun j=>((ts j).subst 1 u).subst 2 v)=v2 v u:=by
    funext j
    refine Fin.cases ?_ (fun k=>Fin.cases ?_ (fun z=>Fin.elim0 z) k) j
    · simp [ts,Term.subst,v2,Aperture.PRA.push]
    · change ((Term.var 1).subst 1 u).subst 2 v=u
      simpa [Term.subst] using term_subst_of_not_mem u 2 v (rawFresh0123 fu 2 (by decide))
  rwa [eq] at tr

#print axioms rawLegalRead
#print axioms rawDescRead
end L2Logic.OmegaExponent

import FiniteOrderCollapsing.Numeric.LazyFiniteInvariant
namespace FiniteTrace.LazyMajorant
open StructuralMajorant
inductive K.FixedCert (root : CostD) (base : ExprD) : K → ExprD → Prop where
  | done : follow root (slot [] 0) = some .one → K.FixedCert root base .done base
  | arg {x : Aperture.Pure.S} {env : EnvW} {p : Prefix} {post : List Finish}
      {k : K} {f : Expr} {out : ExprD} :
      follow root p = some (.eval (.app f (emit x)) env.majors) →
      env.valid → width (emit x) ≤ env.majors.length →
      FinishChain post (.eval (.app f (emit x)) env.majors) out →
      K.FixedCert root base k out → K.FixedCert root base (.arg x env p post k) (.eval f env.majors)
  | fn {f : Answer} {p : Prefix} {post : List Finish} {k : K}
      {fe xe : Expr} {env : List Value} {out : ExprD} :
      follow root p = some (.eval (.app fe xe) env) →
      f.OK (.eval fe env) →
      FinishChain post (.eval (.app fe xe) env) out →
      K.FixedCert root base k out → K.FixedCert root base (.fn f p post k) (.eval xe env)
  | more {total j : Nat} {f : Witness} {p : Prefix} {r : Receipt} {post : List Finish} {k : K}
      {fd xd : ExprD} {x0 : Value} {out : ExprD} :
      follow root p = some (.call fd xd) →
      verify r.left fd = some (.iter total f.major) →
      verify r.right xd = some x0 →
      f.valid → j≤total →
      FinishChain post (.invoke (.iter total f.major) x0) out →
      K.FixedCert root base k out → K.FixedCert root base (.more total j f p r post k) (.iter j f.major (.head x0))

def Shadow.fixedCert (root : CostD) (base : ExprD) : Shadow → Prop
  | .eval e env p post k =>
    follow root p = some (.eval (emit e) env.majors) ∧
    env.valid ∧ width (emit e) ≤ env.majors.length ∧
    ∃ out, FinishChain post (.eval (emit e) env.majors) out ∧ K.FixedCert root base k out
  | .call f x p r post k =>
    ∃ fd xd out, follow root p = some (.call fd xd) ∧
      verify r.left fd = some f.major ∧ verify r.right xd = some x.major ∧
      f.valid ∧ x.valid ∧ FinishChain post (.invoke f.major x.major) out ∧ K.FixedCert root base k out
  | .ret a k => ∃ d, a.OK d ∧ K.FixedCert root base k d

theorem startFixed {e : Aperture.Pure.S} (closed : width (emit e)=0) :
    (Shadow.start e).fixedCert (.root (emit e)) (.eval (emit e) []) :=
  ⟨rfl,trivial,by simp [EnvW.majors,closed],_,.nil _,.done rfl⟩

theorem stepFixed {root : CostD} {base : ExprD} {s t : Shadow} {n : Nat}
    (hs : s.fixedCert root base) (h : sourceStep n s = some t) : t.fixedCert root base := by
  cases s with
  | eval e env p post k =>
    obtain ⟨hp,he,hl,out,hc,hk⟩ := hs
    cases e with
    | var i =>
      cases ef : env.get? i with
      | none => simp [sourceStep,ef] at h
      | some w =>
        simp only [sourceStep,ef,Option.map_some,Option.some.injEq] at h
        subst t
        obtain ⟨hm,hv⟩ := envLookupValid he ef
        refine ⟨out,hc.sound ?_,hk⟩
        exact ⟨hv,by simp [verify,run,step,emit,hm,result]⟩
    | lam b =>
      simp only [sourceStep,Option.some.injEq] at h
      subst t
      obtain ⟨hv,hm⟩ := envTake he (width (emit b)-1)
      refine ⟨out,hc.sound ?_,hk⟩
      refine ⟨⟨hv,?_⟩,?_⟩
      · rw [hm,List.length_take]
        exact Nat.min_eq_left hl
      · simp [verify,run,step,result,emit,Witness.major,hm]
    | draw =>
      simp only [sourceStep,Option.some.injEq] at h
      subst t
      exact ⟨out,hc.sound ⟨⟨rfl,trivial⟩,rfl⟩,hk⟩
    | app f x =>
      simp only [sourceStep,Option.some.injEq] at h
      subst t
      have hp' := followSlot hp (show next (.eval (emit (.app f x)) env.majors) 4 emptyReceipt = some (.eval (emit f) env.majors) from rfl)
      exact ⟨hp',he,Nat.le_trans (Nat.le_max_left _ _) hl,_,.nil _,
        .arg hp he (Nat.le_trans (Nat.le_max_right _ _) hl) hc hk⟩
  | call f x p r post k =>
    obtain ⟨fd,xd,out,hp,hf,hx,hv,hvx,hpost,hk⟩ := hs
    obtain ⟨d,e,hp',hf',hx'⟩ := selectedCall hp hf hx hv
    have hv' := openCallValid hv x.major r
    have chain := (openCallChain (r := r) (x := x.major) hv).append hpost
    generalize ho : openCall f x.major r = o at h hp' hf' hx' hv' chain
    cases ofn : o.fn with
    | joined => simp [sourceStep,ho,ofn] at h
    | clos b env =>
      simp only [sourceStep,ho,ofn,Option.some.injEq] at h
      subst t
      simp only [ofn,Witness.major,Witness.valid] at hf' hv' chain
      refine ⟨followSlot hp' ((callNext hf' hx').trans rfl),⟨hvx,hv'.1⟩,?_,out,.cons .closure chain,hk⟩
      simp only [EnvW.majors,List.length_cons,hv'.2]
      omega
    | num i =>
      simp only [sourceStep,ho,ofn,Option.some.injEq] at h
      subst t
      simp only [ofn,Witness.major] at chain
      exact ⟨out,chain.sound ⟨hvx,rfl⟩,hk⟩
    | iter i fw =>
      simp only [sourceStep,ho,ofn,Option.some.injEq] at h
      subst t
      simp only [ofn,Witness.major,Witness.valid] at hf' hv' chain
      exact ⟨_,⟨hvx,rfl⟩,.more hp' hf' hx' hv' (Nat.zero_le _) chain hk⟩
  | ret a k =>
    obtain ⟨d,ha,hcert⟩ := hs
    cases k with
    | done => simp [sourceStep] at h
    | arg x env p post k =>
      cases hcert with
      | arg hp he hl hc hk =>
        simp only [sourceStep,Option.some.injEq] at h
        subst t
        exact ⟨followSlot hp rfl,he,hl,_,.nil _,.fn hp ha hc hk⟩
    | fn f p post k =>
      cases hcert with
      | fn hp hf hc hk =>
        simp only [sourceStep,Option.some.injEq] at h
        subst t
        exact ⟨_,_,_,followSlot hp rfl,hf.2,ha.2,hf.1,ha.1,.cons (.app hf.2 ha.2) hc,hk⟩
    | more total j f p r post k =>
      cases hcert with
      | more hp hf hx hv hj hc hk =>
        by_cases hl : j<total
        · simp [sourceStep,hl] at h
          subst t
          exact ⟨_,_,_,followSlot hp ((callNext hf hx).trans (iteratorCallChild hl _ _)),
            rfl,ha.2,hv,ha.1,.cons (.accum ha.2) (.nil _),.more hp hf hx hv (by omega) hc hk⟩
        · simp [sourceStep,hl] at h
          subst t
          have eq : j=total := by omega
          subst j
          exact ⟨_,(FinishChain.cons .iterator hc).sound ha,hk⟩

theorem traceFixed {e : Aperture.Pure.S} (closed : width (emit e)=0) {s : Shadow} (h : Trace e s) :
    s.fixedCert (.root (emit e)) (.eval (emit e) []) := by
  induction h with
  | start => exact startFixed closed
  | step _ _ h ih => exact stepFixed ih h


theorem K.FixedCert.forget {root : CostD} {base d : ExprD} {k : K}
    (h : K.FixedCert root base k d) : K.Cert root k d := by
  induction h with
  | done h => exact .done h
  | arg hp hv hs hc hk ih => exact .arg hp hv hs hc ih
  | fn hp hf hc hk ih => exact .fn hp hf hc ih
  | more hp hf hx hv hj hc hk ih => exact .more hp hf hx hv hj hc ih

#print axioms traceFixed
#print axioms stepFixed
#print axioms K.FixedCert.forget
end FiniteTrace.LazyMajorant

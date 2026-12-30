import FiniteOrderCollapsing.Lazy.LazyMajorant
/-! Finite certificate replacement for the semantic continuation
postcondition. Every link is checked by finite syntax and bounded head
receipts. The remaining work is numerical PR coding / object-PRA proof
generation, not a new termination argument. -/
namespace FiniteTrace.LazyMajorant
open StructuralMajorant

inductive FinishLink : Finish → ExprD → ExprD → Prop where
  | app {f x : Expr} {env : List Value} {fv xv : Value} {i j : Nat} :
      verify i (.eval f env) = some fv → verify j (.eval x env) = some xv →
      FinishLink (.evalApp i j) (.invoke fv xv) (.eval (.app f x) env)
  | closure {b : Expr} {env : List Value} {x : Value} :
      FinishLink .closure (.eval b (x::env)) (.invoke (.clos b env) x)
  | iterator {n : Nat} {f x : Value} :
      FinishLink .iterator (.iter n f (.head x)) (.invoke (.iter n f) x)
  | accum {n prior : Nat} {f x y : Value} :
      verify prior (.iter n f (.head x)) = some y →
      FinishLink (.iterAcc prior) (.invoke f y) (.iter (n+1) f (.head x))
  | joined {r : JoinReturn} :
      r.valid → FinishLink (.joined r) (.invoke r.selected r.arg) (.invoke (.join r.h) r.arg)

theorem FinishLink.sound {s : Finish} {d e : ExprD} (h : FinishLink s d e)
    {a : Answer} (ha : a.OK d) : (s.run a).OK e := by
  cases h with
  | app hf hx => exact applicationAnswer hf hx ha
  | closure =>
    exact ⟨ha.1,prependReceipt rfl ha.2⟩
  | iterator => exact iteratorAnswer ha
  | accum hp => exact iterAccAnswer hp ha
  | joined hr => exact ⟨JoinReturn.wrapValid hr ha.1 ha.2,rfl⟩

inductive FinishChain : List Finish → ExprD → ExprD → Prop where
  | nil (d : ExprD) : FinishChain [] d d
  | cons {s ss d e f} : FinishLink s d e → FinishChain ss e f → FinishChain (s::ss) d f

theorem FinishChain.sound {ss : List Finish} {d e : ExprD} (h : FinishChain ss d e)
    {a : Answer} (ha : a.OK d) : (finish ss a).OK e := by
  induction h generalizing a with
  | nil => exact ha
  | cons h _ ih => exact ih (h.sound ha)

theorem FinishChain.append {ss tt : List Finish} {d e f : ExprD}
    (h : FinishChain ss d e) (g : FinishChain tt e f) : FinishChain (ss++tt) d f := by
  induction h with
  | nil => exact g
  | cons h _ ih => exact .cons h (ih g)

theorem openCallChain {w : Witness} {x : Value} {r : Receipt} (hw : w.valid) :
    FinishChain ((openCall w x r).returns.map Finish.joined)
      (.invoke (openCall w x r).fn.major x) (.invoke w.major x) := by
  induction w using Witness.rec (motive_2 := fun _ => True) generalizing r with
  | num _ | clos _ _ _ | iter _ _ _ => exact .nil _
  | joined h i steps child ih =>
    have hc := ih (r := ⟨steps,0⟩) hw.2
    change FinishChain (((openCall child x ⟨steps,0⟩).returns ++ [(⟨h,i,steps,child.major,x⟩ : JoinReturn)]).map Finish.joined) _ _
    rw [List.map_append]
    exact hc.append (.cons (.joined hw.1) (.nil _))
  | nil | cons _ _ _ _ => trivial

/-- A certificate over a finite continuation stack. Each constructor
    contains finite descriptors/receipts, local address facts, and a
    finite chain to the caller's expected descriptor. No universal
    quantification over a future returned answer occurs in the fields. -/
inductive K.Cert (root : CostD) : K → ExprD → Prop where
  | done {d : ExprD} : follow root (slot [] 0) = some .one → K.Cert root .done d
  | arg {x : Aperture.Pure.S} {env : EnvW} {p : Prefix} {post : List Finish}
      {k : K} {f : Expr} {out : ExprD} :
      follow root p = some (.eval (.app f (emit x)) env.majors) →
      env.valid → width (emit x) ≤ env.majors.length →
      FinishChain post (.eval (.app f (emit x)) env.majors) out →
      K.Cert root k out → K.Cert root (.arg x env p post k) (.eval f env.majors)
  | fn {f : Answer} {p : Prefix} {post : List Finish} {k : K}
      {fe xe : Expr} {env : List Value} {out : ExprD} :
      follow root p = some (.eval (.app fe xe) env) →
      f.OK (.eval fe env) →
      FinishChain post (.eval (.app fe xe) env) out →
      K.Cert root k out → K.Cert root (.fn f p post k) (.eval xe env)
  | more {total j : Nat} {f : Witness} {p : Prefix} {r : Receipt} {post : List Finish} {k : K}
      {fd xd : ExprD} {x0 : Value} {out : ExprD} :
      follow root p = some (.call fd xd) →
      verify r.left fd = some (.iter total f.major) →
      verify r.right xd = some x0 →
      f.valid → j≤total →
      FinishChain post (.invoke (.iter total f.major) x0) out →
      K.Cert root k out → K.Cert root (.more total j f p r post k) (.iter j f.major (.head x0))

def Shadow.cert (root : CostD) : Shadow → Prop
  | .eval e env p post k =>
    follow root p = some (.eval (emit e) env.majors) ∧
    env.valid ∧ width (emit e) ≤ env.majors.length ∧
    ∃ out, FinishChain post (.eval (emit e) env.majors) out ∧ K.Cert root k out
  | .call f x p r post k =>
    ∃ fd xd out, follow root p = some (.call fd xd) ∧
      verify r.left fd = some f.major ∧ verify r.right xd = some x.major ∧
      f.valid ∧ x.valid ∧ FinishChain post (.invoke f.major x.major) out ∧ K.Cert root k out
  | .ret a k => ∃ d, a.OK d ∧ K.Cert root k d

theorem K.Cert.accept {root : CostD} {k : K} {d : ExprD} (h : K.Cert root k d)
    {a : Answer} (ha : a.OK d) : K.Accept root k a := by
  induction h generalizing a with
  | done h => exact ⟨ha.1,h⟩
  | arg hp hv hs hc hk ih => exact ⟨_,hp,hv,hs,ha,fun b hb => ih (hc.sound hb)⟩
  | fn hp hf hc hk ih => exact ⟨_,_,_,hp,hf,ha,fun b hb => ih (hc.sound hb)⟩
  | more hp hf hx hv hj hc hk ih => exact ⟨_,_,_,hp,hf,hx,hv,hj,ha,fun b hb => ih (hc.sound hb)⟩

theorem Shadow.certSafe {root : CostD} {s : Shadow} (h : s.cert root) : s.safe root := by
  cases s with
  | eval e env p post k =>
    obtain ⟨hp,he,hl,out,hc,hk⟩ := h
    exact ⟨hp,he,hl,fun a ha => hk.accept (hc.sound ha)⟩
  | call f x p r post k =>
    obtain ⟨fd,xd,out,hp,hf,hx,hv,hvx,hc,hk⟩ := h
    exact ⟨fd,xd,hp,hf,hx,hv,hvx,fun a ha => hk.accept (hc.sound ha)⟩
  | ret a k =>
    obtain ⟨d,ha,hk⟩ := h
    exact hk.accept ha

theorem startCert {e : Aperture.Pure.S} (closed : width (emit e)=0) :
    (Shadow.start e).cert (.root (emit e)) :=
  ⟨rfl,trivial,by simp [EnvW.majors,closed],_,.nil _,.done rfl⟩

theorem stepCert {root : CostD} {s t : Shadow} {n : Nat}
    (hs : s.cert root) (h : sourceStep n s = some t) : t.cert root := by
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

theorem traceCert {e : Aperture.Pure.S} (closed : width (emit e)=0) {s : Shadow} (h : Trace e s) :
    s.cert (.root (emit e)) := by
  induction h with
  | start => exact startCert closed
  | step _ _ h ih => exact stepCert ih h

#print axioms stepCert
#print axioms traceCert
#print axioms FinishLink.sound
#print axioms openCallChain
#print axioms Shadow.certSafe
end FiniteTrace.LazyMajorant

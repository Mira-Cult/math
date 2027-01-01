import GradedClocks.ClosedOpening.FastEmit
namespace Aperture.Graded.Port
open Aperture.Graded Aperture.Graded.Raw
set_option autoImplicit false
variable {n d : Nat}
theorem builtTemplate {q : Plan} {a : Nat} {v : Move}
    (h : q.build n d q.pool.length a=some v) :
    template q d (forget.move v)=forget.move v := by
  have e := agreesBuild h
  simp only [board,h,Option.getD] at e
  rw [←e,shape]
theorem builtNonzero {q : Plan} {a : Nat} {v : Move}
    (h : q.build n d q.pool.length a=some v) (e : ∀ i, v ≠ .pick i) :
    0<q.fuel := by
  have he := agreesBuild h
  simp only [board,h,Option.getD] at he
  by_cases z : q.fuel=0
  · rw [z] at he
    cases v <;> simp_all [clock,Relabel.move]
  · omega

def Static.rawProg {q : Plan} : Static n d q→Prog 0
  | .pick i _ _=>.var i
  | .bind _ _ p=>.bind p.rawProg
  | .feed _ _ p v=>.feed p.rawProg v.rawProg
  | .seal _ w _ p=>.seal p.rawProg w.u
  | .replay _ _ p=>.replay p.rawProg

theorem Static.rawWidth {q : Plan} (p : Static n d q) : p.rawProg.width≤d := by
  induction p with
  | pick=>exact Nat.zero_le _
  | bind _ _ _ ih=>exact ih
  | feed _ _ _ _ ih ik=>exact Nat.max_le.mpr ⟨ih,ik⟩
  | «seal» a w h p ih=>
    have he := builtTemplate h
    simp only [Relabel.move,forget,template,Action.seal.injEq] at he
    exact Nat.max_le.mpr ⟨ih,he.2 ▸ w.fits⟩
  | replay _ _ _ ih=>exact ih

theorem Static.rawHeight {q : Plan} (p : Static n d q) : p.rawProg.height≤q.fuel := by
  induction p with
  | pick=>exact Nat.zero_le _
  | bind a h p ih=>
    have he := builtTemplate h
    have hf := builtNonzero h (by intro i h'; contradiction)
    simp only [Relabel.move,forget,template,Action.bind.injEq] at he
    simp only [rawProg,Prog.height]
    omega
  | feed a h p v ih ik=>
    have he := builtTemplate h
    have hf := builtNonzero h (by intro i h'; contradiction)
    simp only [Relabel.move,forget,template,Action.feed.injEq] at he
    simp only [rawProg,Prog.height]
    omega
  | «seal» a w h p ih=>
    have he := builtTemplate h
    have hf := builtNonzero h (by intro i h'; contradiction)
    simp only [Relabel.move,forget,template,Action.seal.injEq] at he
    simp only [rawProg,Prog.height]
    omega
  | replay a h p ih=>
    have he := builtTemplate h
    have hf := builtNonzero h (by intro i h'; contradiction)
    simp only [Relabel.move,forget,template,Action.replay.injEq] at he
    simp only [rawProg,Prog.height]
    omega

def Static.rawBody {q : Plan} (p : Static n d q) : Body 0 d :=
  ⟨q.fuel,p.rawProg,p.rawHeight,p.rawWidth⟩
end Aperture.Graded.Port

namespace Aperture.Graded.Port
open Aperture.Graded Aperture.Graded.Raw
set_option autoImplicit false
variable {n d : Nat}
def staticToRaw (n d : Nat) : Relabel (StaticPlan n d) (Stencil 0) (Body 0 d) (Stencil 0) :=
  ⟨fun q=>q.2.rawBody,id⟩

theorem builtPickBound {q : Plan} {a i : Nat}
    (h : q.build n d q.pool.length a=some (.pick i)) : i<q.pool.length := by
  unfold Plan.build at h
  simp only at h
  split at h
  · unfold Plan.choice at h
    split at h <;> simp_all
    obtain ⟨hp,rfl⟩ := h
    have hh := q.matching.mp hp
    apply Nat.lt_of_not_ge
    intro hl
    simp [Plan.has,List.getElem?_eq_none hl] at hh
    all_goals first | cases eq : q.childBind <;> simp [eq] at h <;> split at h <;> contradiction | cases eq : (Form.get d (d+1) (a/5)).1.body <;> simp [eq] at h <;> repeat' first | split at h | contradiction
  · contradiction

theorem Static.rawSelect {q : Plan} (p : Static n d q) :
    Raw.select p.rawBody q.pool.length = (staticToRaw n d).move p.action := by
  cases p with
  | pick i a h=>
    simp only [rawBody,rawProg,Raw.select,action,Relabel.move]
    rw [Nat.min_eq_left (by have := builtPickBound h; omega)]
  | bind a h p=>
    have he := builtTemplate h
    simp only [Relabel.move,forget,template,Action.bind.injEq] at he
    simp only [rawBody,rawProg,Raw.select,action,Relabel.move,staticToRaw]
    congr
  | feed a h p v=>
    have he := builtTemplate h
    simp only [Relabel.move,forget,template,Action.feed.injEq] at he
    simp only [rawBody,rawProg,Raw.select,action,Relabel.move,staticToRaw]
    congr <;> omega
  | «seal» a w h p=>
    have he := builtTemplate h
    simp only [Relabel.move,forget,template,Action.seal.injEq] at he
    simp only [rawBody,rawProg,Raw.select,action,Relabel.move,staticToRaw]
    congr <;> omega
  | replay a h p=>
    have he := builtTemplate h
    simp only [Relabel.move,forget,template,Action.replay.injEq] at he
    simp only [rawBody,rawProg,Raw.select,action,Relabel.move,staticToRaw]
    congr

/-- The physical and raw programs have identical selection as long as
the captured pool agrees with its interface declaration. -/
theorem staticRawSelect {p : Nat} (root : Static n d (Plan.initial p))
    (q : StaticPlan n d) (l a : Nat) (h : q.1.pool.length=l) :
    (Raw.rules root.rawBody).select ((staticToRaw n d).plan q) l a =
      (staticToRaw n d).move ((strategyRules root).select q l a) := by
  subst l
  simpa [Raw.rules,staticToRaw,strategyRules] using q.2.rawSelect

#print axioms Static.rawSelect
#print axioms staticRawSelect
end Aperture.Graded.Port

namespace Aperture.Graded.Port
open Aperture.Graded Aperture.Graded.Raw
set_option autoImplicit false
variable {n d p : Nat}
/-- The only condition needed to erase a static frame to an ordinary
Raw frame is exact alignment of the current build pool. -/
def FrameAligned : StaticFrame n d → Prop
  | .build q l=>q.1.pool.length=l.length
  | _=>True

theorem staticRawAgreement (root : Static n d (Plan.initial p))
    (a : Nat) (op : StaticFrame n d) (h : FrameAligned op) :
    (staticToRaw n d).agrees (strategyRules root) (Raw.rules root.rawBody) a a op := by
  cases op with
  | launch=>rfl
  | build q l=>exact staticRawSelect root q l.length a h
  | wire w z r=>change Raw.decide w=(staticToRaw n d).wire (Raw.decide w)
                   ; cases Raw.decide w <;> rfl
  | ask=>rfl
  | _=>trivial

theorem staticRawStep (root : Static n d (Plan.initial p)) (a : Nat)
    (x : StaticCell n d) (k : List (StaticFrame n d)) (op : StaticFrame n d)
    (h : FrameAligned op) :
    (staticToRaw n d).state (step (strategyRules root) x k a op) =
      step (Raw.rules root.rawBody) ((staticToRaw n d).box x) (k.map (staticToRaw n d).frame)
        a ((staticToRaw n d).frame op) :=
  (staticToRaw n d).same rfl op x k (staticRawAgreement root a op h)

def rawPlay (b : Body 0 d) : Raw.Config 0 d→List Nat→Option (Raw.Config 0 d)
  | s,[]=>some s
  | .run x (op::k), a::as=>rawPlay b (step (Raw.rules b) x k a op) as
  | _,_=>none

def AlignedHistory (root : Static n d (Plan.initial p)) : StaticState n d→List Nat→Prop
  | _,[]=>True
  | .run x (op::k),a::as=>FrameAligned op ∧ AlignedHistory root (step (strategyRules root) x k a op) as
  | _,_=>False

/-- Exact raw replay through every aligned private and query step.
A source placement proof must discharge AlignedHistory; it is not
silently inferred from static acceptance. -/
theorem staticRawPlay (root : Static n d (Plan.initial p)) {s t : StaticState n d}
    {rs ds : List Nat} (h : AlignedHistory root s rs)
    (e : staticPlay root s rs=some (ds,t)) :
    rawPlay root.rawBody ((staticToRaw n d).state s) rs=some ((staticToRaw n d).state t) := by
  induction rs generalizing s t ds with
  | nil=>
    simp [staticPlay] at e
    obtain ⟨rfl,rfl⟩:=e
    rfl
  | cons a as ih=>
    cases s with
    | blocked=>contradiction
    | run x ops=>
      cases ops with
      | nil=>contradiction
      | cons op k=>
        simp only [AlignedHistory] at h
        simp only [staticPlay] at e
        cases ee : staticPlay root (step (strategyRules root) x k a op) as with
        | none=>simp [ee] at e
        | some t'=>obtain ⟨digits,u⟩:=t'
                   simp only [ee,Option.bind,bind,Option.some.injEq,Prod.mk.injEq] at e
                   obtain ⟨_,rfl⟩:=e
                   simp only [Relabel.state,List.map_cons,rawPlay,←staticRawStep root a x k op h.1]
                   exact ih h.2 ee
#print axioms staticRawStep
#print axioms staticRawPlay
end Aperture.Graded.Port

namespace Aperture.Graded.Port
open Aperture.Graded Aperture.Graded.Raw
set_option autoImplicit false
variable {n d : Nat}
def FactorPlan.raw : FactorPlan→Prog 0
  | .pick i=>.var i
  | .bind p=>.bind p.raw
  | .feed _ p v=>.feed p.raw v.raw
  | .seal f _ p=>.seal p.raw ((f.body.getD .out).wire)
  | .replay _ p=>.replay p.raw

theorem TypedFactor.emittedRaw {q : Plan} {t : FactorPlan} (h : TypedFactor n q t)
    (hd : h.width≤d) : (h.emitAt hd).rawProg=t.raw := by
  induction h with
  | pick=>rfl
  | bind hq hb hf hc p ih=>
    simp only [emitAt,Static.rawProg,FactorPlan.raw]
    exact congrArg Prog.bind (ih _)
  | feed hq hb hf ha p v ih ik=>
    simp only [emitAt,Static.rawProg,FactorPlan.raw]
    rw [ih,ik]
  | «seal» hq hb hf hsf hsa hl hm he hfb hp ih=>
    simp only [emitAt,Static.rawProg,FactorPlan.raw,hfb,Option.getD_some]
    rw [ih]
  | replay hq hb hf hsf hz hm he hfb hp ih=>
    simp only [emitAt,Static.rawProg,FactorPlan.raw]
    rw [ih]
#print axioms TypedFactor.emittedRaw
end Aperture.Graded.Port

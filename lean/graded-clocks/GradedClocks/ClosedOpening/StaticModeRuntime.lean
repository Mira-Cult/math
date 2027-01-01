import GradedClocks.Realization.ModeRuntime
import GradedClocks.ClosedOpening.FastEmit
namespace Aperture.Graded.Port
open Aperture.Graded Aperture.Graded.Raw
open Aperture.Graded.ParametricRealize
set_option autoImplicit false
variable {n d : Nat}

def Static.mode {q : Plan} : Static n d q → ModeProg 0
  | .pick i _ _=>.var i
  | .bind _ _ p=>match q.goal with
      | .arr ..=>.lam p.mode
      | _=>.gen p.mode
  | .feed _ _ f v=>.feed f.mode v.mode
  | .seal _ w _ p=>.seal p.mode w.u
  | .replay _ _ p=>.replay p.mode

def MoveShape (q : Plan) (d : Nat) (v : Move) : Prop :=
  match v with
    | .pick _=>True
    | .bind r=>q.childBind=some r
    | .feed r s=>r.pool=q.pool ∧ s.pool=q.pool
    | .seal r w=>r.pool=q.pool ∧ w.h=d
    | .replay r=>r.pool=q.pool

theorem choiceShape {q : Plan} {l x : Nat} {raw : Action Nat Nat} {v : Move}
    (h : q.choice n d l x raw=some v) :
    MoveShape q d v := by
  unfold MoveShape
  cases raw with
  | pick => simp only [Plan.choice] at h; split at h <;> cases h; trivial
  | bind =>
    cases e : q.childBind with
    | none=>simp [Plan.choice,e] at h
    | some r=>simp [Plan.choice,e] at h; obtain ⟨_,rfl⟩:=h; rfl
  | feed => simp only [Plan.choice] at h; split at h <;> cases h; exact ⟨rfl,rfl⟩
  | «seal» =>
    cases e : (Form.get d (d+1) x).1.body with
    | none=>simp [Plan.choice,e] at h
    | some r=>
      simp only [Plan.choice,e,Option.bind,bind] at h
      split at h
      · split at h <;> cases h; exact ⟨rfl,rfl⟩
      · contradiction
  | replay=>
    cases e : (Form.get d (d+1) x).1.body with
    | none=>simp [Plan.choice,e] at h
    | some r=>
      simp only [Plan.choice,e,Option.bind,bind] at h
      split at h <;> cases h; rfl

theorem buildShape {q : Plan} {a : Nat} {v : Move}
    (h : q.build n d q.pool.length a=some v) :
    MoveShape q d v := by
  unfold Plan.build at h
  simp only at h
  split at h
  · exact choiceShape h
  · contradiction

def staticModeRuntime {p : Nat} (root : Static n d (Plan.initial p)) :
    ModeRuntime (StaticPlan n d) 0 d where
  root := fun _=>⟨_,root⟩
  select := (strategyRules root).select
  fitsMode := fun q m l=>q.1.pool.length=l ∧ q.2.mode=m
  varSel := by
    rintro ⟨q,t⟩ i l ⟨he,hm⟩ hi
    subst l
    cases t <;> simp_all [Static.mode,strategyRules,Static.action]
    all_goals split at hm <;> contradiction
  lamSel := by
    rintro ⟨q,t⟩ a l ⟨he,hm⟩
    subst l
    cases t <;> simp_all [Static.mode,strategyRules,Static.action]
    rename_i r z c ok
    split at hm <;> simp_all
    rename_i u v hgoal
    obtain rfl := hm
    have hh : q.childBind=some r := buildShape ok
    rw [Plan.childBind,hgoal] at hh
    cases hh
    rfl
  genSel := by
    rintro ⟨q,t⟩ a l ⟨he,hm⟩
    subst l
    cases t <;> simp_all [Static.mode,strategyRules,Static.action]
    rename_i r z c ok
    split at hm <;> simp_all
    all_goals
      subst a
      have hh : q.childBind=some r := buildShape ok
      cases hq : q.goal <;> simp_all [Plan.childBind]
      · obtain rfl := hh; simp [Plan.enter]
      · obtain rfl := hh; simp [Plan.store]
  feedSel := by
    rintro ⟨q,t⟩ a b l ⟨he,hm⟩
    subst l
    cases t <;> simp_all [Static.mode,strategyRules,Static.action]
    · split at hm <;> contradiction
    · rename_i r s z f v ok
      obtain ⟨rfl,rfl⟩:=hm
      obtain ⟨hr,hs⟩: r.pool=q.pool ∧ s.pool=q.pool := buildShape ok
      exact ⟨⟨_,f⟩,⟨_,v⟩,⟨rfl,rfl⟩,⟨by simp [hr],rfl⟩,⟨by simp [hs],rfl⟩⟩
  sealSel := by
    rintro ⟨q,t⟩ a w l ⟨he,hm⟩
    subst l
    cases t <;> simp_all [Static.mode,strategyRules,Static.action]
    · split at hm <;> contradiction
    · rename_i r z s c ok
      obtain ⟨rfl,rfl⟩:=hm
      obtain ⟨hr,hs⟩ : r.pool=q.pool ∧ s.h=d := buildShape ok
      cases s
      simp only at hs
      subst hs
      exact ⟨⟨_,c⟩,⟨rfl,⟨by assumption,rfl⟩⟩,by rw [hr],rfl⟩
  replaySel := by
    rintro ⟨q,t⟩ a l ⟨he,hm⟩
    subst l
    cases t <;> simp_all [Static.mode,strategyRules,Static.action]
    · split at hm <;> contradiction
    · rename_i r z c ok
      obtain rfl := hm
      have hr : r.pool=q.pool := buildShape ok
      simp [hr]

#print axioms staticModeRuntime
end Aperture.Graded.Port

namespace Aperture.Graded.Port
open Aperture.Graded Aperture.Graded.Raw
open Aperture.Graded.ParametricRealize
set_option autoImplicit false
def FactorPlan.modeAt (q : Plan) : FactorPlan → ModeProg 0
  | .pick i=>.var i
  | .bind t=>
    let r := q.childBind.getD q
    match q.goal with
    | .arr ..=>.lam (t.modeAt r)
    | _=>.gen (t.modeAt r)
  | .feed a p v=>.feed (p.modeAt (q.child (.arr a q.goal))) (v.modeAt (q.child a))
  | .seal f _ p=>.seal (p.modeAt (q.child f)) (f.body.getD .out).wire
  | .replay f p=>.replay (p.modeAt (q.child f))

theorem TypedFactor.emittedMode {n d : Nat} {q : Plan} {t : FactorPlan}
    (h : TypedFactor n q t) (hd : h.width≤d) :
    (h.emitAt hd).mode=t.modeAt q := by
  induction h with
  | pick=>rfl
  | bind hq hb hf hc p ih=>
    simp only [emitAt,Static.mode,FactorPlan.modeAt,hc,Option.getD_some]
    rw [ih]
  | feed hq hb hf ha p v ih ik=>
    simp only [emitAt,Static.mode,FactorPlan.modeAt]
    rw [ih,ik]
  | «seal» hq hb hf hsf hsa hl hm he hfb hp ih=>
    simp only [emitAt,Static.mode,FactorPlan.modeAt,hfb,Option.getD_some]
    rw [ih]
  | replay hq hb hf hsf hz hm he hfb hp ih=>
    simp only [emitAt,Static.mode,FactorPlan.modeAt]
    rw [ih]
#print axioms TypedFactor.emittedMode
end Aperture.Graded.Port

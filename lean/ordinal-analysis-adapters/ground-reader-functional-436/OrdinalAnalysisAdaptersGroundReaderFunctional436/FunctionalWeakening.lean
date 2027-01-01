import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalContradiction
/-! Context weakening, exchange and contraction along an actual
finite membership inclusion. Repeated source assumptions are
handled by the matrix-selecting counterexample merge. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Ground.Elementary.Functional
open L2Logic.L2

def projectWitness {Γ : List Ty} (qs : List Form) :
    (ps : List Form)→(∀ q,q∈ps→q∈qs)→
    Pack Γ (contextWitness qs)→Pack Γ (contextWitness ps)
  | [],_,_=>.nil
  | p::ps,h,x=>
    ((Position.ofMem p qs (h p (by simp))).select x).append
      (projectWitness qs ps (fun q hq=>h q (List.mem_cons_of_mem p hq)) x)

def projectV (qs : List Form) :
    (ps : List Form)→(∀ q,q∈ps→q∈qs)→
    Values (contextWitness qs)→Values (contextWitness ps)
  | [],_,_=>.nil
  | p::ps,h,x=>
    ((Position.ofMem p qs (h p (by simp))).selectV x).append
      (projectV qs ps (fun q hq=>h q (List.mem_cons_of_mem p hq)) x)

theorem projectExact {Γ : List Ty} (qs ps : List Form) (h : ∀ q,q∈ps→q∈qs)
    (x : Pack Γ (contextWitness qs)) (f : Nat→Nat) (ρ : DEnv Γ) :
    (projectWitness qs ps h x).den f ρ=projectV qs ps h (x.den f ρ) := by
  induction ps with
  | nil=>rfl
  | cons p ps ih=>simp only [projectWitness,projectV,Pack.den_append,Position.selectExact,ih]

def spreadCounter {Γ : List Ty} (e : Env Γ) (qs : List Form) (x : Pack Γ (contextWitness qs)) :
    (ps : List Form)→(∀ q,q∈ps→q∈qs)→Pack Γ (contextCounter ps)→Pack Γ (contextCounter qs)
  | [],_,_=>Pack.defaults Γ _
  | p::ps,h,y=>
    let uv:=Pack.split (shape p).counter y
    let a:=(Position.ofMem p qs (h p (by simp))).challenge uv.1
    let b:=spreadCounter e qs x ps (fun q hq=>h q (List.mem_cons_of_mem p hq)) uv.2
    contextSelect e qs x a b

theorem spreadValid {Γ : List Ty} (e : Env Γ) (qs ps : List Form)
    (h : ∀ q,q∈ps→q∈qs) (x : Pack Γ (contextWitness qs)) (y : Pack Γ (contextCounter ps))
    (f : Nat→Nat) (ρ : DEnv Γ) :
    contextHolds (e.den f ρ) qs (x.den f ρ) ((spreadCounter e qs x ps h y).den f ρ)→
      contextHolds (e.den f ρ) ps (projectV qs ps h (x.den f ρ)) (y.den f ρ) := by
  induction ps with
  | nil=>intro _; trivial
  | cons p ps ih=>
    intro ha
    simp only [spreadCounter,contextSelectExact] at ha
    let uv:=Pack.split (shape p).counter y
    let i:=Position.ofMem p qs (h p (by simp))
    have a:=i.challengeValid (e.den f ρ) (x.den f ρ) uv.1 f ρ ha.1
    have b:=ih _ uv.2 ha.2
    simp only [projectV,contextHolds,Values.split_append]
    have sp:=Pack.den_split (shape p).counter f ρ y
    have e1 : uv.1.den f ρ=(Values.split (shape p).counter (y.den f ρ)).1:=congrArg Prod.fst sp
    have e2 : uv.2.den f ρ=(Values.split (shape p).counter (y.den f ρ)).2:=congrArg Prod.snd sp
    rw [←e1,←e2]
    exact ⟨a,b⟩

def SequentCode.weaken {Γ ps qs p} (e : Env Γ) (h : ∀ q,q∈ps→q∈qs) (d : SequentCode Γ ps p) :
    SequentCode Γ qs p :=
  let X:=contextWitness qs
  let W:=X++(shape p).counter
  let r : Ren Γ (bindCtx X Γ):=liftRen X Γ
  let s : Ren Γ (bindCtx W Γ):=liftRen W Γ
  let args:=Pack.args W Γ
  let xy:=Pack.split X args
  ⟨Pack.abstract X Γ ((d.rename r).outAt (projectWitness qs ps h (Pack.args X Γ))),
    Pack.abstract W Γ (spreadCounter (e.rename s) qs xy.1 ps h
      ((d.rename s).requestAt (projectWitness qs ps h xy.1) xy.2))⟩

theorem SequentCode.weaken_valid {Γ ps qs p} (e : Env Γ) (inc : ∀ q,q∈ps→q∈qs)
    (d : SequentCode Γ ps p) (h : d.Valid e) : (d.weaken e inc).Valid e := by
  intro f ρ x y hc
  let X:=contextWitness qs
  let W:=X++(shape p).counter
  let r : Ren Γ (bindCtx X Γ):=liftRen X Γ
  let s : Ren Γ (bindCtx W Γ):=liftRen W Γ
  let args:=Pack.args W Γ
  let xy:=Pack.split X args
  let δ : DEnv (bindCtx W Γ):=bindEnv W ρ (x.append y)
  have spl:=Pack.den_split X f δ args
  rw [Pack.args_den,Values.split_append] at spl
  have wx : xy.1.den f δ=x:=congrArg Prod.fst spl
  have wy : xy.2.den f δ=y:=congrArg Prod.snd spl
  let k:=(d.rename s).requestAt (projectWitness qs ps inc xy.1) xy.2
  change contextHolds (e.den f ρ) qs x
    (Values.call W (contextCounter qs) ((Pack.abstract W Γ (spreadCounter (e.rename s) qs xy.1 ps inc k)).den f ρ)
      (x.append y)) at hc
  rw [Pack.abstract_den] at hc
  change contextHolds (e.den f ρ) qs x ((spreadCounter (e.rename s) qs xy.1 ps inc k).den f δ) at hc
  have env:=Env.rename_den e s f ρ δ (fun {_} i=>liftRen_den W Γ ρ (x.append y) i)
  have post:=spreadValid (e.rename s) qs ps inc xy.1 k f δ (by rwa [env,wx])
  unfold k at post
  rw [env,wx,SequentCode.requestAtExact,projectExact,wx,wy,
    d.requestRename s f ρ δ (fun {_} i=>liftRen_den W Γ ρ (x.append y) i)] at post
  change holds (e.den f ρ) p
    (Values.call X (shape p).witness ((Pack.abstract X Γ
      ((d.rename r).outAt (projectWitness qs ps inc (Pack.args X Γ)))).den f ρ) x) y
  rw [Pack.abstract_den,SequentCode.outAtExact,projectExact,Pack.args_den,
    d.outRename r f ρ (bindEnv X ρ x) (fun {_} i=>liftRen_den X Γ ρ x i)]
  exact h f ρ _ _ post

#print axioms SequentCode.weaken
#print axioms SequentCode.weaken_valid
end Ground.Elementary.Functional

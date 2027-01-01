import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalDeltaPointCode
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Ground.Elementary.Functional
open L2Logic L2Logic.L2

abbrev deltaFor (x : Nat) (p q : Form) := Form.all0 x (.imp p q)
abbrev deltaBody (x X : Nat) (p : Form) := Form.all0 x (Form.iff (memberAt x X) p)

structure DeltaRows (Γ : List Ty) (p q : Form) (x X : Nat) where
  set : Term Γ FTy
  out : Pack (.nat::Γ) (shape (Form.iff (memberAt x X) p)).witness
  backward : Pack (.nat::Γ) (shape (.imp q p)).counter
  forward : Pack (.nat::Γ) ((shape (.imp p q)).counter.map (arrows (shape (Form.iff (memberAt x X) p)).counter))

def deltaRows {Γ p q} (e : Env Γ) (x X : Nat) (hp : RCA0.SigmaOne p) (hq : RCA0.PiOne q)
    (u : Pack Γ (shape (deltaFor x p q)).witness)
    (v : Pack Γ (shape (deltaFor x q p)).witness) : DeltaRows Γ p q x X :=
  let r : Ren Γ (.nat::Γ):=fun {_} i=>.there i
  let a:=sigmaBridge p (.nat::Γ) (body0 e x) hp
  let d:=piBridge q (.nat::Γ) (body0 e x) hq
  let ur:=Pack.call [.nat] (shape (.imp p q)).witness (u.rename r) (Pack.one (.var .here))
  let vr:=Pack.call [.nat] (shape (.imp q p)).witness (v.rename r) (Pack.one (.var .here))
  let g : Term Γ FTy:=.lam (deltaTest a d vr)
  let er:=(body0 e x).withSet X (g.rename r)
  let code:PointConjunction (.nat::Γ) p x X:=andIntroCode er (.imp (memberAt x X) p) (.imp p (memberAt x X))
  ⟨g,deltaIffOut x X code a d vr ur,deltaBackChallenge a d vr,deltaPointRequest x X code a d vr ur⟩

def DeltaRows.allOut {Γ p q x X} (d : DeltaRows Γ p q x X) : Pack Γ (shape (deltaBody x X p)).witness :=
  Pack.abstract [.nat] Γ d.out

def DeltaRows.backAt {Γ p q x X} (d : DeltaRows Γ p q x X) (n : Term Γ .nat) :
    Pack Γ (shape (deltaFor x q p)).counter :=
  .cons n (d.backward.subst (Sub.single n))

def DeltaRows.forwardAt {Γ p q x X} (d : DeltaRows Γ p q x X) (n : Term Γ .nat)
    (c : Pack Γ (shape (Form.iff (memberAt x X) p)).counter) : Pack Γ (shape (deltaFor x p q)).counter :=
  .cons n (Pack.call (shape (Form.iff (memberAt x X) p)).counter (shape (.imp p q)).counter
    (d.forward.subst (Sub.single n)) c)

theorem DeltaRows.backAtExact {Γ p q x X} (d : DeltaRows Γ p q x X) (n : Term Γ .nat)
    (f : Nat→Nat) (ρ : DEnv Γ) :
    (d.backAt n).den f ρ=.cons (A:=.nat) (n.den f ρ) (d.backward.den f (extendD ρ (n.den f ρ))) := by
  change Values.cons (A:=.nat) (n.den f ρ) ((d.backward.subst (Sub.single n)).den f ρ)=_
  rw [Pack.subst_den _ _ f (extendD ρ (n.den f ρ)) ρ (fun {_} i=>Sub.single_den n f ρ i)]

theorem DeltaRows.forwardAtExact {Γ p q x X} (d : DeltaRows Γ p q x X) (n : Term Γ .nat)
    (c : Pack Γ (shape (Form.iff (memberAt x X) p)).counter) (f : Nat→Nat) (ρ : DEnv Γ) :
    (d.forwardAt n c).den f ρ=.cons (A:=.nat) (n.den f ρ)
      (Values.call (shape (Form.iff (memberAt x X) p)).counter (shape (.imp p q)).counter
       (d.forward.den f (extendD ρ (n.den f ρ))) (c.den f ρ)) := by
  change Values.cons (A:=.nat) (n.den f ρ) ((Pack.call (shape (Form.iff (memberAt x X) p)).counter
    (shape (.imp p q)).counter (d.forward.subst (Sub.single n)) c).den f ρ)=_
  rw [Pack.den_call,Pack.subst_den _ _ f (extendD ρ (n.den f ρ)) ρ (fun {_} i=>Sub.single_den n f ρ i)]

theorem deltaRows_valid {Γ p q} (e : Env Γ) (x X : Nat) (hp : RCA0.SigmaOne p) (hq : RCA0.PiOne q)
    (fp : X∉p.freeSetVars) (fq : X∉q.freeSetVars)
    (u : Pack Γ (shape (deltaFor x p q)).witness) (v : Pack Γ (shape (deltaFor x q p)).witness)
    (f : Nat→Nat) (ρ : DEnv Γ) (n : Nat) (c : Values (shape (Form.iff (memberAt x X) p)).counter)
    (back : holds (e.den f ρ) (deltaFor x q p) (v.den f ρ)
      (.cons n ((deltaRows e x X hp hq u v).backward.den f (extendD ρ n))))
    (forward : holds (e.den f ρ) (deltaFor x p q) (u.den f ρ)
      (.cons n (Values.call (shape (Form.iff (memberAt x X) p)).counter (shape (.imp p q)).counter
        ((deltaRows e x X hp hq u v).forward.den f (extendD ρ n)) c))) :
    holds ((e.den f ρ).withSet X ((deltaRows e x X hp hq u v).set.den f ρ))
      (deltaBody x X p) ((deltaRows e x X hp hq u v).allOut.den f ρ) (.cons n c) := by
  let r : Ren Γ (.nat::Γ):=fun {_} i=>.there i
  let δ : DEnv (.nat::Γ):=extendD ρ n
  let a:=sigmaBridge p (.nat::Γ) (body0 e x) hp
  let d:=piBridge q (.nat::Γ) (body0 e x) hq
  let ur:=Pack.call [.nat] (shape (.imp p q)).witness (u.rename r) (Pack.one (.var .here))
  let vr:=Pack.call [.nat] (shape (.imp q p)).witness (v.rename r) (Pack.one (.var .here))
  let g : Term Γ FTy:=.lam (deltaTest a d vr)
  let er:=(body0 e x).withSet X (g.rename r)
  let code:PointConjunction (.nat::Γ) p x X:=andIntroCode er (.imp (memberAt x X) p) (.imp p (memberAt x X))
  have eu : ur.den f δ=Values.call [.nat] (shape (.imp p q)).witness (u.den f ρ) (.cons n .nil):=by
    unfold ur
    erw [Pack.den_call,Pack.rename_den r u f ρ δ (fun {_} _=>rfl)]
    rfl
  have ev : vr.den f δ=Values.call [.nat] (shape (.imp q p)).witness (v.den f ρ) (.cons n .nil):=by
    unfold vr
    erw [Pack.den_call,Pack.rename_den r v f ρ δ (fun {_} _=>rfl)]
    rfl
  have erE : er.den f δ=((e.den f ρ).withNum x n).withSet X (g.den f ρ):=by
    unfold er
    rw [Env.den_withSet,body0Exact,Term.rename_den r g f ρ δ (fun {_} _=>rfl)]
  have hn : ∀ f' ρ' z, z∈p.freeNumVars→((body0 e x).den f' ρ').num z=(er.den f' ρ').num z:=by
    intro f' ρ' z _
    unfold er
    rw [Env.den_withSet]
    rfl
  have hs : ∀ f' ρ' Z, Z∈p.freeSetVars→((body0 e x).den f' ρ').set Z=(er.den f' ρ').set Z:=by
    intro f' ρ' Z hz
    unfold er
    rw [Env.den_withSet]
    simp [DEnvS.withSet,show X≠Z from fun eq=>fp (eq.symm ▸ hz)]
  have ha:=a.changeEnv (body0 e x) er (sigmaBridge_valid p (.nat::Γ) (body0 e x) hp) hn hs
  have hnd : ∀ f' ρ' z, z∈q.freeNumVars→((body0 e x).den f' ρ').num z=(er.den f' ρ').num z:=by
    intro f' ρ' z _
    unfold er
    rw [Env.den_withSet]
    rfl
  have hsd : ∀ f' ρ' Z, Z∈q.freeSetVars→((body0 e x).den f' ρ').set Z=(er.den f' ρ').set Z:=by
    intro f' ρ' Z hz
    unfold er
    rw [Env.den_withSet]
    simp [DEnvS.withSet,show X≠Z from fun eq=>fq (eq.symm ▸ hz)]
  have hd:=d.changeEnv (body0 e x) er (piBridge_valid q (.nat::Γ) (body0 e x) hq) hnd hsd
  have val : (er.den f δ).set X ((er.den f δ).num x)=(deltaTest a d vr).den f δ:=by
    rw [erE]
    simp [DEnvS.withNum,DEnvS.withSet,g,Term.den,δ]
  have back0 : holds ((e.den f ρ).withNum x n) (.imp q p) (vr.den f δ) ((deltaBackChallenge a d vr).den f δ):=by
    rw [ev]
    exact back
  have forward0 : holds ((e.den f ρ).withNum x n) (.imp p q) (ur.den f δ)
      (Values.call (shape (Form.iff (memberAt x X) p)).counter (shape (.imp p q)).counter
       ((deltaPointRequest x X code a d vr ur).den f δ) c):=by
    rw [eu]
    exact forward
  have sf : ∀ Z∈(Form.imp p q).freeSetVars, ((e.den f ρ).withNum x n).set Z=(er.den f δ).set Z:=by
    intro Z hz
    rw [erE]
    have neq:X≠Z:=by
      intro eq
      subst Z
      simp [Form.freeSetVars,fp,fq] at hz
    simp [DEnvS.withSet,neq]
  have sb : ∀ Z∈(Form.imp q p).freeSetVars, ((e.den f ρ).withNum x n).set Z=(er.den f δ).set Z:=by
    intro Z hz
    apply sf
    simpa [Form.freeSetVars,List.mem_append,or_comm] using hz
  have back' := (holdsCongr (.imp q p) _ _ (fun _ _=>by rw [erE]; rfl) sb _ _).mp back0
  have forward' := (holdsCongr (.imp p q) _ _ (fun _ _=>by rw [erE]; rfl) sf _ _).mp forward0
  have t:=deltaPoint_valid x X er code (andIntroCode_valid er _ _) a d ha hd vr ur f δ c val back' forward'
  change holds (((e.den f ρ).withSet X (g.den f ρ)).withNum x n) (Form.iff (memberAt x X) p)
    (Values.call [.nat] (shape (Form.iff (memberAt x X) p)).witness
      ((Pack.abstract [.nat] Γ (deltaIffOut x X code a d vr ur)).den f ρ) (.cons n .nil)) c
  erw [Pack.abstract_den]
  rw [erE] at t
  exact t

#print axioms deltaRows_valid
end Ground.Elementary.Functional

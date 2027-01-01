import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalSequent
/-! Literal elementary implication elimination in arbitrary contexts.
Premise uses are merged by selecting a failing counterexample
component, never by an assumed contraction oracle. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Ground.Elementary.Functional
open L2Logic.L2

def impOut {Γ p q} (v : Pack Γ (shape (.imp p q)).witness)
    (u : Pack Γ (shape p).witness) : Pack Γ (shape q).witness :=
  Pack.call (shape p).witness (shape q).witness
    (Pack.split ((shape q).witness.map (arrows (shape p).witness)) v).1 u

def impChallenge {Γ p q} (v : Pack Γ (shape (.imp p q)).witness)
    (u : Pack Γ (shape p).witness) (y : Pack Γ (shape q).counter) : Pack Γ (shape p).counter :=
  Pack.call ((shape p).witness++(shape q).counter) (shape p).counter
    (Pack.split ((shape q).witness.map (arrows (shape p).witness)) v).2 (u.append y)

def impOutV {p q : Form} (v : Values (shape (.imp p q)).witness) (u : Values (shape p).witness) :
    Values (shape q).witness :=
  Values.call (shape p).witness (shape q).witness
    (Values.split ((shape q).witness.map (arrows (shape p).witness)) v).1 u
def impChallengeV {p q : Form} (v : Values (shape (.imp p q)).witness)
    (u : Values (shape p).witness) (y : Values (shape q).counter) : Values (shape p).counter :=
  Values.call ((shape p).witness++(shape q).counter) (shape p).counter
    (Values.split ((shape q).witness.map (arrows (shape p).witness)) v).2 (u.append y)

theorem impOutExact {Γ p q} (v : Pack Γ (shape (.imp p q)).witness)
    (u : Pack Γ (shape p).witness) (f : Nat→Nat) (ρ : DEnv Γ) :
    (impOut v u).den f ρ=impOutV (v.den f ρ) (u.den f ρ) := by
  simp only [shape,implShape] at v
  unfold impOut impOutV
  rw [Pack.den_call]
  have h:=Pack.den_split ((shape q).witness.map (arrows (shape p).witness)) f ρ v
  have a : (Pack.split ((shape q).witness.map (arrows (shape p).witness)) v).1.den f ρ =
      (Values.split ((shape q).witness.map (arrows (shape p).witness)) (v.den f ρ)).1:=congrArg Prod.fst h
  rw [a]
  rfl

theorem impChallengeExact {Γ p q} (v : Pack Γ (shape (.imp p q)).witness)
    (u : Pack Γ (shape p).witness) (y : Pack Γ (shape q).counter) (f : Nat→Nat) (ρ : DEnv Γ) :
    (impChallenge v u y).den f ρ=impChallengeV (v.den f ρ) (u.den f ρ) (y.den f ρ) := by
  simp only [shape,implShape] at v
  unfold impChallenge impChallengeV
  rw [Pack.den_call,Pack.den_append]
  have h:=Pack.den_split ((shape q).witness.map (arrows (shape p).witness)) f ρ v
  have a : (Pack.split ((shape q).witness.map (arrows (shape p).witness)) v).2.den f ρ =
      (Values.split ((shape q).witness.map (arrows (shape p).witness)) (v.den f ρ)).2:=congrArg Prod.snd h
  rw [a]
  rfl

theorem holdsImp {p q : Form} (e : DEnvS) (v : Values (shape (.imp p q)).witness)
    (u : Values (shape p).witness) (y : Values (shape q).counter) :
    holds e (.imp p q) v (u.append y) ↔
      (holds e p u (impChallengeV v u y)→holds e q (impOutV v u) y) := by
  simp [holds,Values.split_append,impChallengeV,impOutV]

def seqMPOut {Γ ps p q} (a : SequentCode Γ ps (.imp p q)) (b : SequentCode Γ ps p)
    (x : Pack Γ (contextWitness ps)) : Pack Γ (shape q).witness :=
  impOut (a.outAt x) (b.outAt x)

def seqMPReq {Γ ps p q} (e : Env Γ) (a : SequentCode Γ ps (.imp p q)) (b : SequentCode Γ ps p)
    (x : Pack Γ (contextWitness ps)) (y : Pack Γ (shape q).counter) : Pack Γ (contextCounter ps) :=
  let u:=b.outAt x
  let v:=a.outAt x
  let y' := impChallenge v u y
  contextSelect e ps x (a.requestAt x (u.append y)) (b.requestAt x y')

theorem seqMPOutExact {Γ ps p q} (a : SequentCode Γ ps (.imp p q)) (b : SequentCode Γ ps p)
    (x : Pack Γ (contextWitness ps)) (f : Nat→Nat) (ρ : DEnv Γ) :
    (seqMPOut a b x).den f ρ=impOutV (a.outValue f ρ (x.den f ρ)) (b.outValue f ρ (x.den f ρ)) := by
  simp only [seqMPOut,impOutExact,SequentCode.outAtExact]

theorem seqMPAtValid {Γ ps p q} (e : Env Γ) (a : SequentCode Γ ps (.imp p q)) (b : SequentCode Γ ps p)
    (ha : a.Valid e) (hb : b.Valid e) (x : Pack Γ (contextWitness ps)) (y : Pack Γ (shape q).counter)
    (f : Nat→Nat) (ρ : DEnv Γ) :
    contextHolds (e.den f ρ) ps (x.den f ρ) ((seqMPReq e a b x y).den f ρ)→
      holds (e.den f ρ) q ((seqMPOut a b x).den f ρ) (y.den f ρ) := by
  intro h
  unfold seqMPReq at h
  rw [contextSelectExact] at h
  have eqA : (a.requestAt x ((b.outAt x).append y)).den f ρ =
      a.requestValue f ρ (x.den f ρ) (((b.outAt x).append y).den f ρ) :=
    a.requestAtExact x ((b.outAt x).append y) f ρ
  have eqB := b.requestAtExact x (impChallenge (a.outAt x) (b.outAt x) y) f ρ
  have h1 := h.1
  have h2 := h.2
  have eapp:=Pack.den_append f ρ (b.outAt x) y
  rw [eqA] at h1
  have h1' := Eq.mp (congrArg
    (fun c : Values (shape (.imp p q)).counter =>
      contextHolds (e.den f ρ) ps (x.den f ρ) (a.requestValue f ρ (x.den f ρ) c)) eapp) h1
  have ux := b.outAtExact x f ρ
  have h1'' := Eq.mp (congrArg
    (fun u : Values (shape p).witness =>
      contextHolds (e.den f ρ) ps (x.den f ρ) (a.requestValue f ρ (x.den f ρ) (u.append (y.den f ρ)))) ux) h1' 
  rw [eqB,impChallengeExact,SequentCode.outAtExact,SequentCode.outAtExact] at h2
  have maj:=ha f ρ _ _ h1''
  have min:=hb f ρ _ _ h2
  rw [holdsImp] at maj
  rw [seqMPOutExact]
  exact maj min

def SequentCode.impE {Γ ps p q} (e : Env Γ) (a : SequentCode Γ ps (.imp p q)) (b : SequentCode Γ ps p) :
    SequentCode Γ ps q :=
  let X:=contextWitness ps
  let Y:=(shape q).counter
  let r : Ren Γ (bindCtx X Γ) := liftRen X Γ
  let s : Ren Γ (bindCtx (X++Y) Γ) := liftRen (X++Y) Γ
  let args:=Pack.args (X++Y) Γ
  let xy:=Pack.split X args
  ⟨Pack.abstract X Γ (seqMPOut (a.rename r) (b.rename r) (Pack.args X Γ)),
    Pack.abstract (X++Y) Γ (seqMPReq (e.rename s) (a.rename s) (b.rename s) xy.1 xy.2)⟩

theorem SequentCode.impE_valid {Γ ps p q} (e : Env Γ) (a : SequentCode Γ ps (.imp p q)) (b : SequentCode Γ ps p)
    (ha : a.Valid e) (hb : b.Valid e) : (impE e a b).Valid e := by
  intro f ρ x y h
  let X:=contextWitness ps
  let Y:=(shape q).counter
  let r : Ren Γ (bindCtx X Γ) := liftRen X Γ
  let s : Ren Γ (bindCtx (X++Y) Γ) := liftRen (X++Y) Γ
  let E:=e.rename s
  let A:=a.rename s
  let B:=b.rename s
  let args:=Pack.args (X++Y) Γ
  let xy:=Pack.split X args
  let δ : DEnv (bindCtx (X++Y) Γ) := bindEnv (X++Y) ρ (x.append y)
  have split:=Pack.den_split X f δ args
  have all:=Pack.args_den (X++Y) Γ f ρ (x.append y)
  rw [all,Values.split_append] at split
  have vx : xy.1.den f δ=x:=congrArg Prod.fst split
  have vy : xy.2.den f δ=y:=congrArg Prod.snd split
  have env : E.den f δ=e.den f ρ :=
    Env.rename_den e s f ρ δ (fun {_} i=>liftRen_den (X++Y) Γ ρ (x.append y) i)
  change contextHolds (e.den f ρ) ps x
    (Values.call (X++Y) (contextCounter ps)
      ((Pack.abstract (X++Y) Γ (seqMPReq E A B xy.1 xy.2)).den f ρ) (x.append y)) at h
  rw [Pack.abstract_den] at h
  change contextHolds (e.den f ρ) ps x ((seqMPReq E A B xy.1 xy.2).den f δ) at h
  have post:=seqMPAtValid E A B (a.validRename e ha s) (b.validRename e hb s) xy.1 xy.2 f δ
    (by rwa [env,vx])
  rw [seqMPOutExact,env,vx,vy] at post
  rw [a.outRename s f ρ δ (fun {_} i=>liftRen_den (X++Y) Γ ρ (x.append y) i),
      b.outRename s f ρ δ (fun {_} i=>liftRen_den (X++Y) Γ ρ (x.append y) i)] at post
  change holds (e.den f ρ) q
    (Values.call X (shape q).witness
      ((Pack.abstract X Γ (seqMPOut (a.rename r) (b.rename r) (Pack.args X Γ))).den f ρ) x) y
  rw [Pack.abstract_den,seqMPOutExact,Pack.args_den,a.outRename,b.outRename]
  · exact post
  · intro T i
    exact liftRen_den X Γ ρ x i
  · intro T i
    exact liftRen_den X Γ ρ x i

#print axioms SequentCode.impE
#print axioms SequentCode.impE_valid
end Ground.Elementary.Functional

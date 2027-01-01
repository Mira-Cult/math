import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalNegation
import OrdinalAnalysisAdaptersGroundReaderFunctional436.NegativeSource
/-! Negative elimination, bottom, and atomic stability in the actual
elementary sequent compiler. The only source stability premise is
the decidability of numerical atoms, including membership tests. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Ground.Elementary.Functional
open L2Logic.L2

def negEReq {Γ ps p} (e : Env Γ) (a : SequentCode Γ ps (.neg p)) (b : SequentCode Γ ps p)
    (x : Pack Γ (contextWitness ps)) : Pack Γ (contextCounter ps) :=
  let u:=b.outAt x
  let v:=a.outAt x
  let y:=Pack.call (shape p).witness (shape p).counter v u
  contextSelect e ps x (a.requestAt x u) (b.requestAt x y)

theorem negEAt {Γ ps p} (e : Env Γ) (a : SequentCode Γ ps (.neg p)) (b : SequentCode Γ ps p)
    (ha : a.Valid e) (hb : b.Valid e) (x : Pack Γ (contextWitness ps)) (f : Nat→Nat) (ρ : DEnv Γ) :
    ¬contextHolds (e.den f ρ) ps (x.den f ρ) ((negEReq e a b x).den f ρ) := by
  intro h
  unfold negEReq at h
  rw [contextSelectExact] at h
  have ea:=a.requestAtExact x (b.outAt x) f ρ
  have h1:=h.1
  rw [ea] at h1
  have eb:=b.requestAtExact x (Pack.call (shape p).witness (shape p).counter (a.outAt x) (b.outAt x)) f ρ
  have h2:=h.2
  rw [eb] at h2
  have eqCall:=Pack.den_call (shape p).witness (shape p).counter f ρ (a.outAt x) (b.outAt x)
  have h2' := Eq.mp (congrArg
    (fun y : Values (shape p).counter=>contextHolds (e.den f ρ) ps (x.den f ρ)
      (b.requestValue f ρ (x.den f ρ) y)) eqCall) h2
  have major:=ha f ρ _ _ h1
  have minor:=hb f ρ _ _ h2'
  change ¬holds (e.den f ρ) p ((b.outAt x).den f ρ)
    (Values.call (shape p).witness (shape p).counter (a.outValue f ρ (x.den f ρ)) ((b.outAt x).den f ρ)) at major
  have eqA:=a.outAtExact x f ρ
  have eqB:=b.outAtExact x f ρ
  have H1 : holds (e.den f ρ) p ((b.outAt x).den f ρ)
      (Values.call (shape p).witness (shape p).counter ((a.outAt x).den f ρ) ((b.outAt x).den f ρ)) :=
    Eq.mpr (congrArg (fun u : Values (shape p).witness =>
      holds (e.den f ρ) p u (Values.call (shape p).witness (shape p).counter ((a.outAt x).den f ρ) ((b.outAt x).den f ρ))) eqB) minor
  exact major (Eq.mp (congrArg (fun v : Values (shape p.neg).witness =>
    holds (e.den f ρ) p ((b.outAt x).den f ρ)
      (Values.call (shape p).witness (shape p).counter v ((b.outAt x).den f ρ))) eqA) H1)

def SequentCode.negE {Γ ps p} (e : Env Γ) (a : SequentCode Γ ps (.neg p)) (b : SequentCode Γ ps p) :
    SequentCode Γ ps Form.bot :=
  let X:=contextWitness ps
  let W:=X++(shape Form.bot).counter
  let r : Ren Γ (bindCtx W Γ):=liftRen W Γ
  let x:=(Pack.split X (Pack.args W Γ)).1
  ⟨.nil,Pack.abstract W Γ (negEReq (e.rename r) (a.rename r) (b.rename r) x)⟩

theorem SequentCode.negE_valid {Γ ps p} (e : Env Γ) (a : SequentCode Γ ps (.neg p)) (b : SequentCode Γ ps p)
    (ha : a.Valid e) (hb : b.Valid e) : (negE e a b).Valid e := by
  intro f ρ x y h
  let X:=contextWitness ps
  let W:=X++(shape Form.bot).counter
  let r : Ren Γ (bindCtx W Γ):=liftRen W Γ
  let δ : DEnv (bindCtx W Γ):=bindEnv W ρ (x.append y)
  let arg:=Pack.args W Γ
  let U:=(Pack.split X arg).1
  have spl:=Pack.den_split X f δ arg
  rw [Pack.args_den] at spl
  have spl':=spl.trans (Values.split_append x y)
  have ux : U.den f δ=x:=congrArg Prod.fst spl'
  change contextHolds (e.den f ρ) ps x
    (Values.call W (contextCounter ps)
      ((Pack.abstract W Γ (negEReq (e.rename r) (a.rename r) (b.rename r) U)).den f ρ) (x.append y)) at h
  rw [Pack.abstract_den] at h
  change contextHolds (e.den f ρ) ps x
    ((negEReq (e.rename r) (a.rename r) (b.rename r) U).den f δ) at h
  have env:=Env.rename_den e r f ρ δ (fun {_} i=>liftRen_den W Γ ρ (x.append y) i)
  exact False.elim (negEAt (e.rename r) (a.rename r) (b.rename r)
    (a.validRename e ha r) (b.validRename e hb r) U f δ (by rwa [env,ux]))

def SequentCode.abort {Γ ps p} (d : SequentCode Γ ps Form.bot) : SequentCode Γ ps p :=
  let X:=contextWitness ps
  let W:=X++(shape p).counter
  let r : Ren Γ (bindCtx W Γ):=liftRen W Γ
  let x:=(Pack.split X (Pack.args W Γ)).1
  ⟨Pack.defaults Γ _,Pack.abstract W Γ ((d.rename r).requestAt x (botPack (bindCtx W Γ)))⟩

theorem SequentCode.abort_valid {Γ ps p} (e : Env Γ) (d : SequentCode Γ ps Form.bot)
    (h : d.Valid e) : (d.abort (p:=p)).Valid e := by
  intro f ρ x y hp
  let X:=contextWitness ps
  let W:=X++(shape p).counter
  let r : Ren Γ (bindCtx W Γ):=liftRen W Γ
  let δ : DEnv (bindCtx W Γ):=bindEnv W ρ (x.append y)
  let arg:=Pack.args W Γ
  let U:=(Pack.split X arg).1
  have spl:=Pack.den_split X f δ arg
  rw [Pack.args_den,Values.split_append] at spl
  have ux : U.den f δ=x:=congrArg Prod.fst spl
  change contextHolds (e.den f ρ) ps x
    (Values.call W (contextCounter ps)
      ((Pack.abstract W Γ ((d.rename r).requestAt U (botPack (bindCtx W Γ)))).den f ρ) (x.append y)) at hp
  rw [Pack.abstract_den] at hp
  change contextHolds (e.den f ρ) ps x
    (((d.rename r).requestAt U (botPack (bindCtx W Γ))).den f δ) at hp
  rw [SequentCode.requestAtExact,botPack_den,ux,
    d.requestRename r f ρ δ (fun {_} i=>liftRen_den W Γ ρ (x.append y) i)] at hp
  exact False.elim (bottomFalse _ _ _ (h f ρ x botVal hp))

/-- Stable atoms have no functional witness or challenge. The proof
uses only decidability of the three numerical atom kinds. -/
theorem atomicDNE (e : DEnvS) {p : Form} (a : Ground.Negative.Atomic p)
    (w : Values (shape (.imp (.neg (.neg p)) p)).witness)
    (c : Values (shape (.imp (.neg (.neg p)) p)).counter) :
    holds e (.imp (.neg (.neg p)) p) w c := by
  cases a <;> cases w <;> cases c <;> simp [holds]

def SequentCode.atomicStable {Γ p} : SequentCode Γ [] (.imp (.neg (.neg p)) p) :=
  closed (Pack.defaults Γ _)

theorem SequentCode.atomicStable_valid {Γ p} (e : Env Γ) (a : Ground.Negative.Atomic p) :
    (atomicStable (Γ:=Γ) (p:=p)).Valid e :=
  closedValid _ e (fun _ _ y=>atomicDNE _ a _ y)

#print axioms SequentCode.negE_valid
#print axioms SequentCode.abort_valid
#print axioms SequentCode.atomicStable_valid
end Ground.Elementary.Functional

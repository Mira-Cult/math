import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalImplicationElim
/-! Elementary currying for implication introduction. The discharged
assumption's counterexample is returned separately from counters for
the undischarged context, preserving dependency on the actual
conclusion challenge. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Ground.Elementary
theorem Values.append_split (xs : List Ty) {ys : List Ty} (a : Values (xs++ys)) :
    (split xs a).1.append (split xs a).2=a := by
  induction xs with
  | nil=>rfl
  | cons A as ih=>cases a with
    | cons t rest=>simp [split,append,ih]
end Ground.Elementary

namespace Ground.Elementary.Functional
open L2Logic.L2

def introF {Γ ps p q} (d : SequentCode Γ (p::ps) q) (x : Pack Γ (contextWitness ps)) :
    Pack Γ ((shape q).witness.map (arrows (shape p).witness)) :=
  let W:=(shape p).witness
  let r : Ren Γ (bindCtx W Γ):=liftRen W Γ
  Pack.abstract W Γ ((d.rename r).outAt ((Pack.args W Γ).append (x.rename r)))

def introG {Γ ps p q} (d : SequentCode Γ (p::ps) q) (x : Pack Γ (contextWitness ps)) :
    Pack Γ ((shape p).counter.map (arrows ((shape p).witness++(shape q).counter))) :=
  let W:=(shape p).witness
  let C:=(shape q).counter
  let r : Ren Γ (bindCtx (W++C) Γ):=liftRen (W++C) Γ
  let args:=Pack.args (W++C) Γ
  let uy:=Pack.split W args
  Pack.abstract (W++C) Γ (Pack.split (shape p).counter
    ((d.rename r).requestAt (uy.1.append (x.rename r)) uy.2)).1

def introOut {Γ ps p q} (d : SequentCode Γ (p::ps) q) (x : Pack Γ (contextWitness ps)) :
    Pack Γ (shape (.imp p q)).witness := (introF d x).append (introG d x)

def introReq {Γ ps p q} (d : SequentCode Γ (p::ps) q) (x : Pack Γ (contextWitness ps))
    (z : Pack Γ (shape (.imp p q)).counter) : Pack Γ (contextCounter ps) :=
  let uy:=Pack.split (shape p).witness z
  (Pack.split (shape p).counter (d.requestAt (uy.1.append x) uy.2)).2

theorem introFExact {Γ ps p q} (d : SequentCode Γ (p::ps) q) (x : Pack Γ (contextWitness ps))
    (f : Nat→Nat) (ρ : DEnv Γ) (u : Values (shape p).witness) :
    Values.call (shape p).witness (shape q).witness ((introF d x).den f ρ) u =
      d.outValue f ρ (u.append (x.den f ρ)) := by
  unfold introF
  rw [Pack.abstract_den,SequentCode.outAtExact,Pack.den_append,Pack.args_den,Pack.rename_den,
    SequentCode.outRename]
  · intro A i
    exact liftRen_den (shape p).witness Γ ρ u i
  · intro A i
    exact liftRen_den (shape p).witness Γ ρ u i

theorem introGExact {Γ ps p q} (d : SequentCode Γ (p::ps) q) (x : Pack Γ (contextWitness ps))
    (f : Nat→Nat) (ρ : DEnv Γ) (u : Values (shape p).witness) (y : Values (shape q).counter) :
    Values.call ((shape p).witness++(shape q).counter) (shape p).counter
      ((introG d x).den f ρ) (u.append y) =
      (Values.split (shape p).counter (d.requestValue f ρ (u.append (x.den f ρ)) y)).1 := by
  let W:=(shape p).witness
  let C:=(shape q).counter
  let r : Ren Γ (bindCtx (W++C) Γ):=liftRen (W++C) Γ
  let δ : DEnv (bindCtx (W++C) Γ):=bindEnv (W++C) ρ (u.append y)
  let args:=Pack.args (W++C) Γ
  let uy:=Pack.split W args
  let z:= (d.rename r).requestAt (uy.1.append (x.rename r)) uy.2
  have spl:=Pack.den_split W f δ args
  rw [Pack.args_den,Values.split_append] at spl
  have su : uy.1.den f δ=u:=congrArg Prod.fst spl
  have sy : uy.2.den f δ=y:=congrArg Prod.snd spl
  change Values.call (W++C) (shape p).counter
    ((Pack.abstract (W++C) Γ (Pack.split (shape p).counter z).1).den f ρ) (u.append y)=_
  rw [Pack.abstract_den]
  have s := Pack.den_split (shape p).counter f δ z
  have eq : (Pack.split (shape p).counter z).1.den f δ=(Values.split (shape p).counter (z.den f δ)).1 :=
    congrArg Prod.fst s
  change (Pack.split (shape p).counter z).1.den f δ=_
  rw [eq]
  unfold z
  rw [SequentCode.requestAtExact,Pack.den_append,su,sy,Pack.rename_den,SequentCode.requestRename]
  · intro A i
    exact liftRen_den (W++C) Γ ρ (u.append y) i
  · intro A i
    exact liftRen_den (W++C) Γ ρ (u.append y) i

theorem introReqExact {Γ ps p q} (d : SequentCode Γ (p::ps) q) (x : Pack Γ (contextWitness ps))
    (z : Pack Γ (shape (.imp p q)).counter) (f : Nat→Nat) (ρ : DEnv Γ) :
    (introReq d x z).den f ρ =
      (Values.split (shape p).counter (d.requestValue f ρ
        ((Values.split (shape p).witness (z.den f ρ)).1.append (x.den f ρ))
        (Values.split (shape p).witness (z.den f ρ)).2)).2 := by
  simp only [shape,implShape] at z
  unfold introReq
  let uy:=Pack.split (shape p).witness z
  let v:=d.requestAt (uy.1.append x) uy.2
  have s:=Pack.den_split (shape p).counter f ρ v
  have eq : (Pack.split (shape p).counter v).2.den f ρ=(Values.split (shape p).counter (v.den f ρ)).2 :=
    congrArg Prod.snd s
  change (Pack.split (shape p).counter v).2.den f ρ=_
  rw [eq]
  unfold v
  rw [SequentCode.requestAtExact,Pack.den_append]
  have spl:=Pack.den_split (shape p).witness f ρ z
  have su : uy.1.den f ρ=(Values.split (shape p).witness (z.den f ρ)).1:=congrArg Prod.fst spl
  have sy : uy.2.den f ρ=(Values.split (shape p).witness (z.den f ρ)).2:=congrArg Prod.snd spl
  rw [su,sy]

def SequentCode.impI {Γ ps p q} (d : SequentCode Γ (p::ps) q) : SequentCode Γ ps (.imp p q) :=
  let X:=contextWitness ps
  let Z:=(shape (.imp p q)).counter
  let r : Ren Γ (bindCtx X Γ) := liftRen X Γ
  let s : Ren Γ (bindCtx (X++Z) Γ) := liftRen (X++Z) Γ
  let args:=Pack.args (X++Z) Γ
  let xz:=Pack.split X args
  ⟨Pack.abstract X Γ (introOut (d.rename r) (Pack.args X Γ)),
    Pack.abstract (X++Z) Γ (introReq (d.rename s) xz.1 xz.2)⟩

theorem SequentCode.impI_valid {Γ ps p q} (e : Env Γ) (d : SequentCode Γ (p::ps) q)
    (h : d.Valid e) : d.impI.Valid e := by
  intro f ρ x z hctx
  have eq : z=((Values.split (shape p).witness z).1.append (Values.split (shape p).witness z).2) :=
    (Values.append_split (shape p).witness z).symm
  let u:=(Values.split (shape p).witness z).1
  let y:=(Values.split (shape p).witness z).2
  change z=u.append y at eq
  rw [eq] at hctx ⊢
  let X:=contextWitness ps
  let Z:=(shape (.imp p q)).counter
  let r : Ren Γ (bindCtx X Γ) := liftRen X Γ
  let s : Ren Γ (bindCtx (X++Z) Γ) := liftRen (X++Z) Γ
  let args:=Pack.args (X++Z) Γ
  let xz:=Pack.split X args
  let δ : DEnv (bindCtx (X++Z) Γ):=bindEnv (X++Z) ρ (x.append (u.append y))
  have spl:=Pack.den_split X f δ args
  rw [Pack.args_den] at spl
  have spl' := spl.trans (Values.split_append x (u.append y))
  have wx : xz.1.den f δ=x:=congrArg Prod.fst spl'
  have wz : xz.2.den f δ=u.append y:=congrArg Prod.snd spl'
  change contextHolds (e.den f ρ) ps x
    (Values.call (X++Z) (contextCounter ps)
      ((Pack.abstract (X++Z) Γ (introReq (d.rename s) xz.1 xz.2)).den f ρ)
        (x.append (u.append y))) at hctx
  rw [Pack.abstract_den] at hctx
  change contextHolds (e.den f ρ) ps x ((introReq (d.rename s) xz.1 xz.2).den f δ) at hctx
  rw [introReqExact,wx] at hctx
  have hc:=Eq.mp (congrArg (fun z : Values Z=>
    contextHolds (e.den f ρ) ps x
      (Values.split (shape p).counter
        ((d.rename s).requestValue f δ ((Values.split (shape p).witness z).1.append x)
          (Values.split (shape p).witness z).2)).2) wz) hctx
  have euy:=Values.split_append u y
  rw [euy,d.requestRename s f ρ δ (fun {_} i=>liftRen_den (X++Z) Γ ρ (x.append (u.append y)) i)] at hc
  change holds (e.den f ρ) (.imp p q)
    (Values.call X (shape (.imp p q)).witness
      ((Pack.abstract X Γ (introOut (d.rename r) (Pack.args X Γ))).den f ρ) x) (u.append y)
  rw [Pack.abstract_den]
  change holds (e.den f ρ) (.imp p q)
    ((introOut (d.rename r) (Pack.args X Γ)).den f (bindEnv X ρ x)) (u.append y)
  let δ0 : DEnv (bindCtx X Γ):=bindEnv X ρ x
  let FF:=introF (d.rename r) (Pack.args X Γ)
  let GG:=introG (d.rename r) (Pack.args X Γ)
  have ee:=Pack.den_append f δ0 FF GG
  change holds (e.den f ρ) (.imp p q) ((FF.append GG).den f δ0) (u.append y)
  apply Eq.mpr (congrArg (fun v : Values (shape (.imp p q)).witness=>
    holds (e.den f ρ) (.imp p q) v (u.append y)) ee)
  apply (holdsImp (e.den f ρ) ((FF.den f δ0).append (GG.den f δ0)) u y).mpr
  unfold impOutV impChallengeV
  have sf := Values.split_append (FF.den f δ0) (GG.den f δ0)
  rw [sf]
  unfold FF GG δ0
  rw [introFExact,introGExact,Pack.args_den,
    d.outRename r f ρ (bindEnv X ρ x) (fun {_} i=>liftRen_den X Γ ρ x i),
    d.requestRename r f ρ (bindEnv X ρ x) (fun {_} i=>liftRen_den X Γ ρ x i)]
  · intro hp
    let req:=d.requestValue f ρ (u.append x) y
    have both : contextHolds (e.den f ρ) (p::ps) (u.append x) req := by
      have s : (Values.split (shape p).counter req).1.append (Values.split (shape p).counter req).2=req :=
        Values.append_split (shape p).counter req
      rw [←s,contextHolds_cons]
      exact ⟨hp,hc⟩
    exact h f ρ _ _ both

#print axioms SequentCode.impI
#print axioms SequentCode.impI_valid
end Ground.Elementary.Functional

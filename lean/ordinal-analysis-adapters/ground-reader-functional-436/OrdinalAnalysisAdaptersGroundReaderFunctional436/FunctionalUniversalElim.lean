import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalFormulaSubstitution
/-! Quantifier elimination instantiates the actual elementary witness
functions at the substituted term and transports only the unchanged
tuple shape. Both source capture guards are mandatory. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace Ground.Elementary.Functional
open L2Logic.L2

def QuantCode.rename {Γ Δ ps A p} (d : QuantCode Γ ps A p) (r : Ren Γ Δ) : QuantCode Δ ps A p :=
  ⟨d.out.rename r,d.request.rename r⟩

def QuantCode.outV {Γ ps A p} (d : QuantCode Γ ps A p) (f : Nat→Nat) (ρ : DEnv Γ)
    (x : Values (contextWitness ps)) : Values (forallShape A (shape p)).witness :=
  Values.call (contextWitness ps) _ (d.out.den f ρ) x

def QuantCode.reqV {Γ ps A p} (d : QuantCode Γ ps A p) (f : Nat→Nat) (ρ : DEnv Γ)
    (x : Values (contextWitness ps)) (t : Denote A) (y : Values (shape p).counter) : Values (contextCounter ps) :=
  Values.call (contextWitness ps++A::(shape p).counter) (contextCounter ps)
    (d.request.den f ρ) (x.append (.cons t y))

def elimOut {Γ ps A p} (d : QuantCode Γ ps A p) (x : Pack Γ (contextWitness ps))
    (t : Term Γ A) : Pack Γ (shape p).witness :=
  Pack.call [A] (shape p).witness
    (Pack.call (contextWitness ps) (forallShape A (shape p)).witness d.out x) (Pack.one t)

def elimReq {Γ ps A p} (d : QuantCode Γ ps A p) (x : Pack Γ (contextWitness ps))
    (t : Term Γ A) (y : Pack Γ (shape p).counter) : Pack Γ (contextCounter ps) :=
  Pack.call (contextWitness ps++A::(shape p).counter) (contextCounter ps) d.request
    (x.append (.cons t y))

theorem elimOutExact {Γ ps A p} (d : QuantCode Γ ps A p) (x : Pack Γ (contextWitness ps))
    (t : Term Γ A) (f : Nat→Nat) (ρ : DEnv Γ) :
    (elimOut d x t).den f ρ=Values.call [A] (shape p).witness (d.outV f ρ (x.den f ρ))
      (.cons (t.den f ρ) .nil) := by
  unfold elimOut QuantCode.outV
  have eq:=Pack.den_call [A] (shape p).witness f ρ
    (Pack.call (contextWitness ps) (forallShape A (shape p)).witness d.out x) (Pack.one t)
  rw [eq]
  have v:=Pack.den_call (contextWitness ps) (forallShape A (shape p)).witness f ρ d.out x
  exact congrArg (fun z : Values (forallShape A (shape p)).witness=>
    Values.call [A] (shape p).witness z (.cons (t.den f ρ) .nil)) v

theorem elimReqExact {Γ ps A p} (d : QuantCode Γ ps A p) (x : Pack Γ (contextWitness ps))
    (t : Term Γ A) (y : Pack Γ (shape p).counter) (f : Nat→Nat) (ρ : DEnv Γ) :
    (elimReq d x t y).den f ρ=d.reqV f ρ (x.den f ρ) (t.den f ρ) (y.den f ρ) := by
  unfold elimReq QuantCode.reqV
  rw [Pack.den_call,Pack.den_append]
  rfl

def quantElim {Γ ps A p q} (d : QuantCode Γ ps A p) (t : Term Γ A) (h : shape p=shape q) :
    SequentCode Γ ps q :=
  let X:=contextWitness ps
  let Y:=(shape q).counter
  let r : Ren Γ (bindCtx X Γ):=liftRen X Γ
  let s : Ren Γ (bindCtx (X++Y) Γ):=liftRen (X++Y) Γ
  let xy:=Pack.split X (Pack.args (X++Y) Γ)
  ⟨Pack.abstract X Γ ((elimOut (d.rename r) (Pack.args X Γ) (t.rename r)).retype (congrArg Shape.witness h)),
    Pack.abstract (X++Y) Γ (elimReq (d.rename s) xy.1 (t.rename s) (xy.2.retype (congrArg Shape.counter h).symm))⟩

theorem quantElimOut {Γ ps A p q} (d : QuantCode Γ ps A p) (t : Term Γ A) (h : shape p=shape q)
    (f : Nat→Nat) (ρ : DEnv Γ) (x : Values (contextWitness ps)) :
    (quantElim d t h).outValue f ρ x =
      (Values.call [A] (shape p).witness (d.outV f ρ x) (.cons (t.den f ρ) .nil)).retype (congrArg Shape.witness h) := by
  let X:=contextWitness ps
  let r : Ren Γ (bindCtx X Γ):=liftRen X Γ
  let δ : DEnv (bindCtx X Γ):=bindEnv X ρ x
  change Values.call X (shape q).witness
    ((Pack.abstract X Γ ((elimOut (d.rename r) (Pack.args X Γ) (t.rename r)).retype
      (congrArg Shape.witness h))).den f ρ) x=_
  rw [Pack.abstract_den]
  change ((elimOut (d.rename r) (Pack.args X Γ) (t.rename r)).retype (congrArg Shape.witness h)).den f δ=_
  rw [Pack.retype_den,elimOutExact,Pack.args_den,
    Term.rename_den r t f ρ δ (fun {_} i=>liftRen_den X Γ ρ x i)]
  unfold QuantCode.outV QuantCode.rename
  rw [Pack.rename_den r d.out f ρ δ (fun {_} i=>liftRen_den X Γ ρ x i)]

theorem quantElimReq {Γ ps A p q} (d : QuantCode Γ ps A p) (t : Term Γ A) (h : shape p=shape q)
    (f : Nat→Nat) (ρ : DEnv Γ) (x : Values (contextWitness ps)) (y : Values (shape q).counter) :
    (quantElim d t h).requestValue f ρ x y=
      d.reqV f ρ x (t.den f ρ) (y.retype (congrArg Shape.counter h).symm) := by
  let X:=contextWitness ps
  let Y:=(shape q).counter
  let s : Ren Γ (bindCtx (X++Y) Γ):=liftRen (X++Y) Γ
  let δ : DEnv (bindCtx (X++Y) Γ):=bindEnv (X++Y) ρ (x.append y)
  let args:=Pack.args (X++Y) Γ
  let xy:=Pack.split X args
  have spl:=Pack.den_split X f δ args
  rw [Pack.args_den,Values.split_append] at spl
  have wx : xy.1.den f δ=x:=congrArg Prod.fst spl
  have wy : xy.2.den f δ=y:=congrArg Prod.snd spl
  change Values.call (X++Y) (contextCounter ps)
    ((Pack.abstract (X++Y) Γ (elimReq (d.rename s) xy.1 (t.rename s)
      (xy.2.retype (congrArg Shape.counter h).symm))).den f ρ) (x.append y)=_
  rw [Pack.abstract_den]
  change (elimReq (d.rename s) xy.1 (t.rename s) (xy.2.retype (congrArg Shape.counter h).symm)).den f δ=_
  rw [elimReqExact,wx,Pack.retype_den,wy,Term.rename_den s t f ρ δ (fun {_} i=>liftRen_den (X++Y) Γ ρ (x.append y) i)]
  unfold QuantCode.reqV QuantCode.rename
  rw [Pack.rename_den s d.request f ρ δ (fun {_} i=>liftRen_den (X++Y) Γ ρ (x.append y) i)]

theorem retypeRoundtrip {xs ys : List Ty} (v : Values xs) (h : xs=ys) (k : ys=xs) :
    (v.retype h).retype k=v := by cases h; rfl

def SequentCode.all0E {Γ ps p} (e : Env Γ) (x : Nat) (t : NumTerm) (d : SequentCode Γ ps (.all0 x p)) :
    SequentCode Γ ps (p.subst0 x t) :=
  quantElim (A:=.nat) (p:=p) ⟨d.out,d.request⟩ (term e t) (shapeSub0 p x t).symm

def SequentCode.all1E {Γ ps p} (e : Env Γ) (X Y : Nat) (d : SequentCode Γ ps (.all1 X p)) :
    SequentCode Γ ps (p.subst1 X Y) :=
  quantElim (A:=FTy) (p:=p) ⟨d.out,d.request⟩ (e.set Y) (shapeSub1 p X Y).symm

theorem SequentCode.all0E_valid {Γ ps p} (e : Env Γ) (x : Nat) (t : NumTerm)
    (d : SequentCode Γ ps (.all0 x p)) (safe : SafeSubst0 x t p) (h : d.Valid e) :
    (d.all0E e x t).Valid e := by
  intro f ρ w c hc
  let y:=c.retype (congrArg Shape.counter (shapeSub0 p x t))
  let Q : QuantCode Γ ps .nat p:=⟨d.out,d.request⟩
  change contextHolds (e.den f ρ) ps w ((quantElim Q (term e t) (shapeSub0 p x t).symm).requestValue f ρ w c) at hc
  rw [quantElimReq] at hc
  change contextHolds (e.den f ρ) ps w
    (d.requestValue f ρ w (.cons ((term e t).den f ρ) y)) at hc
  have v:=h f ρ w _ hc
  change holds ((e.den f ρ).withNum x ((term e t).den f ρ)) p
    (Values.call [.nat] (shape p).witness (Q.outV f ρ w) (.cons ((term e t).den f ρ) .nil)) y at v
  have te:=term_den e t f ρ
  rw [te] at v
  have a:=(functionalSub0 p x t safe (e.den f ρ)) _ _ |>.mp v
  change holds (e.den f ρ) (p.subst0 x t)
    ((quantElim Q (term e t) (shapeSub0 p x t).symm).outValue f ρ w) c
  rw [quantElimOut,te]
  have eq : y.retype (substC0 p x t)=c := by
    unfold y
    exact retypeRoundtrip c _ _
  let v0:= (Values.call [.nat] (shape p).witness (Q.outV f ρ w) (.cons (t.eval (e.den f ρ).num) .nil)).retype (substW0 p x t)
  exact Eq.mp (congrArg (fun z : Values (shape (p.subst0 x t)).counter=>holds (e.den f ρ) (p.subst0 x t) v0 z) eq) a

theorem SequentCode.all1E_valid {Γ ps p} (e : Env Γ) (X Y : Nat)
    (d : SequentCode Γ ps (.all1 X p)) (safe : SafeSubst1 X Y p) (h : d.Valid e) :
    (d.all1E e X Y).Valid e := by
  intro f ρ w c hc
  let y:=c.retype (congrArg Shape.counter (shapeSub1 p X Y))
  let Q : QuantCode Γ ps FTy p:=⟨d.out,d.request⟩
  change contextHolds (e.den f ρ) ps w ((quantElim Q (e.set Y) (shapeSub1 p X Y).symm).requestValue f ρ w c) at hc
  rw [quantElimReq] at hc
  change contextHolds (e.den f ρ) ps w
    (d.requestValue f ρ w (.cons ((e.set Y).den f ρ) y)) at hc
  have v:=h f ρ w _ hc
  change holds ((e.den f ρ).withSet X ((e.den f ρ).set Y)) p
    (Values.call [FTy] (shape p).witness (Q.outV f ρ w) (.cons ((e.set Y).den f ρ) .nil)) y at v
  have a:=(functionalSub1 p X Y safe (e.den f ρ)) _ _ |>.mp v
  change holds (e.den f ρ) (p.subst1 X Y)
    ((quantElim Q (e.set Y) (shapeSub1 p X Y).symm).outValue f ρ w) c
  rw [quantElimOut]
  have eq : y.retype (substC1 p X Y)=c := by
    unfold y
    exact retypeRoundtrip c _ _
  let v0:= (Values.call [FTy] (shape p).witness (Q.outV f ρ w) (.cons ((e.set Y).den f ρ) .nil)).retype (substW1 p X Y)
  exact Eq.mp (congrArg (fun z : Values (shape (p.subst1 X Y)).counter=>holds (e.den f ρ) (p.subst1 X Y) v0 z) eq) a

#print axioms SequentCode.all0E_valid
#print axioms SequentCode.all1E_valid
end Ground.Elementary.Functional

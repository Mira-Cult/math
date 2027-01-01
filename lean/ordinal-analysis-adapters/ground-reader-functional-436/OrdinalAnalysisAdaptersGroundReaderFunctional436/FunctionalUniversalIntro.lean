import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalFreeNames
/-! Universal introduction for numerical and type-one binders uses a
single actual body proof under a typed variable. A single-term
substitution installs the counterexample value; no proof search or
semantic rerun of the proof is involved. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Ground.Elementary.Functional
open L2Logic.L2

def quantOut {Γ ps p A} (d : SequentCode (A::Γ) ps p) (x : Pack Γ (contextWitness ps)) :
    Pack Γ ((shape p).witness.map (arrows [A])) :=
  Pack.abstract [A] Γ (d.outAt (x.rename (fun {_} i=>.there i)))

def quantReq {Γ ps p A} (d : SequentCode (A::Γ) ps p) (x : Pack Γ (contextWitness ps))
    (a : Term Γ A) (y : Pack Γ (shape p).counter) : Pack Γ (contextCounter ps) :=
  (d.subst (Sub.single a)).requestAt x y

theorem quantOutExact {Γ ps p A} (d : SequentCode (A::Γ) ps p)
    (x : Pack Γ (contextWitness ps)) (f : Nat→Nat) (ρ : DEnv Γ) (a : Denote A) :
    Values.call [A] (shape p).witness ((quantOut d x).den f ρ) (.cons a .nil) =
      d.outValue f (extendD ρ a) (x.den f ρ) := by
  unfold quantOut
  have eq := Pack.abstract_den [A] Γ (d.outAt (x.rename (fun {_} i=>.there i))) f ρ (.cons a .nil)
  rw [eq]
  change (d.outAt (x.rename (fun {_} i=>.there i))).den f (extendD ρ a)=_
  rw [SequentCode.outAtExact,Pack.rename_den (fun {_} i=>.there i) x f ρ (extendD ρ a) (fun {_} _=>rfl)]

theorem quantReqExact {Γ ps p A} (d : SequentCode (A::Γ) ps p)
    (x : Pack Γ (contextWitness ps)) (a : Term Γ A) (y : Pack Γ (shape p).counter)
    (f : Nat→Nat) (ρ : DEnv Γ) :
    (quantReq d x a y).den f ρ=d.requestValue f (extendD ρ (a.den f ρ)) (x.den f ρ) (y.den f ρ) := by
  unfold quantReq
  rw [SequentCode.requestAtExact,
    d.requestSubst (Sub.single a) f (extendD ρ (a.den f ρ)) ρ (fun {_} i=>Sub.single_den a f ρ i)]

def headPack {Γ A As} : Pack Γ (A::As)→Term Γ A
  | .cons a _=>a
def tailPack {Γ A As} : Pack Γ (A::As)→Pack Γ As
  | .cons _ as=>as
def headVal {A As} : Values (A::As)→Denote A
  | .cons a _=>a
def tailVal {A As} : Values (A::As)→Values As
  | .cons _ as=>as

theorem headPackExact {Γ A As} (p : Pack Γ (A::As)) (f : Nat→Nat) (ρ : DEnv Γ) :
    (headPack p).den f ρ=headVal (p.den f ρ) := by cases p; rfl
theorem tailPackExact {Γ A As} (p : Pack Γ (A::As)) (f : Nat→Nat) (ρ : DEnv Γ) :
    (tailPack p).den f ρ=tailVal (p.den f ρ) := by cases p; rfl

structure QuantCode (Γ : List Ty) (ps : List Form) (A : Ty) (p : Form) where
  out : Pack Γ (((forallShape A (shape p)).witness).map (arrows (contextWitness ps)))
  request : Pack Γ ((contextCounter ps).map (arrows (contextWitness ps++A::(shape p).counter)))

def quantCode {Γ ps p A} (d : SequentCode (A::Γ) ps p) : QuantCode Γ ps A p :=
  let X:=contextWitness ps
  let C:=A::(shape p).counter
  let r : Ren Γ (bindCtx X Γ):=liftRen X Γ
  let s : Ren Γ (bindCtx (X++C) Γ):=liftRen (X++C) Γ
  let args := Pack.args (X++C) Γ
  let xy:=Pack.split X args
  ⟨Pack.abstract X Γ (quantOut (d.rename r.under) (Pack.args X Γ)),
    Pack.abstract (X++C) Γ (quantReq (d.rename s.under) xy.1 (headPack xy.2) (tailPack xy.2))⟩

theorem quantCodeOut {Γ ps p A} (d : SequentCode (A::Γ) ps p)
    (f : Nat→Nat) (ρ : DEnv Γ) (x : Values (contextWitness ps)) (a : Denote A) :
    Values.call [A] (shape p).witness
      (Values.call (contextWitness ps) (forallShape A (shape p)).witness ((quantCode d).out.den f ρ) x)
      (.cons a .nil)=d.outValue f (extendD ρ a) x := by
  let X:=contextWitness ps
  let r : Ren Γ (bindCtx X Γ):=liftRen X Γ
  change Values.call [A] (shape p).witness
    (Values.call X ((shape p).witness.map (arrows [A]))
      ((Pack.abstract X Γ (quantOut (d.rename r.under) (Pack.args X Γ))).den f ρ) x)
    (.cons a .nil)=_
  rw [Pack.abstract_den,quantOutExact,Pack.args_den]
  apply d.outRename r.under
  intro B i
  cases i with
  | here=>rfl
  | there j=>exact liftRen_den X Γ ρ x j

theorem quantCodeRequest {Γ ps p A} (d : SequentCode (A::Γ) ps p)
    (f : Nat→Nat) (ρ : DEnv Γ) (x : Values (contextWitness ps))
    (a : Denote A) (y : Values (shape p).counter) :
    Values.call (contextWitness ps++A::(shape p).counter) (contextCounter ps)
      ((quantCode d).request.den f ρ) (x.append (.cons a y)) =
      d.requestValue f (extendD ρ a) x y := by
  let X:=contextWitness ps
  let C:=A::(shape p).counter
  let s : Ren Γ (bindCtx (X++C) Γ):=liftRen (X++C) Γ
  let args:=Pack.args (X++C) Γ
  let xy:=Pack.split X args
  let δ : DEnv (bindCtx (X++C) Γ):=bindEnv (X++C) ρ (x.append (.cons a y))
  have spl:=Pack.den_split X f δ args
  rw [Pack.args_den,Values.split_append] at spl
  have wx : xy.1.den f δ=x:=congrArg Prod.fst spl
  have wy : xy.2.den f δ=.cons a y:=congrArg Prod.snd spl
  let u:=headPack xy.2
  let v:=tailPack xy.2
  have wu : u.den f δ=a:= (headPackExact xy.2 f δ).trans (congrArg headVal wy)
  have wv : v.den f δ=y:= (tailPackExact xy.2 f δ).trans (congrArg tailVal wy)
  change Values.call (X++C) (contextCounter ps)
    ((Pack.abstract (X++C) Γ (quantReq (d.rename s.under) xy.1 u v)).den f ρ)
    (x.append (.cons a y))=_
  rw [Pack.abstract_den,quantReqExact,wx,wu,wv]
  apply d.requestRename s.under
  intro B i
  cases i with
  | here=>rfl
  | there j=>exact liftRen_den (X++C) Γ ρ (x.append (.cons a y)) j

def body0 {Γ : List Ty} (e : Env Γ) (x : Nat) : Env (.nat::Γ) :=
  (e.rename (fun {_} i=>.there i)).withNum x (.var .here)
def body1 {Γ : List Ty} (e : Env Γ) (X : Nat) : Env (FTy::Γ) :=
  (e.rename (fun {_} i=>.there i)).withSet X (.var .here)

theorem body0Exact {Γ : List Ty} (e : Env Γ) (x n : Nat) (f : Nat→Nat) (ρ : DEnv Γ) :
    (body0 e x).den f (extendD ρ n)=(e.den f ρ).withNum x n := by
  unfold body0
  rw [Env.den_withNum]
  exact congrArg (fun E=>E.withNum x n) (Env.rename_den e (fun {_} i=>(Var.there i : Var (.nat::Γ) _))
    f ρ (extendD ρ n) (fun {_} _=>rfl))
theorem body1Exact {Γ : List Ty} (e : Env Γ) (X : Nat) (a f : Nat→Nat) (ρ : DEnv Γ) :
    (body1 e X).den f (extendD ρ a)=(e.den f ρ).withSet X a := by
  unfold body1
  rw [Env.den_withSet]
  exact congrArg (fun E=>E.withSet X a) (Env.rename_den e (fun {_} i=>(Var.there i : Var (FTy::Γ) _))
    f ρ (extendD ρ a) (fun {_} _=>rfl))

def SequentCode.all0I {Γ ps p} (x : Nat) (d : SequentCode (.nat::Γ) ps p) :
    SequentCode Γ ps (.all0 x p) :=⟨(quantCode d).out,(quantCode d).request⟩
def SequentCode.all1I {Γ ps p} (X : Nat) (d : SequentCode (FTy::Γ) ps p) :
    SequentCode Γ ps (.all1 X p) :=⟨(quantCode d).out,(quantCode d).request⟩

theorem SequentCode.all0I_valid {Γ ps p} (e : Env Γ) (x : Nat) (d : SequentCode (.nat::Γ) ps p)
    (h : d.Valid (body0 e x)) (fresh : ∀ q∈ps,x∉q.freeNumVars) : (d.all0I x).Valid e := by
  intro f ρ u z hc
  cases z with
  | cons n y=>
    change contextHolds (e.den f ρ) ps u
      (Values.call (contextWitness ps++.nat::(shape p).counter) (contextCounter ps)
        ((quantCode d).request.den f ρ) (u.append (.cons n y))) at hc
    rw [quantCodeRequest] at hc
    have ok:=(contextWithNum ps (e.den f ρ) x n fresh _ _).mpr hc
    rw [←body0Exact e x n f ρ] at ok
    have v:=h f (extendD ρ n) u y ok
    rw [body0Exact] at v
    change holds ((e.den f ρ).withNum x n) p
      (Values.call [.nat] (shape p).witness
        (Values.call (contextWitness ps) (forallShape .nat (shape p)).witness ((quantCode d).out.den f ρ) u)
        (.cons n .nil)) y
    rw [quantCodeOut]
    exact v

theorem SequentCode.all1I_valid {Γ ps p} (e : Env Γ) (X : Nat) (d : SequentCode (FTy::Γ) ps p)
    (h : d.Valid (body1 e X)) (fresh : ∀ q∈ps,X∉q.freeSetVars) : (d.all1I X).Valid e := by
  intro f ρ u z hc
  cases z with
  | cons n y=>
    change contextHolds (e.den f ρ) ps u
      (Values.call (contextWitness ps++FTy::(shape p).counter) (contextCounter ps)
        ((quantCode d).request.den f ρ) (u.append (.cons n y))) at hc
    rw [quantCodeRequest] at hc
    have ok:=(contextWithSet ps (e.den f ρ) X n fresh _ _).mpr hc
    rw [←body1Exact e X n f ρ] at ok
    have v:=h f (extendD ρ n) u y ok
    rw [body1Exact] at v
    change holds ((e.den f ρ).withSet X n) p
      (Values.call [FTy] (shape p).witness
        (Values.call (contextWitness ps) (forallShape FTy (shape p)).witness ((quantCode d).out.den f ρ) u)
        (.cons n .nil)) y
    rw [quantCodeOut]
    exact v

#print axioms SequentCode.all0I_valid
#print axioms SequentCode.all1I_valid
end Ground.Elementary.Functional

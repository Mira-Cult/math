import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalUniversalElim
/-! Literal equality substitution preserves the matrix shape and
transports the witness tuple unchanged. A separate premise
provides the equality of numerical term values. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Ground.Elementary.Functional
open L2Logic.L2

theorem Matrix.Equivalent.symm {a b : Shape} {P : Matrix a} {Q : Matrix b}
    (h : a=b) (v : Equivalent h P Q) : Equivalent h.symm Q P := by
  cases h
  exact fun w c=>(v w c).symm

theorem Matrix.Equivalent.trans {a b c : Shape} {P : Matrix a} {Q : Matrix b} {R : Matrix c}
    (h : a=b) (k : b=c) (v : Equivalent h P Q) (w : Equivalent k Q R) :
    Equivalent (h.trans k) P R := by
  cases h; cases k
  exact fun x y=>(v x y).trans (w x y)

theorem eqSubMatrix (e : DEnvS) (p : Form) (x : Nat) (t u : NumTerm)
    (s : SafeSubst0 x t p) (r : SafeSubst0 x u p) (h : t.eval e.num=u.eval e.num) :
    Matrix.Equivalent ((shapeSub0 p x t).trans (shapeSub0 p x u).symm)
      (holds e (p.subst0 x t)) (holds e (p.subst0 x u)) := by
  have a:=functionalSub0 p x t s e
  have b:=functionalSub0 p x u r e
  rw [h] at a
  exact Matrix.Equivalent.trans _ _ (Matrix.Equivalent.symm _ a) b

def SequentCode.eqRefl {Γ : List Ty} (t : NumTerm) : SequentCode Γ [] (.eq t t) :=
  closed .nil
theorem SequentCode.eqRefl_valid {Γ : List Ty} (t : NumTerm) (e : Env Γ) :
    (eqRefl (Γ:=Γ) t).Valid e :=
  closedValid _ e (fun _ _ _=>rfl)

def eqCounterPack (Γ : List Ty) (t u : NumTerm) : Pack Γ (shape (.eq t u)).counter := .nil
def eqCounterVal (t u : NumTerm) : Values (shape (.eq t u)).counter := .nil

def eqSubReq {Γ : List Ty} {ps : List Form} {p : Form} {x : Nat} {t u : NumTerm} (e : Env Γ) (a : SequentCode Γ ps (.eq t u))
    (b : SequentCode Γ ps (p.subst0 x t)) (w : Pack Γ (contextWitness ps))
    (c : Pack Γ (shape (p.subst0 x u)).counter) : Pack Γ (contextCounter ps) :=
  let z:=(shapeSub0 p x u).trans (shapeSub0 p x t).symm
  contextSelect e ps w (a.requestAt w (eqCounterPack Γ t u)) (b.requestAt w (c.retype (congrArg Shape.counter z)))

def SequentCode.eqSubst {Γ : List Ty} {ps : List Form} {p : Form} {x : Nat} {t u : NumTerm} (e : Env Γ) (a : SequentCode Γ ps (.eq t u))
    (b : SequentCode Γ ps (p.subst0 x t)) : SequentCode Γ ps (p.subst0 x u) :=
  let X:=contextWitness ps
  let W:=X++(shape (p.subst0 x u)).counter
  let r : Ren Γ (bindCtx X Γ):=liftRen X Γ
  let s : Ren Γ (bindCtx W Γ):=liftRen W Γ
  let xy:=Pack.split X (Pack.args W Γ)
  let z:=(shapeSub0 p x t).trans (shapeSub0 p x u).symm
  ⟨Pack.abstract X Γ (((b.rename r).outAt (Pack.args X Γ)).retype (congrArg Shape.witness z)),
    Pack.abstract W Γ (eqSubReq (e.rename s) (a.rename s) (b.rename s) xy.1 xy.2)⟩

theorem SequentCode.eqSubst_valid {Γ : List Ty} {ps : List Form} {p : Form} {x : Nat} {t u : NumTerm} (e : Env Γ) (a : SequentCode Γ ps (.eq t u))
    (b : SequentCode Γ ps (p.subst0 x t)) (s0 : SafeSubst0 x t p) (su : SafeSubst0 x u p)
    (ha : a.Valid e) (hb : b.Valid e) : (eqSubst e a b).Valid e := by
  intro f ρ w y hc
  let X:=contextWitness ps
  let W:=X++(shape (p.subst0 x u)).counter
  let r : Ren Γ (bindCtx X Γ):=liftRen X Γ
  let s : Ren Γ (bindCtx W Γ):=liftRen W Γ
  let args:=Pack.args W Γ
  let xy:=Pack.split X args
  let δ : DEnv (bindCtx W Γ):=bindEnv W ρ (w.append y)
  have spl:=Pack.den_split X f δ args
  rw [Pack.args_den,Values.split_append] at spl
  have wx : xy.1.den f δ=w:=congrArg Prod.fst spl
  have wy : xy.2.den f δ=y:=congrArg Prod.snd spl
  change contextHolds (e.den f ρ) ps w (Values.call W (contextCounter ps)
    ((Pack.abstract W Γ (eqSubReq (e.rename s) (a.rename s) (b.rename s) xy.1 xy.2)).den f ρ) (w.append y)) at hc
  rw [Pack.abstract_den] at hc
  change contextHolds (e.den f ρ) ps w
    ((eqSubReq (e.rename s) (a.rename s) (b.rename s) xy.1 xy.2).den f δ) at hc
  unfold eqSubReq at hc
  have er:=Env.rename_den e s f ρ δ (fun {_} i=>liftRen_den W Γ ρ (w.append y) i)
  rw [←er,←wx,contextSelectExact,er] at hc
  have h1:=hc.1
  have h2:=hc.2
  have ed : (eqCounterPack (bindCtx W Γ) t u).den f δ=eqCounterVal t u:=rfl
  rw [SequentCode.requestAtExact,ed,wx,a.requestRename s f ρ δ
    (fun {_} i=>liftRen_den W Γ ρ (w.append y) i)] at h1
  rw [SequentCode.requestAtExact,Pack.retype_den,wx,wy,b.requestRename s f ρ δ
    (fun {_} i=>liftRen_den W Γ ρ (w.append y) i)] at h2
  have eq : t.eval (e.den f ρ).num=u.eval (e.den f ρ).num :=ha f ρ w _ h1
  let old := y.retype (congrArg Shape.counter ((shapeSub0 p x u).trans (shapeSub0 p x t).symm))
  have v:=hb f ρ w old h2
  have z:=eqSubMatrix (e.den f ρ) p x t u s0 su eq
  let H:=(shapeSub0 p x t).trans (shapeSub0 p x u).symm
  have post:= (z _ _).mp v
  change holds (e.den f ρ) (p.subst0 x u)
    (Values.call X (shape (p.subst0 x u)).witness
      ((Pack.abstract X Γ (((b.rename r).outAt (Pack.args X Γ)).retype (congrArg Shape.witness H))).den f ρ) w) y
  rw [Pack.abstract_den,Pack.retype_den,SequentCode.outAtExact,Pack.args_den,
    b.outRename r f ρ (bindEnv X ρ w) (fun {_} i=>liftRen_den X Γ ρ w i)]
  have round : old.retype (congrArg Shape.counter H)=y:= retypeRoundtrip _ _ _
  exact Eq.mp (congrArg (fun z : Values (shape (p.subst0 x u)).counter=>
    holds (e.den f ρ) (p.subst0 x u) ((b.outValue f ρ w).retype (congrArg Shape.witness H)) z) round) post

#print axioms SequentCode.eqRefl_valid
#print axioms SequentCode.eqSubst_valid
end Ground.Elementary.Functional

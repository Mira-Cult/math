import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalValues
import L2Logic.Semantics
/-! Exact standard-number semantics of the functional matrix compiler.
This verifies the polarity of distinct witness/counterexample lists,
including implication's contravariant counterexample map. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Ground.Elementary.Functional
open Aperture.Bridge Aperture.Code Aperture.Batch L2Logic.L2
set_option linter.unusedSimpArgs false

structure DEnvS where
  num : Nat→Nat
  set : Nat→Nat→Nat
def DEnvS.withNum (e : DEnvS) (x v : Nat) : DEnvS :=
  ⟨fun y=>if x=y then v else e.num y,e.set⟩
def DEnvS.withSet (e : DEnvS) (X : Nat) (v : Nat→Nat) : DEnvS :=
  ⟨e.num,fun Y=>if X=Y then v else e.set Y⟩

def Env.den {Γ : List Ty} (e : Env Γ) (f : Nat→Nat) (ρ : DEnv Γ) : DEnvS :=
  ⟨fun x=>(e.num x).den f ρ,fun X=>(e.set X).den f ρ⟩

theorem Env.den_withNum {Γ : List Ty} (e : Env Γ) (f : Nat→Nat) (ρ : DEnv Γ)
    (x : Nat) (t : Term Γ .nat) :
    (e.withNum x t).den f ρ=(e.den f ρ).withNum x (t.den f ρ) := by
  unfold Env.den Env.withNum DEnvS.withNum
  congr 1
  · funext y
    simp only [Env.den,Env.withNum,DEnvS.withNum]
    split <;> rfl

theorem Env.den_withSet {Γ : List Ty} (e : Env Γ) (f : Nat→Nat) (ρ : DEnv Γ)
    (X : Nat) (t : Term Γ FTy) :
    (e.withSet X t).den f ρ=(e.den f ρ).withSet X (t.den f ρ) := by
  unfold Env.den Env.withSet DEnvS.withSet
  congr 1
  · funext Y
    simp only [Env.den,Env.withSet,DEnvS.withSet]
    split <;> rfl

theorem bin_den {Γ : List Ty} (r : PR 2) (a b : Term Γ .nat)
    (f : Nat→Nat) (ρ : DEnv Γ) : (bin r a b).den f ρ=test r (a.den f ρ) (b.den f ρ) := by
  unfold bin test
  simp only [Term.den]
  congr 1
  funext i
  exact Fin.cases rfl (fun i=>Fin.cases rfl (fun j=>Fin.elim0 j) i) i

theorem unary_den {Γ : List Ty} (r : PR 1) (a : Term Γ .nat)
    (f : Nat→Nat) (ρ : DEnv Γ) : (unary r a).den f ρ=Aperture.Code.unary r (a.den f ρ) := by
  unfold unary Aperture.Code.unary
  simp only [Term.den]
  congr 1
  funext i
  exact Fin.cases rfl (fun j=>Fin.elim0 j) i

theorem times_den (a b : Nat) : test times a b=a*b := by
  induction a with
  | zero=>change (0 : Nat)=0*b; simp
  | succ a ih=>
    change (add (.proj 0) (.proj 2) : PR 3).eval
      (cons (test times a b) (cons a (cons b Fin.elim0)))=_
    rw [runAdd]
    change test times a b+b=(a+1)*b
    rw [ih,Nat.add_mul]
    simp

theorem term_den {Γ : List Ty} (e : Env Γ) (t : NumTerm) (f : Nat→Nat) (ρ : DEnv Γ) :
    (term e t).den f ρ=t.eval (e.den f ρ).num := by
  induction t with
  | zero=>rfl
  | var=>rfl
  | succ t ih=>simp [term,Term.den,PALogic.Spec.PA.Term.eval,ih]
  | add a b ia ib=>simp [term,bin_den,runPlus,ia,ib,PALogic.Spec.PA.Term.eval,Nat.add_comm]
  | mul a b ia ib=>simp [term,bin_den,times_den,ia,ib,PALogic.Spec.PA.Term.eval]

theorem eqTestExact (a b : Nat) : test eqTest a b=0↔a=b := by
  unfold eqTest
  change (eqIf (.proj 0) (.proj 1) .zero (inc .zero) : PR 2).eval (cons a (cons b Fin.elim0)) = 0 ↔ _
  rw [runEq]
  change (if a=b then 0 else 1)=0↔_
  split <;> simp_all

theorem ltTestExact (a b : Nat) : test ltTest a b=0↔a<b := by
  unfold ltTest
  change (ltIf (.proj 0) (.proj 1) .zero (inc .zero): PR 2).eval (cons a (cons b Fin.elim0))=0↔_
  rw [runLt]
  change (if a<b then 0 else 1)=0↔_
  split <;> simp_all

theorem impTestExact (a b : Nat) : test impTest a b=0↔(a=0→b=0) := by
  unfold impTest
  change (chooseZero (.proj 0) (.proj 1) .zero : PR 2).eval (cons a (cons b Fin.elim0))=0↔_
  rw [runChoose]
  change (if a=0 then b else 0)=0↔_
  split <;> simp_all

theorem negTestExact (a : Nat) : Aperture.Code.unary negTest a=0↔a≠0 := by
  unfold negTest Aperture.Code.unary
  rw [runChoose]
  change (if a=0 then 1 else 0)=0↔_
  split <;> simp_all

/-- Independent truth conditions on the witness and counterexample
values, with no appeal to the numeric code. -/
def holds (e : DEnvS) :
    (p : Form)→Values (shape p).witness→Values (shape p).counter→Prop
  | .eq t u,_,_=>t.eval e.num=u.eval e.num
  | .lt t u,_,_=>t.eval e.num<u.eval e.num
  | .mem t X,_,_=>e.set X (t.eval e.num)=0
  | .imp p q,w,c=>
    let a:=shape p
    let b:=shape q
    let fg:=Values.split (b.witness.map (arrows a.witness)) w
    let xY:=Values.split a.witness c
    let y:=Values.call a.witness b.witness fg.1 xY.1
    let X:=Values.call (a.witness++b.counter) a.counter fg.2 c
    holds e p xY.1 X→holds e q y xY.2
  | .neg p,w,c=>¬holds e p c (Values.call (shape p).witness (shape p).counter w c)
  | .all0 x p,w,.cons t rest=>
    holds (e.withNum x t) p (Values.call [.nat] (shape p).witness w (.cons t .nil)) rest
  | .all1 X p,w,.cons t rest=>
    holds (e.withSet X t) p (Values.call [FTy] (shape p).witness w (.cons t .nil)) rest

theorem matrixExact {Γ : List Ty} (p : Form) (e : Env Γ) (f : Nat→Nat) (ρ : DEnv Γ)
    (w : Pack Γ (shape p).witness) (c : Pack Γ (shape p).counter) :
    (matrix e p w c).den f ρ=0↔holds (e.den f ρ) p (w.den f ρ) (c.den f ρ) := by
  induction p generalizing e with
  | eq t u=>simp [matrix,holds,bin_den,eqTestExact,term_den]
  | lt t u=>simp [matrix,holds,bin_den,ltTestExact,term_den]
  | mem t X=>simp [matrix,holds,Term.den,term_den,Env.den]
  | imp p q ip iq=>
    simp only [shape,implShape] at w c
    simp only [matrix,holds,bin_den,impTestExact,ip,iq,Pack.den_call]
    have a:=Pack.den_split ((shape q).witness.map (arrows (shape p).witness)) f ρ w
    have b:=Pack.den_split (shape p).witness f ρ c
    rw [show ((Pack.split _ w).1.den f ρ)=(Values.split _ (w.den f ρ)).1 from congrArg Prod.fst a]
    rw [show ((Pack.split _ w).2.den f ρ)=(Values.split _ (w.den f ρ)).2 from congrArg Prod.snd a]
    rw [show ((Pack.split _ c).1.den f ρ)=(Values.split _ (c.den f ρ)).1 from congrArg Prod.fst b]
    rw [show ((Pack.split _ c).2.den f ρ)=(Values.split _ (c.den f ρ)).2 from congrArg Prod.snd b]
    rfl
  | neg p ih=>
    simp only [shape,negShape] at w c
    simp only [matrix,holds,unary_den,negTestExact,ne_eq,ih,Pack.den_call]
    rfl
  | all0 x p ih=>
    simp only [shape,forallShape] at w c
    cases c with
    | cons t rest=>
      change (matrix (e.withNum x t) p (Pack.call [.nat] (shape p).witness w (Pack.one t)) rest).den f ρ=0 ↔ _
      simp only [holds,ih,Env.den_withNum,Pack.den_call,Pack.one,Pack.den]
      rfl
  | all1 X p ih=>
    simp only [shape,forallShape] at w c
    cases c with
    | cons t rest=>
      change (matrix (e.withSet X t) p (Pack.call [FTy] (shape p).witness w (Pack.one t)) rest).den f ρ=0 ↔ _
      simp only [holds,ih,Env.den_withSet,Pack.den_call,Pack.one,Pack.den]
      rfl

#print axioms term_den
#print axioms matrixExact
end Ground.Elementary.Functional

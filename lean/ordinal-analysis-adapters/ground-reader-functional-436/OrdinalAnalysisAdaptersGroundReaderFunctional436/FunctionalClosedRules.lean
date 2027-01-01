import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalBinders
import OrdinalAnalysisAdaptersGroundReaderFunctional436.FunctionalMatrixMeaning
/-! Actual elementary witness transformations for modus ponens and
universal introduction. A witness is typed term data produced before
the counterexample is supplied; correctness quantifies over every
counterexample value. These combinators do not choose witnesses by
search or use full higher-type recursion. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Ground.Elementary
theorem Values.split_append {xs ys : List Ty} (a : Values xs) (b : Values ys) :
    Values.split xs (a.append b)=(a,b) := by
  induction a with
  | nil=>rfl
  | cons t ts ih=>simp [append,split,ih]
end Ground.Elementary

namespace Ground.Elementary.Functional
open L2Logic.L2

def Env.rename {Γ Δ : List Ty} (e : Env Γ) (r : Ren Γ Δ) : Env Δ :=
  ⟨fun x=>(e.num x).rename r,fun X=>(e.set X).rename r⟩

theorem Env.rename_den {Γ Δ : List Ty} (e : Env Γ) (r : Ren Γ Δ)
    (f : Nat→Nat) (ρ : DEnv Γ) (δ : DEnv Δ)
    (h : ∀ {A} (i : Var Γ A), δ (r i)=ρ i) :
    (e.rename r).den f δ=e.den f ρ := by
  unfold Env.rename Env.den
  congr 1
  · funext x
    exact Term.rename_den r (e.num x) f ρ δ h
  · funext X
    exact Term.rename_den r (e.set X) f ρ δ h

abbrev ClosedCode (p : Form) := (Γ : List Ty)→Env Γ→Pack Γ (shape p).witness

def Realizes {p : Form} (w : ClosedCode p) : Prop :=
  ∀ Γ (e : Env Γ) f (ρ : DEnv Γ) (c : Values (shape p).counter),
    holds (e.den f ρ) p ((w Γ e).den f ρ) c

def mpCode {p q : Form} (major : ClosedCode (.imp p q)) (minor : ClosedCode p) : ClosedCode q :=
  fun Γ e=>
    let a:=shape p
    let b:=shape q
    let fg:=Pack.split (b.witness.map (arrows a.witness)) (major Γ e)
    Pack.call a.witness b.witness fg.1 (minor Γ e)

theorem mpRealizes {p q : Form} {major : ClosedCode (.imp p q)} {minor : ClosedCode p}
    (h : Realizes major) (k : Realizes minor) : Realizes (mpCode major minor) := by
  intro Γ e f ρ c
  let x:=(minor Γ e).den f ρ
  let fg:=Values.split ((shape q).witness.map (arrows (shape p).witness)) ((major Γ e).den f ρ)
  let y:=x.append c
  have m:=h Γ e f ρ y
  change (holds (e.den f ρ) p (Values.split (shape p).witness y).1
      (Values.call ((shape p).witness++(shape q).counter) (shape p).counter fg.2 y) →
    holds (e.den f ρ) q (Values.call (shape p).witness (shape q).witness fg.1
      (Values.split (shape p).witness y).1) (Values.split (shape p).witness y).2) at m
  have ys : Values.split (shape p).witness y=(x,c):=Values.split_append x c
  rw [ys] at m
  have v:=m (k Γ e f ρ _)
  unfold mpCode
  change holds (e.den f ρ) q ((Pack.call (shape p).witness (shape q).witness
    (Pack.split ((shape q).witness.map (arrows (shape p).witness)) (major Γ e)).1
    (minor Γ e)).den f ρ) c
  rw [Pack.den_call]
  have eq:=Pack.den_split ((shape q).witness.map (arrows (shape p).witness)) f ρ (major Γ e)
  have eq1 : (Pack.split ((shape q).witness.map (arrows (shape p).witness)) (major Γ e)).1.den f ρ=fg.1 :=
    congrArg Prod.fst eq
  rw [eq1]
  exact v

def gen0Code (x : Nat) {p : Form} (a : ClosedCode p) : ClosedCode (.all0 x p) :=
  fun Γ e=>
    let e' : Env (.nat::Γ) := (e.rename (fun {_} i=>(Var.there i : Var (.nat::Γ) _))).withNum x (.var .here)
    Pack.abstract [.nat] Γ (a (.nat::Γ) e')

def gen1Code (X : Nat) {p : Form} (a : ClosedCode p) : ClosedCode (.all1 X p) :=
  fun Γ e=>
    let e' : Env (FTy::Γ) := (e.rename (fun {_} i=>(Var.there i : Var (FTy::Γ) _))).withSet X (.var .here)
    Pack.abstract [FTy] Γ (a (FTy::Γ) e')

theorem gen0Realizes (x : Nat) {p : Form} {a : ClosedCode p}
    (h : Realizes a) : Realizes (gen0Code x a) := by
  intro Γ e f ρ c
  cases c with
  | cons n rest=>
    let e' : Env (.nat::Γ) := (e.rename (fun {_} i=>(Var.there i : Var (.nat::Γ) _))).withNum x (.var .here)
    have k:=h (.nat::Γ) e' f (extendD ρ n) rest
    change holds ((e.den f ρ).withNum x n) p
      (Values.call [.nat] (shape p).witness ((Pack.abstract [.nat] Γ (a (.nat::Γ) e')).den f ρ)
      (.cons n .nil)) rest
    have b := Pack.abstract_den [.nat] Γ (a (.nat::Γ) e') f ρ (.cons n .nil)
    rw [b]
    change holds ((e.den f ρ).withNum x n) p ((a (.nat::Γ) e').den f (extendD ρ n)) rest
    have parity : e'.den f (extendD ρ n)=(e.den f ρ).withNum x n := by
      unfold e'
      rw [Env.den_withNum,Env.rename_den]
      · rfl
      · intro A i
        rfl
    rw [← parity]
    exact k

theorem gen1Realizes (X : Nat) {p : Form} {a : ClosedCode p}
    (h : Realizes a) : Realizes (gen1Code X a) := by
  intro Γ e f ρ c
  cases c with
  | cons g rest=>
    let e' : Env (FTy::Γ) := (e.rename (fun {_} i=>(Var.there i : Var (FTy::Γ) _))).withSet X (.var .here)
    have k:=h (FTy::Γ) e' f (extendD ρ g) rest
    change holds ((e.den f ρ).withSet X g) p
      (Values.call [FTy] (shape p).witness ((Pack.abstract [FTy] Γ (a (FTy::Γ) e')).den f ρ)
      (.cons g .nil)) rest
    have b := Pack.abstract_den [FTy] Γ (a (FTy::Γ) e') f ρ (.cons g .nil)
    rw [b]
    change holds ((e.den f ρ).withSet X g) p ((a (FTy::Γ) e').den f (extendD ρ g)) rest
    have parity : e'.den f (extendD ρ g)=(e.den f ρ).withSet X g := by
      unfold e'
      rw [Env.den_withSet,Env.rename_den]
      · rfl
      · intro A i
        rfl
    rw [← parity]
    exact k

#print axioms mpCode
#print axioms mpRealizes
#print axioms gen0Realizes
#print axioms gen1Realizes
end Ground.Elementary.Functional

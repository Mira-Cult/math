import OrdinalAnalysisAdaptersClosedOpeningSpectrum436.ZeroReaderTypes
import ParameterFreeReadersRank.VeblenWitness.ActualQueryTree
import GradedClocks.ArrowFloor.Scripts
namespace ParameterFreeReaders.ZeroReader
open ParameterFreeReaders.Buchholz.ID.Candidates
open Aperture.Graded.ArrowFloor
open ParameterFreeReaders.Stream
open ParameterFreeReaders.VeblenWitness
set_option autoImplicit false
namespace Suspended

def srcTy : STy → SimpleTy
  | .o => .arr .nat .nat
  | .arr a b => .arr (srcTy a) (srcTy b)

def church : ParameterFreeReaders.Term :=
  .lam (.lam (.recur (.var 2) (.var 0) (.lam (.lam (.app (.var 3) (.var 0))))))

def ask : ParameterFreeReaders.Term :=
  .lam (.lam (.app (.lam (.app (.app (.var 2) church) (.num 0))) .draw))

def read : {Γ : List STy} → {a : STy} → Tm Γ a → ParameterFreeReaders.Term
  | _,_,.var v => .var v.index
  | _,_,.lam b => .lam (read b)
  | _,_,.app f x => .app (read f) (read x)
  | _,_,.endView => .lam (.num 0)
  | _,_,.queryView _ => ask

theorem varType {Γ : List STy} {a : STy} (v : Var Γ a) :
    (Γ.map srcTy)[v.index]? = some (srcTy a) := by
  induction v with
  | zero => rfl
  | succ v ih => exact ih

def churchTyped (a : STy) (Γ : List SimpleTy) :
    SimpleTyped (.nat::Γ) church (srcTy (Num a)) :=
  .lam (.lam (.recur (.var rfl) (.var rfl)
    (.lam (.lam (.app (.var rfl) (.var rfl))))))

def askTyped (a : STy) (Γ : List SimpleTy) :
    SimpleTyped Γ ask (srcTy (Q a)) :=
  .lam (.lam (.app (.lam (.app (.app (.var rfl)
    (churchTyped a _)) (.num 0))) .draw))

def readTyped {Γ : List STy} {a : STy} (t : Tm Γ a) :
    SimpleTyped (Γ.map srcTy) (read t) (srcTy a) :=
  match t with
  | .var v => .var (varType v)
  | .lam b => .lam (readTyped b)
  | .app f x => .app (readTyped f) (readTyped x)
  | .endView => .lam (.num 0)
  | .queryView a => askTyped a _

def Rep (op : Op) : (a : STy) → Value → Denote a → Prop
  | .o,v,t => ∀ g q, Apply op g v (.num 0) q (.num 0) (treeEnd t g q)
  | .arr a b,v,f => ∀ x y, Rep op a x y →
      ∀ g q, ∃ w, Apply op g v x q w q ∧ Rep op b w (f y)

def EnvRep (op : Op) : {Γ : List STy} → List Value → Env Γ → Prop
  | [],e,_ => e=[]
  | a::Γ,e,η => ∃ x xs,e=x::xs ∧ Rep op a x η.1 ∧ EnvRep op (Γ:=Γ) xs η.2

theorem varRep {op : Op} {Γ : List STy} {a : STy} (v : Var Γ a)
    {e : List Value} {η : Env Γ} (h : EnvRep op e η) :
    ∃ x,e[v.index]?=some x ∧ Rep op a x (Env.get v η) := by
  induction v generalizing e with
  | zero =>
    obtain ⟨x,xs,rfl,hx,_⟩ := h
    exact ⟨x,rfl,hx⟩
  | succ v ih =>
    obtain ⟨x,xs,rfl,_,h'⟩ := h
    exact ih h'

theorem loopRep {op : Op} (a : STy) {f z : Value} {F : Denote a→Denote a}
    {x : Denote a} (hf : Rep op (.arr a a) f F) (hz : Rep op a z x)
    (n i : Nat) (initial : Value) (e : List Value) (g : Nat→Nat) (q : Nat) :
    ∃ w, Iterate op g (.lam (.lam (.app (.var 3) (.var 0))) (initial::f::e))
      i n z q w q ∧ Rep op a w (iterate F n x) := by
  induction n generalizing i z x with
  | zero => exact ⟨z,.zero,hz⟩
  | succ n ih =>
    obtain ⟨b,hb,hr⟩ := hf z x hz g q
    obtain ⟨w,hw,hwr⟩ := ih hr (i+1)
    exact ⟨w,.succ (.beta .lam) (.beta (.app (.var rfl) (.var rfl) hb)) hw,hwr⟩

theorem churchRep (op : Op) (a : STy) (n : Nat) (e : List Value) :
    Rep op (Num a) (.lam (.lam (.recur (.var 2) (.var 0)
      (.lam (.lam (.app (.var 3) (.var 0)))))) (.num n::e)) (numeralSem a n) := by
  intro f F hf g q
  refine ⟨_,.beta .lam,?_⟩
  intro z x hz g' q'
  obtain ⟨w,hw,hr⟩ := loopRep a hf hz n 0 z (.num n::e) g' q'
  exact ⟨w,.beta (.recur (.var rfl) (.var rfl) .lam hw),hr⟩

theorem askRep (op : Op) (a : STy) (e : List Value) :
    Rep op (Q a) (.lam (.lam (.app (.lam (.app (.app (.var 2) church)
      (.num 0))) .draw)) e) (querySem a) := by
  intro k K hk g q
  refine ⟨_,.beta .lam,?_⟩
  intro g' q'
  obtain ⟨w,hw,hr⟩ := hk _ _ (churchRep op a (g' q') (.num 0::k::e)) g' (q'+1)
  exact .beta (.app .lam .draw (.beta
    (.app (.app (.var rfl) .lam hw) .num (hr g' (q'+1)))))

theorem readRep (op : Op) {Γ : List STy} {a : STy} (t : Tm Γ a)
    {e : List Value} {η : Env Γ} (h : EnvRep op e η) (g : Nat→Nat) (q : Nat) :
    ∃ v,Eval op g (read t) e q v q ∧ Rep op a v (t.eval η) := by
  induction t generalizing e g q with
  | var v =>
    obtain ⟨x,hx,hr⟩:=varRep v h
    exact ⟨x,.var hx,hr⟩
  | lam b ih =>
    refine ⟨_,.lam,?_⟩
    intro x X hx g' q'
    obtain ⟨y,hy,hyr⟩:=ih (η:=(X,η)) (e:=x::e) ⟨x,e,rfl,hx,h⟩ g' q'
    exact ⟨y,.beta hy,hyr⟩
  | app f x ihf ihx =>
    obtain ⟨v,hv,hvr⟩:=ihf h g q
    obtain ⟨w,hw,hwr⟩:=ihx h g q
    obtain ⟨z,hz,hzr⟩:=hvr w _ hwr g q
    exact ⟨z,.app hv hw hz,hzr⟩
  | endView =>
    exact ⟨_,.lam,fun _ _=>.beta .num⟩
  | queryView a =>
    exact ⟨_,.lam,askRep op a e⟩


end Suspended
end ParameterFreeReaders.ZeroReader

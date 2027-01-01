import ApertureTierOracle
import InfinitaryTyped.Bound
set_option autoImplicit false
set_option warningAsError true
set_option linter.unusedTactic false
set_option maxHeartbeats 10000000
namespace SelectedArithmetic
open Aperture
open Aperture.InfinitaryTyped
abbrev STy := Aperture.Tier.Ty
abbrev Check := Aperture.Tier.Native.Ask.Check
def V : STy → Ty
 | .arr a b => .arr (V a) (.arr (.arr (V b) .o) .o)
 | _ => .o
abbrev K (a : STy) : Ty := .arr (V a) .o
abbrev C (a : STy) : Ty := .arr (K a) .o
abbrev VCtx (Γ : List STy) := Γ.map V
abbrev Val {Γ : List Ty} (a:STy) := Term Γ (V a)
abbrev Comp {Γ : List Ty} (a:STy) := Term Γ (C a)

def lookup {Γ : List STy}{i : Nat}{a : STy} (h:Γ[i]?=some a):Var (VCtx Γ) (V a) := by
 induction Γ generalizing i with
 | nil=>simp at h
 | cons b Γ ih=>
   cases i with
   | zero=>
     simp only [List.getElem?_cons_zero,Option.some.injEq] at h
     subst a
     exact .zero
   | succ i=>exact .succ (ih (by simpa using h))
def pureT {Γ a}(x : @Val Γ a):@Comp Γ a :=
 .lam (.app (.var .zero) x.weaken)
def bindT {Γ a b}(m : @Comp Γ a)(k : @Comp (V a::Γ) b):@Comp Γ b :=
 .lam (.app m.weaken (.lam (.app (k.rename (Ren.lift (fun x=>.succ x))) (.var (.succ .zero)))))
def choiceT {Γ a}(f : Nat→@Comp Γ a):@Comp Γ a :=
 .lam (.node fun n=>.app (f n).weaken (.var .zero))
def waitT {Γ:List Ty}:Nat→Term Γ .o→Term Γ .o
 | 0,t=>t
 | n+1,t=>.node fun _=>waitT n t
def delayT {Γ a}(n:Nat)(t : @Comp Γ a):@Comp Γ a :=
 .lam (waitT n (.app t.weaken (.var .zero)))

def iterT {Γ a}(z : @Val Γ a)(h : @Val Γ (.arr .ground (.arr a a))):Nat→@Comp Γ a
 | 0 => pureT z
 | n+1 => bindT (iterT z h n)
     (bindT (Term.app h.weaken .leaf) (.app (.var .zero) (.var (.succ .zero))))
def oracleT {Γ : List Ty}:@Val Γ (.arr .ground .ground) :=
 .lam (choiceT fun n=>delayT n (pureT (a:=.ground) .leaf))

def finalT {Γ : List Ty}:Term Γ (K .ground) :=
 .lam (.node fun n=>waitT n .leaf)

def simpleOnly {g Γ m a} : Check g Γ m a→Bool
 | .lam h=>simpleOnly h
 | .bind a b=>simpleOnly a && simpleOnly b
 | .gen .. | .spec ..=>false
 | _=>true

noncomputable def compile {g Γ m a}(d:Check g Γ m a)(simple:simpleOnly d=true):@Comp (VCtx Γ) a := by
  induction d with
  | ret h=> exact pureT (.var (lookup h))
  | zero=> exact pureT .leaf
  | succ _=> exact pureT .leaf
  | lam h ih=>
    exact pureT (.lam (ih simple))
  | call f a=>exact .app (.var (lookup f)) (.var (lookup a))
  | bind d1 d2 ih jh=>
    have hs:(simpleOnly d1=true) ∧ (simpleOnly d2=true) := by simpa [simpleOnly,Bool.and_eq_true] using simple
    exact bindT (ih hs.1) (jh hs.2)
  | recN z h n=>exact choiceT (iterT (.var (lookup z)) (.var (lookup h)))
  | gen _ _=>simp [simpleOnly] at simple
  | spec _ _ _ _=>simp [simpleOnly] at simple

noncomputable def closedT (w : Aperture.Tier.Native.Ask.Source 0)(hs:simpleOnly w.typed=true):Term [] .o :=
 .app (.app (.lam (compile w.typed hs)) oracleT) finalT

#print axioms compile
end SelectedArithmetic

import GradedClocks.Internal.ApertureTierKappa
import GradedClocks.Realization.ParametricBuild

/-! The outside port is used both at the terminal and at a numerical
request. Preserve both uses through every binder and close the build
proof by induction on the given typing derivation. -/
namespace Aperture.Graded.Live
open Aperture.Graded.Raw
open Aperture.Graded.Realize (Demand At Arr All Closed Wraps Maps Cast Saved Payload Slot)
open Aperture.Tier (Ty Obj Rename lift under bump rename lower raised localCut operand argOperand inst)
open Aperture.Tier.Factor (Cut)
open Aperture.Tier.Scan (ht)

variable {g d i R j k c z : Nat} {b : Body g d} {m n : Link} {a u v : Ty}
  {A B C D : Demand g d} {G H L : Store g d} {S T U : View g d k}
open Aperture.Pure (extend)
open Aperture.Tier (Deriv)
open Aperture.Tier.Factor (P erase run beta factor kappa mark)
open Aperture.Tier.Scan (Req height)
open Aperture.Graded.Realize (Builds Num Ground Admin gate atomWrap selfWrap terminal
  variableOK lamOK feedOK genOK Root Shows)
variable {Γ : List Ty} {ρ : Pure.Env} {l : List (Value g d)} {r : Nat → Nat}
  {t : Pure.T} {f : P}

def AskAt (b : Body g d) (G : Store g d) (y : Value g d) :=
  ∀ n x, Arr b (Num b) (interp b .ground G) n x →
    Admin b x (.call y) (interp b .ground G (.q n))

theorem numDuo (m : Link) : Duo m 3 (Num b) (Num b) := by
  first | (apply ParametricLive.numDuo (b:=ParametricRealize.rawModeRuntime b) <;> assumption) | (apply ParametricLive.numDuo <;> assumption)

theorem askMap (key : Key m 0 G.root H.root) (le : 5 ≤ d)
    {y : Value g d} (p : AskAt b G y) :
    AskAt b H (.guard d m false y) := by
  first | (apply ParametricLive.askMap (b:=ParametricRealize.rawModeRuntime b) <;> assumption) | (apply ParametricLive.askMap <;> assumption)

theorem askWrap (le : 5 ≤ d) {y : Value g d} (g : AskAt b G y) :
    AskAt b G (wrap d y) := by
  first | (apply ParametricLive.askWrap (b:=ParametricRealize.rawModeRuntime b) <;> assumption) | (apply ParametricLive.askWrap <;> assumption)

abbrev Outside (b : Body g d) (G : Store g d) (l : List (Value g d)) (i : Nat) : Prop :=
  ParametricLive.Outside (ParametricRealize.rawModeRuntime b) G l i

namespace Outside
abbrev mk {g d : Nat} {b : Body g d} := @ParametricLive.Outside.mk (Body g d) g d (ParametricRealize.rawModeRuntime b)
abbrev live {g d : Nat} {b : Body g d} {G : Store g d} {l : List (Value g d)} {i : Nat} (s : Outside b G l i) := ParametricLive.Outside.live s
noncomputable abbrev rec {g d : Nat} {b : Body g d} := @ParametricLive.Outside.rec (Body g d) g d (ParametricRealize.rawModeRuntime b)
noncomputable abbrev recOn {g d : Nat} {b : Body g d} := @ParametricLive.Outside.recOn (Body g d) g d (ParametricRealize.rawModeRuntime b)
noncomputable abbrev casesOn {g d : Nat} {b : Body g d} := @ParametricLive.Outside.casesOn (Body g d) g d (ParametricRealize.rawModeRuntime b)
end Outside

theorem Outside.next {m : Nat} (v : Key (.shift 1) 0 G.root H.root) (le : 5 ≤ d) (h : Outside b G l m) :
    Outside b H (Realize.raised d l) m := by
  first | (apply ParametricLive.Outside.next (b:=ParametricRealize.rawModeRuntime b) <;> assumption) | (apply ParametricLive.Outside.next <;> assumption)

theorem Outside.begin (b : Body g d) (G : Store g d) (e : G.root = 0) (le : 5 ≤ d) :
    Outside b G [wrap d .dot] 0 := by
  first | (apply ParametricLive.Outside.begin (b:=ParametricRealize.rawModeRuntime b) <;> assumption) | (apply ParametricLive.Outside.begin <;> assumption)

theorem emitQ (le : 5 ≤ d) (h : Outside b G l i)
    {p : Prog g} {m : Pure.T} (g : Builds b l p (Arr b (Num b) (interp b .ground G) m)) :
    Builds b l (.feed (.var i) p) (interp b .ground G (.q m)) := by
  apply Realize.buildsFromMode (mode:=.feed (.var i) (Realize.modeOfRaw p))
  · exact ParametricLive.emitQ le h (Realize.buildsToMode g (Realize.modeOfRawRaw p))
  · simp [ParametricRealize.ModeProg.raw]

theorem numeral (G : Store g d) : interp b Tier.N G = Num b := by
  first | (apply ParametricLive.numeral (b:=ParametricRealize.rawModeRuntime b) <;> assumption) | (apply ParametricLive.numeral <;> assumption)

theorem Outside.bind (h : Outside b G l i) (v : Value g d) : Outside b G (v::l) (i+1) := by
  first | (apply ParametricLive.Outside.bind (b:=ParametricRealize.rawModeRuntime b) <;> assumption) | (apply ParametricLive.Outside.bind <;> assumption)

theorem Outside.gen (h : Outside b G l i) (le : 5 ≤ d) (s : Valid 0 G)
    (k : Nat) (Y : ObjAt g d k) : Outside b (plus G k Y) (Realize.raised d l) i := by
  first | (apply ParametricLive.Outside.gen (b:=ParametricRealize.rawModeRuntime b) <;> assumption) | (apply ParametricLive.Outside.gen <;> assumption)

def Fits (b : Body g d) (G : Store g d) (Γ : List Ty) (ρ : Pure.Env)
    (l : List (Value g d)) (r : Nat → Nat) :=
  ∀ {i : Nat} {u : Ty}, Γ[i]? = some u → ht u ≤ d →
    ∃ y, l[r i]? = some y ∧ interp b u G (ρ i) y

theorem Fits.bind (h : Fits b G Γ ρ l r) {v} (e : interp b u G t v) :
    Fits b G (u::Γ) (extend t ρ) (v::l) (Pure.liftRen r) := by
  first | (apply ParametricLive.Fits.bind (b:=ParametricRealize.rawModeRuntime b) <;> assumption) | (apply ParametricLive.Fits.bind <;> assumption)

theorem Fits.gen (h : Fits b G Γ ρ l r) (s : Valid 0 G) (k : Nat) (Y : ObjAt g d k) :
    Fits b (plus G k Y) (Γ.map (rename (bump k))) ρ (Realize.raised d l) r := by
  first | (apply ParametricLive.Fits.gen (b:=ParametricRealize.rawModeRuntime b) <;> assumption) | (apply ParametricLive.Fits.gen <;> assumption)

def specP (j : Nat) (a u : Ty) (f : P) :=
  P.app (kappa j a u false) (.seal f (mark j 0 u))

theorem buildSpec (s : Valid 0 G) (le : 3*R+6 ≤ d) (q : Req R j 0 a u)
    (ok : (specP j a u f).color ≤ g)
    (h : ∀ e, Builds b l (erase r i f e) (interp b (.all j u) G (run ρ f))) :
    Builds b l (erase r i (specP j a u f) ok) (interp b (inst j 0 a u) G (run ρ (specP j a u f))) := by
  exact Realize.buildsFromMode
    (ParametricLive.buildSpec (b:=ParametricRealize.rawModeRuntime b) s le q ok
      (fun e=>Realize.buildsToMode (h e) (ParametricRealize.modeEraseRaw f r i e)))
    (ParametricRealize.modeEraseRaw _ r i ok)

/-- Unused entries need not be short. A read supplies its own height bound. -/
theorem runOpen (e : Deriv Γ t u) (width : 3*R+6 ≤ d) (small : height e ≤ R)
    (s : Valid 0 G) (h : Fits b G Γ ρ l r) (out : Outside b G l i) :
    ∀ ok, Builds b l (erase r i (factor e) ok) (interp b u G (run ρ (factor e))) := by
  intro ok
  exact Realize.buildsFromMode
    (ParametricLive.runOpen (b:=ParametricRealize.rawModeRuntime b) e width small s h out ok)
    (ParametricRealize.modeEraseRaw _ r i ok)

def seed (b : Body g d) : Store g d :=
  let X : Realize.Slot g d := ⟨Payload b,Realize.payloadClosed⟩
  ⟨0,fun k _ => atRole k 0 (match k with | 0 => X | _+1 => fun _ => X)⟩

theorem seedValid (b : Body g d) : Valid 0 (seed b) := by
  first | (apply ParametricLive.seedValid (b:=ParametricRealize.rawModeRuntime b) <;> assumption) | (apply ParametricLive.seedValid <;> assumption)

theorem closed (e : Deriv [] t .ground) (width : 3*height e+6 ≤ d)
    (b : Body (Tier.Factor.used e) d) (eq : b.p = Tier.Factor.program e) :
    Root b (Tier.Factor.label (factor e)) := by
  unfold Root
  rw [eq]
  exact Realize.buildsFromMode
    (ParametricLive.closed e width (ParametricRealize.rawModeRuntime b) (Tier.Factor.factorColor e))
    (ParametricRealize.modeEraseRaw _ id 0 _)

end Aperture.Graded.Live

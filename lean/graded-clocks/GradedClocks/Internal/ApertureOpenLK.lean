import GradedClocks.Internal.ApertureWitnessAnalysis

/-! Open LK programs with addressed ports for every occurrence.
An ambient frame and its semantics are fixed through structural and
propositional rules; quantifier rules must still change the frame. -/
namespace Aperture.Bridge.OpenLK
open Pure.Oracle Descent
open Aperture.Pure (extend)
open Arith (N)
open Counter (Comp Arr)
open Syntax (Proper)
open Positive (fn jt andT Both J PRel)
open Z3Source

abbrev disT (a b : Proper) := fn (fn a N) (fn (fn b N) N)
def EitherP (g : Stream) (R A B : PRel) := Arr g (Arr g A R) (Arr g (Arr g B R) R)

structure Language where
  World : Type
  home : List Proper
  available : World → Stream → PRel → Pure.Oracle.Env → Prop
  inner : Fm → Proper
  atom : World → Stream → PRel → Fm → PRel

def Language.ty (m : Language) : Fm → Proper
  | .bot => N
  | .neg a => fn (m.ty a) N
  | .imp a b => fn (m.ty a) (m.ty b)
  | .and a b => andT (m.ty a) (m.ty b)
  | .or a b => disT (m.ty a) (m.ty b)
  | a => m.inner a
def Language.sem (m : Language) (w : m.World) (g : Stream) (R : PRel) : Fm → PRel
  | .bot => R
  | .neg a => Arr g (m.sem w g R a) R
  | .imp a b => Arr g (m.sem w g R a) (m.sem w g R b)
  | .and a b => Both g R (m.sem w g R a) (m.sem w g R b)
  | .or a b => EitherP g R (m.sem w g R a) (m.sem w g R b)
  | a => m.atom w g R a

abbrev Language.dual (m : Language) (a : Fm) := fn (m.ty a) N
abbrev Language.neg (m : Language) (w : m.World) (g : Stream) (R : PRel) (a : Fm) :=
  Arr g (m.sem w g R a) R

inductive Ports (Γ : List Proper) (t : Fm → Proper) : List Fm → Type
  | nil : Ports Γ t []
  | add {a as} (i : Nat) (h : Γ[i]? = some (t a)) (rest : Ports Γ t as) : Ports Γ t (a::as)

namespace Ports
variable {Γ : List Proper} {t : Fm → Proper} {L : List Fm} {a : Fm}
  {s : Fm → PRel} {ρ : Pure.Oracle.Env}

def valid (s : Fm → PRel) (ρ : Pure.Oracle.Env) : {L : List Fm} → Ports Γ t L → Prop
  | _, .nil => True
  | _, .add (a := a) i _ rest => s a (ρ i) ∧ valid s ρ rest

def top : Ports Γ t (a::L) → Nat
  | .add i _ _ => i
def tail : Ports Γ t (a::L) → Ports Γ t L
  | .add _ _ r => r
theorem typed (x : Ports Γ t (a::L)) : Γ[x.top]? = some (t a) := by
  cases x with | add _ h _ => exact h
theorem good {x : Ports Γ t (a::L)} (h : valid s ρ x) : s a (ρ x.top) := by
  cases x; exact h.1
theorem rest {x : Ports Γ t (a::L)} (h : valid s ρ x) : valid s ρ x.tail := by
  cases x; exact h.2

def up (u : Proper) : {L : List Fm} → Ports Γ t L → Ports (u::Γ) t L
  | _, .nil => .nil
  | _, .add i h rest => .add (i+1) h (up u rest)
theorem later {x : Ports Γ t L} (h : valid s ρ x) (u : Proper) (y : Data) :
    valid s (extend y ρ) (x.up u) := by
  induction x with
  | nil => trivial
  | add i h' r ih => exact ⟨h.1,ih h.2⟩

end Ports

variable {m : Language} {w : m.World} {g : Stream} {R : PRel} {ρ : Pure.Oracle.Env}
  {L K : List Fm} {a b : Fm}

/-- Old object slots may be distributed throughout the live frame.
Aliasing is allowed. In particular an eigenvariable can be put at the
top without moving the caller's old continuation closures. -/
structure Frame (m : Language) where
  types : List Proper
  loc : Nat → Nat
  valid : ∀ {i a}, m.home[i]? = some a → types[loc i]? = some a

def Frame.start (m : Language) : Frame m := ⟨m.home,id,fun h => h⟩

def Frame.push (a : Proper) (Δ : Frame m) : Frame m :=
  ⟨a::Δ.types,fun i => Δ.loc i + 1,fun h => Δ.valid h⟩

local infixr:67 " +: " => Frame.push

abbrev Ls (m : Language) (Δ : Frame m) := Ports Δ.types m.ty
abbrev Rs (m : Language) (Δ : Frame m) := Ports Δ.types m.dual

def Ready (m : Language) (w : m.World) (g : Stream) (R : PRel)
    (Δ : Frame m) (ρ : Pure.Oracle.Env) :=
  m.available w g R (fun i => ρ (Δ.loc i))

theorem pushReady {Δ : Frame m} (ok : Ready m w g R Δ ρ) (a : Proper) (x : Data) :
    Ready m w g R (a +: Δ) (extend x ρ) := ok

structure Proof (m : Language) (L K : List Fm) where
  term : ∀ Δ, Ls m Δ L → Rs m Δ K → E
  typed : ∀ Δ l k, Check Δ.types (term Δ l k) N
  sound : ∀ Δ l k g R w ρ, Ready m w g R Δ ρ →
    Ports.valid (m.sem w g R) ρ l → Ports.valid (m.neg w g R) ρ k →
    Comp g R (.run (term Δ l k) ρ)

structure Stable (m : Language) (a : Fm) where
  term : Frame m → E
  typed : ∀ Δ, Check Δ.types (term Δ) (fn (jt (m.ty a)) (m.ty a))
  sound : ∀ Δ g R w ρ, Ready m w g R Δ ρ →
    Comp g (Arr g (J g R (m.sem w g R a)) (m.sem w g R a)) (.run (term Δ) ρ)

def ident (m : Language) (a : Fm) : Proof m [a] [a] where
  term := fun _ l k => .call k.top l.top
  typed := fun _ l k => .call k.typed l.typed
  sound := by
    intro Δ l k g R w ρ _ hl hk
    obtain ⟨y,hy,ok⟩ := Ports.good hk _ (Ports.good hl)
    exact ⟨y,.call hy,ok⟩

def bottom (m : Language) : Proof m [.bot] [] where
  term := fun _ l _ => .ret l.top
  typed := fun _ l _ => .ret l.typed
  sound := fun _ _ _ _ _ _ _ _ hl _ => ⟨_,.ret,Ports.good hl⟩

def wkL (a : Fm) (d : Proof m L K) : Proof m (a::L) K where
  term := fun Δ l k => d.term Δ l.tail k
  typed := fun Δ l k => d.typed Δ l.tail k
  sound := fun Δ l k g R w ρ ok hl hk => d.sound Δ l.tail k g R w ρ ok (Ports.rest hl) hk

def wkR (a : Fm) (d : Proof m L K) : Proof m L (a::K) where
  term := fun Δ l k => d.term Δ l k.tail
  typed := fun Δ l k => d.typed Δ l k.tail
  sound := fun Δ l k g R w ρ ok hl hk => d.sound Δ l k.tail g R w ρ ok hl (Ports.rest hk)

def ctrL (d : Proof m (a::a::L) K) : Proof m (a::L) K where
  term := fun Δ l k => d.term Δ (.add l.top l.typed l) k
  typed := fun Δ l k => d.typed Δ (.add l.top l.typed l) k
  sound := fun Δ l k g R w ρ ok hl hk =>
    d.sound Δ (.add l.top l.typed l) k g R w ρ ok ⟨Ports.good hl,hl⟩ hk

def ctrR (d : Proof m L (a::a::K)) : Proof m L (a::K) where
  term := fun Δ l k => d.term Δ l (.add k.top k.typed k)
  typed := fun Δ l k => d.typed Δ l (.add k.top k.typed k)
  sound := fun Δ l k g R w ρ ok hl hk =>
    d.sound Δ l (.add k.top k.typed k) g R w ρ ok hl ⟨Ports.good hk,hk⟩

end Aperture.Bridge.OpenLK

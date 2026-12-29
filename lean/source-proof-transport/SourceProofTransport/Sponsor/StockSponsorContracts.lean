import SourceProofTransport.Sponsor.StockSponsorMount
import SourceProofTransport.Lazy.StockLazyUnifiedCallerD
import SourceProofTransport.Lazy.StockLazyUnifiedScopeCapture

/-!
**Search terms** · inherited source port | polymorphic price |
varying intersection | lexical closure | two continuations |
caller-selected D | type erasure

A contract describes immutable values. Its elimination requires the
application constructor of a bill. The argument is selected at the use,
so even a repeated use with the very same argument must pay separately.
-/

set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor
open RichGentzen RichGentzen.Signed StockIndexedCutTree
open StockTheoryLeafEnvelope (Root)
open StockLazyShellLocal (Handle Leaf)
open StockLazyUnifiedFront
open StockLazyUnifiedCommand (Instr Cmd readyHead codeTransport)
open StockLazyUnifiedCell (Cell Env Kont)
open StockLazyLogicalPlan (routeIndices)
open StockIndexedCutTree.Full (ILine)

variable {R : Root} {k : Nat} {C F D : Frame}

open StockLazyUnifiedFront.ScopeCredit
open ScopedSem (Algebra Objects Stack eval visible padding selectedD)
open RichGentzen.Internal (Typed opened room)

abbrev Test := V → Prop
abbrev Scope := Objects Test

def N (X : Test) : Test := fun f => ∀ x, X x → Funded (.apply f x)
def P (X : Test) : Test := N (N X)
def ground : Test := fun v => v = .unit
def product (X Y : Test) : Test := fun v =>
  ∃ l r, v = .pair l r ∧ P X l ∧ P Y r
def intersect (k s : Nat) (G : ScopedSem.D Test s → Test) : Test :=
  fun f => ∀ d, OK k [] (ScopedSem.tag s d) (.obj s) → P (G d) f

def algebra (k : Nat) : Algebra Test where
  bot := ground
  eq := fun _ _ => ground
  not := N
  and := product
  all := intersect k
  atom := fun _ _ => ground

def port (k : Nat) (ρ : Scope) (a : E) : Test := (eval (algebra k) ρ padding a).2
def signed (k : Nat) (ρ : Scope) : Signed → Test
  | .pos a => P (port k ρ a)
  | .neg a => N (port k ρ a)

def stop : V := .fn .stop [.unit]
def out (x : V) : V := .fn send [x]
def first (x : V) : V := .fn take [x]
def select (p : V) : V := .fn selectBody [p]
def pass (p q : V) : V := .fn passLine [p,q]

variable {X Y : Test} {p q v : V} {g : Store} {c : Plan}

theorem stopN (X : Test) : N X stop :=
  fun _ _ => Funded.fn Funded.zero

theorem outP (h : X v) : P X (out v) :=
  fun _ ok => Funded.fn (ok v h)

theorem firstP (h : P X p) : P X (first p) :=
  fun q ok => Funded.fn (h q ok)

theorem denyN (h : P (N X) p) : N X (.fn denyOut [p]) :=
  fun _ ok => Funded.fn (h _ (firstP (outP ok)))

theorem affirmP (h : N (N X) q) : P X (.fn affirmOut [q]) :=
  fun _ ok => Funded.fn (Funded.fn (h _ ok))

theorem selectP {s : Nat} {G : ScopedSem.D Test s → Test}
    (h : P (intersect k s G) p) (d : ScopedSem.D Test s)
    (ht : OK k [] (ScopedSem.tag s d) (.obj s)) : P (G d) (select p) :=
  fun q ok => Funded.fn (h (.fn send [q]) (fun _ hf => Funded.fn (hf d ht q ok)))

theorem pairP (l : P X p) (r : P Y q) : P (product X Y) (out (.pair p q)) :=
  outP ⟨_,_,rfl,l,r⟩

theorem splitN (cost : ∀ l r, P X l → P Y r → Funded (c.fill (l :: r :: g))) :
    N (product X Y) (.fn (.split c) g) := by
  rintro _ ⟨l,r,rfl,hl,hr⟩
  exact Funded.fn (p:=.split c) (g:=g) (x:=.pair l r) (cost l r hl hr)

theorem passN (u : P ground p) (w : N ground q) : N ground (pass p q) :=
  fun _ _ => Funded.fn (u q w)

theorem useN (h : N ground q) : N ground (.fn useLine [q]) :=
  fun _ _ => Funded.fn (outP (X:=ground) (v:=.unit) rfl q h)

/-- This interface is indexed by the complete semantic witness.
In particular the erased body need not have a fixed result carrier. -/
abbrev matrix (k : Nat) (ρ : Scope) (s : Nat) (a : E) (d : ScopedSem.D Test s) :=
  (eval (algebra k) ρ (ScopedSem.push ⟨s,d⟩ padding) a).2

theorem port_all (k s : Nat) (ρ : Scope) (a : E) :
    port k ρ (.all s a) = intersect k s (matrix k ρ s a) := rfl

theorem select_actual {ρ : Scope} {s : Nat} {a t : E} (sorts : Typed k (visible ρ))
    (ha : OK k [s] a .fm) (ht : OK k [] t (.obj s)) (h : P (port k ρ (.all s a)) p) :
    let packet := selectedD (M:=algebra k) (σ:=padding) sorts ht
    port k ρ (E.plug t 0 a) = matrix k ρ s a packet.value ∧
      P (port k ρ (E.plug t 0 a)) (select p) := by
  intro packet
  have he : port k ρ (E.plug t 0 a) = matrix k ρ s a packet.value := by
    unfold port matrix
    rw [ScopedSem.instanceAt sorts ha ht,packet.selected]
  rw [he,port_all] at *
  exact ⟨rfl,selectP h _ packet.typedValueTag⟩

/-- The two actual object denotations of this matrix impose different
contracts. Universal elimination needs an indexed rule. -/
theorem varies (k : Nat) (ρ : Scope) :
    let b := E.ap (.slot 0) .zero
    let den (a : E) := ScopedSem.proj (algebra k) 1
      (eval (algebra k) ρ padding (.abs 0 a)).1
    matrix k ρ 1 b (den .bot) ≠ matrix k ρ 1 b (den (.conj .bot .bot)) := by
  intro b den
  change ground ≠ product ground ground
  intro e
  have h : ground .unit := rfl
  rw [e] at h
  obtain ⟨_,_,bad,_⟩ := h
  contradiction

#print axioms select_actual
#print axioms varies

end StockSponsor

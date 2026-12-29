import OperationalController.Physical.InputCore
import PaidScripts.Script
/-! Transfer from actual scripts to all-stream execution certificates.
Local conservation applies to every constructor, not selected histories.
Coverage of every primitive physical step remains a compiler obligation. -/
set_option autoImplicit false
namespace StockSponsor.Live.Gentzen
open Aperture.Descent (Stream)
namespace Physical
variable {g : Nat} {E A : Type}

structure Meter (g : Nat) (E : Type) where
  balance : Mark g → Nat
  credit : E → Nat
  charge : E → Nat

def Meter.localPaid (m : Meter g E) (e : Entry g E) : Prop :=
  m.balance e.src + m.credit e.action =
    m.charge e.action + m.balance e.dst

def credits (m : Meter g E) (l : List (Entry g E)) : Nat :=
  (l.map fun e => m.credit e.action).sum

def charges (m : Meter g E) (l : List (Entry g E)) : Nat :=
  (l.map fun e => m.charge e.action).sum

def Certified (m : Meter g E) (finish : A → Prop) :
    {a : Mark g} → Script g E A a → Prop
  | _, .stop r => finish r
  | a, @Script.tick _ _ _ _ b e _ next =>
      m.localPaid ⟨a,e,none,b⟩ ∧ Certified m finish (next ())
  | a, .ask s e b _ next =>
      ∀ n, m.localPaid ⟨a,e n,some (s,n),b n⟩ ∧ Certified m finish (next n)

theorem Certified.run {a : Mark g} {s : Script g E A a}
    {m : Meter g E} {finish : A → Prop}
    (h : Certified m finish s) (o : Stream) :
    finish (s.result o) ∧
    (∀ e ∈ s.history o, m.localPaid e) ∧
    m.balance a + credits m (s.history o) =
      charges m (s.history o) + m.balance (s.terminal o) := by
  induction s with
  | stop r =>
    exact ⟨h, by simp [Script.history], by simp [credits,charges,Script.history,Script.terminal]⟩
  | @tick a b e lower next ih =>
    obtain ⟨hp,hn⟩ := h
    obtain ⟨hf,he,hc⟩ := ih () hn
    refine ⟨hf,?_,?_⟩
    · intro t ht
      simp only [Script.history,List.mem_cons] at ht
      rcases ht with rfl|ht
      · exact hp
      · exact he _ ht
    · simp only [Script.history,Script.terminal,credits,charges,List.map_cons,List.sum_cons] at *
      unfold Meter.localPaid at hp
      dsimp at hp
      omega
  | @ask a site e target lower next ih =>
    obtain ⟨hp,hn⟩ := h (o site)
    obtain ⟨hf,he,hc⟩ := ih (o site) hn
    refine ⟨hf,?_,?_⟩
    · intro t ht
      simp only [Script.history,List.mem_cons] at ht
      rcases ht with rfl|ht
      · exact hp
      · exact he _ ht
    · simp only [Script.history,Script.terminal,credits,charges,List.map_cons,List.sum_cons] at *
      unfold Meter.localPaid at hp
      dsimp at hp
      omega

def physicalSteps (o : Stream) : {a : Mark g} → Script g E A a → Nat
  | _, .stop _ => 0
  | _, .tick _ _ next => 1 + physicalSteps o (next ())
  | _, .ask site _ _ _ next => 1 + physicalSteps o (next (o site))

def readSteps (o : Stream) : {a : Mark g} → Script g E A a → Nat
  | _, .stop _ => 0
  | _, .tick _ _ next => readSteps o (next ())
  | _, .ask site _ _ _ next => 1 + readSteps o (next (o site))

theorem physical_exact {a : Mark g} (s : Script g E A a) (o : Stream) :
    physicalSteps o s = (s.history o).length := by
  induction s with
  | stop => rfl
  | tick _ _ next ih => simp [physicalSteps,Script.history,ih,Nat.add_comm]
  | ask _ _ _ _ next ih => simp [physicalSteps,Script.history,ih,Nat.add_comm]

theorem reads_exact {a : Mark g} (s : Script g E A a) (o : Stream) :
    readSteps o s = ((s.history o).filter fun e => e.reply.isSome).length := by
  induction s with
  | stop => rfl
  | tick _ _ next ih => simp [readSteps,Script.history,ih]
  | ask _ _ _ _ next ih => simp [readSteps,Script.history,ih,Nat.add_comm]

structure Compiled {k : Nat} (i : Input k) (E : Type) where
  initial : Mark (k-2)
  code : Script (k-2) E RichGentzen.Tree initial
  meter : Meter (k-2) E
  certified : Certified meter (fun p => p.audit k i.goal = true) code
  unitCharge : ∀ e, meter.charge e = 1

theorem Compiled.allStreams {k : Nat} {i : Input k} (p : Compiled i E) (o : Stream) :
    (p.code.result o).audit k i.goal = true ∧
    Script.Paid o p.initial (p.code.history o) (p.code.terminal o) ∧
    p.meter.balance p.initial + credits p.meter (p.code.history o) =
      physicalSteps o p.code + p.meter.balance (p.code.terminal o) := by
  obtain ⟨h,_,l⟩ := p.certified.run o
  have q : ∀ w : List (Entry (k-2) E), charges p.meter w = w.length := by
    intro w
    induction w with
    | nil => rfl
    | cons e w ih => simp [charges,p.unitCharge,← ih,Nat.add_comm]
  rw [q,← physical_exact] at l
  exact ⟨h,p.code.paid o,l⟩

#print axioms Certified.run
#print axioms physical_exact
#print axioms reads_exact
#print axioms Compiled.allStreams
end Physical
end StockSponsor.Live.Gentzen

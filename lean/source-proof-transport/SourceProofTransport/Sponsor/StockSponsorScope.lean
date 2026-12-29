import SourceProofTransport.Sponsor.StockSponsorContracts
import GuardedSequentEditor.Draft.Typed

/-!
**Search terms** · ordered occurrences | repeated slots | lexical
environment | nominal support | eigenvariable | instantiation contract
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

variable {ρ : Scope} {g : Store} {u : V} {a : E} {s n : Nat}
  {m : Signed} {r : Role}

structure Fits (k : Nat) (ρ : Scope) (F : Frame) (g : Store) : Prop where
  read : ∀ {r m}, (h : Read F r m) → signed k ρ m (get g h.slot)

theorem Fits.cons (w : Fits k ρ F g) (h : signed k ρ m u) :
    Fits k ρ (⟨r,m⟩ :: F) (u :: g) := by
  constructor
  rintro l t ⟨i,hit⟩
  cases i with
  | zero =>
    have e : (⟨r,m⟩ : Row) = ⟨l,t⟩ := Option.some.inj hit
    obtain ⟨rfl,rfl⟩ := Row.mk.inj e
    exact h
  | succ j => exact w.read (r:=l) (m:=t) ⟨j,hit⟩

theorem Fits.pull (w : Fits k ρ F g) (f : ThinMap F D) :
    Fits k ρ D ((routeIndices f).map (get g)) := by
  constructor
  intro l a h
  have e : get ((routeIndices f).map (get g)) h.slot = get g (reindexRead f h).slot := by
    unfold get
    rw [List.getElem?_map,reindexed_slot f h]
    rfl
  rw [e]
  exact w.read (reindexRead f h)

theorem oldEval (ρ : Scope) (k : Nat) (d : ScopedSem.D Test s) (ha : a.roof ≤ n) :
    port k (scopedOverride ρ s n d) a = port k ρ a := by
  unfold port
  apply congrArg Prod.snd
  apply ScopedSem.eval_agrees_on_support
  intro l i present
  have age : i < n := Nat.lt_of_lt_of_le (ScopedSem.roof_support present) ha
  have distinct : (s,n) ≠ (l,i) := fun e => Nat.ne_of_gt age (congrArg Prod.snd e)
  simp [scopedOverride,distinct]

theorem oldSigned (k : Nat) (ρ : Scope) {B : Br} (mem : m ∈ B)
    (hf : bound B ≤ n) (d : ScopedSem.D Test s) :
    signed k (scopedOverride ρ s n d) m = signed k ρ m := by
  have age := Nat.le_trans (Full.Graft.Env.Alpha.roof_of_mem mem) hf
  cases m <;> simp only [Full.Graft.Env.Alpha.signRoof] at age <;>
    simp only [signed,oldEval ρ k d age]

theorem Fits.inheritScope (w : Fits k ρ F g)
    (hf : bound (bracket F) ≤ n) (d : ScopedSem.D Test s) :
    Fits k (scopedOverride ρ s n d) F g := by
  constructor
  intro l a h
  rw [oldSigned k ρ h.mem hf d]
  exact w.read h

def Safe (k : Nat) (F : Frame) (b : Plan) : Prop :=
  typed k (bracket F) → ∀ (ρ : Scope), Typed k (visible ρ) →
    ∀ g, Fits k ρ F g → Funded (b.fill g)



/-- The family itself supplies a contract for *every* full admissible
parameter, using its own old capture. Only the new slot changes. -/
theorem oldFamily {b : Plan} {l : Role}
    (f : typed k (bracket F)) (sorts : Typed k (visible ρ)) (w : Fits k ρ F g)
    (read : Read F r (neg (.all s a))) (hf : bound (bracket F) ≤ n)
    (fresh : Safe k (⟨l,neg (E.plug (.p s n) 0 a)⟩::F) b) :
    port k ρ (.all s a) (.fn b g) := by
  have valid : OK k [] (.all s a) .fm := f _ read.mem
  cases valid with
  | all level body =>
    intro d ok q role
    have aOK : OK k [] (E.plug (.p s n) 0 a) .fm := opened body (.p level)
    have nr : N (port k (scopedOverride ρ s n d) (E.plug (.p s n) 0 a)) q := by
      unfold port
      rw [old_scope_parametric_open (algebra k) ρ padding sorts body (room read.mem hf) d ok]
      exact role
    apply Funded.fn
    exact fresh (typed_neg aOK f) _ (scoped_override_typed sorts d ok) _
      ((w.inheritScope hf d).cons nr)

#print axioms oldFamily
#print axioms Fits.inheritScope

end StockSponsor

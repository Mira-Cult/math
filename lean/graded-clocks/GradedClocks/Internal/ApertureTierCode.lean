import GradedClocks.Internal.ApertureTierPorts
import GradedClocks.Realization.ParametricCode

/-! Code witnesses range over all physical pools, term substitutions
and index maps. Future pools move every demanded value one binder deeper;
this makes a positive map available at every actual lower operand. -/
namespace Aperture.Graded.Live
open Aperture.Graded.Raw
open Aperture.Graded.Realize (Demand At Arr All Closed Wraps Maps Cast Saved Payload Slot
  Builds variableOK lamOK feedOK genOK replayOK stable allWrap)
open Aperture.Tier (Ty Obj Rename lift under bump rename lower raised localCut operand argOperand inst)
open Aperture.Tier.Factor (Cut)
open Aperture.Tier.Scan (ht)

variable {g d i R j k c z : Nat} {b : Body g d} {m n : Link} {a u v : Ty}
  {A B C D : Demand g d} {G H L : Store g d} {S T U : View g d k}
open Aperture.Pure (extend)
open Aperture.Tier.Factor (P erase run beta)
variable {f x y : P} {Γ Δ : List (Demand g d)} {ρ : Pure.Env}
  {l : List (Value g d)} {r : Nat → Nat} {o : Nat}

def Matches (Γ : List (Demand g d)) (ρ : Pure.Env) (l : List (Value g d)) (r : Nat → Nat) :=
  ∀ {i : Nat} {A : Demand g d}, Γ[i]? = some A → ∃ y, l[r i]? = some y ∧ A (ρ i) y

def Code (b : Body g d) (Γ : List (Demand g d)) (p : P) (A : Demand g d) :=
  ∀ ok : p.color ≤ g, ∀ {ρ l r}, Matches Γ ρ l r → ∀ out,
    Builds b l (erase r out p ok) (A (run ρ p))

theorem codeEq (b : Body g d) (Γ : List (Demand g d)) (p : P) (A : Demand g d) :
    Code b Γ p A = ParametricLive.Code (ParametricRealize.rawModeRuntime b) Γ p A := by
  apply propext
  constructor
  · intro h ok ρ l r hm out
    exact Realize.buildsToMode (h ok hm out) (ParametricRealize.modeEraseRaw p r out ok)
  · intro h ok ρ l r hm out
    exact Realize.buildsFromMode (h ok hm out) (ParametricRealize.modeEraseRaw p r out ok)

def Moves (Γ Δ : List (Demand g d)) :=
  ∀ {i : Nat} {A : Demand g d}, Δ[i]? = some A →
    ∃ B, Γ[i]? = some B ∧ Maps (.shift 1) false d B A

theorem Moves.nil : Moves ([] : List (Demand g d)) [] := by
  first | (apply ParametricLive.Moves.nil (b:=(ParametricRealize.rawModeRuntime b)) <;> assumption) | (apply ParametricLive.Moves.nil <;> assumption)

theorem Moves.cons (h : Moves Γ Δ) (m : Maps (.shift 1) false d A B) :
    Moves (A::Γ) (B::Δ) := by
  first | (apply ParametricLive.Moves.cons (b:=(ParametricRealize.rawModeRuntime b)) <;> assumption) | (apply ParametricLive.Moves.cons <;> assumption)

theorem Matches.next (h : Matches Γ ρ l r) (e : Moves Γ Δ) :
    Matches Δ ρ (Realize.raised d l) r := by
  first | (apply ParametricLive.Matches.next (b:=(ParametricRealize.rawModeRuntime b)) <;> assumption) | (apply ParametricLive.Matches.next <;> assumption)

theorem Matches.cons (h : Matches Γ ρ l r) {u v} (g : A u v) :
    Matches (A::Γ) (extend u ρ) (v::l) (Pure.liftRen r) := by
  first | (apply ParametricLive.Matches.cons (b:=(ParametricRealize.rawModeRuntime b)) <;> assumption) | (apply ParametricLive.Matches.cons <;> assumption)

theorem cvar (e : Γ[i]? = some A) : Code b Γ (.var i) A := by
  simp only [codeEq] at *
  first | (apply ParametricLive.cvar (b:=(ParametricRealize.rawModeRuntime b)) <;> assumption) | (apply ParametricLive.cvar <;> assumption)

theorem Code.skip (h : Code b Γ f A) (B : Demand g d) : Code b (B::Γ) (.skip f) A := by
  simp only [codeEq] at *
  first | (apply ParametricLive.Code.skip (b:=(ParametricRealize.rawModeRuntime b)) <;> assumption) | (apply ParametricLive.Code.skip <;> assumption)

theorem clam (a : Ready A i) (c : Ready B j) (le : max i j + 1 ≤ d)
    (h : Code b (A::Γ) f B) : Code b Γ (.lam f) (Arr b A B) := by
  simp only [codeEq] at *
  first | (apply ParametricLive.clam (b:=(ParametricRealize.rawModeRuntime b)) <;> assumption) | (apply ParametricLive.clam <;> assumption)

theorem capp (a : Ready A i) (c : Ready B j) (le : max i j + 1 ≤ d)
    (h : Code b Γ f (Arr b A B)) (g : Code b Γ x A) : Code b Γ (.app f x) B := by
  simp only [codeEq] at *
  exact ParametricLive.capp (b:=ParametricRealize.rawModeRuntime b) a c le h g

theorem cgen {α : Type} {F : α → Demand g d} {op : Nat}
    (a : ∀ Y, Ready (F Y) i) (le : i+1 ≤ d)
    (h : ∀ Y, ∃ Δ, Moves Γ Δ ∧ Code b Δ f (F Y)) :
    Code b Γ (.gen op f) (All b F) := by
  simp only [codeEq] at *
  first | (apply ParametricLive.cgen (b:=(ParametricRealize.rawModeRuntime b)) <;> assumption) | (apply ParametricLive.cgen <;> assumption)

theorem creplay {α : Type} {F : α → Demand g d} (a : ∀ Y, Ready (F Y) i)
    (le : i+1 ≤ d) (h : Code b Γ f (All b F)) (Y : α)
    (e : Maps (gap 1) true d (F Y) B) :
    Code b Γ (.replay f) B := by
  simp only [codeEq] at *
  first | (apply ParametricLive.creplay (b:=(ParametricRealize.rawModeRuntime b)) <;> assumption) | (apply ParametricLive.creplay <;> assumption)

theorem carr (a : Ready A i) (c : Ready B j) (e : Ready C k) (w : Ready D o)
    (le : max (max i j) (max k o) + 2 ≤ d)
    (hf : Code b Γ f (Arr b C A)) (hg : Code b Γ y (Arr b B D)) :
    Code b Γ (Tier.Factor.arrMap f y) (Arr b (Arr b A B) (Arr b C D)) := by
  simp only [codeEq] at *
  first | (apply ParametricLive.carr (b:=(ParametricRealize.rawModeRuntime b)) <;> assumption) | (apply ParametricLive.carr <;> assumption)

theorem skip3 (h : Code b Γ f A) : Code b (B::C::D::Γ) (Tier.Factor.lift3 f) A := by
  simp only [codeEq] at *
  first | (apply ParametricLive.skip3 (b:=(ParametricRealize.rawModeRuntime b)) <;> assumption) | (apply ParametricLive.skip3 <;> assumption)

theorem cseal {α : Type} {F : α → Demand g d} {w : Cut}
    (a : ∀ Y, Ready (F Y) i) (le : i+1 ≤ d) (h : Code b Γ f (All b F))
    (Y : α) (r : Cast b 0 w j j (F Y) B) (ok : j ≤ d) :
    Code b Γ (.seal f w) B := by
  simp only [codeEq] at *
  first | (apply ParametricLive.cseal (b:=(ParametricRealize.rawModeRuntime b)) <;> assumption) | (apply ParametricLive.cseal <;> assumption)

theorem cid (a : Ready A i) (le : i+1 ≤ d) : Code b Γ (Tier.Factor.ident 0) (Arr b A A) := by
  simp only [codeEq] at *
  first | (apply ParametricLive.cid (b:=(ParametricRealize.rawModeRuntime b)) <;> assumption) | (apply ParametricLive.cid <;> assumption)

theorem callMap {α : Type} {U V W : α → Demand g d} {op : Nat}
    (a : ∀ Y, Ready (U Y) i) (c : ∀ Y, Ready (V Y) i)
    (e : ∀ Y, Ready (W Y) i) (le : i + 2 ≤ d)
    (mo : Moves Γ Δ)
    (link : ∀ Y, Duo (gap 1) i (U Y) (W Y))
    (fwd : ∀ Y, Code b Δ f (Arr b (U Y) (V Y))) :
    Code b Γ (Tier.Factor.allMap op f) (Arr b (All b U) (All b V)) := by
  simp only [codeEq] at *
  first | (apply ParametricLive.callMap (b:=(ParametricRealize.rawModeRuntime b)) <;> assumption) | (apply ParametricLive.callMap <;> assumption)

abbrev Pool (g d : Nat) := Nat → List (Demand g d)

def Tail (L : Pool g d) : Pool g d := fun z => L (z+1)
def Flow (L : Pool g d) := ∀ z, Moves (L z) (L (z+1))
def stack (L : Pool g d) (A : Nat → Demand g d) : Pool g d :=
  fun z => A z :: L z

variable {σ τ : Pool g d}

theorem Flow.tail (h : Flow σ) : Flow (Tail σ) := by
  first | (apply ParametricLive.Flow.tail (b:=(ParametricRealize.rawModeRuntime b)) <;> assumption) | (apply ParametricLive.Flow.tail <;> assumption)

theorem Flow.stack (h : Flow σ) (F : Nat → Demand g d)
    (e : ∀ z, Maps (.shift 1) false d (F z) (F (z+1))) :
    Flow (Live.stack σ F) := by
  first | (apply ParametricLive.Flow.stack (b:=(ParametricRealize.rawModeRuntime b)) <;> assumption) | (apply ParametricLive.Flow.stack <;> assumption)

theorem replayMap {S T : View g d (k+1)} (p : Natural S i) (q : Natural T i)
    (le : i+2 ≤ d) (h : Code b Γ f (mapD b (k+1) (later S 1) (later T 1))) (Y : ObjAt g d k) :
    Code b Γ (.replay f) (Arr b (S 0 Y) (T 0 Y)) := by
  simp only [codeEq] at *
  first | (apply ParametricLive.replayMap (b:=(ParametricRealize.rawModeRuntime b)) <;> assumption) | (apply ParametricLive.replayMap <;> assumption)

theorem cident (p : Natural S i) (le : i+2 ≤ d) (mo : Moves Γ Δ) :
    Code b Γ (Tier.Factor.ident k) (mapD b k S S) := by
  simp only [codeEq] at *
  first | (apply ParametricLive.cident (b:=(ParametricRealize.rawModeRuntime b)) <;> assumption) | (apply ParametricLive.cident <;> assumption)

theorem ccomp (p : Natural S i) (q : Natural T i) (r : Natural U i)
    (le : i+2 ≤ d) (mo : Moves Γ Δ)
    (hg : Code b Γ y (mapD b k T U)) (hf : Code b Γ x (mapD b k S T))
    (hg' : Code b Δ y (mapD b k (later T 1) (later U 1)))
    (hf' : Code b Δ x (mapD b k (later S 1) (later T 1))) :
    Code b Γ (Tier.Factor.comp k y x) (mapD b k S U) := by
  simp only [codeEq] at *
  exact ParametricLive.ccomp (b:=ParametricRealize.rawModeRuntime b) p q r le mo hg hf hg' hf'

open Aperture.Tier.Factor (ident point comp neutral lift3)

abbrev DuoP := Tier.Factor.Maps

def Sends (b : Body g d) (σ : Pool g d) (f : P) (S T : View g d k) :=
  ∀ z, Code b (σ z) f (mapD b k (later S z) (later T z))

theorem sendsEq (b : Body g d) (σ : Pool g d) (f : P) (S T : View g d k) :
    Sends b σ f S T = ParametricLive.Sends (ParametricRealize.rawModeRuntime b) σ f S T := by
  unfold Sends ParametricLive.Sends
  simp only [codeEq]
  rfl

def Pair (b : Body g d) (σ : Pool g d) (p : DuoP) (S T : View g d k) :=
  Sends b σ (p false) S T ∧ Sends b σ (p true) T S

theorem pairEq (b : Body g d) (σ : Pool g d) (p : DuoP) (S T : View g d k) :
    Pair b σ p S T = ParametricLive.Pair (ParametricRealize.rawModeRuntime b) σ p S T := by
  unfold Pair ParametricLive.Pair
  simp only [sendsEq]

def Now (b : Body g d) (Γ : List (Demand g d)) (p : DuoP) (A B : Demand g d) :=
  Code b Γ (p false) (Arr b A B) ∧ Code b Γ (p true) (Arr b B A)

theorem nowEq (b : Body g d) (Γ : List (Demand g d)) (p : DuoP) (A B : Demand g d) :
    Now b Γ p A B = ParametricLive.Now (ParametricRealize.rawModeRuntime b) Γ p A B := by
  unfold Now ParametricLive.Now
  simp only [codeEq]
  rfl

def after (σ : Pool g d) (n : Nat) : Pool g d := fun z => σ (n+z)

variable {p q : DuoP}

theorem Flow.after (m : Flow σ) (n : Nat) : Flow (Live.after σ n) := by
  first | (apply ParametricLive.Flow.after (b:=(ParametricRealize.rawModeRuntime b)) <;> assumption) | (apply ParametricLive.Flow.after <;> assumption)

theorem Sends.after (h : Sends b σ f S T) (n : Nat) :
    Sends b (Live.after σ n) f (later S n) (later T n) := by
  simp only [sendsEq] at *
  first | (apply ParametricLive.Sends.after (b:=(ParametricRealize.rawModeRuntime b)) <;> assumption) | (apply ParametricLive.Sends.after <;> assumption)

theorem Pair.after (h : Pair b σ p S T) (n : Nat) :
    Pair b (Live.after σ n) p (later S n) (later T n) := by
  simp only [pairEq] at *
  first | (apply ParametricLive.Pair.after (b:=(ParametricRealize.rawModeRuntime b)) <;> assumption) | (apply ParametricLive.Pair.after <;> assumption)

theorem Sends.now (h : Sends b σ f S T) :
    Code b (σ 0) f (mapD b k S T) := by
  simp only [codeEq,sendsEq] at *
  first | (apply ParametricLive.Sends.now (b:=(ParametricRealize.rawModeRuntime b)) <;> assumption) | (apply ParametricLive.Sends.now <;> assumption)

theorem Pair.zero {S T : View g d 0} (h : Pair b σ p S T) :
    Now b (σ 0) p (S 0 ()) (T 0 ()) := by
  simp only [pairEq,nowEq] at *
  first | (apply ParametricLive.Pair.zero (b:=(ParametricRealize.rawModeRuntime b)) <;> assumption) | (apply ParametricLive.Pair.zero <;> assumption)

theorem sid (h : Flow σ) (ok : Natural S i) (le : i+2 ≤ d) :
    Sends b σ (ident k) S S := by
  simp only [sendsEq] at *
  first | (apply ParametricLive.sid (b:=(ParametricRealize.rawModeRuntime b)) <;> assumption) | (apply ParametricLive.sid <;> assumption)

theorem same (h : Flow σ) (ok : Natural S i) (le : i+2 ≤ d) :
    Pair b σ (fun _ => ident k) S S := by
  simp only [pairEq] at *
  first | (apply ParametricLive.same (b:=(ParametricRealize.rawModeRuntime b)) <;> assumption) | (apply ParametricLive.same <;> assumption)

theorem Sends.stack (h : Sends b σ f S T) (D : Nat → Demand g d) :
    Sends b (Live.stack σ D) (.skip f) S T := by
  simp only [sendsEq] at *
  first | (apply ParametricLive.Sends.stack (b:=(ParametricRealize.rawModeRuntime b)) <;> assumption) | (apply ParametricLive.Sends.stack <;> assumption)

theorem scomp (a : Natural S i) (c : Natural T i) (e : Natural U i) (le : i+2 ≤ d)
    (mo : Flow σ) (hg : Sends b σ y T U) (hf : Sends b σ x S T) :
    Sends b σ (comp k y x) S U := by
  simp only [sendsEq] at *
  exact ParametricLive.scomp (b:=ParametricRealize.rawModeRuntime b) a c e le mo hg hf

theorem pairedPoint (h : Flow σ) (a : Natural S i) (c : Natural T i) (le : i+2 ≤ d)
    (f : ∀ z (Y : Input g d k), Now b (σ (depth k z)) p (S z Y) (T z Y)) :
    Pair b σ (fun t => point k (p t)) S T := by
  simp only [pairEq,nowEq] at *
  first | (apply ParametricLive.pairedPoint (b:=(ParametricRealize.rawModeRuntime b)) <;> assumption) | (apply ParametricLive.pairedPoint <;> assumption)

theorem mapStep (a : Natural S i) (c : Natural T i) (le : i+2 ≤ d) (z : Nat) :
    Maps (.shift 1) false d (mapD b k (later S z) (later T z))
      (mapD b k (later S (z+1)) (later T (z+1))) := by
  first | (apply ParametricLive.mapStep (b:=(ParametricRealize.rawModeRuntime b)) <;> assumption) | (apply ParametricLive.mapStep <;> assumption)

def lane (b : Body g d) (S T : View g d k) (z : Nat) :=
  mapD b k (later S z) (later T z)

def triple (σ : Pool g d) (E : Nat → Demand g d) (b : Body g d)
    (S T : View g d k) :=
  stack (stack (stack σ E) (lane b S T)) (lane b T S)

theorem tripleFlow (h : Flow σ) (E : Nat → Demand g d)
    (e : ∀ z, Maps (.shift 1) false d (E z) (E (z+1)))
    (a : Natural S i) (c : Natural T i) (le : i+2 ≤ d) :
    Flow (triple σ E b S T) := by
  first | (apply ParametricLive.tripleFlow (b:=(ParametricRealize.rawModeRuntime b)) <;> assumption) | (apply ParametricLive.tripleFlow <;> assumption)

theorem tripleLift {E : Nat → Demand g d} {j : Nat} {V W : View g d j}
    (h : Sends b σ f V W) :
    Sends b (triple σ E b S T) (lift3 f) V W := by
  simp only [sendsEq] at *
  first | (apply ParametricLive.tripleLift (b:=(ParametricRealize.rawModeRuntime b)) <;> assumption) | (apply ParametricLive.tripleLift <;> assumption)

end Aperture.Graded.Live

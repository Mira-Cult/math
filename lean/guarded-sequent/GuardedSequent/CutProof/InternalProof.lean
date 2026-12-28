import GuardedSequent.CutProof.InternalSubst
/-! The unguarded target *with* arbitrary cuts. The conclusion of a cut
forgets only its formula. Weakening includes contraction/exchange. -/
namespace RichGentzen.Internal
open Signed

inductive Proof (k : Nat) : Br → Prop where
  | bot {C} : pos .bot ∈ C → Proof k C
  | clash {C x y} : pos (.ap x y) ∈ C → neg (.ap x y) ∈ C → Proof k C
  | clashE {C x y} : NumEq k C x y → neg (.eq x y) ∈ C → Proof k C
  | impossible {C x} : NumEq k C (.succ x) .zero → Proof k C
  | notT {C a} : pos (.neg a) ∈ C → Proof k (neg a :: C) → Proof k C
  | notF {C a} : neg (.neg a) ∈ C → Proof k (pos a :: C) → Proof k C
  | andT {C a b} : pos (.conj a b) ∈ C → Proof k (pos a :: pos b :: C) → Proof k C
  | andF {C a b} : neg (.conj a b) ∈ C → Proof k (neg a :: C) → Proof k (neg b :: C) → Proof k C
  | allT {C s a t} : pos (.all s a) ∈ C → OK k [] t (.obj s) →
      Proof k (pos (E.plug t 0 a) :: C) → Proof k C
  | fresh {C s a n} : neg (.all s a) ∈ C → bound C ≤ n →
      Proof k (neg (E.plug (.p s n) 0 a) :: C) → Proof k C
  | betaT {C s a t} : pos (.ap (.abs s a) t) ∈ C →
      Proof k (pos (E.plug t 0 a) :: C) → Proof k C
  | betaF {C s a t} : neg (.ap (.abs s a) t) ∈ C →
      Proof k (neg (E.plug t 0 a) :: C) → Proof k C
  | thin {C R} : R ⊆ C → Proof k R → Proof k C
  | cut {C a} : OK k [] a .fm → Proof k (neg a :: C) → Proof k (pos a :: C) → Proof k C

variable {k : Nat} {C R Q : Br} {a b x y : E} {m : Signed} {ρ : Env k}

theorem includeCF {f : Bool} (p : Proves k f C) : Proof k C := by
  induction p with
  | bot u => exact .bot u
  | clash u v => exact .clash u v
  | clashE u v => exact .clashE u v
  | impossible u => exact .impossible u
  | notT u _ ih => exact .notT u ih
  | notF u _ ih => exact .notF u ih
  | andT u _ ih => exact .andT u ih
  | andF u _ _ ih jh => exact .andF u ih jh
  | allT u v _ ih => exact .allT u v ih
  | fresh u v _ ih => exact .fresh u v ih
  | @cof _ _ _ n u v _ ih => exact .fresh u v (ih n (Nat.le_refl _))
  | betaT u _ ih => exact .betaT u ih
  | betaF u _ ih => exact .betaF u ih

def Sorted (k : Nat) (C : Br) := ∀ m ∈ C, match m with
  | pos a | neg a => OK k [] a .fm

theorem Sorted.morePos (g : Sorted k C) (w : OK k [] a .fm) : Sorted k (pos a :: C) := by
  intro d p
  rcases List.mem_cons.mp p with rfl|l
  · exact w
  · exact g _ l

theorem Sorted.moreNeg (g : Sorted k C) (w : OK k [] a .fm) : Sorted k (neg a :: C) := by
  intro d p
  rcases List.mem_cons.mp p with rfl|l
  · exact w
  · exact g _ l

def truth (ρ : Env k) (a : E) := (eval ρ (padded k) a).2

def atSign (ρ : Env k) : Signed → Fact k
  | pos a => truth ρ a
  | neg a => (truth ρ a).dual

def Holds (ρ : Env k) (C R : Br) := ∀ m ∈ C, atSign ρ m R
def Valid (k : Nat) (C : Br) := ∀ (ρ : Env k) (R : Br), Ready ρ → Holds ρ C R → Cof k R

theorem Holds.mono (h : Holds ρ C R) (u : R ⊆ Q) : Holds ρ C Q :=
  fun a d => (atSign ρ a).mono (h a d) u

theorem Holds.cons (h : Holds ρ C R) (u : atSign ρ m R) : Holds ρ (m::C) R := by
  intro d g
  rcases List.mem_cons.mp g with rfl|e
  · exact u
  · exact h _ e

theorem Valid.conclude (p : Valid k (neg a::C)) (r : Ready ρ) (h : Holds ρ C R) :
    truth ρ a R :=
  (truth ρ a).build (fun Q d u => p ρ Q r ((h.mono d).cons u))

theorem Valid.cut (p : Valid k (neg a::C)) (q : Valid k (pos a::C)) : Valid k C :=
  fun ρ R r h => q ρ R r (h.cons (p.conclude r h))

def num (ρ : Env k) (x : E) : E := read 0 (eval ρ (padded k) x).1

theorem numeric (r : Ready ρ) (u : Gnd k x) : Gnd k (num ρ x) := by
  obtain ⟨v,e,m,_⟩ := value r (padded k) u
  rw [num,e,read_pack]
  exact m

theorem equation (p : NumEq k C x y) (r : Ready ρ) (h : Holds ρ C R) :
    HasEq k R (num ρ x) (num ρ y) := by
  induction p with
  | hyp e => exact h _ e
  | refl w => exact HasEq.here (.refl (numeric r w))
  | sym _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh
  | succ _ ih => exact ih.succ
  | add _ _ ih jh => exact ih.add jh
  | mul _ _ ih jh => exact ih.mul jh
  | inj _ ih => exact ih.inj
  | addZ d => exact HasEq.here (.addZ (numeric r d))
  | addS d e => exact HasEq.here (.addS (numeric r d) (numeric r e))
  | mulZ d => exact HasEq.here (.mulZ (numeric r d))
  | mulS d e => exact HasEq.here (.mulS (numeric r d) (numeric r e))

end RichGentzen.Internal

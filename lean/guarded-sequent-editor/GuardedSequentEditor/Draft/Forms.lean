import GuardedSequentEditor.Draft.Identity
import GuardedSequentEditor.Draft.Typed
set_option autoImplicit false
set_option warningAsError true
namespace StockSponsor.Live
open RichGentzen RichGentzen.Signed StockIndexedCutTree
open RichGentzen.Internal (opened)
variable {k : Nat} {C F D : Frame}
/-- One-premise proof contexts, with the exact live ambient extension. -/
inductive Link (k : Nat) : Frame → Frame → Type where
  | pass {C : Frame} : Link k C C
  | andT {C r} (a b : E) (x y : Role) : Read C r (pos (.conj a b)) →
      Link k C (⟨x,pos a⟩::⟨y,pos b⟩::C)
  | fresh {C r} (s : Nat) (a : E) (n : Nat) (x : Role) :
      Read C r (neg (.all s a)) → bound (bracket C) ≤ n →
      Link k C (⟨x,neg (E.plug (.p s n) 0 a)⟩::C)
  | betaT {C r} (s : Nat) (a t : E) (x : Role) :
      Read C r (pos (.ap (.abs s a) t)) → Link k C (⟨x,pos (E.plug t 0 a)⟩::C)
  | betaF {C r} (s : Nat) (a t : E) (x : Role) :
      Read C r (neg (.ap (.abs s a) t)) → Link k C (⟨x,neg (E.plug t 0 a)⟩::C)
  | notT {C r} (a : E) (x : Role) : Read C r (pos (.neg a)) → Link k C (⟨x,neg a⟩::C)
  | notF {C r} (a : E) (x : Role) : Read C r (neg (.neg a)) → Link k C (⟨x,pos a⟩::C)
  | allT {C r} (s : Nat) (a t : E) (x : Role) : Read C r (pos (.all s a)) →
      t.kind k [] = some (.obj s) → Link k C (⟨x,pos (E.plug t 0 a)⟩::C)

inductive Fork : Frame → Frame → Frame → Type where
  | andF {C r} (a b : E) (x y : Role) : Read C r (neg (.conj a b)) →
      Fork C (⟨x,neg a⟩::C) (⟨y,neg b⟩::C)

inductive Close (k : Nat) (C : Frame) where
  | done (t : Tree) : t.check k (bracket C) = true → Close k C
  | identity {r l : Role} {a : E} : Read C r (pos a) → Read C l (neg a) → Close k C

inductive Draft (k : Nat) (H : Frame → Type) : Frame → Type where
  | port {C : Frame} : H C → Draft k H C
  | leaf {C : Frame} : Close k C → Draft k H C
  | wrap {C D : Frame} : Link k C D → Draft k H D → Draft k H C
  | fork {C D F : Frame} : Fork C D F → Draft k H D → Draft k H F → Draft k H C

def Link.plug : Link k C D → Tree → Tree
  | .pass => id
  | .andT a b .. => .andT a b
  | .fresh s a n .. => .fresh s a n
  | .betaT s a t .. => .betaT s a t
  | .betaF s a t .. => .betaF s a t
  | .notT a .. => .notT a
  | .notF a .. => .notF a
  | .allT s a t .. => .allT s a t

def Fork.plug : Fork C D F → Tree → Tree → Tree
  | .andF a b .. => .andF a b

def Close.plug : Close k C → Tree
  | .done t _ => t
  | .identity (a:=a) _ _ => StockReadyAll.idEmit (StockReadyAll.idDepth a+1) (bracket C) a

theorem betaOpened {s : Nat} {a t : E} (h : OK k [] (.ap (.abs s a) t) .fm) :
    OK k [] (E.plug t 0 a) .fm := by
  cases h with
  | ap g u =>
    cases g with
    | abs _ v => exact opened v u

theorem Link.down (l : Link k C D) (w : typed k (bracket C)) : typed k (bracket D) := by
  cases l with
  | pass => exact w
  | andT a b _ _ h =>
    have v : OK k [] (.conj a b) .fm := w _ h.mem
    cases v with
    | conj x y => exact typed_pos x (typed_pos y w)
  | fresh s a _ _ h _ =>
    have v : OK k [] (.all s a) .fm := w _ h.mem
    cases v with
    | all t u => exact typed_neg (opened u (.p t)) w
  | betaT _ _ _ _ h => exact typed_pos (betaOpened (w _ h.mem)) w
  | betaF _ _ _ _ h => exact typed_neg (betaOpened (w _ h.mem)) w
  | notT a _ h =>
    have v : OK k [] (.neg a) .fm := w _ h.mem
    cases v with
    | neg x => exact typed_neg x w
  | notF a _ h =>
    have v : OK k [] (.neg a) .fm := w _ h.mem
    cases v with
    | neg x => exact typed_pos x w
  | allT s a _ _ h ht =>
    have v : OK k [] (.all s a) .fm := w _ h.mem
    cases v with
    | all _ u => exact typed_pos (opened u (.ofCheck ht)) w

theorem Fork.down (f : Fork C D F) (w : typed k (bracket C)) :
    typed k (bracket D) ∧ typed k (bracket F) := by
  cases f with
  | andF a b _ _ h =>
    have v : OK k [] (.conj a b) .fm := w _ h.mem
    cases v with
    | conj x y => exact ⟨typed_neg x w,typed_neg y w⟩

theorem Link.check (l : Link k C D) {t : Tree} (e : t.check k (bracket D) = true) :
    (l.plug t).check k (bracket C) = true := by
  cases l with
  | pass => exact e
  | andT _ _ _ _ h | betaT _ _ _ _ h | betaF _ _ _ _ h | notT _ _ h | notF _ _ h =>
    simpa only [plug,Tree.check,h.mem,decide_true,Bool.true_and,ITree.bracket_cons] using e
  | fresh _ _ _ _ h b | allT _ _ _ _ h b =>
    simpa only [plug,Tree.check,h.mem,b,decide_true,Bool.true_and,ITree.bracket_cons] using e

theorem Fork.check (f : Fork C D F) {t u : Tree} (e : t.check k (bracket D) = true)
    (d : u.check k (bracket F) = true) :
    (f.plug t u).check k (bracket C) = true := by
  cases f with
  | andF _ _ _ _ h =>
    simpa only [plug,Tree.check,h.mem,decide_true,Bool.true_and,Bool.and_eq_true,
      ITree.bracket_cons] using And.intro e d

theorem Close.check (c : Close k C) (w : typed k (bracket C)) :
    c.plug.check k (bracket C) = true := by
  cases c with
  | done _ h => exact h
  | identity p q => exact (StockReadyAll.completeId p q (well_iff.mpr w)).property

#print axioms Link.down
#print axioms Fork.down
#print axioms Link.check
#print axioms Fork.check
#print axioms Close.check

end StockSponsor.Live

import GuardedSequent.Certificate.Lines
/-! Unindexed, finite, first-order target trees. Neither the data nor the
executable verifier has a cofinite branch, a black-box premise, or a cut. -/
namespace RichGentzen
open Signed Z3Source

inductive Tree where
  | bot
  | clash (x y : E)
  | clashE (line : Line)
  | impossible (x : E) (line : Line)
  | notT (a : E) (p : Tree)
  | notF (a : E) (p : Tree)
  | andT (a b : E) (p : Tree)
  | andF (a b : E) (p q : Tree)
  | allT (s : Nat) (a t : E) (p : Tree)
  | fresh (s : Nat) (a : E) (n : Nat) (p : Tree)
  | betaT (s : Nat) (a t : E) (p : Tree)
  | betaF (s : Nat) (a t : E) (p : Tree)
  deriving Repr

namespace Tree

def check (k : Nat) (C : Br) : Tree → Bool
  | .bot => decide (pos .bot ∈ C)
  | .clash x y => decide (pos (.ap x y) ∈ C) && decide (neg (.ap x y) ∈ C)
  | .clashE d => d.check k C && decide (neg (.eq d.ends.1 d.ends.2) ∈ C)
  | .impossible x d => d.check k C && decide (d.ends = (.succ x,.zero))
  | .notT a p => decide (pos (.neg a) ∈ C) && p.check k (neg a::C)
  | .notF a p => decide (neg (.neg a) ∈ C) && p.check k (pos a::C)
  | .andT a b p => decide (pos (.conj a b) ∈ C) && p.check k (pos a::pos b::C)
  | .andF a b p q => decide (neg (.conj a b) ∈ C) && p.check k (neg a::C) && q.check k (neg b::C)
  | .allT s a t p => decide (pos (.all s a) ∈ C) && decide (t.kind k [] = some (.obj s)) &&
      p.check k (pos (E.plug t 0 a)::C)
  | .fresh s a n p => decide (neg (.all s a) ∈ C) && decide (bound C ≤ n) &&
      p.check k (neg (E.plug (.p s n) 0 a)::C)
  | .betaT s a t p => decide (pos (.ap (.abs s a) t) ∈ C) && p.check k (pos (E.plug t 0 a)::C)
  | .betaF s a t p => decide (neg (.ap (.abs s a) t) ∈ C) && p.check k (neg (E.plug t 0 a)::C)

def audit (k : Nat) (C : Br) (p : Tree) : Bool := well k C && check k C p

variable {k : Nat} {C : Br}

theorem sound {p : Tree} (h : check k C p = true) : CF k C := by
  induction p generalizing C <;> simp only [check,Bool.and_eq_true,decide_eq_true_eq] at h
  case bot => exact .bot h
  case clash _ _ => exact .clash h.1 h.2
  case clashE d => exact .clashE (Line.sound h.1) h.2
  case impossible x d =>
    have g := Line.sound h.1
    rw [h.2] at g
    exact .impossible g
  case notT _ _ ih => exact .notT h.1 (ih h.2)
  case notF _ _ ih => exact .notF h.1 (ih h.2)
  case andT _ _ _ ih => exact .andT h.1 (ih h.2)
  case andF _ _ _ _ ih jh => exact .andF h.1.1 (ih h.1.2) (jh h.2)
  case allT _ _ _ _ ih => exact .allT h.1.1 (OK.ofCheck h.1.2) (ih h.2)
  case fresh _ _ _ _ ih => exact .fresh h.1.1 h.1.2 (ih h.2)
  case betaT _ _ _ _ ih => exact .betaT h.1 (ih h.2)
  case betaF _ _ _ _ ih => exact .betaF h.1 (ih h.2)

theorem complete {f} (h : Proves k f C) : ∃ p : Tree, check k C p = true := by
  induction h with
  | bot q => exact ⟨.bot,decide_eq_true q⟩
  | @clash _ _ x y u v => exact ⟨.clash x y,by simp [check,u,v]⟩
  | clashE u v =>
    obtain ⟨d,h,t⟩ := Line.complete u
    exact ⟨.clashE d,by simp [check,h,t,v]⟩
  | @impossible _ _ x u =>
    obtain ⟨d,h,t⟩ := Line.complete u
    exact ⟨.impossible x d,by simp [check,h,t]⟩
  | @notT _ _ a u _ ih =>
    obtain ⟨p,h⟩ := ih
    exact ⟨.notT a p,by simp [check,u,h]⟩
  | @notF _ _ a u _ ih =>
    obtain ⟨p,h⟩ := ih
    exact ⟨.notF a p,by simp [check,u,h]⟩
  | @andT _ _ a b u _ ih =>
    obtain ⟨p,h⟩ := ih
    exact ⟨.andT a b p,by simp [check,u,h]⟩
  | @andF _ _ a b u _ _ ih jh =>
    obtain ⟨p,h⟩ := ih; obtain ⟨q,g⟩ := jh
    exact ⟨.andF a b p q,by simp [check,u,h,g]⟩
  | @allT _ _ s a t u w _ ih =>
    obtain ⟨p,h⟩ := ih
    exact ⟨.allT s a t p,by simp [check,u,w.check,h]⟩
  | @fresh _ s a n u w _ ih =>
    obtain ⟨p,h⟩ := ih
    exact ⟨.fresh s a n p,by simp [check,u,w,h]⟩
  | @cof _ s a n u w _ ih =>
    obtain ⟨p,h⟩ := ih n (Nat.le_refl _)
    exact ⟨.fresh s a n p,by simp [check,u,w,h]⟩
  | @betaT _ _ s a t u _ ih =>
    obtain ⟨p,h⟩ := ih
    exact ⟨.betaT s a t p,by simp [check,u,h]⟩
  | @betaF _ _ s a t u _ ih =>
    obtain ⟨p,h⟩ := ih
    exact ⟨.betaF s a t p,by simp [check,u,h]⟩

theorem audited : (∃ p : Tree, audit k C p = true) ↔ typed k C ∧ CF k C := by
  simp only [audit,Bool.and_eq_true,well_iff]
  constructor
  · rintro ⟨_,h,t⟩; exact ⟨h,sound t⟩
  · rintro ⟨h,t⟩; obtain ⟨p,g⟩ := complete t; exact ⟨p,h,g⟩

end Tree

/-- Checks a stock proof and the proposed cut-free readback. No search. -/
def pairCheck (c : Ctx) (p : Pf) (out : Tree) : Bool :=
  match infer c p with
  | none => false
  | some q => Tree.audit c.length (translate c q) out

theorem paired {c : Ctx} {p : Pf} (hk : 1 < c.length) :
    (∃ q, infer c p = some q) ↔ (∃ out : Tree, pairCheck c p out = true) := by
  constructor
  · rintro ⟨q,h⟩
    rw [show pairCheck c p = Tree.audit c.length (translate c q) by funext; simp [pairCheck,h]]
    exact Tree.audited.mpr (elimination hk h)
  · rintro ⟨out,h⟩
    unfold pairCheck at h
    split at h
    · contradiction
    · rename_i q g; exact ⟨q,g⟩

#print axioms Tree.audited
#print axioms paired
end RichGentzen

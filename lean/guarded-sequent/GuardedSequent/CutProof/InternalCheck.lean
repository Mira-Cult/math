import GuardedSequent.CutProof.InternalCut
import GuardedSequent.Certificate.Printer
/-! Independent executable auditors for finite input and output trees.
The input has cut and thinning, the output has neither. -/
namespace RichGentzen.Internal
open Signed

inductive CutTree where
  | bot
  | clash (x y : E)
  | clashE (line : Line)
  | impossible (x : E) (line : Line)
  | notT (a : E) (p : CutTree)
  | notF (a : E) (p : CutTree)
  | andT (a b : E) (p : CutTree)
  | andF (a b : E) (p q : CutTree)
  | allT (s : Nat) (a t : E) (p : CutTree)
  | fresh (s : Nat) (a : E) (n : Nat) (p : CutTree)
  | betaT (s : Nat) (a t : E) (p : CutTree)
  | betaF (s : Nat) (a t : E) (p : CutTree)
  | thin (R : Br) (p : CutTree)
  | cut (a : E) (p q : CutTree)
  deriving Repr

namespace CutTree

def check (k : Nat) (C : Br) : CutTree → Bool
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
  | .thin R p => R.all (fun a => decide (a ∈ C)) && p.check k R
  | .cut a p q => decide (a.kind k [] = some .fm) && p.check k (neg a::C) && q.check k (pos a::C)

def audit (k : Nat) (C : Br) (p : CutTree) : Bool := well k C && check k C p

variable {k : Nat} {C : Br}

theorem sound {p : CutTree} (h : check k C p = true) : Proof k C := by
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

  case thin R _ ih =>
    apply Proof.thin (R:=R) _ (ih h.2)
    intro a d; exact of_decide_eq_true ((List.all_eq_true.mp h.1) a d)
  case cut _ _ _ ih jh => exact .cut (OK.ofCheck h.1.1) (ih h.1.2) (jh h.2)

theorem complete (h : Proof k C) : ∃ p : CutTree, check k C p = true := by
  induction h with
  | bot q => exact ⟨.bot,decide_eq_true q⟩
  | @clash _ x y u v => exact ⟨.clash x y,by simp [check,u,v]⟩
  | clashE u v =>
    obtain ⟨d,h,t⟩ := Line.complete u
    exact ⟨.clashE d,by simp [check,h,t,v]⟩
  | @impossible _ x u =>
    obtain ⟨d,h,t⟩ := Line.complete u
    exact ⟨.impossible x d,by simp [check,h,t]⟩
  | @notT _ a u _ ih =>
    obtain ⟨p,h⟩ := ih
    exact ⟨.notT a p,by simp [check,u,h]⟩
  | @notF _ a u _ ih =>
    obtain ⟨p,h⟩ := ih
    exact ⟨.notF a p,by simp [check,u,h]⟩
  | @andT _ a b u _ ih =>
    obtain ⟨p,h⟩ := ih
    exact ⟨.andT a b p,by simp [check,u,h]⟩
  | @andF _ a b u _ _ ih jh =>
    obtain ⟨p,h⟩ := ih; obtain ⟨q,g⟩ := jh
    exact ⟨.andF a b p q,by simp [check,u,h,g]⟩
  | @allT _ s a t u w _ ih =>
    obtain ⟨p,h⟩ := ih
    exact ⟨.allT s a t p,by simp [check,u,w.check,h]⟩
  | @fresh _ s a n u w _ ih =>
    obtain ⟨p,h⟩ := ih
    exact ⟨.fresh s a n p,by simp [check,u,w,h]⟩
  | @betaT _ s a t u _ ih =>
    obtain ⟨p,h⟩ := ih
    exact ⟨.betaT s a t p,by simp [check,u,h]⟩
  | @betaF _ s a t u _ ih =>
    obtain ⟨p,h⟩ := ih
    exact ⟨.betaF s a t p,by simp [check,u,h]⟩

  | @thin C R u _ ih =>
    obtain ⟨p,h⟩ := ih
    exact ⟨.thin R p, by simp only [check,h,List.all_eq_true,decide_eq_true_eq,Bool.and_true]
                         exact fun _ d => u d⟩
  | @cut _ a u _ _ ih jh =>
    obtain ⟨p,h⟩ := ih; obtain ⟨q,g⟩ := jh
    exact ⟨.cut a p q,by simp [check,u.check,h,g]⟩

theorem audited : (∃ p : CutTree, audit k C p = true) ↔ typed k C ∧ Proof k C := by
  simp only [audit,Bool.and_eq_true,well_iff]
  constructor
  · rintro ⟨_,h,t⟩; exact ⟨h,sound t⟩
  · rintro ⟨h,t⟩; obtain ⟨p,g⟩ := complete t; exact ⟨p,h,g⟩

end CutTree

theorem normalized {k : Nat} {C : Br} {p : CutTree} (u : CutTree.audit k C p = true) :
    ∃ q : Tree, Tree.audit k C q = true := by
  obtain ⟨w,h⟩ := CutTree.audited.mp ⟨p,u⟩
  exact Tree.audited.mpr ⟨w,eliminate h w⟩

theorem cutIff {k : Nat} {C : Br} :
    (∃ p : CutTree, CutTree.audit k C p = true) ↔ (∃ q : Tree, Tree.audit k C q = true) := by
  rw [CutTree.audited,Tree.audited]
  exact ⟨fun h => ⟨h.1,eliminate h.2 h.1⟩,fun h => ⟨h.1,includeCF h.2⟩⟩

#print axioms CutTree.audited
#print axioms normalized
#print axioms cutIff
end RichGentzen.Internal

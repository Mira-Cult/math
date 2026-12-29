import OperationalCommon.WOTravel.StockSponsorLiveWOTravelOrder


/-!
**Search terms** · coverage of every legal reply prefix under every extension,
uniqueness of the settled proof and the physical configuration, online
sampling. No choice of a special oracle when comparing positions.
-/
namespace StockSponsor.Live.WOEditor
open Z3Source Aperture
open Aperture.Bridge (PR test)

open Tier.Source
open Aperture.Graded
open Aperture.Graded.Realize (Shows)
open Aperture.KB (Word)
open StockSponsor.Graph (follow Legal)
open StockSponsor.Graph.Numeric (yes)
open Aperture.Graded.Wide (literal literalOrder)

namespace Machine

variable {k g d K : Nat} {i : Target.Input k} {b : Graded.Raw.Body g d}

variable {x y : Frame g d} {o : Descent.Stream} {t u : Tree Nat}
variable {z : Frame g d} {r s : Word}

def Follows (o : Descent.Stream) (n : Nat) (r : Word) :=
  Graded.prefixOf r.length (fun j => o (n+j)) = r

theorem Follows.cons {n j : Nat} (a : Follows o n (j::r)) :
    o n = j ∧ Follows o (n+1) r := by
  have h : Descent.tail (fun m => o (n+m)) = fun m => o (n+1+m) := by
    funext m
    unfold Descent.tail
    exact congrArg o (show n+(m+1) = n+1+m by omega)
  unfold Follows at *
  rw [List.length_cons,Graded.prefixOf,h] at a
  exact List.cons.inj a

def complete : Word → Descent.Stream
  | [] => fun _ => 0
  | j::r => Failure.put j (complete r)

theorem completed (r : Word) : Follows (complete r) 0 r := by
  unfold Follows
  simp only [Nat.zero_add]
  induction r with
  | nil => rfl
  | cons j r ih => exact congrArg (List.cons j) ih

theorem Driven.covers {m : Nat} (a : Driven i b x t u) (e : walk b o m = some x)
    (v : KB.valid t r) (f : Follows o x.cursor.index r) :
    ∃ n y, m ≤ n ∧ walk b o n = some y ∧ Settled y ∧
      record o y = record o x ++ r := by
  induction a generalizing m r with
  | done =>
    cases r with
    | nil => exact ⟨_,_,Nat.le_refl _,e,.inr ⟨_,rfl⟩,(List.append_nil _).symm⟩
    | cons => contradiction
  | @privateStep a l op c w _ _ p _ ih =>
    have z := privateMove (b := b) (v := a) (l := l) p c w
    have h : walk b o (m+1) = some (quiet b a l op c w) := by rw [walk,e]; exact z.move _
    obtain ⟨n,y,h₁,h₂,h₃,h₄⟩ := ih h v f
    exact ⟨n,y,Nat.le_of_succ_le h₁,h₂,h₃,h₄⟩
  | @ask a l z c w _ _ _ _ ih =>
    cases r with
    | nil => exact ⟨_,_,Nat.le_refl _,e,.inl ⟨_,_,_,rfl⟩,(List.append_nil _).symm⟩
    | cons j r =>
      obtain ⟨rfl,g⟩ := f.cons
      have h : walk b o (m+1) = some (child b a l z c w (o c.index)) := by rw [walk,e]; rfl
      obtain ⟨n,y,h₁,h₂,h₃,h₄⟩ := ih _ h v (by
        change Follows o (c.read _).index r
        rw [Cursor.position]
        exact g)
      refine ⟨n,y,Nat.le_of_succ_le h₁,h₂,h₃,?_⟩
      rw [h₄]
      change Graded.prefixOf (c.read (o c.index)).index o ++ r =
        Graded.prefixOf c.index o ++ o c.index :: r
      rw [Cursor.position,snoc,List.append_assoc]
      rfl

theorem Driven.valid (a : Driven i b x t u) (e : Travel b x r y) : KB.valid t r := by
  induction a generalizing r with
  | done =>
    cases e with
    | here => rfl
    | silent p => exact False.elim (p.active (.inr ⟨_,rfl⟩))
    | read p => exact False.elim (Private.noTerminal ⟨_,rfl⟩ p.active)
  | @privateStep v l op c w _ _ p _ ih =>
    have h := privateMove (b := b) (v := v) (l := l) p c w
    cases e with
    | here => simp only [KB.valid]
    | silent q d =>
      cases Option.some.inj ((h.move 0).symm.trans (q.move 0))
      exact ih d
    | read q => exact False.elim (h.active (.inl q.active))
  | @ask v l z c w _ _ _ _ ih =>
    cases e with
    | here => rfl
    | silent p => exact False.elim (p.active (.inl ⟨_,_,_,rfl⟩))
    | @read _ _ _ _ j q d =>
      cases Option.some.inj ((sampleMove (b := b) v l z c w j).move.symm.trans q.move)
      exact ih j d

abbrev SampleOf (i : Target.Input k) := Log (grade i) (width i)

def Reached (i : Target.Input k) (s : SampleOf i) :=
  Settled s.core ∧ ∃ o m, online (body i) o m = some s

theorem realize (h : 2 ≤ k) (v : KB.valid (Target.tree i false) r)
    (f : Follows o 0 r) :
    ∃ m s, online (body i) o m = some s ∧ Settled s.core ∧ s.saved.reverse = r := by
  obtain ⟨m,y,_,a,q,z⟩ := (driven h i).covers (o := o) (m := 0) rfl v f
  refine ⟨m,log o y,by rw [onlineExact,a]; rfl,q,?_⟩
  exact (List.reverse_reverse _).trans z

theorem Reached.details {s : SampleOf i} (h : 2 ≤ k) (p : Reached i s) :
    Travel (body i) (initial (grade i) (width i)) s.saved.reverse s.core ∧
    KB.valid (Target.tree i false) s.saved.reverse ∧
    Legal (price i s.core) ∧ Good i (snapshot i s) ∧
    Shape.erase (snapshot i s) = Shape.path s.saved.reverse := by
  obtain ⟨q,o,m,e⟩ := p
  rw [onlineExact] at e
  obtain ⟨x,a,rfl⟩ := Option.map_eq_some_iff.mp e
  have d := walked h (i := i) a
  have l := pathTo (i := i) h a
  rw [frontExact]
  simp only [log,List.reverse_reverse]
  exact ⟨l,(driven h i).valid l,Graph.live d.hit,(enter d).checked.2,silhouette d q⟩

end Machine

end StockSponsor.Live.WOEditor

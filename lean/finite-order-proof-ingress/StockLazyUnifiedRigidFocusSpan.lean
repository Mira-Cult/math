
import StockLazyUnifiedRigidPairIngress

set_option warningAsError true

namespace Aperture.Tier.RigidLazyCompiler
open Aperture.Pure (extend)
open Aperture.Pure.Oracle (Data Job)
open Aperture.Descent (Stream)
open Aperture.Tier.GentzenTypedECompositional.OnlineQuote (Actual Mark)

theorem ActualSame {g : Stream} {j : Job} {x y : Data} {l r : List Mark}
    (a : Actual g j x l) (b : Actual g j y r) : x = y ∧ l = r := by
  induction a generalizing y r with
  | call _ ih =>
    cases b with | call b => obtain ⟨rfl,rfl⟩ := ih b; exact ⟨rfl,rfl⟩
  | beta _ ih =>
    cases b with | beta b => obtain ⟨rfl,rfl⟩ := ih b; exact ⟨rfl,rfl⟩
  | bind _ _ ih jh =>
    cases b with
    | bind b c => obtain ⟨rfl,rfl⟩ := ih b; obtain ⟨rfl,rfl⟩ := jh c; exact ⟨rfl,rfl⟩
  | step _ _ ih jh =>
    cases b with
    | step b c => obtain ⟨rfl,rfl⟩ := ih b; obtain ⟨rfl,rfl⟩ := jh c; exact ⟨rfl,rfl⟩
  | advance _ _ ih jh =>
    cases b with
    | advance b c => obtain ⟨rfl,rfl⟩ := ih b; obtain ⟨rfl,rfl⟩ := jh c; exact ⟨rfl,rfl⟩
  | succ h =>
    cases b with
    | succ e => exact ⟨congrArg (fun n => Data.num (n+1)) (Data.num.inj (h.symm.trans e)),rfl⟩
  | recN h _ ih =>
    cases b with
    | recN e b =>
      have z := Data.num.inj (h.symm.trans e)
      cases z
      obtain ⟨rfl,rfl⟩ := ih b
      exact ⟨rfl,rfl⟩
  | _ => cases b; exact ⟨rfl,rfl⟩

/-- Proof-producing prefix, with inversion into the very same possibly
partial program, not just a sufficient rule for a supplied future tail. -/
inductive FocusSpan : Nat → Job → Job → Prop where
  | empty (j : Job) : FocusSpan 0 j j
  | call {rho : Env} {i j : Nat} {t : Job} {n : Nat} :
      FocusSpan n (.invoke (rho i) (rho j)) t → FocusSpan (n+1) (.run (.call i j) rho) t
  | beta {rho : Env} {m : Pgm} {x : Data} {t : Job} {n : Nat} :
      FocusSpan n (.run m (extend x rho)) t → FocusSpan (n+1) (.invoke (.clos m rho) x) t
  | bind {rho : Env} {m b : Pgm} {x : Data} {t : Job} {n h : Nat} :
      (∀ stream, Actual stream (.run m rho) x (List.replicate h .tick)) →
      FocusSpan n (.run b (extend x rho)) t → FocusSpan (n+h+1) (.run (.bind m b) rho) t
  | comp {s j t : Job} {n h : Nat} : FocusSpan n s j → FocusSpan h j t → FocusSpan (n+h) s t

theorem ticksCons {n : Nat} (marks : List Mark) :
    .tick :: (List.replicate n .tick ++ marks) = List.replicate (n+1) .tick ++ marks := by
  rw [Nat.add_comm n 1]
  change List.replicate 1 .tick ++ (List.replicate n .tick ++ marks) = _
  rw [← List.append_assoc,List.replicate_append_replicate]

theorem FocusSpan.factor {s t : Job} {n : Nat} (p : FocusSpan n s t) :
    ∀ (g : Stream) {v : Data} {m : List Mark}, Actual g s v m ↔
      ∃ tail, m = List.replicate n .tick ++ tail ∧ Actual g t v tail := by
  induction p with
  | empty => intro g v m; simp
  | call p ih =>
    intro g v m
    constructor
    · intro h
      cases h with
      | call replay =>
        obtain ⟨tail,rfl,next⟩ := (ih g).mp replay
        exact ⟨tail,ticksCons tail,next⟩
    · rintro ⟨tail,rfl,h⟩
      rw [← ticksCons]
      exact .call ((ih g).mpr ⟨_,rfl,h⟩)
  | beta p ih =>
    intro g v m
    constructor
    · intro h
      cases h with
      | beta replay =>
        obtain ⟨tail,rfl,next⟩ := (ih g).mp replay
        exact ⟨tail,ticksCons tail,next⟩
    · rintro ⟨tail,rfl,h⟩
      rw [← ticksCons]
      exact .beta ((ih g).mpr ⟨_,rfl,h⟩)
  | @bind rho m b x t n h known p ih =>
    intro g v mark
    have app (tail : List Mark) :
        .tick :: (List.replicate h .tick ++ (List.replicate n .tick ++ tail)) =
          List.replicate (n+h+1) .tick ++ tail := by
      rw [← List.append_assoc,List.replicate_append_replicate,ticksCons,Nat.add_comm n h]
    constructor
    · intro k
      cases k with
      | bind first second =>
        obtain ⟨rfl,rfl⟩ := ActualSame (known g) first
        obtain ⟨tail,rfl,h⟩ := (ih g).mp second
        exact ⟨tail,app tail,h⟩
    · rintro ⟨tail,rfl,k⟩
      rw [← app]
      exact .bind (known g) ((ih g).mpr ⟨_,rfl,k⟩)
  | @comp s j t n h _ _ p q =>
    intro g v mark
    simp only [p,q]
    constructor
    · rintro ⟨_,x,tail,h,k⟩
      exact ⟨tail,by rw [x,h,←List.append_assoc,List.replicate_append_replicate],k⟩
    · rintro ⟨tail,x,k⟩
      exact ⟨_,by rw [x,←List.append_assoc,List.replicate_append_replicate],tail,rfl,k⟩

theorem FocusSpan.toIngress {s t : Job} {n : Nat} (p : FocusSpan n s t) : Ingress n s t := by
  intro g value tail h
  exact (p.factor g).mpr ⟨tail,rfl,h⟩

theorem FocusSpan.actualSpend {s t : Job} {n : Nat} (p : FocusSpan n s t) {g : Stream}
    {v : Data} {l : List Mark} (h : Actual g s v l) :
    ∃ new, Actual g t v new ∧ l.length = n + new.length := by
  obtain ⟨l',e,paid⟩ := (p.factor g).mp h
  exact ⟨l',paid,by simp [e]⟩

#print axioms ActualSame
#print axioms FocusSpan.factor
#print axioms FocusSpan.actualSpend
end Aperture.Tier.RigidLazyCompiler

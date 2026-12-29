import FiniteOrderAnalysis.Internal.ApertureDiagramMoves

/-! Scope support for blank, positive and negative hits, and
the distinct one-older-copy property needed by Replay. -/
namespace Aperture.Names.Mixed.Board
open Z3Source Z3Source.Diagram
variable {M : Henkin 3} {o : Ops} {Y : Type} {a : Y → Assign.Map}
  {G T D H A : Store} {d h s t z : Nat} {i j u f l x : N} {r c : Bool} {m : Link}

theorem replay (w : Read M G .zero A) (v : Cons M G A H) :
    Compat M G H (gap 1) false := by
  have head (c : Bool) (X : Nat) : See M G c .zero X ↔ See M H c .zero X := by
    have a := w (key c)
    have b := v.here (key c)
    exact ⟨fun z => Row.retarget (fits _) b (Row.unique (fits _) a z),
      fun z => Row.retarget (fits _) a (Row.unique (fits _) b z)⟩
  constructor
  · intro c i j e X
    change Move M false c (.lift false (.shift 1)) i j at e
    rw [Move] at e
    rcases e with ⟨_,a,b⟩|⟨x,y,a,b,t⟩
    · rw [seeEq a,seeEq b]; exact head c X
    · rw [seeEq a,seeEq b]
      exact (seeEq (i := x.succ) (j := y) (Equal.symm (by decide) t)).trans
        ((v (key c)).2 y X).symm
  · intro c i j e X
    change Move M true c (.lift false (.shift 1)) i j at e
    rw [Move] at e
    rcases e with ⟨_,a,b⟩|⟨x,y,a,b,t⟩
    · rw [seeEq a,seeEq b]; exact (head c X).symm
    · rw [seeEq a,seeEq b]
      exact ((v (key c)).2 x X).trans (seeEq t)

inductive Scope (M : Henkin 3) (o : Ops) (d : Nat) (T : Store) :
    Nat → Store → Store → Prop where
  | base {A G : Store} : Pivot M o d T A → Cons M T A G → Scope M o d T 0 G T
  | ext {z : Nat} {G D A H K : Store} : Scope M o d T z G D →
      Cons M G A H → Cons M D A K → Scope M o d T (z+1) H K

theorem Scope.entry (p : Scope M o d T z G D) :
    ∃ A, Pivot M o d T A ∧ Read M G (skip z .zero) A := by
  induction p with
  | base q w => exact ⟨_,q,w.here⟩
  | ext _ l _ ih =>
    obtain ⟨A,v,r⟩ := ih
    exact ⟨A,v,(l.there _ _).mpr r⟩

theorem Scope.insert (p : Scope M o d T z G D) :
    Compat M T D (.shift z) false := by
  apply shift
  intro c i B
  induction p with
  | base => rfl
  | ext _ _ v ih => exact ih.trans ((v (key c)).2 _ B).symm

theorem Scope.blank (p : Scope M o d T z G D) :
    Compat M D G (gap z) false := by
  induction p with
  | base _ v => exact stepShift v
  | ext _ l v ih => exact ih.lift v l

theorem Scope.support (p : Scope M o d T z G D) (c : Bool) (ok : (c && z == 0) = false) :
    ∃ H, (∀ u, Selected M G c (skip z .zero) u ↔ Safe M o H d u) ∧
      Compat M H D (hitLink c z) false := by
  cases c
  · obtain ⟨A,v,l⟩ := p.entry
    exact ⟨T,fun u => (l 0 u).trans (v.1 u),p.insert⟩
  · obtain ⟨A,v,l⟩ := p.entry
    obtain ⟨_,F,_,w⟩ := v
    cases p with
    | base => contradiction
    | @ext z G D B H K p a b =>
      obtain ⟨Q,q⟩ := extend M (by decide) T (slot (B 0) F)
      refine ⟨Q,?_,p.insert.pin q b rfl⟩
      intro u
      exact ((a.here 0).roleAt (by decide) _ _ _).trans
        (((l 1).atFamily (by decide) _ _).trans (w _ Q q u))

end Aperture.Names.Mixed.Board

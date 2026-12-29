import FiniteOrderAnalysis.Internal.ApertureHeightMoves

/-! Scope support for blank, positive and negative hits, and
the distinct one-older-copy property needed by Replay. -/
namespace Aperture.Names.Mixed.Height
open Z3Source Z3Source.Diagram
variable {vmax : Nat}
variable {M : Henkin (vmax+3)} {o : Ops vmax} {Y : Type} {a : Y → Assign.Map}
  {G T D H A : Store vmax} {d h s t z : Nat} {i j u f l x : N} {r : Bool} {c : Hue vmax} {m : Link}

theorem replay (w : Read M G .zero A) (v : Cons M G A H) :
    Compat M G H (gap 1) false := by
  have head (c : Hue vmax) (X : Nat) : See M G c .zero X ↔ See M H c .zero X := by
    have a := w (key c)
    have b := v.here (key c)
    exact ⟨fun z => Row.retarget (fits _) b (Row.unique (fits _) a z),
      fun z => Row.retarget (fits _) a (Row.unique (fits _) b z)⟩
  constructor
  · intro c i j e X
    change Move M false c (.lift none (.shift 1)) i j at e
    rw [Move] at e
    rcases e with ⟨_,a,b⟩|⟨x,y,a,b,t⟩
    · rw [seeEq a,seeEq b]; exact head c X
    · rw [seeEq a,seeEq b]
      exact (seeEq (i := x.succ) (j := y) (Equal.symm (by omega) t)).trans
        ((v (key c)).2 y X).symm
  · intro c i j e X
    change Move M true c (.lift none (.shift 1)) i j at e
    rw [Move] at e
    rcases e with ⟨_,a,b⟩|⟨x,y,a,b,t⟩
    · rw [seeEq a,seeEq b]; exact (head c X).symm
    · rw [seeEq a,seeEq b]
      exact ((v (key c)).2 x X).trans (seeEq t)

inductive Scope (M : Henkin (vmax+3)) (o : Ops vmax) (d : Nat) (T : Store vmax) :
    Nat → Store vmax → Store vmax → Prop where
  | base {A G : Store vmax} : Pivot M o d T A → Cons M T A G → Scope M o d T 0 G T
  | ext {z : Nat} {G D A H K : Store vmax} : Scope M o d T z G D →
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

theorem Scope.support (p : Scope M o d T z G D) (c : Hue vmax) (ok : (c.val != 0 && z == 0) = false) :
    ∃ H, (∀ u, Selected M G c (skip z .zero) u ↔ Safe M o H d u) ∧
      Compat M H D (hitLink c z) false := by
  cases c using Fin.cases with
  | zero =>
    obtain ⟨A,v,l⟩ := p.entry
    exact ⟨T,fun u => (l (0 : Hue vmax) u).trans (v.1 u),p.insert⟩
  | succ j =>
    obtain ⟨A,v,l⟩ := p.entry
    cases p with
    | base => simp at ok
    | @ext z G D B H K p a b =>
      obtain ⟨Q,q⟩ := extend M (by omega) T (only j (B j.castSucc))
      refine ⟨Q,?_,p.insert.pin q b j (onlyHere _ _)⟩
      intro u
      have g := fits (k := vmax+3) j.succ
      exact (applyAt (s := axis j.val) g (a.here j.castSucc) _ _ _).trans
        ((familyAt (s := axis j.val) g (l j.succ) _ _).trans (v.2 j _ Q q u))

end Aperture.Names.Mixed.Height

import StockSponsorDelivery

/-!
**Search terms** · application inlet | exact E focus span | erasure |
administrative stutter | same captured caller | no dead inlet

Reach the next application as soon as it is exposed. A reserve that
erases to zero work can only land at another reserve or a branch.
The premises exclude an exhausted budget. Actual live commands prove
this side condition by their shape.
-/

set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Erase
open Aperture.Pure renaming extend → put
open Aperture.Pure.Oracle (E Data Env Job)
open Aperture.Descent (Stream)
open Aperture.Tier.RigidLazyCompiler (FocusSpan QuietCode)
open Aperture.Tier.GentzenTypedECompositional.OnlineQuote (Actual)
open Aperture.Tier.Source.AndIntro (pairBody openBoth)


open Aperture.Tier.RigidLazyCompiler (openFocus)

inductive Linked : Bill → Job → Prop where
  | cap {p : Plan} {s : Layout} {g : Store} {ρ : Env} :
      FitsAt s g ρ → Linked (.cap (p.fill g)) (.run (emit s p) ρ)
  | both {r : Bool} {p q : Plan} {s : Layout} {g : Store} {ρ : Env} :
      FitsAt s g ρ → Linked (.both r (p.fill g) (q.fill g)) (.run (emit s (.both r p q)) ρ)
  | apply {u v : V} {x y : Data} :
      Carries u x → Carries v y → Linked (.apply u v) (.invoke x y)

def waiting : Bill → Prop
  | .cap _ | .both .. => True
  | _ => False

def Prepared (b : Bill) (p : Job) : Prop :=
  ∃ n q, FocusSpan n p q ∧ Linked b q ∧ (n = 0 → waiting b)

theorem Prepared.prepend {n : Nat} {p q : Job} {b : Bill}
    (w : Prepared b q) (h : FocusSpan n p q) : Prepared b p := by
  obtain ⟨m,t,a,d,e⟩ := w
  exact ⟨n+m,t,h.comp a,d,fun hz => e (by omega)⟩

theorem prepare {s : Layout} {g : Store} {ρ : Env}
    (w : FitsAt s g ρ) (p : Plan) (live : p.fill g ≠ .zero) :
    Prepared (p.fill g) (.run (emit s p) ρ) := by
  cases p with
  | stop => exact False.elim (live rfl)
  | reserve p => exact ⟨0,_,.empty _,.cap (p:=p) w,fun _ => True.intro⟩
  | both r p q => exact ⟨0,_,.empty _,.both (r:=r) (p:=p) (q:=q) w,fun _ => True.intro⟩
  | use f x =>
    exact ⟨_,_,enterCall s ρ f x,
      .apply (represents w f) (represents (w.skip _) x),fun h => False.elim (by omega)⟩
  | push x p =>
    have tail := prepare (w.more (represents w x)) p live
    exact tail.prepend (.bind (delivered s ρ x) (.empty _))
  | route is p => exact prepare (w.route is) p live
  | split p =>
    cases g with
    | nil => exact False.elim (live rfl)
    | cons d g =>
      cases d with
      | unit | fn => exact False.elim (live rfl)
      | pair l r =>
        have h : Carries (.pair l r) (ρ (s.slot 0)) := w.slots 0
        generalize eq : ρ (s.slot 0) = x at h
        cases h with
        | @pair _ _ τ left right =>
          exact (prepare (w.openPair left right) p live).prepend
            (openFocus ρ τ (s.slot 0) 1 0 (emit s.openPair p) eq)
termination_by structural p

def height : Bill → Nat
  | .zero | .apply .. => 0
  | .cap b => height b + 1
  | .both _ p q => height p + height q + 1

/-- For an application the focus prefix is genuinely productive, even
if the body can immediately expose its own reserve. -/
theorem focus {b c : Bill} {a : Job} (j : Linked b a)
    (e : b.next? = some c) (live : c ≠ .zero) :
    ∃ n t, FocusSpan n a t ∧ Linked c t ∧
      (n = 0 → waiting c ∧ height c < height b) := by
  cases j with
  | @cap p s g ρ w =>
    cases e
    obtain ⟨n,t,x,y,z⟩ := prepare w p live
    exact ⟨n,t,x,y,fun h => ⟨z h,Nat.lt_succ_self _⟩⟩
  | @both r p q s g ρ w =>
    cases r
    · cases e
      obtain ⟨n,t,x,y,z⟩ := prepare w p live
      exact ⟨n,t,x,y,fun h => ⟨z h,by simp [height] <;> omega⟩⟩
    · cases e
      obtain ⟨n,t,x,y,z⟩ := prepare w q live
      exact ⟨n,t,x,y,fun h => ⟨z h,by simp [height] <;> omega⟩⟩
  | @apply u v x y fn arg =>
    cases fn with
    | unit | pair => contradiction
    | @fn p g ρ s pad fit =>
      cases e
      obtain ⟨n,t,x,y,_⟩ := prepare (FitsAt.more (s:=s) (g:=g) (ρ:=ρ) ⟨pad,fit⟩ arg) p live
      exact ⟨_,t,.beta x,y,fun h => False.elim (by omega)⟩

theorem nonzero {b c : Bill} {n : Nat} (e : Spends n b c) (live : c ≠ .zero) :
    b ≠ .zero := by
  cases e with
  | nil => exact live
  | step e _ => intro h; rw [h] at e; contradiction

theorem travel {b c : Bill} {j : Job} {r : Nat} (h : Linked b j) (e : Spends r b c)
    (live : c ≠ .zero) :
    ∃ n t, FocusSpan n j t ∧ Linked c t ∧
      (n = 0 → 0 < r → waiting c ∧ height c < height b) := by
  induction e generalizing j with
  | nil => exact ⟨0,_,.empty _,h,fun _ bad => False.elim (by omega)⟩
  | @step b u c m e tail ih =>
    obtain ⟨n,t,left,mid,less⟩ := focus h e (nonzero tail live)
    obtain ⟨d,k,right,last,lower⟩ := ih mid live
    refine ⟨n+d,k,left.comp right,last,?_⟩
    intro zero _
    have prev := less (by omega)
    cases m with
    | zero => cases tail; exact prev
    | succ i =>
      obtain ⟨wait,dec⟩ := lower (by omega) (by omega)
      exact ⟨wait,Nat.lt_trans dec prev.2⟩

#print axioms prepare
#print axioms focus
#print axioms travel

end StockSponsor.Erase

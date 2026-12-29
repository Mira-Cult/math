import GradedClocks.Internal.ApertureTierProofBudget
namespace Aperture.Tier.Native.Ask.Static
open Bridge Aperture.Pure.Online
open Aperture.Syntax (Proper Argument)
open Meter (keep keepVar keepLam keepApp keepSpec keepGen wrk extra)
open F3 (annotation level)
variable {Γ : List Proper} {a b : Proper} {m n : Pure.S}
variable (c : Bool)

def cash (d : Pure.CBV Γ m a) := keep c (embed (Nat.le_refl 1) d)

theorem var {i} (h : Γ[i]? = some a) :
    cash c (.var h) = wrk c (annotation a) := rfl

theorem lam (d : Pure.CBV (a::Γ) m b) :
    cash c (.lam d) = max (wrk c (annotation (.arr a b))) (cash c d) := by
  unfold cash; erw [embed,keepLam]; rfl

theorem app (f : Pure.CBV Γ m (.arr a b)) (x : Pure.CBV Γ n a) :
    cash c (.app f x) = max (cash c f) (cash c x) := by
  unfold cash; erw [embed,keepApp]; rfl

theorem gen {op} (v : Pure.ValueForm m) (d : Pure.CBV (Γ.map (Pure.bump op)) m a) :
    cash c (Pure.CBV.gen (Γ := Γ) v d) =
      max (wrk c (annotation (.all op a))) (cash c d) := by
  unfold cash; erw [embed,keepGen]
  erw [keepErase]
  all_goals first | rfl | exact (F3.context _ _).symm

theorem spec (x : Argument) (d : Pure.CBV Γ m (.all x.operator a)) :
    cash c (.spec x d) = max (extra c (level x.operator) (annotation x.body) (annotation a))
      (cash c d) := by
  unfold cash; erw [embed]
  erw [keepErase]
  · erw [keepSpec]; rfl
  all_goals first | rfl | exact (F3.specialized _ _).symm

theorem shift {Δ : List Proper} {v : Pure.S}
    (e : Pure.CBV Γ m a = Pure.CBV Δ v b) (d : Pure.CBV Γ m a)
    (ctx : Γ = Δ) (term : m = v) (res : a = b) :
    cash c (Eq.mp e d) = cash c d := by
  cases ctx; cases term; cases res; rfl

def quota (c : Bool) := if c then 0 else 24

theorem zero (Γ : List Proper) : cash c (Pure.Online.zeroTyped Γ) ≤ quota c := by
  erw [Pure.Online.zeroTyped,gen,lam,lam,var]
  cases c <;> decide +kernel

theorem succ (Γ : List Proper) : cash c (Pure.Online.succTyped Γ) ≤ quota c := by
  erw [Pure.Online.succTyped,lam,gen,lam,lam,app,var,app,app,atType,spec,var,var,var]
  cases c <;> decide +kernel


theorem select (Γ : List Proper) (s : Bool) : cash c (getTyped Γ s) ≤ quota c := by
  cases s <;> erw [getTyped,lam,lam,var] <;> cases c <;> decide +kernel

theorem make (Γ : List Proper) : cash c (mkTyped Γ) ≤ quota c := by
  erw [mkTyped,lam,lam,lam,app,app,var,var]
  cases c <;> decide +kernel

theorem projected (Γ Δ : List Proper) (s : Bool) : cash c (projTyped Γ s Δ) ≤ quota c := by
  erw [projTyped,app,var]
  refine Nat.max_le.mpr ⟨?_,select c _ _⟩
  cases c <;> decide +kernel

theorem loop (x : Pure.CBV Γ m Pure.N) (z : Pure.CBV Γ n Pure.N)
    {w : Pure.S} (s : Pure.CBV (Pair::Γ) w Pure.N)
    (hx : cash c x ≤ quota c) (hz : cash c z ≤ quota c)
    (hs : cash c s ≤ quota c) : cash c (loopTyped x z s) ≤ quota c := by
  erw [loopTyped,app,app,app,atType,spec,lam,app,app,app,app,app,app,var]
  simp only [Nat.max_le]
  repeat' apply And.intro
  all_goals first | assumption | exact make _ _ | exact select _ _ _ |
    exact projected _ _ _ _ | exact succ _ _ | exact zero _ _ | skip
  all_goals cases c <;> decide +kernel


variable {q : Nat} {x : Fin q → Frag}
theorem step (h : ∀ i, Pure.Online.Typed Γ (x i)) (u : ∀ i Δ, cash c (h i Δ) ≤ quota c)
    (Δ : List Proper) (i : Fin (q+2)) (Θ : List Proper) :
    cash c (stepTypedPR h Δ i Θ) ≤ quota c := by
  refine Fin.cases (projected c _ _ false) (fun j => ?_) i
  refine Fin.cases (projected c _ _ true) (fun k => ?_) j
  unfold stepTypedPR
  erw [shift,shift]
  · exact u k (Θ ++ Pair :: Δ)
  all_goals first | rfl | simp
  change x k _ = x k (Θ.length+1+Δ.length)
  exact congrArg _ (by omega)

theorem emitted (p : PR q) (h : ∀ i, Pure.Online.Typed Γ (x i)) (u : ∀ i Δ, cash c (h i Δ) ≤ quota c)
    (Δ : List Proper) : cash c (emitTyped p h Δ) ≤ quota c := by
  induction p generalizing Γ Δ with
  | zero => exact zero _ _
  | succ => erw [emitTyped,app]; exact Nat.max_le.mpr ⟨succ c _,u 0 Δ⟩
  | proj i => exact u i Δ
  | comp f gs i j => rw [emitTyped]; exact i _ (fun a => j a h u) _
  | recN b g i j =>
    rw [emitTyped]
    exact loop c _ _ _ (u 0 Δ) (i (fun a => h a.succ) (fun a => u a.succ) Δ)
      (j _ (step c (fun a => h a.succ) (fun a => u a.succ) Δ) [])

theorem twoArgsCash (Γ : List Proper) (i : Fin 2) (Δ) :
    cash c (twoTyped Γ i Δ) ≤ quota c := by
  refine Fin.cases ?_ (fun j => ?_) i
  · erw [twoTyped,var]
    cases c <;> decide +kernel
  · erw [twoTyped,var]
    cases c <;> decide +kernel

theorem binary (p : PR 2) (Γ) : cash c (binaryTyped p Γ) ≤ quota c := by
  erw [binaryTyped,lam,lam]
  refine Nat.max_le.mpr ⟨?_,Nat.max_le.mpr ⟨?_,emitted c _ _ (twoArgsCash c Γ) []⟩⟩
  all_goals cases c <;> decide +kernel

theorem proceed (Γ) : cash c (proceedTyped Γ) ≤ quota c := by
  erw [proceedTyped,lam,lam,app,var,app,app,var]
  simp only [Nat.max_le]
  repeat' apply And.intro
  all_goals first | exact binary _ _ _ | cases c <;> decide +kernel

theorem push (p : PR 2) (Γ) : cash c (pushTyped p Γ) ≤ quota c := by
  erw [pushTyped,lam,lam,lam,app,app,app,atType,spec,app,app,var]
  simp only [Nat.max_le]
  repeat' apply And.intro
  all_goals first | exact binary _ _ _ | exact proceed _ _ | skip
  all_goals repeat' first | erw [lam] | erw [var]
  all_goals cases c <;> decide +kernel

variable {e : Pure.Online.Test} (L : Pure.Online.Library e)
theorem force (su : ∀ Γ, cash c (L.succ.typed Γ) ≤ quota c) : cash c (forceTyped L) ≤ quota c := by
  erw [forceTyped,lam,lam,app,app,app,app]
  repeat' first | erw [lam] | erw [var] | erw [spec]
  simp only [Nat.max_le]
  repeat' apply And.intro
  all_goals first | exact su _ | skip
  all_goals cases c <;> decide +kernel

theorem draw (Γ) :
    cash c (Pure.CBV.draw (Γ := Γ)) ≤ quota c := by
  cases c <;> exact of_decide_eq_true rfl

theorem stride (pu : ∀ Γ, cash c (L.push.typed Γ) ≤ quota c) (Γ) :
    cash c (Pure.Online.stepTyped L Γ) ≤ quota c := by
  erw [Pure.Online.stepTyped,lam,lam,lam,app,app,app]
  simp only [Nat.max_le]
  repeat' apply And.intro
  all_goals first | exact pu _ | exact draw _ _ | skip
  all_goals repeat' first | erw [lam] | erw [app] | erw [var]
  all_goals cases c <;> decide +kernel

theorem service (pu : ∀ Γ, cash c (L.push.typed Γ) ≤ quota c)
    (mi : ∀ Γ, cash c (L.missing.typed Γ) ≤ quota c) (fe : ∀ Γ, cash c (L.fetch.typed Γ) ≤ quota c)
    (Γ) : cash c (readTyped L Γ) ≤ quota c := by
  erw [readTyped,lam,lam,lam,app,app,app,app,iterAt,spec,app,app]
  simp only [Nat.max_le]
  repeat' apply And.intro
  all_goals first | exact stride c L pu _ | exact mi _ | exact fe _ | skip
  all_goals repeat' first | erw [lam] | erw [app] | erw [var]
  all_goals try simp only [Nat.max_le]
  repeat' apply And.intro
  all_goals first | exact fe _ | cases c <;> decide +kernel

theorem exactLibrary (p : PR 2) : libraryCost c (library p) = quota c := by
  have ht : wrk c (.arr (annotation Read) Native.I) = quota c := by
    cases c <;> decide +kernel
  unfold libraryCost
  rw [ht]
  exact Nat.max_eq_left (Nat.max_le.mpr ⟨zero c _,
    Nat.max_le.mpr ⟨force c _ (succ c),service c _ (push c p) (binary c _) (binary c _) []⟩⟩)

end Aperture.Tier.Native.Ask.Static

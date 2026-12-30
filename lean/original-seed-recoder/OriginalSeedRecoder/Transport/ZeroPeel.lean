import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.ZeroEntries
import OriginalSeedRecoder.Transport.ZeroIntro

/-! Cast rows do not consume a machine step. At a closed build slot,
their equality certificates compare literal values; strip an arbitrary
prefix in a primitive recursion before choosing the next action. -/
namespace Aperture.PRA.Finite.Expr.Data
open Bridge Code Rows
open BoolCode (both either lt test no)
variable {M : Type} [Ops M] [Model M]

open Exec (eqv eqvHit eqvMiss)
def peelLast (u : M) := eqv (kOf (head (F (F u)))) (lit 6) (F (G u)) (F (F u))
def peel : Recursor := ⟨Z,Z,Z,peelLast sym⟩
def clean (c : M) := peel.go c Z

declare_model_quote qClean for clean [c] at x
theorem cleanEq (a l r : M) : clean (tree a l r) =
    eqv (kOf a) (lit 6) (clean l) (tree a l r) := by
  rw [clean,Recursor.fork]
  simp only [peel,peelLast,omega_quote,sym,fstPair,sndPair,tagTree]
  rfl

def peelTest (d γ p t e c : M) :=
  either (no ((instanceOf actual W).entriesN γ d (px e) (py e) (ty e) e))
    (either (no (typedN actual d Z (ty e) p t c))
      (both (typedN actual d Z (ty e) p t (clean c)) (no (test (kOf (head (clean c))) (lit 6)))))

theorem peelIff (d γ p t e c : M) : peelTest d γ p t e c = O ↔
    (Entries actual W γ d (px e) (py e) (ty e) e →
      Typed actual d Z (ty e) p t c →
        Typed actual d Z (ty e) p t (clean c) ∧ kOf (head (clean c)) ≠ lit 6) := by
  simp only [peelTest,Entries,Runtime.Entries,Typed,BoolCode.either_iff,BoolCode.no_iff,
    BoolCode.both_iff,BoolCode.test_iff,Ne]
  exact ⟨fun h x y => (h.resolve_left (fun n => n x)).resolve_left (fun n => n y),
    fun h => Classical.or_iff_not_imp_left.mpr (fun x =>
      Classical.or_iff_not_imp_left.mpr (fun y => h (Classical.byContradiction x)
        (Classical.byContradiction y)))⟩

def peelCase (c u : M) := peelTest (dOf u) (namesOf u) (typesOf u) (ticketOf u) (outOf u) c

theorem peelCheck (c u : M) : peelCase c u = O := by
  refine byNodes (fun c u => peelCase c u = O)
    ⟨peelCase (F sym) (G sym),?_⟩ (fun _ u => u) (fun _ u => u)
    (by cert_matrix) (by cert_matrix) ?_ ?_ c u
  · intro z;simp only [peelCase,peelTest,omega_quote,sym]
  · intro z;apply (peelIff ..).mpr;intro _ h;exact False.elim (noEmpty _ _ _ _ _ _ h)
  · intro a l r v hl _
    apply (peelIff ..).mpr
    intro env h
    rw [cleanEq]
    by_cases eq : kOf a = lit 6
    · rw [eqvHit _ _ eq]
      have q : mark (lit 6) (aOf a) (bOf a) (iOf a) (qOf a) (rOf a) = a := by
        rw [← eq,showMark]
      rw [← q] at h
      obtain ⟨b,g⟩ := row6.mp h
      have same := g.closed env.noBot
      rw [same] at b
      exact (peelIff ..).mp hl env b
    · rw [eqvMiss _ _ eq,tagTree]
      exact ⟨h,eq⟩

theorem cleanTyped {d γ p t e c x y g : M} (env : Entries actual W γ d x y g e)
    (h : Typed actual d Z g p t c) :
    Typed actual d Z g p t (clean c) ∧ kOf (head (clean c)) ≠ lit 6 := by
  have checked := peelCheck c (scope d γ p t e)
  simp only [peelCase,dOf,namesOf,typesOf,ticketOf,outOf,scope,fstPair,sndPair,peelIff] at checked
  rw [env.proj.2.2,env.proj.2.1,env.proj.1] at checked
  exact checked env h

#print axioms cleanTyped
end Aperture.PRA.Finite.Expr.Data

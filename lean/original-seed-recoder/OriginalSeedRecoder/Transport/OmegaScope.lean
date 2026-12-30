import OriginalSeedRecoder.Transport.OmegaMemSub
import OriginalSeedRecoder.Transport.ZeroContext
namespace Aperture.PRA.Finite.View
open Bridge Code Expr
open Exec (eqv eqvHit eqvMiss less leOrLt)
variable {M : Type} [Ops M] [Model M]

open Rows
/-! The scope is the pair of a numerical-expression stack and a
sorted stack (binder predecessor, expression). A physical age counts
*all* intervening non-numerical binders, irrespective of their colour. -/

def push (e s x : M) := cond s (pairN (consN x (F e)) (G e))
    (pairN (F e) (consN (pairN (P s) x) (G e)))
def pack2 (f : PR 1) : PR 2 := one f (pair (.proj 0) (.proj 1))
def cvN : PR 2 := pack2 (changeAt (F sym) (G sym))
def cvX : PR 2 := pack2 (onPt (F sym) (G sym))
def ns (u e : M) := at2 (Pool.mapped cvN) u e
def xs (u e : M) := at2 (Pool.mapped cvX) u e
def chScope (u e : M) := pairN (ns u (F e)) (xs u (G e))
def wkScope (e : M) := chScope (raising Z O) e
def enter (e s : M) := push (wkScope e) s (variableN Z)
def Normal (e : M) := chScope (raising Z Z) e = e

theorem pack2E (f : PR 1) (u x : M) : at2 (pack2 f) u x = at1 f (pairN u x) := by
  unfold at2 pack2;rw [oneE,pairE,Equations.proj,Equations.proj];rfl
theorem cvNE (u x : M) : at2 cvN u x = changeAt u x := by
  rw [cvN,pack2E];simp only [omega_quote,fstPair,sndPair]
theorem cvXE (u x : M) : at2 cvX u x = onPt u x := by
  rw [cvX,pack2E];simp only [omega_quote,fstPair,sndPair]

theorem pushZ (e x : M) : push e Z x = pairN (consN x (F e)) (G e) := condZ ..
theorem pushS (e s x : M) : push e (S s) x = pairN (F e) (consN (pairN s x) (G e)) := by
  rw [push,condS,predS]

theorem nsNil (u : M) : ns u Z = Z := mapNil ..
theorem xsNil (u : M) : xs u Z = Z := mapNil ..
theorem nsCons (u x l : M) : ns u (consN x l) = consN (changeAt u x) (ns u l) := by
  rw [ns,mapCons,cvNE,ns]
theorem xsCons (u x l : M) : xs u (consN x l) = consN (onPt u x) (xs u l) := by
  rw [xs,mapCons,cvXE,xs]
theorem nsWidth (u l : M) : width (ns u l) = width l := Pool.mappedWidth ..
theorem xsWidth (u l : M) : width (xs u l) = width l := Pool.mappedWidth ..
theorem nsSlot (u : M) {i l : M} (h : i <ₚ width l) : slot i (ns u l) = changeAt u (slot i l) := by
  rw [ns,Pool.mappedSlot _ _ h,cvNE]
theorem xsSlot (u : M) {i l : M} (h : i <ₚ width l) : slot i (xs u l) = onPt u (slot i l) := by
  rw [xs,Pool.mappedSlot _ _ h,cvXE]
theorem onPair (u s x : M) : onPt u (pairN s x) = pairN s (changeAt u x) := by
  rw [onPt,point,fstPair,sndPair]
theorem chPush (u e s x : M) : chScope u (push e s x) = push (chScope u e) s (changeAt u x) := by
  rcases casesZS s with rfl|⟨s,rfl⟩
  · simp only [chScope,pushZ,fstPair,sndPair,nsCons]
  · simp only [chScope,pushS,fstPair,sndPair,xsCons,onPair]

theorem chWeak (u e : M) : chScope (changeUp u) (wkScope e) = wkScope (chScope u e) := by
  simp only [wkScope,chScope,fstPair,sndPair,Expr.pairEq]
  constructor
  · apply sameRows (by simp only [nsWidth])
    intro i h;rw [nsWidth,nsWidth] at h
    rw [nsSlot _ (by rw [nsWidth];exact h),nsSlot _ h,
      nsSlot _ (by rw [nsWidth];exact h),nsSlot _ h,chRaise,chRaise,chWk]
  · apply sameRows (by simp only [xsWidth])
    intro i h;rw [xsWidth,xsWidth] at h
    rw [xsSlot _ (by rw [xsWidth];exact h),xsSlot _ h,
      xsSlot _ (by rw [xsWidth];exact h),xsSlot _ h]
    simp only [onPt,point,fstPair,sndPair,chRaise,chWk]

theorem chEnter (u e s : M) : chScope (changeUp u) (enter e s) = enter (chScope u e) s := by
  rw [enter,enter,chPush,chWeak,chFresh]

theorem normalIff {e : M} : Normal e ↔
    (∀ i, i <ₚ width (F e) → machine.normal (slot i (F e))) ∧
    (∀ i, i <ₚ width (G e) → machine.normal (G (slot i (G e)))) := by
  let u : M := raising Z Z
  have root : Normal e ↔ ns u (F e) = F e ∧ xs u (G e) = G e := by
    rw [←Expr.pairEq,pair_decode];rfl
  rw [root]
  constructor
  · rintro ⟨a,b⟩
    constructor
    · intro i h;rw [←chNormal,←nsSlot _ h,a]
    · intro i h;rw [←chNormal,←onTerm,←xsSlot _ h,b]
  · rintro ⟨a,b⟩
    constructor
    · apply sameRows (nsWidth ..)
      intro i h;rw [nsWidth] at h;rw [nsSlot _ h];exact (chNormal _).mpr (a i h)
    · apply sameRows (xsWidth ..)
      intro i h;rw [xsWidth] at h;rw [xsSlot _ h,onNormal (b i h)]

theorem normalScope (u e : M) : Normal (chScope u e) := by
  have n (x : M) : machine.normal (changeAt u x) := by
    rw [changeAt]
    rcases casesZS (F u) with k|⟨j,k⟩
    · rw [k,condZ];exact machine.normalPlug ..
    · rw [k,condS];exact machine.normalShift ..
  rw [normalIff,chScope,fstPair,sndPair,nsWidth,xsWidth]
  constructor
  · intro i h;rw [nsSlot _ h];exact n _
  · intro i h;rw [xsSlot _ h,onTerm];exact n _

theorem normalPush {e x : M} (s : M) (he : Normal e) (hx : machine.normal x) : Normal (push e s x) := by
  rw [Normal,chPush,he,chStrong hx]
theorem normalEnter (e s : M) : Normal (enter e s) :=
  normalPush s (normalScope _ _) (machine.normalVar _)

@[omega_quote] theorem qpush (a b c : PR 1) (v : M) :
    at1 (push a b c) v = push (at1 a v) (at1 b v) (at1 c v) := by simp only [push,omega_quote]
@[omega_quote] theorem qScope (a b : PR 1) (v : M) :
    at1 (chScope a b) v = chScope (at1 a v) (at1 b v) := by simp only [chScope,ns,xs,omega_quote]
@[omega_quote] theorem qwkScope (a : PR 1) (v : M) :
    at1 (wkScope a) v = wkScope (at1 a v) := by simp only [wkScope,raising,omega_quote]
@[omega_quote] theorem qenter (a b : PR 1) (v : M) :
    at1 (enter a b) v = enter (at1 a v) (at1 b v) := by simp only [enter,omega_quote]

#print axioms chWeak
#print axioms normalIff
#print axioms normalEnter
end Aperture.PRA.Finite.View

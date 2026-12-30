import OriginalSeedRecoder.Transport.PrinterProfile

/-! Contextual reduction for an arbitrary machine with syntax-controlled
    branching. A second call may depend on the first answer. The ambient
    stack is never truncated, and a branch may change all non-syntax fields. -/
namespace Aperture.PRA.Finite.Printer
open Bridge Code
open Graded.PrimitiveDescent
open Graded.PrimitiveDescent.Walk
variable {M : Type} [Ops M] [Model M]

structure Schema where
  w : Machine
  field : E
  geometry : Profile

namespace Schema
variable (c : Schema)

def syntaxN (i : M) := at1 c.field i
def steps (i : M) := c.geometry.time (c.syntaxN i)
def output (i : M) := result c.w (quadruple (c.syntaxN i)) i
def Checks (i s : M) := c.steps i ≤ₚ quadruple (c.syntaxN i) ∧
  Call c.w i (c.steps i) (c.output i) s

def Local (i : M) :=
  let x := c.syntaxN i
  let t := c.geometry.mode x
  (t = Z ∧ ∃ v, at1 c.w.enter i = ret v) ∨
  (t ≠ Z ∧ ∃ j k, at1 c.w.enter i = req j k ∧
    c.syntaxN j = c.geometry.L x ∧
    ((t = O ∧ ∀ v, ∃ y, at1 c.w.back (pairN k v) = ret y) ∨
     (t ≠ O ∧ ∀ v, ∃ l r, at1 c.w.back (pairN k v) = req l r ∧
       c.syntaxN l = c.geometry.R x ∧
       ∀ u, ∃ y, at1 c.w.back (pairN r u) = ret y)))

def Valid (M : Type) [Ops M] := c.geometry.Safe M ∧ ∀ i : M, c.Local i

def fstCmd (i : M) := at1 c.w.enter i
def firstI (i : M) := P (F (c.fstCmd i))
def sndCmd (i : M) := at1 c.w.back (pairN (G (c.fstCmd i)) (c.output (c.firstI i)))
def secondI (i : M) := P (F (c.sndCmd i))

def Lcheck (i s : M) := c.Checks (c.firstI i) (consN (G (c.fstCmd i)) s)
def Rcheck (i s : M) := c.Checks (c.secondI i) (consN (G (c.sndCmd i)) s)

theorem fix {i y s : M}
    (b : c.steps i ≤ₚ quadruple (c.syntaxN i))
    (empty : Call c.w i (c.steps i) y Z)
    (walk : Call c.w i (c.steps i) y s) :
    c.Checks i s := by
  have e : c.output i = y := complete empty b
  rw [Checks,e];exact ⟨b,walk⟩

theorem step (ok : c.Valid M) (i s : M)
    (l : c.syntaxN (c.firstI i) <ₚ c.syntaxN i → c.Lcheck i Z ∧ c.Lcheck i s)
    (r : c.syntaxN (c.secondI i) <ₚ c.syntaxN i → c.Rcheck i Z ∧ c.Rcheck i s) :
    c.Checks i s := by
  rcases ok.2 i with ⟨e,y,st⟩|⟨e,j,k,st,a,m⟩
  · apply c.fix (y:=y)
    · rw [steps,c.geometry.terminal e];exact leZ _
    · rw [steps,c.geometry.terminal e];exact leaf st
    · rw [steps,c.geometry.terminal e];exact leaf st
  obtain ⟨u,v⟩ := c.geometry.dropsAt ok.1 e
  have fl : c.firstI i = j := by rw [firstI,fstCmd,st,req,fstPair,predS]
  have la := l (by rw [fl,a];exact u)
  simp only [Lcheck,fl,fstCmd,st,req,sndPair] at la
  have hr : S (c.syntaxN j ⊕ₚ c.geometry.R (c.syntaxN i)) ≤ₚ c.syntaxN i := by
    rw [a];exact ok.1 _ e
  rcases m with ⟨d,b⟩|⟨d,b⟩
  · obtain ⟨y,w⟩ := b (c.output j)
    have eq : c.steps i = S (S (c.steps j)) := by
      rw [steps,c.geometry.oneChild ok.1 d,← a];rfl
    apply c.fix (y:=y)
    · rw [eq]
      exact leTrans (leParts _ _) (slack hr la.1.1 (leZ _))
    · rw [eq];exact single st la.1.2 w
    · rw [eq];exact single st la.2.2 w
  · obtain ⟨z,b,w,q,dest⟩ := b (c.output j)
    obtain ⟨y,last⟩ := dest (c.output z)
    have sw : c.sndCmd i = req z b := by
      rw [sndCmd,fl,fstCmd,st,req,sndPair];exact w
    have sr : c.secondI i = z := by rw [secondI,sw,req,fstPair,predS]
    have rb := r (by rw [sr,q];exact v)
    simp only [Rcheck,sr,sw,req,sndPair] at rb
    have eq : c.steps i = S (S (c.steps j)) ⊕ₚ S (S (c.steps z)) := by
      rw [steps,c.geometry.twoChildren ok.1 e d,← a,← q];rfl
    apply c.fix (y:=y)
    · rw [eq]
      rw [← q] at hr
      exact slack hr la.1.1 rb.1.1
    · rw [eq];exact double st la.1.2 w rb.1.2 last
    · rw [eq];exact double st la.2.2 w rb.2.2 last

#print axioms step
end Schema
end Aperture.PRA.Finite.Printer
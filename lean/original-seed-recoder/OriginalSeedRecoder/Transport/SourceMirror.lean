import OriginalSeedRecoder.Transport.SourceDisplace

/-! Changing ghost information cannot alter the computation of any
    input slot. This includes malformed formulas: an ordinary bounded
    iteration is synchronized at each turn, with no typing premise. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss ltLit)
open BoolCode (both either)
namespace Relay
open Checker (bin normT normN normF dataN pairEq FormData formShape termSub)
variable {M : Type} [Ops M] [Model M]
variable {s i j k e d a b x y t c n f r l u w h v D g : M}

variable {z u' t' : M}

def Mirrors (z t : M) := scope z = scope t ∧ ports z = ports t

theorem Mirrors.growEq (h : Mirrors z t) (a : M) : Mirrors (grow z a) (grow t a) := by
  simp only [Mirrors,scopeGrow,portsGrow,h.1,h.2,and_self]
theorem Mirrors.select (h : Mirrors z t) (g : Mirrors u' t') (x y : M) :
    Mirrors (eqv x y z u') (eqv x y t t') := by
  by_cases a : x = y
  · rw [eqvHit _ _ a,eqvHit _ _ a];exact h
  rw [eqvMiss _ _ a,eqvMiss _ _ a];exact g
theorem Mirrors.choose (h : Mirrors z t) (g : Mirrors u' t') (x : M) :
    Mirrors (cond x z u') (cond x t t') := by
  by_cases a : x = Z
  · rw [a,condZ,condZ];exact h
  rw [condNZ a,condNZ a];exact g
theorem Mirrors.below (h : Mirrors z t) (g : Mirrors u' t') (x y : M) :
    Mirrors (Exec.less x y z u') (Exec.less x y t t') := by
  rcases Exec.leOrLt y x with a|a
  · rw [Exec.large a,Exec.large a];exact g
  rw [Exec.small a,Exec.small a];exact h

def mirrorCursor (l r : M) :=
  F l = F r ∧ F (G l) = F (G r) ∧ Mirrors (G (G l)) (G (G r))

theorem mirrorPack (eq : Mirrors z t) (b x : M) :
    mirrorCursor (pack x b z) (pack x b t) := by
  simp only [mirrorCursor,pack,fstPair,sndPair,eq,true_and]

theorem mirrorTurn {l r : M} (h : mirrorCursor l r) : mirrorCursor (at1 turn l) (at1 turn r) := by
  obtain ⟨x,b,z,rfl⟩ : ∃ x b z, l = pack x b z :=
    ⟨_,_,_,by rw [pack,pair_decode,pair_decode]⟩
  obtain ⟨y,c,t,rfl⟩ : ∃ y c t, r = pack y c t :=
    ⟨_,_,_,by rw [pack,pair_decode,pair_decode]⟩
  simp only [mirrorCursor,pack,fstPair,sndPair] at h
  obtain ⟨rfl,rfl,eq⟩ := h
  by_cases a : F x = lit 4
  · rw [turnEq,turnEq,advanceD,advanceD,eqvHit _ _ a,eqvHit _ _ a,target,target,eq.1]
    exact mirrorPack (eq.growEq _) _ _
  rw [turnStop a,turnStop a];exact mirrorPack eq _ _

theorem mirrorRun (eq : Mirrors z t) (b x k : M) :
    mirrorCursor (run turn k (pack x b z)) (run turn k (pack x b t)) := by
  refine Model.induction
    (fun i => mirrorCursor (run turn i (pack x b z)) (run turn i (pack x b t)))
    (by unfold mirrorCursor Mirrors scope ports;pra_matrix) ?_ ?_ k
  · rw [runZ,runZ];exact mirrorPack eq _ _
  · intro i ih;rw [runS,runS];exact mirrorTurn ih

theorem mirrorZone (h : Mirrors z t) (b j a : M) :
    Mirrors (finalZone j a b z) (finalZone j a b t) := by
  simp only [finalZone,orZone,joined,opposed,target,existential,h.1]
  exact (h.choose (h.growEq _) _).select ((h.growEq _).select
    ((h.growEq _).select (((h.growEq _).growEq _).select
      ((h.growEq _).below h _ _) _ _) _ _) _ _) _ _

theorem mirrorSink {z t : M} (eq : scope z = scope t ∧ ports z = ports t) (b x : M) :
    scope (sink b z x) = scope (sink b t x) ∧ ports (sink b z x) = ports (sink b t x) := by
  have h : mirrorCursor (drift x b z) (drift x b t) := mirrorRun eq b x (S x)
  simp only [sink,h.1,h.2.1]
  exact mirrorZone h.2.2 _ _ _

#print axioms mirrorSink
end Relay
end Aperture.PRA.Finite.Expr.Plain

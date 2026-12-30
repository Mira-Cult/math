import OriginalSeedRecoder.Transport.OmegaCellM
namespace Aperture.PRA.Finite.View
open Bridge Code Expr
open Exec (eqv eqvHit eqvMiss less leOrLt)
variable {M : Type} [Ops M] [Model M]

open Aperture.PRA.Finite.Printer (arrN blankN hitN boxN cardHeight maximumN maxLeft maxRight)
open Aperture.PRA.Finite.Expr.Plain (nativeB Wired hitWN)
local notation "printW" => Aperture.PRA.Finite.Printer.cardN
variable {v d w u z a b x y c i s t r f : M}
open Aperture.PRA.Finite.Expr.Plain (noWire dblWN andWN orWN bothWN quantWN memberWN equalWN)

open Aperture.PRA.Finite.Expr.Plain (basisN rootMN rootBN expandN specWireN unboxWireN markN)
open Aperture.Graded.PrimitiveDescent.Walk (grow)

/-! Explicit two-child induction. A child uses a weaker target sort;
no unbounded quantifier over a nonstandard formula is used. -/
def packMem (v d z w u x a y b : M) :=
  pairN (pairN (pairN v d) z) (pairN (pairN w (pairN x a)) (pairN u (pairN y b)))

def WMem (s v d z w u x a y b : M) :=
  Cell v w z s x a → Cell v u z (S s) y b →
    Span v d (memberWN s w u) z (mem s x y) (mem s a b)

def memCase (s e : M) :=
  WMem s (F (F (F e))) (G (F (F e))) (G (F e)) (F (F (G e))) (F (G (G e)))
    (F (G (F (G e)))) (G (G (F (G e)))) (F (G (G (G e)))) (G (G (G (G e))))

def through (s p : M) := over s (over (S s) p)

def pickL (s e : M) :=
  packMem (F (F (F e))) (G (F (F e))) (more s (S (G (F e)))) blankN (F (F (G e)))
    fresh fresh (through s (F (G (F (G e))))) (through s (G (G (F (G e)))))

def pickR (s e : M) :=
  packMem (F (F (F e))) (G (F (F e))) (more s (S (G (F e)))) blankN blankN
    fresh fresh (over s fresh) (over s fresh)

def gateL (s e : M) := cellN (F (F (F e))) (F (F (G e))) (G (F e)) s
    (F (G (F (G e)))) (G (G (F (G e))))
def gateR (s e : M) := cellN (F (F (F e))) (F (G (G e))) (G (F e)) (S s)
    (F (G (G (G e)))) (G (G (G (G e))))
def judgeMem (s e : M) := spanN (F (F (F e))) (G (F (F e)))
    (memberWN s (F (F (G e))) (F (G (G e)))) (G (F e))
    (mem s (F (G (F (G e)))) (F (G (G (G e)))))
    (mem s (G (G (F (G e)))) (G (G (G (G e)))))

def memCaseTest : Test (M:=M) fun u => memCase (F u) (G u) :=
  (show Test (M:=M) (fun u => gateL (F u) (G u) = O) from
    ⟨gateL (F sym) (G sym),by intro u;simp only [gateL,omega_quote]⟩).imp
  ((show Test (M:=M) (fun u => gateR (F u) (G u) = O) from
    ⟨gateR (F sym) (G sym),by intro u;simp only [gateR,omega_quote]⟩).imp
    ⟨judgeMem (F sym) (G sym),by intro u; simp only [judgeMem,omega_quote,spanIff]⟩)

theorem memAt (s v d z w u x a y b : M) :
    memCase s (packMem v d z w u x a y b) ↔ WMem s v d z w u x a y b := by
  simp only [memCase,packMem,fstPair,sndPair]

theorem memStart (e : M) : memCase Z e := by
  intro p q
  obtain ⟨l,n⟩ := cellZero.mp p
  rw [memberZero,memZero,memZero,l]
  exact (q.use (.inl rfl) n).dbl

theorem memNext (t e : M) (l : memCase t (pickL t e)) (r : memCase t (pickR t e)) :
    memCase (S t) e := by
  intro p q
  rw [pickL,memAt] at l
  rw [pickR,memAt] at r
  have h := p.under (S t)
  have a := q.under (S t)
  have n := newCell (v:=F (F (F e))) (G (F e)) (S t)
  rw [moreSucc] at h a n
  have L := l (newCell _ _) (h.under _)
  have R := r (newCell _ _) (n.under _)
  rw [memberSucc,memSucc,memSucc,eqSucc,eqSucc]
  exact ((L.iffW R).quant.arr (a.use (.inr (Equations.nz _)) (machine.normalVar _)).dbl).box

theorem wireMem (p : Cell v w z s x a) (q : Cell v u z (S s) y b) :
    Span v d (memberWN s w u) z (mem s x y) (mem s a b) := by
  have k := bySort memCase memCaseTest pickL pickR
    ⟨pickL (F sym) (G sym),by intro i;simp only [pickL,through,packMem,omega_quote]⟩
    ⟨pickR (F sym) (G sym),by intro i;simp only [pickR,packMem,omega_quote]⟩
    memStart memNext s (packMem v d z w u x a y b)
  exact (memAt ..).mp k p q

theorem wireEqual (p : Cell v w z s x a) (q : Cell v u z s y b) :
    Span v d (equalWN s w u) z (equal s x y) (equal s a b) := by
  rcases casesZS s with rfl|⟨t,rfl⟩
  · have k := Span.blank (v:=v) (d:=d) (mAny (Plain.mEqual Z a b) z)
    rw [ageEqual,skipZ,skipZ] at k
    rw [equalZero,eqZero,eqZero,(cellZero.mp p).1,(cellZero.mp q).1]
    rwa [eqZero] at k
  · rw [equalSucc,eqSucc,eqSucc]
    exact ((wireMem (newCell _ t) (p.under t)).iffW (wireMem (newCell _ t) (q.under t))).quant

#print axioms wireMem
#print axioms wireEqual
end Aperture.PRA.Finite.View

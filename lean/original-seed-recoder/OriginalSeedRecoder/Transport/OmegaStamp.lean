import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.OmegaProtected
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

open Checker (termSub termLift underM liftM substM pushM wfM)
open Exec (ltLit small large eqvE)
open Aperture.PRA.Finite.Printer (readN readLeaf readNeg readPair readQuant closeD shiftD)
open Aperture.Graded.PrimitiveDescent.Walk (marking chosen occ incAt)

open Rows (width)
variable {e p j : M}

open Exec (liftAt linkAt)
variable {h m k : M}

def stampN (k z s x : M) := cond s O (eqv (F x) z (BoolCode.test (P s) k) O)
def Stamp (k z s x : M) := stampN k z s x = O
declare_model_quote qstampN for stampN [a, b, c, d] at v



theorem stampZ (k z x : M) : Stamp k z Z x := condZ ..
theorem stampS : Stamp k z (S s) x ↔ (F x = z → s = k) := by
  rw [Stamp,stampN,condS,predS]
  by_cases h : F x = z
  · rw [eqvHit _ _ h,BoolCode.test_iff];exact ⟨fun e _ => e,fun f => f h⟩
  · rw [eqvMiss _ _ h];exact ⟨fun _ t => (h t).elim,fun _ => rfl⟩

theorem stampFresh (z s : M) : Stamp k (more s z) s fresh := by
  rcases casesZS s with rfl|⟨s,rfl⟩
  · exact stampZ ..
  · rw [stampS,fresh,point,fstPair,moreSucc]
    exact fun h => False.elim (Equations.nz _ h.symm)

theorem Stamp.under (h : Stamp k z s x) (t : M) :
    Stamp k (more t z) s (over t x) := by
  rcases casesZS s with rfl|⟨s,rfl⟩
  · exact stampZ ..
  rw [stampS] at h ⊢
  rw [over,point,fstPair]
  intro p;apply h
  rcases casesZS t with rfl|⟨t,rfl⟩
  · simpa only [moreZero] using p
  · simpa only [moreSucc,predS] using congrArg P p

theorem Stamp.atom (h : Stamp k z (S s) x) (p : s = Z ∨ z ≠ Z) (a : M) :
    Protected k z (View.atom s x a) := Protected.tag _ (stampS.mp h) p _

def protL (t e : M) := pairN (F e) (ageL t (G e))
def protR (t e : M) := pairN (F e) (ageR t (G e))
def protMem (s k z x y : M) := Stamp k z s x → Stamp k z (S s) y → Protected k z (mem s x y)

theorem protectMem (a : Stamp k z s x) (b : Stamp k z (S s) y) :
    Protected k z (mem s x y) := by
  have u := bySort (fun s e => protMem s (F e) (F (G e)) (F (G (G e))) (G (G (G e))))
    ((show Test (M:=M) (fun u => Stamp (F (G u)) (F (G (G u))) (F u) (F (G (G (G u))))) from
        ⟨stampN (F (G sym)) (F (G (G sym))) (F sym) (F (G (G (G sym)))),
        by intro u;simp only [Stamp,omega_quote]⟩).imp <|
      (show Test (M:=M) (fun u => Stamp (F (G u)) (F (G (G u))) (S (F u)) (G (G (G (G u))))) from
        ⟨stampN (F (G sym)) (F (G (G sym))) (S (F sym)) (G (G (G (G sym)))),
        by intro u;simp only [Stamp,omega_quote]⟩).imp
      ⟨protectedN (F (G sym)) (F (G (G sym)))
        (mem (F sym) (F (G (G (G sym)))) (G (G (G (G sym))))),
        by intro u;simp only [Protected,omega_quote]⟩)
    protL protR ⟨protL (F sym) (G sym),by intro u;simp only [protL,ageL,argL,omega_quote]⟩
      ⟨protR (F sym) (G sym),by intro u;simp only [protR,ageR,argR,omega_quote]⟩
    (by intro e _ g;rw [memZero];exact (g.atom (.inl rfl) _).dbl)
    (by intro t e l r f g
        simp only [protMem,protL,protR,ageL,ageR,argL,argR,fstPair,sndPair] at l r
        have h := f.under (S t)
        have m := g.under (S t)
        have n := stampFresh (k:=F e) (F (G e)) (S t)
        rw [moreSucc] at h m n
        rw [memSucc,eqSucc]
        have p := l (stampFresh _ _) (h.under _)
        have q := r (stampFresh _ _) (n.under _)
        exact ((p.iffW q).quant.arr (m.atom (.inr (Equations.nz _)) _).dbl).uni)
    s (pairN k (pairN z (pairN x y)))
  simp only [protMem,fstPair,sndPair] at u
  exact u a b

theorem protectEqual (a : Stamp k z s x) (b : Stamp k z s y) :
    Protected k z (equal s x y) := by
  rcases casesZS s with rfl|⟨s,rfl⟩
  · rw [eqZero];exact (Protected.rigid _).dbl
  rw [eqSucc]
  exact ((protectMem (stampFresh _ s) (a.under s)).iffW
    (protectMem (stampFresh _ s) (b.under s))).quant

#print axioms protectMem
#print axioms protectEqual
end Aperture.PRA.Finite.View

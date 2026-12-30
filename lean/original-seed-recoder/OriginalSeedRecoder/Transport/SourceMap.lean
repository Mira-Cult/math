import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.SourceReindex
import OriginalSeedRecoder.Transport.ReviewFocus
import OriginalSeedRecoder.Transport.OmegaDepth

/-! Relations with the model checker. This is an actual row map over
    arbitrary numerical lists, including nonstandard lengths. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]

open View (depth hInterp depthLeaf depthPair depthQuant depthNeg)
open Checker (insertM)

theorem three {t : M} (a : lit 3 <ₚ t) (b : t <ₚ lit 7) :
    t = lit 4 ∨ t = lit 5 ∨ t = lit 6 := by
  rcases ltOrEq a with c|c
  · rcases ltOrEq c with d|d
    · rcases ltOrEq d with f|f
      · exact (notLT _ (leTrans f (lePred b))).elim
      · exact .inr (.inr f.symm)
    · exact .inr (.inl d.symm)
  · exact .inl c.symm

theorem descHeight (x : M) : F (descN x) = depth x := by
  refine Checker.byForm (fun a _ => F (descN a) = depth a)
    ⟨BoolCode.test (F (descN (F sym))) (depth (F sym)),by
      intro u;simp only [depth,omega_quote,BoolCode.test_iff]⟩
    (fun _ e => e) Num.arg.snd ?_ ?_ ?_ ?_ x Z
  · intro t d _ h
    rw [descLeaf h,depthLeaf h,dLeaf,View.leafH]
    by_cases a : t = Z
    · rw [a,eqvHit _ _ rfl,condZ,dbot,fstPair]
    rw [eqvMiss _ _ a,condNZ a]
    by_cases b : t = O
    · rw [eqvHit _ _ b,eqvHit _ _ b,deq,fstPair]
    · rw [eqvMiss _ _ b,eqvMiss _ _ b,dmem,fstPair]
  · intro d _ h;rw [descNeg,depthNeg,dneg,fstPair,h]
  · intro t d _ l r a b
    rw [descPair l r,depthPair l r]
    rcases three l r with rfl|rfl|rfl <;>
      simp (config := {decide:=true}) only [dPair,View.connH,eqvLit,ite_true,ite_false,
        dimp,dand,dor,fstPair,a,b]
  · intro t d _ h q
    rw [descQuant h,depthQuant h,dQuant,View.binderH]
    by_cases a : t = lit 7
    · rw [eqvHit _ _ a,eqvHit _ _ a,dall,fstPair,q]
    · rw [eqvMiss _ _ a,eqvMiss _ _ a,dex,fstPair,q]

def mapP : PR 2 := one (descN sym) (.proj 1)
def mapped (l : M) := at2 (Pool.mapped mapP) Z l

theorem mapE (x : M) : at2 mapP Z x = descN x := by
  rw [at2,mapP,oneE,Equations.proj]
  change at1 (descN sym) x = _
  simp only [omega_quote]
theorem mapZ : mapped (Z:M) = Z := mapNil ..
theorem mapS (x l : M) : mapped (consN x l) = consN (descN x) (mapped l) := by
  rw [mapped,mapCons,mapE];rfl

theorem headMap {l : M} (h : l ≠ Z) : head (mapped l) = descN (head l) := by
  rcases splitCons l with rfl|⟨x,t,rfl⟩
  · exact (h rfl).elim
  rw [mapS,headCons,headCons]
theorem tailMap (l : M) : tail (mapped l) = mapped (tail l) := by
  rcases splitCons l with rfl|⟨x,t,rfl⟩
  · rw [mapZ,tail,predZ,sndZ,mapZ]
  rw [mapS,tailCons,tailCons]

declare_model_quote qSourcemapped for mapped [a]

theorem mapInsert (i x l : M) : mapped (insertM i x l) = insertM i (descN x) (mapped l) := by
  have k := Checker.byLists (fun l e =>
      mapped (insertM (F e) (G e) l) = insertM (F e) (descN (G e)) (mapped l))
    ⟨BoolCode.test (mapped (insertM (F (G sym)) (G (G sym)) (F sym)))
        (insertM (F (G sym)) (descN (G (G sym))) (mapped (F sym))),by
      intro u;simp only [insertM,Checker.updateM,result,omega_quote,BoolCode.test_iff]⟩
    (fun _ e => pairN (P (F e)) (G e)) (by cert_matrix) ?_ ?_ l (pairN i x)
  · simpa only [fstPair,sndPair] using k
  · intro e;rw [mapZ]
    by_cases h : F e = Z
    · simp only [insertM,h,Checker.updateZ,Checker.base,condS,predS,mapS,mapZ]
    · rw [←pos h,insertM,insertM,Checker.updateNil,Checker.updateNil,mapZ]
  · intro a t e h
    by_cases j : F e = Z
    · simp only [insertM,j,Checker.updateZ,Checker.base,condS,predS,mapS]
    · simp only [fstPair,sndPair,insertM] at h
      rw [←pos j,insertM,insertM,mapS,Checker.updateS,Checker.updateS,mapS,h]

theorem mapMove (s l : M) : mapped (Checker.move s l) = mapped l := by
  have k := Checker.byLists (fun l e => mapped (Checker.move e l) = mapped l)
    ⟨BoolCode.test (mapped (Checker.move (G sym) (F sym))) (mapped (F sym)),by
      intro u;simp only [Checker.move,Checker.listM,result,omega_quote,BoolCode.test_iff]⟩
    (fun _ e => e) Num.arg.snd ?_ ?_ l s
  · exact k
  · intro e;rw [Checker.moveNil]
  · intro a t e h;rw [Checker.moveCons,mapS,mapS,h,descLift]

#print axioms descHeight
#print axioms mapMove
#print axioms mapInsert
end Aperture.PRA.Finite.Expr.Plain

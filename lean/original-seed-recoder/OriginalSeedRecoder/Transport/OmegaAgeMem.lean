import OriginalSeedRecoder.Transport.OmegaAgeLogic
import OriginalSeedRecoder.Transport.SourceGood
namespace Aperture.PRA.Finite.View
open Bridge Code Expr
open Exec (eqv eqvHit eqvMiss less leOrLt)
variable {M : Type} [Ops M] [Model M]


theorem skipOverS (z t u p : M) :
    skip (S z) (S u) (over (S t) p) = over (S t) (skip z (S u) p) := by
  simpa only [moreSucc] using skipOver z (S t) u p

theorem skipFreshS (z t : M) : skip (S z) (S t) fresh = fresh := by
  simpa only [moreSucc] using skipFresh z (S t)

theorem skipTerm (z s p : M) : G (skip z s p) = G p := by rw [skip,point,sndPair]

theorem ageAtom (z c p a : M) :
    ageShift z (atom c p a) = atom c (skip z (S c) p) a := by
  simp only [atom,skipS,point,ageTagged,fstPair,sndPair]

def ageL (t e : M) := pairN (more t (S (F e))) (argL t (F (G e)))
def ageR (t e : M) := pairN (more t (S (F e))) (argR t)
def aged (s z x f : M) :=
  ageShift z (mem s x f) = mem s (skip z s x) (skip z (S s) f)

theorem ageMem (z s x f : M) :
    ageShift z (mem s x f) = mem s (skip z s x) (skip z (S s) f) := by
  have T := bySort (fun s e => aged s (F e) (F (G e)) (G (G e)))
    ⟨BoolCode.test (ageShift (F (G sym)) (mem (F sym) (F (G (G sym))) (G (G (G sym)))))
      (mem (F sym) (skip (F (G sym)) (F sym) (F (G (G sym))))
        (skip (F (G sym)) (S (F sym)) (G (G (G sym))))),
      by intro u;simp only [aged,omega_quote,BoolCode.test_iff]⟩
    ageL ageR ⟨ageL (F sym) (G sym),by intro u;simp only [ageL,argL,omega_quote]⟩
      ⟨ageR (F sym) (G sym),by intro u;simp only [ageR,argR,omega_quote]⟩
    (by intro e
        have q : mobile (F e) (atom Z (G (G e)) (G (F (G e)))) := (mobileTagged ..).mpr (.inl rfl)
        rw [aged,memZero,memZero,ageDouble q,skipZ,ageAtom])
    (by
      intro t e l r
      simp only [aged,ageL,ageR,argL,argR,fstPair,sndPair] at l r
      have h := mAny (Plain.mEqual (S t) (over (S t) (F (G e))) fresh) (S (F e))
      have a : mobile (S (F e)) (atom (S t) (over (S t) (G (G e))) (variableN Z)) :=
        (mobileTagged ..).mpr (.inr (Equations.nz _))
      rw [aged,memSucc,memSucc,ageUni,Plain.ageArr h (mobDouble a),ageDouble a,ageAtom,
        eqSucc,ageQuant,ageIff (mAny (Plain.mMem ..) _) (mAny (Plain.mMem ..) _),l,r]
      simp only [eqSucc,skipFresh,skipOver,skipFreshS,skipOverS])
    s (pairN z (pairN x f))
  simpa only [aged,fstPair,sndPair] using T

theorem ageEqual (z s x y : M) :
    ageShift z (equal s x y) = equal s (skip z s x) (skip z s y) := by
  rcases casesZS s with rfl|⟨t,rfl⟩
  · rw [eqZero,eqZero,skipZ,skipZ,eqt,ageDouble (mobileRigid ..),ageRigid]
  · rw [eqSucc,eqSucc,ageQuant,ageIff (mAny (Plain.mMem ..) _) (mAny (Plain.mMem ..) _)]
    simp only [ageMem,skipFresh,skipOver]

#print axioms ageMem
#print axioms ageEqual
end Aperture.PRA.Finite.View

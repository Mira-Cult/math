import OriginalSeedRecoder.Transport.SourceWork

/-! In every model, a successful unpadded compiler-side certificate is
    accepted by the runtime checker after hereditary decoration. This
    lemma is independent of the proof grammar and of the semantic
    content of the grade, move, and wire gates. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select)
variable {M : Type} [Ops M] [Model M]

theorem fork (B : Backend) (h l z e : M)
    (L : ready B l (downL (tree h l z) e))
    (R : ready B z (downR (tree h l z) e)) :
    ready B (tree h l z) e := by
  obtain ⟨k,a,b,i,q,r,rfl⟩ : ∃ k a b i q r, h = mark k a b i q r :=
    ⟨_,_,_,_,_,_,(showMark h).symm⟩
  obtain ⟨v,d,D,g,p,t,n,rfl⟩ : ∃ v d D g p t n, e = request v d D g p t n :=
    ⟨_,_,_,_,_,_,_,(coverRequest e).symm⟩
  rw [atRequest]
  simp only [downL,downR,tagTree,request,leftScope,rightScope,kOf,aOf,bOf,iOf,qOf,rOf,
    dOf,namesOf,typesOf,ticketOf,scope,mark,fstPair,sndPair] at L R
  exact step B v d D g p t n k a b i q r l z L R

theorem readyAll (B : Backend) (c e : M) : ready B c e := by
  refine byNodes (ready B) (readyTest B) downL downR leftTest rightTest ?_ (fork B) c e
  intro w
  simp only [ready,Sound]
  intro a
  exact (noHas _ _ _ _ _ _ _ a).elim

theorem decorated {B : Backend} {v d D g p t c n : M}
    (a : Has B v d D g p t c) (h : F p ≤ₚ n) (u : pw p ≤ₚ d) :
    Typed B.k d D g (ticketN d n p) t (decorate d n c) ∧ BodyOK B.w v (ticketN d n p) := by
  have k := readyAll B c (request v d D g p t n)
  rw [atRequest] at k
  exact k a h u

theorem actual {B : Backend} {v p c : M}
    (a : Has B v (widthN v p) Z (consN token Z) (bodyN v p) bot c) :
    let s := at1 Graded.PrimitiveDescent.Walk.buildCode (pairN v p)
    let d := F s
    let y := G (G s)
    F (G s) = v ∧
    Typed B.k d Z (consN token Z) y bot (decorate d (F y) c) ∧ BodyOK B.w v y := by
  simp only [builds,fstPair,sndPair,payloadN,ticketHeight]
  exact ⟨True.intro,decorated a (leR _) (widthBound v p).2.1⟩

#print axioms readyAll
#print axioms decorated
#print axioms actual
end Aperture.PRA.Finite.Expr.Plain

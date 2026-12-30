import OriginalSeedRecoder.Transport.ReviewLift

/-! Capture-avoiding substitution below arbitrary binders, using a
    changing replacement in a quantifier-free numerical induction. No
    formula code, grade, or index need be standard. -/
namespace Aperture.PRA.Finite.Checker
open Aperture.Bridge Aperture.Code
open Aperture.Graded.PrimitiveDescent
open DescentReview (zo)
open Printer
variable {M : Type} [Ops M] [Model M]
open DescentReview Aperture.Graded.PrimitiveDescent.Walk
open Exec (eqvHit eqvMiss)

def liftTerm {a b c : M → M} (s : Num a) (k : Num b) (x : Num c) :
    Num fun u => termLift (a u) (b u) (c u) := by
  refine ⟨Q.liftT s.code k.code x.code,?_⟩
  intro u;rw [at1,termLiftE]
  change termLift (at1 s.code u) (at1 k.code u) (at1 x.code u) = _
  rw [s.eval,k.eval,x.eval]

theorem subFalseM (s k w d : M) : substM s k w (pairN Z d) = pairN Z d := by
  rw [substM,readLeaf _ (t:=Z) (Exec.ltLit (show 0 < 3 by decide))]
  simp only [Q.substF,Q.change,at1,pra_eval]

def SubWf (x c s k w : M) := ContextOK c → k ≤ₚ depth c s → hasM c s w ≠ Z →
    wfM (pushM c s) x ≠ Z → wfM c (substM s k w x) ≠ Z
def shiftSub (u a : M) :=
  let c := F a
  let s := F (G a)
  let k := F (G (G a))
  let w := G (G (G a))
  pairN (pushM c u) (pairN s (pairN (underM s k u) (termLift u Z w)))

def subTest : Test (M:=M) fun v => SubWf (F v) (F (G v)) (F (G (G v)))
    (F (G (G (G v)))) (G (G (G (G v)))) :=
  let x := (Num.arg (M:=M)).fst
  let c := Num.arg.snd.fst
  let s := Num.arg.snd.snd.fst
  let k := Num.arg.snd.snd.snd.fst
  let w := Num.arg.snd.snd.snd.snd
  (contextTest c).imp ((Test.le k (depthTerm c s)).imp
    ((Test.ne (hasTerm c s w) Num.zero).imp
    ((wfTest (pushTerm c s) x).imp
    (wfTest c (readTerm Q.substF (s.pairCode (k.pairCode w)) x)))))

def shiftSubT : Num (M:=M) fun v => shiftSub (F (G (F v))) (G v) :=
  let u := (Num.arg (M:=M)).fst.snd.fst
  let c := Num.arg.snd.fst
  let s := Num.arg.snd.snd.fst
  let k := Num.arg.snd.snd.snd.fst
  let w := Num.arg.snd.snd.snd.snd
  (pushTerm c u).pairCode (s.pairCode ((underTerm s k u).pairCode (liftTerm u Num.zero w)))

theorem underLe {s k c u : M} (h : ContextOK c) (b : k ≤ₚ depth c s)
    (l : u <ₚ F c) : underM s k u ≤ₚ depth (pushM c u) s := by
  by_cases e : s = u
  · subst s
    rw [underM,eqvHit _ _ rfl,depthHit h l];exact leSucc b
  · rw [underM,eqvMiss _ _ e,depthMiss h (Ne.symm e)];exact b

theorem subWf {s k c x w : M} (hc : ContextOK c) (hk : k ≤ₚ depth c s)
    (hw : hasM c s w ≠ Z) (h : wfM (pushM c s) x ≠ Z) :
    wfM c (substM s k w x) ≠ Z := by
  have j := byForm (fun x e : M => SubWf x (F e) (F (G e)) (F (G (G e))) (G (G (G e))))
    subTest shiftSub shiftSubT
    (by
      intro t d e b m z g r
      by_cases nz : t = Z
      · rw [nz,subFalseM,wfFalseM];exact Equations.nz _
      obtain ⟨u,v,rfl⟩ : ∃ u v, d = pairN u v := ⟨_,_,(pair_decode _).symm⟩
      rw [←pair_decode v,wfPairM b nz,ctxWidth] at r
      rw [←pair_decode v,subAtomM b nz,wfPairM b nz]
      exact ⟨⟨r.1.1,subHas m z g r.1.2⟩,subHas m z g r.2⟩)
    (by intro d e ih m z g r;rw [wfNeg] at r;rw [subNegM,wfNeg];exact ih m z g r)
    (by
      intro t d e a b l r m z g v;rw [←pair_decode d,wfBinary a b] at v
      rw [←pair_decode d,subPairM a b,wfBinary a b]
      exact ⟨l m z g v.1,r m z g v.2⟩)
    (by
      intro t d e b ih m z g v
      simp only [shiftSub,fstPair,sndPair] at ih
      rw [←pair_decode d,wfQuant b,ctxWidth,pushComm m] at v
      rw [←pair_decode d,subQuantM b,wfQuant b]
      exact ⟨v.1,ih (ctxOK m _) (underLe m z v.1) (liftHas _ _ m g) v.2⟩)
    x (pairN c (pairN s (pairN k w)))
  rw [fstPair,sndPair,fstPair,sndPair,fstPair,sndPair] at j
  exact j hc hk hw h

theorem instantiate {s c x w : M} (hc : ContextOK c) (hw : hasM c s w ≠ Z)
    (h : wfM (pushM c s) x ≠ Z) :
    wfM c (substM s Z w x) ≠ Z := subWf hc (leZ _) hw h

#print axioms subWf
#print axioms instantiate
end Aperture.PRA.Finite.Checker

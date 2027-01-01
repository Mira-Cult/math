import ArithmeticCalculusL2.Normalization
import ArithmeticCalculusL2.RawScopedParse
import GradedClocks.Internal.ApertureFormula

/-! The exact original graph representation in intrinsically scoped
number/real syntax, independently of a named-variable translation. -/
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ArithmeticCalculusL2.Scoped
open Z3Source Aperture.Bridge
variable {n r m : Nat}

def legacyShift {n : Nat} : (m : Nat)→N n→N (n+m)
  | 0,x=>x
  | m+1,x=>(legacyShift m x).num

theorem legacyShiftRaw (m : Nat) (x : N n) :
    (legacyShift m x).raw=Aperture.Formula.shift m x.raw := by
  induction m with
  | zero=>rfl
  | succ m ih=>rw [legacyShift,N.num,shift0.out,Aperture.Formula.shift,ih]

def legacyScopedEx {n r : Nat} : (m : Nat)→F (n+m) r→F n r
  | 0,a=>a
  | m+1,a=>legacyScopedEx m (.exN a)

theorem legacyScopedExRaw (m : Nat) (a : F (n+m) r) :
    (legacyScopedEx m a).raw=Aperture.Formula.exVec m a.raw := by
  induction m with
  | zero=>rfl
  | succ m ih=>rw [legacyScopedEx,ih,Aperture.Formula.exVec,F.raw]

def legacyScopedConj {n r : Nat} : (m : Nat)→(Fin m→F n r)→F n r
  | 0,_=>.neg .bot
  | m+1,f=>.and (f 0) (legacyScopedConj m (fun i=>f i.succ))

theorem legacyScopedConjRaw (m : Nat) (f : Fin m→F n r) :
    (legacyScopedConj m f).raw=Aperture.Formula.conjunction m (fun i=>(f i).raw) := by
  induction m with
  | zero=>rfl
  | succ m ih=>rw [legacyScopedConj,F.raw,Aperture.Formula.conjunction,ih]

def legacyScopedPair (a b : N n) : N n := .add (.mul (.add a b) (.add a b)) a

def legacyScopedGraph (a b : N n) : F n (r+1) :=
  .bit (legacyScopedPair a b) 0

def legacyScopedRep : {k n r : Nat}→PR k→(Fin k→N n)→N n→F n r
  | _,_,_,.zero,_,y=>.eq y .zero
  | _,_,_,.succ,xs,y=>.eq y (.succ (xs 0))
  | _,_,_,.proj i,xs,y=>.eq y (xs i)
  | _,n,_,.comp (m:=m) f gs,xs,y=>
    let v : Fin m→N (n+m) := fun i=>.atN ⟨i.val,by omega⟩
    legacyScopedEx m (.and
      (legacyScopedConj m (fun i=>legacyScopedRep (gs i) (fun j=>legacyShift m (xs j)) (v i)))
      (legacyScopedRep f v (legacyShift m y)))
  | _,_,_,.recN b s,xs,y=>
    let base := F.allN (.imp
      (legacyScopedRep b (fun j=>(xs j.succ).num) (.atN 0))
      (legacyScopedGraph .zero (.atN 0)))
    let step := F.allN (.allN (.allN (.imp
      (.and (legacyScopedGraph (.atN 2) (.atN 1))
        (legacyScopedRep s (Fin.cases (.atN 1) (Fin.cases (.atN 2) (fun j=>legacyShift 3 (xs j.succ)))) (.atN 0)))
      (legacyScopedGraph (.succ (.atN 2)) (.atN 0)))))
    .allR (.imp (.and base step) (legacyScopedGraph (xs 0) y))

theorem legacyScopedRepRaw {k n r : Nat} (p : PR k) (xs : Fin k→N n) (y : N n) :
    (legacyScopedRep (r:=r) p xs y).raw=Aperture.Formula.represent p (fun j=>(xs j).raw) y.raw := by
  induction p generalizing n r y with
  | zero | succ | proj=>rfl
  | @comp k m f gs ih jh=>
    simp only [legacyScopedRep,legacyScopedExRaw,F.raw,legacyScopedConjRaw,ih,jh,legacyShiftRaw,Aperture.Formula.represent,N.raw]
  | @recN k b s ih jh=>
    simp only [legacyScopedRep,F.raw,Aperture.Formula.represent,ih,jh,legacyShiftRaw,
      legacyScopedGraph,legacyScopedPair,Aperture.Bridge.graph,N.raw,N.num,shift0.out]
    have e : (fun j : Fin (k+2)=>(Fin.cases (N.atN 1) (Fin.cases (N.atN 2) (fun j=>legacyShift 3 (xs j.succ))) j : N (n+3)).raw)=
      Aperture.Formula.terms (.var 1) (Aperture.Formula.terms (.var 2) (fun j=>Aperture.Formula.shift 3 (xs j.succ).raw)) := by
      funext j
      cases j using Fin.cases with
      | zero=>rfl
      | succ j=>cases j using Fin.cases with
        | zero=>rfl
        | succ j=>exact legacyShiftRaw _ _
    rw [e]
    rfl

theorem legacyScopedRepWf {k n r : Nat} (p : PR k) (xs : Fin k→N n) (y : N n) :
    (Aperture.Formula.represent p (fun j=>(xs j).raw) y.raw).wf [n,r]=true := by
  rw [←legacyScopedRepRaw (r:=r)]
  exact (legacyScopedRep (r:=r) p xs y).wf

#print axioms legacyScopedRepRaw
#print axioms legacyScopedRepWf
end ArithmeticCalculusL2.Scoped


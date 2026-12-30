import FiniteOrderAnalysis.Internal.AperturePairing
import GradedClocks.Internal.ApertureFormula

namespace Aperture.LK
open Z3Source Bridge Formula
local infixl:65 " +: " => plus
local infixl:40 " >>: " => trans

-- Inductive elimination of the *specified* recN representation. No
-- graph of a recursive function is assumed available by choice.
def introClosed (p : D) (base : N → D → D) (step : N → N → N → D → D) : D := fun g =>
  let a := p g
  match a.1 with
  | .imp (.and (.all .nat (.imp b _))
      (.all .nat (.all .nat (.all .nat (.imp c _))))) _ =>
    mp (fun _ => a) (pair
      (allI fun i => given (fun _ => b) (base i))
      (allI fun i => allI fun u => allI fun v => given (fun _ => c) (step i u v))) g
  | _ => err

def invRec (inj : D) (n y : N) (p : D) (P : N → N → F)
    (base : N → D → D) (step : N → N → N → D → D → D) : D :=
  collect (fun t => allN fun i => allN fun u => thenF (eq t (code i u)) (P i u))
    fun X spec =>
    let unpack := fun i u h =>
      mp (at2 (mp (fst (atN spec (code i u))) h) i u) (refl (code i u))
    let pack := fun i u h =>
      mp (snd (atN spec (code i u))) (allI fun j => allI fun v =>
        given (eq (code i u) (code j v)) fun e =>
          save (mp (at4 inj i u j v) e) fun r =>
            change (snd r) (P j) (change (fst r) (fun t => P t u) h))
    unpack n y (introClosed (atR p X)
      (fun u h => pack z u (base u h))
      (fun i u v h => pack (s i) v (step i u v (unpack i u (fst h)) (snd h))))

-- Boolean order on naturals of type ω+1. 0 is the top, positives
-- are in ordinary order. Argument order is (new,old).
def predecessor : PR 1 := .recN .zero (.proj 1)
def minus : PR 2 := .recN (.proj 0) (.comp predecessor (fun _ => .proj 0))
def once {n} : PR n := .comp .succ (fun _ => .zero)
def nonzero : PR 1 := .recN .zero once
def cmpStep : PR 4 :=
  .comp nonzero (fun _ => .comp minus (Fin.cases (.proj 3) (fun _ => .proj 1)))
def topStep : PR 3 := .comp (.recN (n := 2) once cmpStep)
  (Fin.cases (.proj 2) (Fin.cases (.proj 0) (fun _ => .proj 1)))
def topOrder : PR 2 := .recN .zero topStep

def relation (p : PR 2) (i x y : N) : F := fun g =>
  represent p (terms (i g) (terms (x g) Fin.elim0)) (y g)

def predInv (inj : D) (a b : N) (p : D) :=
  invRec inj a b p (fun i u => thenF (pos u) (eq i (s u)))
    (fun u h => given (pos u) fun hu => absurd (eq z (s u)) hu h)
    (fun _ _ v _ h => given (pos v) fun _ => sym (congr s h))

def diffInv (inj zl sl : D) (a b u : N) (p : D) :=
  invRec inj a u p (fun i v => thenF (pos v) (eq b (i +: v)))
    (fun v h => given (pos v) fun _ => sym h >>: sym (atN zl v))
    (fun i v w ih h => given (pos w) fun hw =>
      exE h fun arg e =>
        let pr := predInv inj arg w (snd e)
        save (sym (fst (fst e)) >>: mp pr hw) fun eqw =>
          let hv := refute (eq v z) fun hv0 => absurd void (snz w) (sym eqw >>: hv0)
          mp ih hv >>: congr (fun t => i +: t) eqw >>: addS i w >>: sym (at2 sl i w))

def nzInv (inj : D) (a b : N) (p : D) :=
  invRec inj a b p (fun i u => thenF (pos u) (pos i))
    (fun u h => given (pos u) fun hu => absurd (pos z) hu h)
    (fun i _ v _ _ => given (pos v) fun _ => snz i)

def innerInv (inj zl sl dec : D) (a b u : N) (p : D) :=
  invRec inj b u p (fun i v => thenF (pos v) (either (eq i z) (less (s a) i)))
    (fun v _ => given (pos v) fun _ => inl (refl z) (less (s a) z))
    (fun i _ w _ h => given (pos w) fun hw =>
      exE h fun val e =>
        let hv := mp (nzInv inj val w (snd e)) hw
        inr (eq (s i) z) (exE (fst (fst e)) fun j hj =>
          exE hj fun y e' =>
            let eqy := fst (fst e')
            let eqj := fst (snd (fst e'))
            let eqb := congr (fun t => t +: val) eqy
            let raw := mp (diffInv inj zl sl y j val (snd e')) hv
            let line := sym eqj >>: raw >>: eqb
            splitOn (atN dec val)
              (fun h0 => absurd (less (s a) (s i)) hv h0)
              (fun hS => exE hS fun d ed =>
                exI (fun t => eq (s i) (s a +: s t)) d
                  (congr s (line >>: congr (fun t => a +: t) ed) >>:
                    sym (at2 sl a (s d))))))

def topInv (inj zl sl dec : D) := allI fun a => allI fun b =>
  given (relation topOrder a b (s z)) fun h =>
    let predF := fun i v => thenF (pos v) (both (pos i) (either (eq b z) (less i b)))
    let rule := invRec inj a (s z) h predF
      (fun v e => given (pos v) fun hv =>
        absurd (both (pos z) (either (eq b z) (less z b))) hv e)
      (fun i _ w _ e => given (pos w) fun hw =>
        pair (snz i) (exE e fun j hj => exE hj fun _ hk => exE hk fun v q =>
          let head := fst q
          let eqv := fst head
          let eqj := fst (snd (snd head))
          let actual := innerInv inj zl sl dec j v w (snd q)
          let rem := change eqj (fun t => either (eq v z) (less (s t) v)) (mp actual hw)
          change eqv (fun t => either (eq t z) (less (s i) t)) rem))
    mp rule (snz z)

def includeClosed (p : D) : D := fun _ => root p

def topFrom (inj : D) :=
  save (includeClosed zeroLeft) fun zl =>
  save (includeClosed succLeft) fun sl =>
  save (includeClosed decompose) fun dec =>
  topInv inj zl sl dec

end Aperture.LK


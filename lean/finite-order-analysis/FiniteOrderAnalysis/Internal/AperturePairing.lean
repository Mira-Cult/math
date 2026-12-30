import ArithmeticCalculus.Embedding
import ArithmeticCalculus.Builder

/-!
Concrete checked-source ingredients for the graph-coded primitive recursion
in ApertureFormula. The square pairing is its exact arithmetic term, not
the separate diagonal code used to enumerate history words.
-/
namespace Aperture.LK
open Z3Source
local infixl:65 " +: " => plus
local infixl:70 " *: " => times
local infixl:40 " >>: " => trans

def az (x : N) := atN (pa .addZero) x
def addS (x y : N) := at2 (pa .addSucc) x y
def mz (x : N) := atN (pa .mulZero) x
def mulS (x y : N) := at2 (pa .mulSucc) x y
def snz (x : N) := atN (pa .succNeZero) x
def injS (x y : N) (e : D) := mp (at2 (pa .succInj) x y) e

def zeroLeft := inductionOn (fun n => eq (z +: n) n)
  (az z) (fun n h => addS z n >>: congr s h)

def succLeft := allI fun x =>
  inductionOn (fun n => eq (s x +: n) (s (x +: n)))
    (az (s x) >>: sym (congr s (az x)))
    (fun n h => addS (s x) n >>: congr s h >>: sym (congr s (addS x n)))

def assoc := allI fun x => allI fun y =>
  inductionOn (fun n => eq ((x +: y) +: n) (x +: (y +: n)))
    (az (x +: y) >>: sym (congr (fun t => x +: t) (az y)))
    (fun n h => addS (x +: y) n >>: congr s h >>: sym (addS x (y +: n)) >>:
      sym (congr (fun t => x +: t) (addS y n)))

def comm (zl sl : D) := allI fun x =>
  inductionOn (fun n => eq (x +: n) (n +: x))
    (az x >>: sym (atN zl x))
    (fun n h => addS x n >>: congr s h >>: sym (at2 sl n x))

def cancel (zl sl : D) :=
  inductionOn (fun a => allN fun x => allN fun y =>
    thenF (eq (a +: x) (a +: y)) (eq x y))
    (allI fun x => allI fun y => given (eq (z +: x) (z +: y)) fun h =>
      sym (atN zl x) >>: h >>: atN zl y)
    (fun a ih => allI fun x => allI fun y => given (eq (s a +: x) (s a +: y)) fun h =>
      mp (at2 ih x y) (injS (a +: x) (a +: y)
        (sym (at2 sl a x) >>: h >>: at2 sl a y)))

def distrL (aa : D) := allI fun a => allI fun b =>
  inductionOn (fun n => eq (a *: (b +: n)) (a *: b +: a *: n))
    (congr (fun t => a *: t) (az b) >>: sym (az (a *: b)) >>:
      sym (congr (fun t => a *: b +: t) (mz a)))
    (fun n h => congr (fun t => a *: t) (addS b n) >>: mulS a (b +: n) >>:
      congr (fun t => t +: a) h >>: at3 aa (a *: b) (a *: n) a >>:
      sym (congr (fun t => a *: b +: t) (mulS a n)))

def swapMid (aa ac : D) (a b c d : N) :=
  at3 aa a b (c +: d) >>:
  congr (fun t => a +: t)
    (sym (at3 aa b c d) >>: congr (fun t => t +: d) (at2 ac b c) >>: at3 aa c b d) >>:
  sym (at3 aa a c (b +: d))

def distrR (aa ac : D) := allI fun a => allI fun b =>
  inductionOn (fun n => eq ((a +: b) *: n) (a *: n +: b *: n))
    (mz (a +: b) >>: sym (mz a) >>: sym (az (a *: z)) >>:
      sym (congr (fun t => a *: z +: t) (mz b)))
    (fun n h => mulS (a +: b) n >>: congr (fun t => t +: (a +: b)) h >>:
      swapMid aa ac (a *: n) (b *: n) a b >>:
      sym (congr (fun t => t +: (b *: n +: b)) (mulS a n)) >>:
      sym (congr (fun t => a *: s n +: t) (mulS b n)))

def isSucc (a : N) := someN fun t => eq a (s t)

def decompose :=
  inductionOn (fun a => either (eq a z) (isSucc a))
    (inl (refl z) (isSucc z))
    (fun n _ => inr (eq (s n) z) (exI (fun t => eq (s n) (s t)) n (refl (s n))))

def less (x y : N) := someN fun u => eq y (x +: s u)
def cmp (x y : N) := either (eq x y) (either (less x y) (less y x))

def liftLess (sl : D) (x y : N) (p : D) :=
  exE p fun d e =>
    exI (fun u => eq (s y) (s x +: s u)) d (congr s e >>: sym (at2 sl x (s d)))

def compareN (zl sl dec : D) :=
  inductionOn (fun x => allN fun y => cmp x y)
    (allI fun y => splitOn (atN dec y)
      (fun e => inl (sym e) (either (less z y) (less y z)))
      (fun h => exE h fun u e =>
        inr (eq z y) (inl (exI (fun t => eq y (z +: s t)) u
          (e >>: sym (atN zl (s u)))) (less y z))))
    (fun x ih => allI fun y => splitOn (atN dec y)
      (fun e => inr (eq (s x) y) (inr (less (s x) y)
        (exI (fun t => eq (s x) (y +: s t)) x
          (sym (congr (fun t => t +: s x) e >>: atN zl (s x))))))
      (fun h => exE h fun u e => change (sym e) (cmp (s x))
        (splitOn (atN ih u)
          (fun l => inl (congr s l) (either (less (s x) (s u)) (less (s u) (s x))))
          (fun m => inr (eq (s x) (s u)) (splitOn m
            (fun l => inl (liftLess sl x u l) (less (s u) (s x)))
            (fun l => inr (less (s x) (s u)) (liftLess sl u x l)))))))

def code (x y : N) := (x +: y) *: (x +: y) +: x

structure Ring where
  zl : D
  sl : D
  aa : D
  ac : D
  cancelL : D
  dl : D
  dr : D
  dec : D
  cmpN : D

def bindRing (k : Ring → D) : D :=
  save zeroLeft fun zl =>
  save succLeft fun sl =>
  save assoc fun aa =>
  save (comm zl sl) fun ac =>
  save (cancel zl sl) fun c =>
  save (distrL aa) fun dl =>
  save (distrR aa ac) fun dr =>
  save decompose fun dec =>
  save (compareN zl sl dec) fun cmpN =>
  k ⟨zl,sl,aa,ac,c,dl,dr,dec,cmpN⟩

-- If the diagonal i+j is larger, expand its square at x+y. The
-- remainder after removing code(x,y) contains a visible successor.
def wider (r : Ring) (x y i j : N) (big same : D) : D :=
  exE big fun d h =>
    let a := x +: y
    let b := i +: j
    let A := a *: a
    let B := s d *: a
    let C := b *: d
    let E := (B +: C) +: i
    let L := code x y
    let e₁ := congr (fun t => b *: t) h >>: at3 r.dl b a (s d) >>:
      congr (fun t => t *: a +: b *: s d) h >>:
      congr (fun t => t +: b *: s d) (at3 r.dr a (s d) a) >>:
      congr (fun t => (A +: B) +: t) (mulS b d) >>:
      at3 r.aa A B (C +: b) >>:
      congr (fun t => A +: t) (sym (at3 r.aa B C b) >>: at2 r.ac (B +: C) b)
    let e₂ := congr (fun t => t +: i) e₁ >>:
      at3 r.aa A (b +: (B +: C)) i >>:
      congr (fun t => A +: t) (at3 r.aa b (B +: C) i) >>:
      congr (fun t => A +: (t +: E)) (h >>: at3 r.aa x y (s d)) >>:
      congr (fun t => A +: t) (at3 r.aa x (y +: s d) E) >>:
      sym (at3 r.aa A x ((y +: s d) +: E))
    let e₃ := mp (at3 r.cancelL L ((y +: s d) +: E) z)
      (sym e₂ >>: sym same >>: sym (az L))
    let e₄ := congr (fun t => t +: E) (addS y d) >>: at2 r.sl (y +: d) E
    absurd void (snz ((y +: d) +: E)) (sym e₄ >>: e₃)

def pairing (r : Ring) := allI fun x => allI fun y => allI fun i => allI fun j =>
  given (eq (code x y) (code i j)) fun same =>
    let a := x +: y
    let b := i +: j
    splitOn (at2 r.cmpN a b)
      (fun e =>
        let e₁ := same >>: congr (fun t => t *: t +: i) (sym e)
        save (mp (at3 r.cancelL (a *: a) x i) e₁) fun hx =>
          pair hx (mp (at3 r.cancelL x y j) (e >>: congr (fun t => t +: j) (sym hx))))
      (fun h =>
        let q := splitOn h (fun l => wider r x y i j l same)
          (fun l => wider r i j x y l (sym same))
        explode (both (eq x i) (eq y j)) q)

def pairAx := bindRing pairing

end Aperture.LK


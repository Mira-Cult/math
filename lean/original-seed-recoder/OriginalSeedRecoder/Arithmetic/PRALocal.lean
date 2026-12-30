import OriginalSeedRecoder.Arithmetic.PRANative

/-!
The arithmetic consequence of five local obligations, without a hypothesis
about any arbitrarily long run. All numerical symbols are PR syntax. The
transitions of the private driver and the public recognizer are distinct:
the view must agree with the latter on the digit emitted by the former.
-/
namespace Aperture.PRA
open Bridge Code Graded.PrimitiveDescent.Encoded Graded

structure System extends Protocol where
  build : PR 1
  view : PR 3

namespace System
variable (p : System)
variable {M : Type} [Ops M] [Model M]

def digits := compose reverseDigits p.build
def width (x : M) := F (at1 p.build x)
def header (i x c : M) := pairN (pairN (F x) (p.width x)) (at3 p.view i x c)

def withState (s : PR 2) : PR 2 := pair (pair (one first (.proj 1))
  (one first (one p.build (.proj 1)))) s

def state : PR 2 := p.withState (.comp p.view (push (.proj 0)
  (push (.proj 1) (push p.cert Fin.elim0))))

/-- The obligations are universally closed over ordinary first-order numbers;
    q, initial, valid, update, build and view are fixed PR symbols. -/
structure Local (x : M) : Prop extends p.toProtocol.Local x where
  grade : at1 p.check x = O → F (G (at1 p.build x)) = F x
  root : at1 p.check x = O → at3 p.view Z x (at1 p.initial x) = lit Graded.Code.initial
  move : ∀ i c, at1 p.check x = O → at3 p.valid i x c = O →
    at2 Wide.Dynamic.kernel (p.header i x c) (History.event p.digits x i) =
      S (p.header (S i) x (at3 p.update i x c))

theorem digitsTrace (x : M) : History.Trace p.digits x where
  start := by rw [digits,composed,nilAt]
  snoc i := by
    simp only [digits,History.event,composed]
    exact (privateTrace (at1 p.build x)).snoc i

theorem wordAt (i x : M) :
    History.word p.digits x i = History.word reverseDigits (at1 p.build x) i := by
  rw [History.word,History.part,digits,composed]; rfl

theorem stateAt (i x : M) :
    at2 p.state i x = p.header i x (at2 p.cert i x) := by
  unfold at2 state withState header width
  rw [pairE,pairE,oneE,oneE,oneE,Equations.proj,Equations.comp]
  apply congrArg (pairN _)
  unfold at3
  congr 1
  funext j
  refine Fin.cases ?_ (fun k => Fin.cases ?_
    (fun l => Fin.cases ?_ (fun m => Fin.elim0 m) l) k) j
  all_goals simp only [push,Fin.cases_zero,Fin.cases_succ,Equations.proj] <;> rfl

theorem rootAt {x : M} (l : p.Local x) (q : at1 p.check x = O) :
    at2 p.state Z x = pairN (pairN (F x) (p.width x)) (lit Graded.Code.initial) := by
  rw [stateAt,header,Protocol.certZ,l.root q]

theorem active {x : M} (l : p.Local x) (q : at1 p.check x = O) (n : M) :
    at2 Wide.Dynamic.kernel (at2 p.state n x) (History.event p.digits x n) =
      S (at2 p.state (S n) x) := by
  rw [stateAt,stateAt,Protocol.certS]
  exact l.move n _ q (p.toProtocol.checked l.toLocal q n)

theorem accepted {x : M} (l : p.Local x) (q : at1 p.check x = O) (n : M) :
    at1 Wide.literalValid (seat (F x) (p.width x) (History.word p.digits x n)) = O := by
  rw [checkSeat,← p.rootAt l q]
  exact History.accepted (p.digitsTrace x) (p.active l q) n

theorem fixedAt' (x n : M) :
    at2 (compose fixed p.build) n x = pairN (p.width x) (History.word p.digits x n) := by
  rw [composed,fixedAt,wordAt]; rfl

theorem allAt' {x : M} (l : p.Local x) (q : at1 p.check x = O) (n : M) :
    at2 (compose allGrades p.build) n x =
      seat (F x) (p.width x) (History.word p.digits x n) := by
  rw [composed,allAt,l.grade q,wordAt]; rfl

/-- A fixed universal PR matrix. p is chosen outside the object language;
    the variables are the packed ordinary proof input x and stage n. -/
def Descent (x n : M) :=
  at1 p.check x = O →
    at3 cmp (F x) (at2 (compose fixed p.build) (S n) x) (at2 (compose fixed p.build) n x) = O ∧
    at2 Wide.literal (at2 (compose allGrades p.build) (S n) x)
      (at2 (compose allGrades p.build) n x) = O

theorem descent {x : M} (l : p.Local x) (n : M) : p.Descent x n := by
  intro q
  rw [fixedAt',fixedAt',cmpSeat,p.allAt' l q,p.allAt' l q]
  have h := compareGood (p.accepted l q (S n)) (p.accepted l q n)
    (History.earlier (p.digitsTrace x) _ _ n)
  exact ⟨h,h⟩

#print axioms stateAt
#print axioms accepted
#print axioms descent
end System
end Aperture.PRA

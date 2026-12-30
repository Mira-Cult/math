import PrimitiveDescent.Internal.PRDescentSymbols

namespace Aperture.Graded.PrimitiveDescent.Walk
open Aperture.Batch
open Aperture.Code (E unary left right pair ltIf eqIf constant inc add one pred chooseZero
  sub consCode hd tl entry)
open Aperture.Graded.Raw (Wire Prog)
variable {g : Nat}

open Z3Source

def sequent (s : Seq) :=
  encode (Aperture.KB.pack (s.ant.map form)) (Aperture.KB.pack (s.suc.map form))

def node (rule data p q : Nat) := encode rule (encode data (encode p q))

/-- The ordinary source tree, with exactly the fields of Z3Source.Pf.
    No sequents, grades, compiler outputs or annotations have been added.
    Tags are the one-based constructor numbers of the pinned declaration. -/
def proof : Pf → Nat
  | .id a => node 1 (form a) 0 0
  | .botL => node 2 0 0 0
  | .wkL a p => node 3 (form a) (proof p) 0
  | .wkR a p => node 4 (form a) (proof p) 0
  | .ctrL p => node 5 0 (proof p) 0
  | .ctrR p => node 6 0 (proof p) 0
  | .unfocusL i p => node 7 i (proof p) 0
  | .unfocusR i p => node 8 i (proof p) 0
  | .cut a p q => node 9 (form a) (proof p) (proof q)
  | .negL p => node 10 0 (proof p) 0
  | .negR p => node 11 0 (proof p) 0
  | .impL p q => node 12 0 (proof p) (proof q)
  | .impR p => node 13 0 (proof p) 0
  | .andL1 a p => node 14 (form a) (proof p) 0
  | .andL2 a p => node 15 (form a) (proof p) 0
  | .andR p q => node 16 0 (proof p) (proof q)
  | .orL p q => node 17 0 (proof p) (proof q)
  | .orR1 a p => node 18 (form a) (proof p) 0
  | .orR2 a p => node 19 (form a) (proof p) 0
  | .allL s a t p => node 20 (encode s.level (encode (form a) (term t))) (proof p) 0
  | .allR s a r p => node 21 (encode s.level (encode (form a) (sequent r))) (proof p) 0
  | .exR s a t p => node 22 (encode s.level (encode (form a) (term t))) (proof p) 0
  | .exL s a r p => node 23 (encode s.level (encode (form a) (sequent r))) (proof p) 0
  | .comp s a => node 24 (encode s.level (form a)) 0 0
  | .ext s => node 25 s.level 0 0
  | .ind a => node 26 (form a) 0 0
  | .eqRefl s t => node 27 (encode s.level (term t)) 0 0
  | .eqSubst s t u a => node 28 (encode s.level (encode (term t) (encode (term u) (form a)))) 0 0
  | .pa x => node 29 (axiomNo x) 0 0

def input (g : Nat) (p : Pf) := encode g (proof p)

def toBottom (x : E) := pair (constant 9)
  (pair (constant 0) (pair x (constant (node 2 0 0 0))))

theorem toBottomSpec {p : Pf} {x : E} {s : Nat} (h : unary x s = proof p) :
    unary (toBottom x) s = proof (.cut .bot p .botL) := by
  simp only [toBottom,clock_code,h,proof,form,node]; rfl

#print axioms proof
#print axioms toBottomSpec

end Aperture.Graded.PrimitiveDescent.Walk
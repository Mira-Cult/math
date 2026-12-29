import SourceProofTransport.Source.StockScopedNumber

/-! Private unrun proof-only adapter for the exact frozen Real EqSubst
with unchanged Class observer. No Native trace or proof budget claim. -/
namespace StockEqSubstRealClass
open Z3Source RichGentzen RichGentzen.Signed
open StockPALeavesSymbolicThree (impT leftT)

/-- Body of the two binders in Good(Set s) for the unchanged observer. -/
def pairBody (s : SortTy) (Q : E) : E :=
  E.arr (E.equality s (.slot 1) (.slot 0))
    (E.iff (.ap Q.up2 (.slot 1)) (.ap Q.up2 (.slot 0)))

/-- A predeclared guarded forward direction. The supplied literal skill
closes only the lower negative relation hole at the actual prepared roof. -/
def forward (s : SortTy) (Q a b : E) (C : Br)
    (lower : Br → Tree) : Tree :=
  let j := s.level
  let low := E.equality s a b
  let lhs := E.ap Q a
  let rhs := E.ap Q b
  let f := E.arr lhs rhs
  let r := E.arr rhs lhs
  let I := E.conj f r
  let m := pairBody s Q
  let m' := E.plug a 1 m
  let D := pos (E.arr low I) :: pos (E.all j m') :: C
  .allT j (.all j m) a (.allT j m' b
    (impT low I (lower (leftT low I D))
      (.andT f r (impT lhs rhs (.clash Q a) (.clash Q b)))))

/-- The higher-sort EqRefl case reads the inherited selected Good(x);
the ordered sidecar checks that exact port before invoking this identity. -/
def eqReflHigher (elem : SortTy) (x : E) (C : Br) : Tree :=
  StockCanonicalSpec.identity (E.guard (.set elem) x) C

def frozen (ν : Names) (C : Br) (observer : Nat := 0) : Tree :=
  let a := ν .real 0
  let b := ν .real 1
  let Q := ν .cls observer
  let lower := E.equality .real a b
  forward .real Q a b C (StockCanonicalSpec.identity lower)

namespace Smoke

def c : Ctx := [0,2,1]
def a : Tm := .setVar .nat 0
def b : Tm := .setVar .nat 1
def phi : Fm := .memR 0 0
def src : Pf := .eqSubst .real a b phi
def q : Seq := ⟨[.eq .real a b,.memR 0 0],[.memR 1 0]⟩
def C : Br := translate c q
def revQ : Seq := ⟨[.eq .real b a,.memR 0 0],[.memR 1 0]⟩
def revC : Br := translate c revQ

def reflQ : Seq := ⟨[],[.eq .real a a]⟩
def reflC : Br := translate c reflQ

#guard infer c src == some q
#guard infer c (.eqRefl .real a) == some reflQ
#guard (eqReflHigher .nat (names .real 0) reflC).audit 3 reflC
#guard (frozen names C).audit 3 C
#guard StockPALeavesSymbolicThree.tally (frozen names C) == (150,3)
#guard !((frozen names revC).audit 3 revC)

-- A stronger wrong-head control: both Real and both Class guards are
-- in scope; only Class0 has the actual positive and negative member ports.
def bothClass : Br := translate [0,2,2] q
#guard (frozen names bothClass 0).audit 3 bothClass
#guard !((frozen names bothClass 1).audit 3 bothClass)

end Smoke
end StockEqSubstRealClass

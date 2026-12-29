import SourceProofTransport.Source.StockLegacyReadBudget

/-! Count the exact templates used at a historical Nat read; no output is
computed by the quote. These proofs expand only rigid finite constructors. -/
namespace StockLegacyNumericQuote
open Z3Source RichGentzen RichGentzen.Signed
open StockPALeavesSymbolicThree StockLegacyReadBudget
open Lean in
local macro "idGoImpl" : term => do
  pure (← StockCanonicalSpec.internalIdent `idGo)
def lineNodes : Line → Nat
  | .sym d | .succ d | .inj _ _ d => 1+lineNodes d
  | .trans d e | .add d e | .mul d e => 1+lineNodes d+lineNodes e
  | _ => 1

def trees : Tree → Nat
  | .andF _ _ p q => 1+trees p+trees q
  | .notT _ p | .notF _ p | .andT _ _ p | .allT _ _ _ p | .fresh _ _ _ p |
    .betaT _ _ _ p | .betaF _ _ _ p => 1+trees p
  | _ => 1

def lines : Tree → Nat
  | .clashE d | .impossible _ d => lineNodes d
  | .andF _ _ p q => lines p+lines q
  | .notT _ p | .notF _ p | .andT _ _ p | .allT _ _ _ p | .fresh _ _ _ p |
    .betaT _ _ _ p | .betaF _ _ _ p => lines p
  | _ => 0

def formulaTrees : E → Nat
  | .neg a | .all _ a => 2+formulaTrees a
  | .conj a b => 2+formulaTrees a+formulaTrees b
  | _ => 1

def formulaLines : E → Nat
  | .eq .. => 1
  | .neg a | .all _ a => formulaLines a
  | .conj a b => formulaLines a+formulaLines b
  | _ => 0

open Lean Parser.Tactic in
local macro "shapeSimp" : tactic => do
  let id ← StockCanonicalSpec.internalIdent `idGo
  `(tactic| simp [$id:ident,trees,lines,lineNodes,formulaTrees,formulaLines, *])

theorem identityCost (a : E) (rho : Nat → E) (C : Br) :
    trees (idGoImpl a rho C) = formulaTrees a ∧
      lines (idGoImpl a rho C) = formulaLines a := by
  induction a generalizing rho C <;> shapeSimp
  all_goals omega

theorem idShape (a : E) (C : Br) :
    trees (StockCanonicalSpec.identity a C) = formulaTrees a ∧
      lines (StockCanonicalSpec.identity a C) = formulaLines a :=
  identityCost a _ C

theorem identityNumber (x : E) (C : Br) :
    trees (StockCanonicalSpec.identity (.number x) C) = 53 ∧
      lines (StockCanonicalSpec.identity (.number x) C) = 1 :=
  idShape (.number x) C

theorem identityTester (x : E) (C : Br) :
    trees (StockCanonicalSpec.identity (.conj (x.invariant) (x.induct)) C) = 44 ∧
      lines (StockCanonicalSpec.identity (.conj (x.invariant) (x.induct)) C) = 1 :=
  idShape (.conj (x.invariant) (x.induct)) C

theorem transportedNumber (x y : E) (C : Br) :
    trees (numberFrom C x y (.hyp x y)) = 65 ∧
      lines (numberFrom C x y (.hyp x y)) = 2 := by
  simp [numberFrom,moveClose,impF,impT,trees,lines,lineNodes,
    (identityTester _ _).1,(identityTester _ _).2]

def natRead (x y : E) (C : Br) : Tree :=
  let nx := E.number x
  let ny := E.number y
  let e := E.eq x y
  let D := StockLowerNatDiagonal.readPrefix x y ++ C
  let v : StockSealedRelation.NatView := ⟨x,2,.refl x,.hyp x y,.hyp x y⟩
  let p := StockSealedRelation.natTarget (neg nx::D) v x v.l
  let q := StockSealedRelation.natTarget (neg ny::neg (.conj ny e)::D) v y v.r
  StockLowerNatDiagonal.wrapRead x y (.andF nx (.conj ny e) p (.andF ny e q (.clashE v.lr)))

theorem actualBaseTemplate (x y : E) (C : Br) :
    Cost.le ⟨trees (natRead x y C),lines (natRead x y C)⟩ ⟨123,4⟩ := by
  by_cases same : x = y
  · simp [Cost.le,natRead,StockSealedRelation.natTarget,StockLowerNatDiagonal.wrapRead,
      same,trees,lines,lineNodes,(identityNumber _ _).1,(identityNumber _ _).2]
  · simp [Cost.le,natRead,StockSealedRelation.natTarget,StockLowerNatDiagonal.wrapRead,
      same,trees,lines,lineNodes,(identityNumber _ _).1,(identityNumber _ _).2,
      (transportedNumber _ _ _).1,(transportedNumber _ _ _).2]

end StockLegacyNumericQuote

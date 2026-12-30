import NativeTreeFieldsModel
namespace NativeLongAsk.FinitePlan.Numeric
open Aperture.Bridge Aperture.Code
/-! Exact syntax parser definitions from historical MarkerNativeSyntax.lean at
da85e6fd16fcea5c760b9695de4c46ae76e3f8fc, and lookupPR from
NativePRBinary.lean at 43bfc428. No semantic/calibration imports. -/
def lookupPR {k : Nat} (t i j : PR k) : PR k :=
  hd (two (iterate tails) (sub i (inc j)) t)
inductive SynSort where
 | kind | ty | term | step | label | source | sources | macro
 deriving DecidableEq, Repr, Inhabited

def SynSort.idx : SynSort→Nat
 | .kind=>0 | .ty=>1 | .term=>2 | .step=>3 | .label=>4 | .source=>5 | .sources=>6 | .macro=>7

def synSorts : List SynSort := [.kind,.ty,.term,.step,.label,.source,.sources,.macro]

inductive SynPat where
 | atom (n : Nat)
 | anyAtom
 | fork (a b : SynPat)
 | ref (s : SynSort)
 deriving Repr,Inhabited

def chainPat : List SynPat→Nat→SynPat
 | [],t=>.atom t
 | a::as,t=>.fork a (chainPat as t)

def synPatterns : SynSort→List SynPat
 | .kind=>[.atom 0,chainPat [.ref .kind,.ref .kind] 1]
 | .ty=>[chainPat [.anyAtom] 0,chainPat [.ref .ty,.ref .ty] 1,chainPat [.ref .kind,.ref .ty] 2,
    chainPat [.ref .kind,.ref .ty] 3,chainPat [.ref .ty,.ref .ty] 4]
 | .term=>[chainPat [.anyAtom] 0,chainPat [.ref .ty,.ref .term] 1,chainPat [.ref .term,.ref .term] 2,
    chainPat [.ref .kind,.ref .term] 3,chainPat [.ref .term,.ref .ty] 4,chainPat [.ref .term] 5]
 | .step=>[.atom 0,.atom 1,chainPat [.anyAtom] 2,chainPat [.ref .step] 3,chainPat [.ref .step] 4,
    chainPat [.ref .step] 5,chainPat [.ref .step] 6]
 | .label=>[.atom 0,chainPat [.anyAtom] 1]
 | .source=>[chainPat [.ref .term,.ref .term,.ref .label,.ref .step] 0]
 | .sources=>[.atom 0,chainPat [.ref .source,.ref .sources] 1]
 | .macro=>[chainPat [.ref .source,.ref .sources] 0]

def SynPat.rootRef : SynPat→Bool | .ref _=>true | _=>false

theorem patternRootSafe (s : SynSort) (p : SynPat) (h:p∈synPatterns s) : p.rootRef=false := by
  cases s <;> simp [synPatterns,chainPat] at h <;> repeat
    first | (subst p; rfl) | (rcases h with h|h)

def anyPR {k} : List (PR k) → PR k
  | [] => .zero
  | a::as => chooseZero a (anyPR as) (numeralPR 1)

def SynPat.compile {k} (tab i x : PR k) : SynPat→PR k
  | .atom n => eqBit x (numeralPR (2*n))
  | .anyAtom => eqBit (one parityPR x) .zero
  | .ref s => wordAt (lookupPR tab i x) (numeralPR s.idx)
  | .fork a b => chooseZero (one parityPR x) .zero
      (andPR (a.compile tab i (one leftPR x)) (b.compile tab i (one rightPR x)))

def flagAt {k} (tab i : PR k) (s : SynSort) : PR k :=
  anyPR ((synPatterns s).map (fun p=>p.compile tab i i))

def syntaxStep : PR 2 :=
  inc (pair (packPR (synSorts.map (flagAt (.proj 0) (.proj 1)))) (.proj 0))
def syntaxTable : PR 1 := .recN .zero syntaxStep

def syntaxFlagPR (s : SynSort) : PR 1 :=
  wordAt (hd (one syntaxTable (inc (.proj 0)))) (numeralPR s.idx)
end NativeLongAsk.FinitePlan.Numeric

import ModeAcaFirstChecked

/-! A literal source proof control, not a post-extraction mock.
The zero comparator is a simple test of the failure predicate
used by the compiler (every comparison fails), with free total graphs. -/
set_option autoImplicit false
set_option maxHeartbeats 10000000
namespace Subclock.FiniteType.Extract.FirstControl
open Subclock.Deduction Subclock.Deduction.Aca Z3Source
open Aperture.Bridge (PR)
local instance : Inhabited Fm := ⟨.bot⟩

def comparator : PR 2 := .zero
def sentence := firstOrderSentence comparator
def ctx : Ctx := [0,2]
def G := sentence.ant
def goal := sentence.suc.head!
def total := G[0]!
def law := G[2]!

def wk (g : List Fm) (p : Pf) := g.foldr Pf.wkL p

def fromSingleton (G : List Fm) (a : Fm) (p : Pf) : Pf :=
  let k := G.idxOf a
  let tail := G.drop (k+1)
  let p' := wk tail p
  let p'' := (List.range tail.length).foldl (fun q _ => Pf.unfocusL tail.length q) p'
  wk (G.take k) p''

def hyp (G : List Fm) (a : Fm) := fromSingleton G a (.id a)

def frontSucc (a : Fm) (p : Pf) : Pf := .unfocusR 1 (.wkR a p)

def applyImp (G : List Fm) (A B : Fm) (f a : Pf) : Pf :=
  .cut (.imp A B) (frontSucc B f)
    (.impL (frontSucc B a) (.unfocusL 0 (fromSingleton (B::G) B (.id B))))

def projLeft (G : List Fm) (A B : Fm) (p : Pf) : Pf :=
  .cut (.and A B) (frontSucc A p) (.andL1 B (hyp (A::G) A))

def inst (a : Fm) (w : Tm) : Fm :=
  match a with
  | .all .nat body | .ex .nat body => body.subst .nat 0 w
  | _ => .bot

def insts (a : Fm) (ws : List Tm) : Fm := ws.foldl inst a

def allSource (a : Fm) (ws : List Tm) : Pf :=
  match ws,a with
  | [],_ => .id a
  | w::ws,.all .nat b => .allL .nat b w (allSource (b.subst .nat 0 w) ws)
  | _,_ => .botL

def allUse (G : List Fm) (a : Fm) (ws : List Tm) : Pf :=
  fromSingleton G a (allSource a ws)

def liftG (G : List Fm) := G.map (Fm.lift .nat 0)
def z : Tm := .num .zero
def one : Tm := .num (.succ .zero)
def v (i : Nat) : Tm := .num (.var i)
def xEx := inst total z
def yEx := inst total one
def G1 := (match xEx with | .ex .nat b => b | _ => .bot) :: liftG G
def yEx1 := yEx.lift .nat 0
def G2 := (match yEx1 with | .ex .nat b => b | _ => .bot) :: liftG G1

def x := G2[1]!
def y := G2[0]!
def cmp0 := (tagCmp 0 (1 : Fin 2)).val.raw
def cmp := cmp0.subst .nat 2 z
def eq1 := Fm.eq .nat one z

def lawInst := insts law [v 1,v 0,one]
def leftImp := match lawInst with | .and a _ => a | _ => .bot
def rightImp := match lawInst with | .and _ b => b | _ => .bot

def lawPf := allUse G2 law [v 1,v 0,one]
def impPf := projLeft G2 leftImp rightImp lawPf
def cmpNeg : Pf :=
  let g := cmp::G2
  let implication := .wkL cmp impPf
  let eqP := applyImp g cmp eq1 implication (hyp g cmp)
  let no := wk g (.pa .succNeZero)
  -- succNeZero is universal; specialize using cut below
  let negOne := (PAAxiom.succNeZero.formula)
  match negOne with
  | .all .nat b =>
    let neq := b.subst .nat 0 z
    let p := .cut negOne (frontSucc neq no) (.allL .nat b z (hyp (neq::g) neq))
    .negR (.cut eq1 eqP (.cut neq (.wkL eq1 p) (.negL (hyp (eq1::g) eq1))))
  | _ => .botL

def exBody (a : Fm) : Fm := match a with
  | .ex .nat b => b
  | _ => .bot

def exIntro (A : Fm) (w : Tm) (p : Pf) : Pf := .exR .nat (exBody A) w p

def underTwo : Pf :=
  let gx := inst goal z
  let gy := inst gx (v 1)
  let bodyPf := Pf.andR (hyp G2 x) (.andR (hyp G2 y) cmpNeg)
  exIntro goal z (exIntro gx (v 1) (exIntro gy (v 0) bodyPf))

def eliminate (G : List Fm) (target : Fm) (A : Fm) (producer consumer : Pf) : Pf :=
  .cut A (frontSucc target producer) (.exL .nat (exBody A) ⟨G,[target]⟩ consumer)

def underOne : Pf := eliminate G1 goal yEx1 (allUse G1 total [one]) underTwo
def submitted : Pf := eliminate G goal xEx (allUse G total [z]) underOne

#eval infer [2,2] underTwo == some ⟨G2,[goal]⟩
#eval infer [1,2] underOne == some ⟨G1,[goal]⟩
#eval infer [0,2] submitted == some sentence
#eval firstGateFlag 0 0 2 submitted
example : infer [0,2] submitted = some sentence := by decide
example : firstGateFlag 0 0 2 submitted = true := by decide
theorem accepted : FirstOrderInput 0 comparator submitted :=
  ⟨(firstGateFlag_spec 0 0 2 submitted).mp (by decide),by decide⟩
def reader : Reader (some 0) comparator := compileFirstOrder 0 comparator submitted accepted
example : reader.height≤0 := compileFirstOrder_bound 0 comparator submitted accepted
example : (compileFirstOrderChecked 0 comparator submitted).isSome=true :=
  (compileFirstOrderChecked_spec 0 comparator submitted).mpr accepted

def piTwoBody : Fm :=
  .all .nat (.ex .nat (.eqN (.var 0) (.var 1)))
def sigTwoBody : Fm :=
  .ex .nat (.all .nat (.eqN (.var 0) (.var 1)))

def wrapInd (a : Fm) : Pf :=
  .cut (indFormula a) (frontSucc goal (wk G (.ind a))) (.wkL (indFormula a) submitted)

example : infer [0,2] (wrapInd piTwoBody) = some sentence := by decide
example : infer [0,2] (wrapInd sigTwoBody) = some sentence := by decide
#eval firstGateFlag 0 0 2 (wrapInd piTwoBody)
#eval firstGateFlag 1 0 2 (wrapInd piTwoBody)
#eval firstGateFlag 0 0 2 (wrapInd sigTwoBody)
#eval firstGateFlag 1 0 2 (wrapInd sigTwoBody)
example : firstGateFlag 0 0 2 (wrapInd piTwoBody) = false := by decide
example : firstGateFlag 1 0 2 (wrapInd piTwoBody) = true := by decide
example : firstGateFlag 0 0 2 (wrapInd sigTwoBody) = false := by decide
example : firstGateFlag 1 0 2 (wrapInd sigTwoBody) = true := by decide
example : (compileFirstOrderChecked 0 comparator (wrapInd piTwoBody)).isSome=false := by
  cases h : (compileFirstOrderChecked 0 comparator (wrapInd piTwoBody)).isSome
  · rfl
  · have e := (compileFirstOrderChecked_spec ..).mp h
    have z := (firstGateFlag_spec 0 0 2 (wrapInd piTwoBody)).mpr e.1
    have y : firstGateFlag 0 0 2 (wrapInd piTwoBody)=false := by decide
    rw [y] at z
    contradiction

theorem acceptedPi : FirstOrderInput 1 comparator (wrapInd piTwoBody) :=
  ⟨(firstGateFlag_spec 1 0 2 _).mp (by decide),by decide⟩
theorem acceptedSig : FirstOrderInput 1 comparator (wrapInd sigTwoBody) :=
  ⟨(firstGateFlag_spec 1 0 2 _).mp (by decide),by decide⟩
def piReader := compileFirstOrder 1 comparator (wrapInd piTwoBody) acceptedPi
def sigReader := compileFirstOrder 1 comparator (wrapInd sigTwoBody) acceptedSig
example : piReader.height≤1 := Reader.bound _
example : sigReader.height≤1 := Reader.bound _

-- Interspersed bounded/unbounded quantification: for all i below the
-- induction parameter t there exists w=i. The old syntactic scan
-- charges the guard and quantifier alternation; collection compiles at 0.
def interspersed : Formula 1 2 :=
  ((lessFormula (.atN 0) (N.atN (n:=1) 0).num).imp
    ((Formula.eq (.atN 0) (.atN 1) : Formula 3 2).exN)).allN
def interspersedSource := wrapInd interspersed.val.raw
#eval (sourceShape interspersed.val).depth
#eval recipeLevel interspersed
#eval firstGateFlag 0 0 2 interspersedSource
example : recipeLevel interspersed=0 := by decide
example : infer [0,2] interspersedSource = some sentence := by decide
example : firstGateFlag 0 0 2 interspersedSource = true := by decide
theorem acceptedCollected : FirstOrderInput 0 comparator interspersedSource :=
  ⟨(firstGateFlag_spec 0 0 2 _).mp (by decide),by decide⟩
def collectedReader := compileFirstOrder 0 comparator interspersedSource acceptedCollected
example : collectedReader.height≤0 := Reader.bound _
def sigmaNested : Formula 1 2 :=
  ((lessFormula (.atN 0) (N.atN (n:=2) 1).num).imp
    ((lessFormula (.atN 0) (N.atN (n:=4) 3).num).and
      (Formula.eq (.atN 0) (.atN 1) : Formula 5 2)).exN.exN).allN.exN
def piNested : Formula 1 2 :=
  ((lessFormula (.atN 0) (N.atN (n:=2) 1).num).and
    ((lessFormula (.atN 0) (N.atN (n:=4) 3).num).imp
      (Formula.eq (.atN 0) (.atN 1) : Formula 5 2)).allN.allN).exN.allN
#eval recipeLevel sigmaNested
#eval recipeLevel piNested
example : recipeLevel sigmaNested=0 := by decide
example : recipeLevel piNested=0 := by decide
example : infer [0,2] (wrapInd sigmaNested.val.raw)=some sentence := by decide
example : infer [0,2] (wrapInd piNested.val.raw)=some sentence := by decide
example : firstGateFlag 0 0 2 (wrapInd sigmaNested.val.raw)=true := by decide
example : firstGateFlag 0 0 2 (wrapInd piNested.val.raw)=true := by decide

def mixedPiTwo := sigmaNested.num.allN
def mixedSigmaTwo := piNested.num.exN
#eval (MixedParse.decode mixedPiTwo).map (fun p => p.1)
#eval (MixedParse.decode mixedSigmaTwo).map (fun p => p.1)
example : recipeLevel mixedPiTwo≤1 := by decide
example : recipeLevel mixedSigmaTwo≤1 := by decide
example : infer [0,2] (wrapInd mixedPiTwo.val.raw)=some sentence := by decide
example : infer [0,2] (wrapInd mixedSigmaTwo.val.raw)=some sentence := by decide
example : firstGateFlag 1 0 2 (wrapInd mixedPiTwo.val.raw)=true := by decide
example : firstGateFlag 1 0 2 (wrapInd mixedSigmaTwo.val.raw)=true := by decide

-- Both polarities of a bounded quantifier enclosing a nonfinal
-- alternating block. These require the higher finite-choice bridge.
def sigTwoCollected : Formula 1 2 :=
  ((lessFormula (.atN 0) (N.atN (n:=1) 0).num).imp
    ((Formula.eq (.atN 0) (.atN 1) : Formula 4 2).allN.exN)).allN
def piTwoCollected : Formula 1 2 :=
  ((lessFormula (.atN 0) (N.atN (n:=1) 0).num).and
    ((Formula.eq (.atN 0) (.atN 1) : Formula 4 2).exN.allN)).exN
def piThreeCollected := sigTwoCollected.num.allN
def sigThreeCollected := piTwoCollected.num.exN
#eval (PackedParse.decode sigTwoCollected).map (fun p => p.1)
#eval (PackedParse.decode piTwoCollected).map (fun p => p.1)
#eval (PackedParse.decode piThreeCollected).map (fun p => p.1)
#eval (PackedParse.decode sigThreeCollected).map (fun p => p.1)
example : recipeLevel sigTwoCollected=1 := by decide
example : recipeLevel piTwoCollected=1 := by decide
example : recipeLevel piThreeCollected=2 := by decide
example : recipeLevel sigThreeCollected=2 := by decide
example : infer [0,2] (wrapInd sigTwoCollected.val.raw)=some sentence := by decide
example : infer [0,2] (wrapInd piTwoCollected.val.raw)=some sentence := by decide
example : firstGateFlag 1 0 2 (wrapInd sigTwoCollected.val.raw)=true := by decide
example : firstGateFlag 1 0 2 (wrapInd piTwoCollected.val.raw)=true := by decide
example : firstGateFlag 0 0 2 (wrapInd sigTwoCollected.val.raw)=false := by decide
example : firstGateFlag 0 0 2 (wrapInd piTwoCollected.val.raw)=false := by decide

theorem acceptedTwoCollected : FirstOrderInput 1 comparator (wrapInd sigTwoCollected.val.raw) :=
  ⟨(firstGateFlag_spec 1 0 2 _).mp (by decide),by decide⟩
def twoCollectedReader := compileFirstOrder 1 comparator (wrapInd sigTwoCollected.val.raw) acceptedTwoCollected
example : twoCollectedReader.height≤1 := Reader.bound _
#print axioms twoCollectedReader

#print axioms collectedReader

#print axioms reader
#print axioms piReader
#print axioms sigReader
end Subclock.FiniteType.Extract.FirstControl

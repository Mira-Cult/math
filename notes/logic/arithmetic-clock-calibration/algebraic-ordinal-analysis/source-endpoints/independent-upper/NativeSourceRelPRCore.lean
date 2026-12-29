import NativeMacroPRCore
namespace NativeLongAsk.FinitePlan.Numeric
open Aperture.Bridge Aperture.Code
def leftOfPR {k : Nat} (n : PR k) : PR k := one leftPR n
def rightOfPR {k : Nat} (n : PR k) : PR k := one leftPR (one rightPR n)
def wordAt {k : Nat} (w i : PR k) : PR k := hd (two (iterate tails) i w)
def fieldPR {k : Nat} (row : PR k) (i : Nat) : PR k := wordAt row (numeralPR i)
def tagPR {k : Nat} (n : PR k) : PR k :=
  let r:=one rightPR n
  one halfPR (chooseZero (one parityPR r) r (one rightPR r))
def packPR {k : Nat} : List (PR k) → PR k
  | []=>.zero
  | a::as=>inc (pair a (packPR as))
inductive LX where
 | num (n : Nat)
 | field (i : Nat)
 | left (p : LX)
 | right (p : LX)
 | rawRight (p : LX)
 | tag (p : LX)
 | half (p : LX)
 | plus (p q : LX)
 | pred (p : LX)
 | fork (p q : LX)
 | shift (d δ i : LX)
 deriving Inhabited

def LX.compile : LX→PR 1
 | .num n=>numeralPR n
 | .field i=>fieldPR (.proj 0) i
 | .left p=>leftOfPR p.compile
 | .right p=>rightOfPR p.compile
 | .rawRight p=>one rightPR p.compile
 | .tag p=>tagPR p.compile
 | .half p=>one halfPR p.compile
 | .plus p q=>add p.compile q.compile
 | .pred p=>sub p.compile (numeralPR 1)
 | .fork p q=>two forkPR p.compile q.compile
 | .shift d δ i=>ltIf i.compile d.compile i.compile (add i.compile δ.compile)

inductive LG where
 | eq (a b : LX)
 | ne (a b : LX)
 | lt (a b : LX)
 | ge (a b : LX)
 deriving Inhabited

def LG.compile : LG→PR 1
 | .eq a b=>eqBit a.compile b.compile
 | .ne a b=>eqIf a.compile b.compile .zero (numeralPR 1)
 | .lt a b=>ltIf a.compile b.compile (numeralPR 1) .zero
 | .ge a b=>ltIf a.compile b.compile .zero (numeralPR 1)

structure LCase where
  guards : List LG
  children : List (List LX)
  deriving Inhabited

def guardsPR (gs : List LG) : PR 1 := allPR (gs.map LG.compile)
def pushPR (cs : List (List LX)) : PR 2 :=
  match cs with
  | []=>.proj 1
  | es::cs=>inc (pair (packPR (es.map (fun e=>one e.compile (.proj 0)))) (pushPR cs))

def localPR (rs : List LCase) : PR 2 :=
  match rs with
  | []=>.zero
  | r::rs=>eqIf (one (guardsPR r.guards) (.proj 0)) (numeralPR 1) (inc (pushPR r.children)) (localPR rs)

abbrev L := LX
abbrev G := LG
def v (i : Nat) : L := .field i
def n (i : Nat) : L := .num i
def zeroL : L := n 0
def nextL (x : L) : L := .plus x (n 1)
def aL := v 1
def bL := v 2
def sL := v 3
def dL := v 4
def deltaL := v 5
def eL := v 6
def epsL := v 7
def tagEq (x : L) (t : Nat) : G := .eq (.tag x) (n t)
def opEq (t : Nat) : G := .eq (v 0) (n t)
def atVar (x i : L) : List G := [tagEq x 0,.eq (.half (.left x)) i]
def matching (op t : Nat) : List G := [opEq op,tagEq aL t,tagEq bL t]
def mk (tag : Nat) (a b s d δ e ε : L) : List L := [n tag,a,b,s,d,δ,e,ε]
def tySh (a b d δ : L) := mk 0 a b zeroL d δ zeroL zeroL
def tySu (s a b d : L) := mk 1 a b s d zeroL zeroL zeroL
def tmSh (a b d δ e ε : L) := mk 2 a b zeroL d δ e ε
def tmSu (s a b d k : L) := mk 3 a b s d zeroL k zeroL
def tmTySu (s a b d : L) := mk 4 a b s d zeroL zeroL zeroL
def iterT (k t : L) := mk 5 t zeroL k zeroL zeroL zeroL zeroL
def churchT (k t : L) := mk 6 t zeroL k zeroL zeroL zeroL zeroL
def stepT (c a b o : L) := mk 7 a b c o zeroL zeroL zeroL
def RC (gs : List G) (cs : List (List L)) : LCase := ⟨gs,cs⟩

def tyShiftCases : List LCase :=
 [RC ([opEq 0,tagEq aL 0]++atVar bL (.shift dL deltaL (.half (.left aL)))) [],
  RC (matching 0 1) [tySh (.left aL) (.left bL) dL deltaL,tySh (.right aL) (.right bL) dL deltaL],
  RC (matching 0 2++[.eq (.left aL) (.left bL)]) [tySh (.right aL) (.right bL) (nextL dL) deltaL],
  RC (matching 0 3++[.eq (.left aL) (.left bL)]) [tySh (.right aL) (.right bL) (nextL dL) deltaL],
  RC (matching 0 4) [tySh (.left aL) (.left bL) dL deltaL,tySh (.right aL) (.right bL) dL deltaL]]

def tySubCases : List LCase :=
 let i:=.half (.left aL)
 [RC ([opEq 1,tagEq aL 0,.lt i dL]++atVar bL i) [],
  RC [opEq 1,tagEq aL 0,.eq i dL] [tySh sL bL zeroL dL],
  RC ([opEq 1,tagEq aL 0,.lt dL i]++atVar bL (.pred i)) [],
  RC (matching 1 1) [tySu sL (.left aL) (.left bL) dL,tySu sL (.right aL) (.right bL) dL],
  RC (matching 1 2++[.eq (.left aL) (.left bL)]) [tySu sL (.right aL) (.right bL) (nextL dL)],
  RC (matching 1 3++[.eq (.left aL) (.left bL)]) [tySu sL (.right aL) (.right bL) (nextL dL)],
  RC (matching 1 4) [tySu sL (.left aL) (.left bL) dL,tySu sL (.right aL) (.right bL) dL]]

def tmShiftCases : List LCase :=
 [RC ([opEq 2,tagEq aL 0]++atVar bL (.shift dL deltaL (.half (.left aL)))) [],
  RC (matching 2 1) [tySh (.left aL) (.left bL) eL epsL,tmSh (.right aL) (.right bL) (nextL dL) deltaL eL epsL],
  RC (matching 2 2) [tmSh (.left aL) (.left bL) dL deltaL eL epsL,tmSh (.right aL) (.right bL) dL deltaL eL epsL],
  RC (matching 2 3++[.eq (.left aL) (.left bL)]) [tmSh (.right aL) (.right bL) dL deltaL (nextL eL) epsL],
  RC (matching 2 4) [tmSh (.left aL) (.left bL) dL deltaL eL epsL,tySh (.right aL) (.right bL) eL epsL],
  RC (matching 2 5) [tmSh (.left aL) (.left bL) dL deltaL eL epsL]]

def tmSubCases : List LCase :=
 let i:=.half (.left aL)
 [RC ([opEq 3,tagEq aL 0,.lt i dL]++atVar bL i) [],
  RC [opEq 3,tagEq aL 0,.eq i dL] [tmSh sL bL zeroL dL zeroL eL],
  RC ([opEq 3,tagEq aL 0,.lt dL i]++atVar bL (.pred i)) [],
  RC (matching 3 1++[.eq (.left aL) (.left bL)]) [tmSu sL (.right aL) (.right bL) (nextL dL) eL],
  RC (matching 3 2) [tmSu sL (.left aL) (.left bL) dL eL,tmSu sL (.right aL) (.right bL) dL eL],
  RC (matching 3 3++[.eq (.left aL) (.left bL)]) [tmSu sL (.right aL) (.right bL) dL (nextL eL)],
  RC (matching 3 4++[.eq (.right aL) (.right bL)]) [tmSu sL (.left aL) (.left bL) dL eL],
  RC (matching 3 5) [tmSu sL (.left aL) (.left bL) dL eL]]

def tmTySubCases : List LCase :=
 [RC (matching 4 0++[.eq (.left aL) (.left bL)]) [],
  RC (matching 4 1) [tySu sL (.left aL) (.left bL) dL,tmTySu sL (.right aL) (.right bL) dL],
  RC (matching 4 2) [tmTySu sL (.left aL) (.left bL) dL,tmTySu sL (.right aL) (.right bL) dL],
  RC (matching 4 3++[.eq (.left aL) (.left bL)]) [tmTySu sL (.right aL) (.right bL) (nextL dL)],
  RC (matching 4 4) [tmTySu sL (.left aL) (.left bL) dL,tySu sL (.right aL) (.right bL) dL],
  RC (matching 4 5) [tmTySu sL (.left aL) (.left bL) dL]]

def churchCases : List LCase :=
 [RC ([opEq 5,.eq sL zeroL]++atVar aL zeroL) [],
  RC ([opEq 5,.ne sL zeroL,tagEq aL 2]++atVar (.left aL) (n 1)) [iterT (.pred sL) (.right aL)],
  RC [opEq 6,tagEq aL 3,.eq (.left aL) (n (0)),tagEq (.right aL) 1,
      .eq (.left (.right aL)) (n (275)),tagEq (.right (.right aL)) 1,
      .eq (.left (.right (.right aL))) (n (1))] [iterT sL (.right (.right (.right aL)))]]

def stepCases : List LCase :=
 let f:=.left aL; let arg:=.right aL; let f':=.left bL; let arg':=.right bL
 let cd:=.left sL; let rt:=.tag sL
 let wrapper (k : Nat) := [opEq 7,.ne sL zeroL,.ne sL (n 2),.eq rt (n k)]
 let value (t : L) (rest : List G) (cs : List (List L)) := [RC (rest++[tagEq t 1]) cs,RC (rest++[tagEq t 3]) cs]
 (value arg [opEq 7,.eq sL zeroL,tagEq aL 2,tagEq f 1,.eq dL zeroL] [tmSu arg (.right f) bL zeroL zeroL]) ++
 [RC [opEq 7,.eq sL (n 2),tagEq aL 4,tagEq f 3,.eq dL zeroL] [tmTySu arg (.right f) bL zeroL]] ++
 (value f (wrapper 2++[tagEq aL 5,tagEq bL 2,.eq f f',.eq dL (.fork cd (n 2))]) [churchT (.half cd) arg']) ++
 [RC (wrapper 3++[tagEq aL 2,tagEq bL 2,.eq arg arg']) [stepT cd f f' dL]] ++
 (value f (wrapper 4++[tagEq aL 2,tagEq bL 2,.eq f f']) [stepT cd arg arg' dL]) ++
 [RC (wrapper 5++[tagEq aL 4,tagEq bL 4,.eq arg arg']) [stepT cd f f' dL],
  RC (wrapper 6++[tagEq aL 5,tagEq bL 5]) [stepT cd f f' dL]]

def relCases : List LCase := tyShiftCases++tySubCases++tmShiftCases++tmSubCases++tmTySubCases++churchCases++stepCases

def relGroup (g : Nat) : List LCase :=
  match g with
  | 0=>tyShiftCases | 1=>tySubCases | 2=>tmShiftCases | 3=>tmSubCases
  | 4=>tmTySubCases | 5=>churchCases | 6=>churchCases | 7=>stepCases | _=>[]
def relDispatch : List Nat → PR 2
 | []=>.zero
 | g::gs=>eqIf (fieldPR (.proj 0) 0) (numeralPR g) (localPR (relGroup g)) (relDispatch gs)
def relLocalPR : PR 2 := relDispatch [0,1,2,3,4,5,6,7]

def relWorkStepPR : PR 1 :=
  let st : PR 1:=.proj 0
  let word:=sub st (numeralPR 1)
  eqIf st .zero .zero (eqIf st (numeralPR 1) (numeralPR 1)
    (two relLocalPR (hd word) (one tails word)))

def initRelPR : PR 1 :=
  let v : PR 1:=.proj 0
  let p:=one rightPR v
  let p2:=one rightPR p
  let p3:=one rightPR p2
  let task:=packPR [numeralPR 7,one leftPR v,one leftPR p,one leftPR p3,one leftPR p2,.zero,.zero,.zero]
  inc (packPR [task])

def relMulPR : PR 2 := .recN .zero (add (.proj 0) (.proj 2))
def budgetRelPR : PR 1 :=
  let m:=add (add (.proj 0) (.proj 0)) (numeralPR 4)
  two relMulPR (two relMulPR m m) m

def sourceRelPR : PR 1 := eqBit (two (iterate relWorkStepPR) budgetRelPR initRelPR) (numeralPR 1)


end NativeLongAsk.FinitePlan.Numeric


namespace NativeLongAsk.FinitePlan.Numeric
open Aperture.PRA Aperture.Bridge Aperture.Code
open Aperture.MarkerAddress.Model
open Aperture.PRA.Rows
variable {X : Type} [Ops X] [Aperture.PRA.Model X]

def LG.holdsModel (w : X) : LG → Prop
  | .eq a b => at1 a.compile w = at1 b.compile w
  | .ne a b => at1 a.compile w ≠ at1 b.compile w
  | .lt a b => at1 a.compile w <ₚ at1 b.compile w
  | .ge a b => at1 b.compile w ≤ₚ at1 a.compile w

theorem lgModel (g : LG) (w : X) :
    at1 g.compile w = O ↔ g.holdsModel w := by
  classical
  cases g with
  | eq a b => exact eqBitModel a.compile b.compile _
  | ne a b =>
    unfold at1 LG.compile LG.holdsModel
    rw [eqIfModel,numeralModel,Equations.zero]
    change (if at1 a.compile w = at1 b.compile w then Z else O) = O ↔ at1 a.compile w ≠ at1 b.compile w
    split <;> simp_all [O]
    exact (Equations.nz (Z:X)).symm
  | lt a b =>
    unfold at1 LG.compile LG.holdsModel
    rw [Exec.lessE,numeralModel,Equations.zero]
    change Exec.less (at1 a.compile w) (at1 b.compile w) O Z = O ↔ at1 a.compile w <ₚ at1 b.compile w
    rcases Exec.leOrLt (at1 b.compile w) (at1 a.compile w) with h|h
    · rw [Exec.large h]
      constructor
      · intro e; exact False.elim (Equations.nz _ e.symm)
      · intro he; exact False.elim (notLT _ (leTrans he h))
    · rw [Exec.small h]
      exact ⟨fun _ => h,fun _ => rfl⟩
  | ge a b =>
    unfold at1 LG.compile LG.holdsModel
    rw [Exec.lessE,numeralModel,Equations.zero]
    change Exec.less (at1 a.compile w) (at1 b.compile w) Z O = O ↔ at1 b.compile w ≤ₚ at1 a.compile w
    rcases Exec.leOrLt (at1 b.compile w) (at1 a.compile w) with h|h
    · rw [Exec.large h]
      exact ⟨fun _ => h,fun _ => rfl⟩
    · rw [Exec.small h]
      constructor
      · intro e; exact False.elim (Equations.nz _ e.symm)
      · intro he; exact False.elim (notLT _ (leTrans h he))

theorem guardsModel (gs : List LG) (w : X) :
    at1 (guardsPR gs) w = O ↔ ∀ g ∈ gs, g.holdsModel w := by
  unfold guardsPR at1
  rw [allModel]
  constructor
  · intro h g hg
    exact (lgModel g w).mp (h _ (List.mem_map.mpr ⟨g,hg,rfl⟩))
  · intro h p hp
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hp
    exact (lgModel g w).mpr (h g hg)

/-- Successful local checked expansion means some literal guarded case
of the original group fired, with exactly the compiled child stack. -/
theorem localModel (rs : List LCase) (w tail : X)
    (h : at2 (localPR rs) w tail ≠ Z) :
    ∃ c ∈ rs, (∀ g ∈ c.guards, g.holdsModel w) ∧
      at2 (localPR rs) w tail = S (at2 (pushPR c.children) w tail) := by
  classical
  induction rs with
  | nil => exact False.elim (h (Equations.zero _))
  | cons c rs ih =>
    have eq : at2 (localPR (c::rs)) w tail =
      if at1 (guardsPR c.guards) w = O then S (at2 (pushPR c.children) w tail)
      else at2 (localPR rs) w tail := by
      unfold at2
      rw [localPR,eqIfModel,oneE,numeralModel,incE,Equations.proj]
      simp only [Aperture.PRA.push,Fin.cases_zero]
      rfl
    rw [eq] at h ⊢
    by_cases e : at1 (guardsPR c.guards) w = O
    · exact ⟨c,List.mem_cons_self, (guardsModel _ _).mp e, by simp [e]⟩
    · rw [ite_eq_right e] at h ⊢
      obtain ⟨d,hd,hg,he⟩ := ih h
      exact ⟨d,List.mem_cons_of_mem _ hd,hg,he⟩

/-- These are exact two fixed states of the source-relational checker,
not a special-world assumption. -/
theorem relFrozenZero : at1 relWorkStepPR (Z:X) = Z := by
  unfold at1 relWorkStepPR
  rw [eqIfSame]
  · exact Equations.zero _
  · rw [Equations.proj,Equations.zero]; rfl

theorem relFrozenOne : at1 relWorkStepPR (O:X) = O := by
  unfold at1 relWorkStepPR
  rw [eqIfDiff]
  · rw [eqIfSame]
    · exact numeralModel 1 _
    · rw [Equations.proj,numeralModel]; rfl
  · rw [Equations.proj,Equations.zero]
    exact Equations.nz _

theorem sourceRelModel (v : X) :
    at1 sourceRelPR v = O ↔
      run relWorkStepPR (at1 budgetRelPR v) (at1 initRelPR v) = O := by
  unfold at1 sourceRelPR
  rw [eqBitModel,twoE,iterE,numeralModel]
  rfl

theorem sourceRelPrefixLive (v i : X)
    (h : at1 sourceRelPR v = O) (hi : i ≤ₚ at1 budgetRelPR v) :
    run relWorkStepPR i (at1 initRelPR v) ≠ Z := by
  intro hz
  have he := pad hz relFrozenZero hi
  have h' := (sourceRelModel v).mp h
  rw [h'] at he
  exact Equations.nz _ he

#print axioms guardsModel
#print axioms localModel
#print axioms sourceRelPrefixLive
end NativeLongAsk.FinitePlan.Numeric

namespace NativeLongAsk.FinitePlan.Numeric
open Aperture.PRA Aperture.Bridge Aperture.Code
open Aperture.PRA.Rows
variable {X : Type} [Ops X] [Aperture.PRA.Model X]

theorem dispatchModel (gs : List Nat) (w tail : X)
    (h : at2 (relDispatch gs) w tail ≠ Z) :
    ∃ g ∈ gs, at1 (fieldPR (.proj 0) 0) w = lit g ∧
      at2 (relDispatch gs) w tail = at2 (localPR (relGroup g)) w tail := by
  classical
  induction gs with
  | nil => exact False.elim (h (Equations.zero _))
  | cons g gs ih =>
    have eq : at2 (relDispatch (g::gs)) w tail =
      if at1 (fieldPR (.proj 0) 0) w = lit g then at2 (localPR (relGroup g)) w tail
      else at2 (relDispatch gs) w tail := by
      unfold at2
      rw [relDispatch,eqIfModel,numeralModel]
      have he : Aperture.PRA.eval (fieldPR (.proj 0) 0) (push w (push tail Fin.elim0)) =
          at1 (fieldPR (.proj 0) 0) w := by
        unfold at1 fieldPR wordAt
        simp only [pra_eval,numeralModel,Equations.proj,Aperture.PRA.push,Fin.cases_zero]
      rw [he]
      rfl
    rw [eq] at h ⊢
    by_cases e : at1 (fieldPR (.proj 0) 0) w = lit g
    · exact ⟨g,List.mem_cons_self,e,by simp [e]⟩
    · rw [ite_eq_right e] at h ⊢
      obtain ⟨j,hj,hg,he⟩ := ih h
      exact ⟨j,List.mem_cons_of_mem _ hj,hg,he⟩

theorem relWorkModel (state : X) (hz : state ≠ Z) (ho : state ≠ O) :
    at1 relWorkStepPR state = at2 relLocalPR (head (P state)) (tail (P state)) := by
  unfold at1 relWorkStepPR
  rw [eqIfDiff]
  · rw [eqIfDiff]
    · simp only [pra_eval,numeralModel,Equations.proj,Aperture.PRA.push,Fin.cases_zero]
      change at2 relLocalPR (head (state ⊖ₚ S Z)) (at1 tails (state ⊖ₚ S Z)) = _
      rw [subS,subZ]
      unfold at1 tails; rw [tailE,Equations.proj]; rfl
    · rw [Equations.proj,numeralModel]
      exact ho
  · rw [Equations.proj,Equations.zero]
    exact hz

theorem sourceRelPrefixCase (v i : X)
    (h : at1 sourceRelPR v = O) (hi : S i ≤ₚ at1 budgetRelPR v)
    (hn : run relWorkStepPR i (at1 initRelPR v) ≠ O) :
    let pre := run relWorkStepPR i (at1 initRelPR v)
    let w := head (P pre)
    let rest := tail (P pre)
    ∃ g ∈ [0,1,2,3,4,5,6,7], ∃ c ∈ relGroup g,
      at1 (fieldPR (.proj 0) 0) w = lit g ∧
      (∀ b ∈ c.guards, b.holdsModel w) ∧
      run relWorkStepPR (S i) (at1 initRelPR v) = S (at2 (pushPR c.children) w rest) := by
  dsimp only
  let pre := run relWorkStepPR i (at1 initRelPR v)
  let w := head (P pre)
  let rest := tail (P pre)
  have hz := sourceRelPrefixLive v i h (leTrans (leStep _) hi)
  have hz' := sourceRelPrefixLive v (S i) h hi
  have e : run relWorkStepPR (S i) (at1 initRelPR v) = at2 relLocalPR w rest := by
    rw [runS,relWorkModel _ hz hn]
  rw [e] at hz' ⊢
  obtain ⟨g,hg,hf,he⟩ := dispatchModel [0,1,2,3,4,5,6,7] w rest hz'
  rw [relLocalPR,he] at hz' ⊢
  obtain ⟨c,hc,hh,hh'⟩ := localModel (relGroup g) w rest hz'
  exact ⟨g,hg,c,hc,hf,hh,hh'⟩

#print axioms dispatchModel
#print axioms relWorkModel
#print axioms sourceRelPrefixCase
end NativeLongAsk.FinitePlan.Numeric

namespace NativeLongAsk.FinitePlan.Numeric.ObjectProof
open Aperture.PRA Aperture.PRA.Object Aperture.Bridge Aperture.Code

def sourcePrefixMatrix : Fm :=
  let v := Tm.var 0
  let i := Tm.var 1
  .imp (.eq (.one sourceRelPR v) (.succ .zero))
    (.imp (.eq (.two (sub (.proj 0) (.proj 1)) i (.one budgetRelPR v)) .zero)
      (Fm.eq (.two (iterate relWorkStepPR) i (.one initRelPR v)) .zero).neg)

theorem sourcePrefixProof : Derives plain [] sourcePrefixMatrix := by
  apply Aperture.PRA.Object.complete
  intro X ox mx sat ν ass
  simp only [sourcePrefixMatrix,Fm.holds,Fm.holdsNeg,Tm.valOne,Tm.valTwo,Tm.valSucc,Tm.valZero,Tm.val]
  intro h hi
  apply sourceRelPrefixLive _ _ h
  unfold at2 at hi
  rw [subE] at hi
  simp only [Equations.proj,Aperture.PRA.push,Fin.cases_zero] at hi
  exact hi

/-- Expand local guard formulas; the left/right operand values are
computed by the literal original LX arithmetic expressions. -/
def guardFormula (w : Tm) : LG → Fm
  | .eq a b => .eq (.one a.compile w) (.one b.compile w)
  | .ne a b => (Fm.eq (.one a.compile w) (.one b.compile w)).neg
  | .lt a b => .eq (.two (sub (.proj 0) (.proj 1)) (.succ (.one a.compile w)) (.one b.compile w)) .zero
  | .ge a b => .eq (.two (sub (.proj 0) (.proj 1)) (.one b.compile w) (.one a.compile w)) .zero

theorem guardFormulaHolds {X : Type} [Ops X] [Aperture.PRA.Model X] (ν : Nat → X)
    (w : Tm) (g : LG) :
    (guardFormula w g).holds ν ↔ g.holdsModel (w.val ν) := by
  cases g <;> simp only [guardFormula,Fm.holds,Fm.holdsNeg,Tm.valOne,Tm.valTwo,Tm.valSucc,Tm.valZero,LG.holdsModel]
  all_goals first | rfl | (unfold at2; rw [subE]; simp only [Equations.proj,Aperture.PRA.push,Fin.cases_zero]; rfl)

def andAll : List Fm → Fm
  | [] => .eq .zero .zero
  | p::ps => Fm.conj p (andAll ps)

def orAll : List Fm → Fm
  | [] => .bot
  | p::ps => Fm.disj p (orAll ps)

theorem andAllHolds {X : Type} [Ops X] [Aperture.PRA.Model X] (ν : Nat → X)
    (ps : List Fm) : (andAll ps).holds ν ↔ ∀ p ∈ ps,p.holds ν := by
  induction ps <;> simp_all [andAll,Fm.holdsConj,Fm.holds,Tm.valZero]

theorem orAllHolds {X : Type} [Ops X] [Aperture.PRA.Model X] (ν : Nat → X)
    (ps : List Fm) : (orAll ps).holds ν ↔ ∃ p ∈ ps,p.holds ν := by
  classical
  induction ps <;> simp_all [orAll,Fm.holdsDisj,Fm.holds]

def caseFormula (w rest next : Tm) (c : LCase) : Fm :=
  Fm.conj (andAll (c.guards.map (guardFormula w)))
    (.eq next (.succ (.two (pushPR c.children) w rest)))

def groupFormula (w rest next : Tm) (g : Nat) : Fm :=
  Fm.conj (.eq (.one (fieldPR (.proj 0) 0) w) (.one (numeralPR g) .zero))
    (orAll ((relGroup g).map (caseFormula w rest next)))

def sourceRuleMatrix : Fm :=
  let v := Tm.var 0
  let i := Tm.var 1
  let pre := Tm.two (iterate relWorkStepPR) i (.one initRelPR v)
  let w := Tm.one (hd (.proj 0)) (.one pred pre)
  let rest := Tm.one tails (.one pred pre)
  let next := Tm.two (iterate relWorkStepPR) (.succ i) (.one initRelPR v)
  .imp (.eq (.one sourceRelPR v) (.succ .zero))
    (.imp (.eq (.two (sub (.proj 0) (.proj 1)) (.succ i) (.one budgetRelPR v)) .zero)
      (.imp (Fm.eq pre (.succ .zero)).neg
        (orAll ([0,1,2,3,4,5,6,7].map (groupFormula w rest next)))))

theorem modelHead {X : Type} [Ops X] [Aperture.PRA.Model X] (x : X) :
    at1 (hd (.proj 0)) x = head x := by
  unfold at1
  rw [headE,Equations.proj]
  rfl

theorem modelPred {X : Type} [Ops X] [Aperture.PRA.Model X] (x : X) :
    at1 pred x = P x := rfl

theorem modelTail {X : Type} [Ops X] [Aperture.PRA.Model X] (x : X) :
    at1 tails x = tail x := by
  unfold at1 tails
  rw [tailE,Equations.proj]
  rfl

theorem modelNum {X : Type} [Ops X] [Aperture.PRA.Model X] (g : Nat) (x : X) :
    at1 (numeralPR g) x = lit g := numeralModel _ _

theorem sourceRuleProof : Derives plain [] sourceRuleMatrix := by
  apply Aperture.PRA.Object.complete
  intro X ox mx sat ν ass
  simp only [sourceRuleMatrix,Fm.holds,Fm.holdsNeg,Tm.valOne,Tm.valTwo,Tm.valSucc,Tm.valZero,Tm.val]
  intro h hi hn
  have hi' : S (ν 1) ≤ₚ at1 budgetRelPR (ν 0) := by
    unfold at2 at hi
    rw [subE] at hi
    simp only [Equations.proj,Aperture.PRA.push,Fin.cases_zero] at hi
    exact hi
  obtain ⟨g,hg,c,hc,hord,hguard,hnext⟩ := sourceRelPrefixCase (ν 0) (ν 1) h hi' hn
  rw [orAllHolds]
  refine ⟨_,List.mem_map.mpr ⟨g,hg,rfl⟩,?_⟩
  rw [groupFormula,Fm.holdsConj]
  constructor
  · simp only [Fm.holds,Tm.valOne,Tm.valTwo,Tm.valZero,Tm.val]
    rw [modelNum,modelHead,modelPred]
    exact hord
  · rw [orAllHolds]
    refine ⟨_,List.mem_map.mpr ⟨c,hc,rfl⟩,?_⟩
    rw [caseFormula,Fm.holdsConj,andAllHolds]
    constructor
    · intro p hp
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hp
      rw [guardFormulaHolds]
      simp only [Tm.valOne,Tm.valTwo,Tm.val]
      rw [modelHead,modelPred]
      exact hguard b hb
    · simp only [Fm.holds,Tm.valTwo,Tm.valOne,Tm.valSucc,Tm.val]
      change run relWorkStepPR (S (ν 1)) (at1 initRelPR (ν 0)) = _
      rw [hnext]
      rw [modelHead,modelPred,modelTail]
      rfl

#print axioms sourcePrefixProof
#print axioms sourceRuleProof
end NativeLongAsk.FinitePlan.Numeric.ObjectProof

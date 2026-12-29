import MarkerAddressPRA
namespace NativeLongAsk.FinitePlan.Numeric
open Aperture.Bridge Aperture.Code
def parityPR : PR 1 := .recN .zero (chooseZero (.proj 0) (inc .zero) .zero)
def halfPR : PR 1 := .recN .zero (add (.proj 0) (one parityPR (.proj 1)))

def nativePairPR : PR 2 := pair (.proj 1) (.proj 0)
def atomPR : PR 1 := add (.proj 0) (.proj 0)
def forkPR : PR 2 := inc (one atomPR nativePairPR)
def leftPR : PR 1 := one second halfPR
def rightPR : PR 1 := one first halfPR

def numeralPR {n : Nat} : Nat→PR n
  | 0 => .zero
  | n+1 => inc (numeralPR n)
def andPR {k : Nat} (a b : PR k) : PR k :=
  eqIf a (numeralPR 1) b .zero
def eqBit {k : Nat} (a b : PR k) : PR k := eqIf a b (numeralPR 1) .zero
def nonzeroBit {k : Nat} (a : PR k) : PR k := chooseZero a .zero (numeralPR 1)
def allPR {k : Nat} : List (PR k)→PR k
  | [] => numeralPR 1
  | a::as => andPR a (allPR as)
def LPR {k : Nat} (p : PR k) : PR k := one leftPR p
def RPR {k : Nat} (p : PR k) : PR k := one rightPR p
def labelReplyPR {k : Nat} (n : PR k) : PR k := two forkPR (add n n) (numeralPR 2)
def silentStepPR (src : PR 1) : PR 1 :=
  let state : PR 1 := .proj 0
  let rs := one first state
  let status := one second state
  let r := LPR rs
  let valid := allPR [eqBit (LPR r) (one pred status),eqBit (one src r) (numeralPR 1),
    eqBit (LPR (RPR (RPR r))) .zero]
  chooseZero status state (chooseZero rs state
    (pair (LPR (RPR rs)) (eqIf valid (numeralPR 1) (inc (LPR (RPR r))) .zero)))

def macroPR (qu src : PR 1) : PR 3 :=
  let t : PR 3 := .proj 0
  let n : PR 3 := .proj 1
  let mc : PR 3 := .proj 2
  let r := LPR mc
  let rs := LPR (RPR mc)
  let valid := allPR [eqBit (one qu t) (numeralPR 1),eqBit (LPR r) t,
    eqBit (one src r) (numeralPR 1),eqBit (LPR (RPR (RPR r))) (labelReplyPR n)]
  let init := pair rs (eqIf valid (numeralPR 1) (inc (LPR (RPR r))) .zero)
  let out := one second (two (iterate (silentStepPR src)) rs init)
  chooseZero out .zero (eqIf (one qu (one pred out)) (numeralPR 1) out .zero)


end NativeLongAsk.FinitePlan.Numeric

namespace NativeLongAsk.FinitePlan.Numeric
open Aperture.PRA Aperture.Bridge Aperture.Code
open Aperture.MarkerAddress.Model
variable {X : Type} [Ops X] [Aperture.PRA.Model X]

theorem numeralModel {n} (a : Nat) (v : Fin n → X) :
    Aperture.PRA.eval (numeralPR a) v = lit a := by
  induction a with
  | zero => exact Equations.zero _
  | succ a ih => rw [numeralPR,incE,ih]; rfl

noncomputable local instance : DecidableEq X := Classical.typeDecidableEq X

theorem eqIfModel {n} (a b p q : PR n) (v : Fin n → X) :
    Aperture.PRA.eval (eqIf a b p q) v =
      if Aperture.PRA.eval a v = Aperture.PRA.eval b v then
        Aperture.PRA.eval p v else Aperture.PRA.eval q v := by
  classical
  split
  · rename_i e; exact eqIfSame a b p q v e
  · rename_i e; exact eqIfDiff a b p q v e

theorem eqBitModel {n} (a b : PR n) (v : Fin n → X) :
    Aperture.PRA.eval (eqBit a b) v = O ↔
      Aperture.PRA.eval a v = Aperture.PRA.eval b v := by
  classical
  unfold eqBit
  rw [eqIfModel,numeralModel,Equations.zero]
  split <;> simp_all [O,lit]
  exact (Equations.nz _).symm

theorem allModel {n} (ps : List (PR n)) (v : Fin n → X) :
    Aperture.PRA.eval (allPR ps) v = O ↔
      ∀ p ∈ ps, Aperture.PRA.eval p v = (O:X) := by
  classical
  induction ps with
  | nil => simp [allPR,numeralModel,O,lit]
  | cons p ps ih =>
    rw [allPR,andPR,eqIfModel,numeralModel,Equations.zero]
    change (if Aperture.PRA.eval p v = O then Aperture.PRA.eval (allPR ps) v else Z) = O ↔ _
    split <;> simp_all [O]
    exact (Equations.nz _).symm

def l (x : X) := at1 leftPR x
def r (x : X) := at1 rightPR x

theorem lModel {n} (p : PR n) (v : Fin n → X) :
    Aperture.PRA.eval (LPR p) v = l (Aperture.PRA.eval p v) := by
  rw [LPR,oneE]; rfl

theorem rModel {n} (p : PR n) (v : Fin n → X) :
    Aperture.PRA.eval (RPR p) v = r (Aperture.PRA.eval p v) := by
  rw [RPR,oneE]; rfl

theorem silentZero (src : PR 1) (w : X) :
    at1 (silentStepPR src) (pairN w Z) = pairN w Z := by
  unfold at1 silentStepPR
  rw [chooseE]
  simp only [oneE,Equations.proj,gE,Aperture.PRA.push,Fin.cases_zero,sndPair,condZ]

theorem silentZeroStable (src : PR 1) {s : X} (h : G s = Z) :
    at1 (silentStepPR src) s = s := by
  have e := Specialize.decode s
  rw [h] at e
  rw [←e,silentZero]

theorem silentPrefixLive (src : PR 1) (i j w k : X)
    (hi : i ≤ₚ j) (h : G (run (silentStepPR src) j (pairN w k)) ≠ Z) :
    G (run (silentStepPR src) i (pairN w k)) ≠ Z := by
  intro z
  have e : run (silentStepPR src) j (pairN w k) = run (silentStepPR src) i (pairN w k) :=
    pad rfl (silentZeroStable src z) hi
  exact h (e ▸ z)

#print axioms silentPrefixLive
end NativeLongAsk.FinitePlan.Numeric

namespace NativeLongAsk.FinitePlan.Numeric
open Aperture.PRA Aperture.Bridge Aperture.Code
variable {X : Type} [Ops X] [Aperture.PRA.Model X]

def macroGuardPR (qu src : PR 1) : PR 3 :=
  let t : PR 3 := .proj 0
  let n : PR 3 := .proj 1
  let mc : PR 3 := .proj 2
  let raw := LPR mc
  allPR [eqBit (one qu t) (numeralPR 1),eqBit (LPR raw) t,
    eqBit (one src raw) (numeralPR 1),eqBit (LPR (RPR (RPR raw))) (labelReplyPR n)]

def macroInitPR (qu src : PR 1) : PR 3 :=
  let raw := LPR (.proj 2 : PR 3)
  let rs := LPR (RPR (.proj 2 : PR 3))
  pair rs (eqIf (macroGuardPR qu src) (numeralPR 1) (inc (LPR (RPR raw))) .zero)

def macroOutPR (qu src : PR 1) : PR 3 :=
  one second (two (iterate (silentStepPR src)) (LPR (RPR (.proj 2))) (macroInitPR qu src))

theorem macro_unfold (qu src : PR 1) :
    macroPR qu src = chooseZero (macroOutPR qu src) .zero
      (eqIf (one qu (one pred (macroOutPR qu src))) (numeralPR 1) (macroOutPR qu src) .zero) := rfl

theorem macroOutModel (qu src : PR 1) (t n mc : X) :
    at3 (macroOutPR qu src) t n mc =
      G (run (silentStepPR src) (l (r mc)) (at3 (macroInitPR qu src) t n mc)) := by
  unfold at3 macroOutPR
  rw [oneE,twoE,iterE,lModel,rModel]
  simp only [Equations.proj,Aperture.PRA.push,gE]
  rfl

theorem macroLive (qu src : PR 1) (t n mc : X)
    (h : at3 (macroPR qu src) t n mc ≠ Z) :
    at3 (macroOutPR qu src) t n mc ≠ Z ∧
    at1 qu (P (at3 (macroOutPR qu src) t n mc)) = O ∧
    at3 (macroPR qu src) t n mc = at3 (macroOutPR qu src) t n mc := by
  classical
  have e : at3 (macroPR qu src) t n mc =
    cond (at3 (macroOutPR qu src) t n mc) Z
      (if at1 qu (P (at3 (macroOutPR qu src) t n mc)) = O then
        at3 (macroOutPR qu src) t n mc else Z) := by
    rw [macro_unfold]
    unfold at3
    simp only [chooseE,Equations.zero,eqIfModel,oneE,predE,numeralModel]
    rfl
  rw [e] at h ⊢
  by_cases hz : at3 (macroOutPR qu src) t n mc = Z
  · rw [hz,condZ] at h
    exact False.elim (h rfl)
  · rw [condNZ hz] at h ⊢
    by_cases hq : at1 qu (P (at3 (macroOutPR qu src) t n mc)) = O
    · simp [hz,hq]
    · simp [hq] at h

#print axioms macroLive
end NativeLongAsk.FinitePlan.Numeric

namespace NativeLongAsk.FinitePlan.Numeric
open Aperture.PRA Aperture.Bridge Aperture.Code
variable {X : Type} [Ops X] [Aperture.PRA.Model X]

theorem macroInitShape (qu src : PR 1) (t n mc : X) :
    ∃ k, at3 (macroInitPR qu src) t n mc = pairN (l (r mc)) k ∧
      (k ≠ Z → at3 (macroGuardPR qu src) t n mc = O ∧
        k = S (l (r (l mc)))) := by
  classical
  unfold at3 macroInitPR
  rw [pairE,lModel,rModel,eqIfModel,numeralModel]
  simp only [Equations.proj,Aperture.PRA.push,Equations.zero]
  split
  · rename_i e
    refine ⟨_,rfl,fun _ => ⟨e,?_⟩⟩
    rw [incE,lModel,rModel,lModel,Equations.proj]
    rfl
  · exact ⟨_,rfl,fun h => False.elim (h rfl)⟩

theorem macroInitialGuard (qu src : PR 1) (t n mc : X)
    (h : at3 (macroPR qu src) t n mc ≠ Z) :
    at1 qu t = O ∧ l (l mc) = t ∧ at1 src (l mc) = O ∧
    l (r (r (l mc))) = at1 (labelReplyPR (.proj 0)) n := by
  obtain ⟨hout,_,_⟩ := macroLive qu src t n mc h
  obtain ⟨k,hinit,hvalid⟩ := macroInitShape qu src t n mc
  rw [macroOutModel,hinit] at hout
  have hk := silentPrefixLive src Z (l (r mc)) (l (r mc)) k (leZ _) hout
  rw [runZ,sndPair] at hk
  have hg := (hvalid hk).1
  unfold at3 macroGuardPR at hg
  rw [allModel] at hg
  have a := hg (eqBit (one qu (.proj 0)) (numeralPR 1)) (by simp)
  have b := hg (eqBit (LPR (LPR (.proj 2))) (.proj 0)) (by simp)
  have c := hg (eqBit (one src (LPR (.proj 2))) (numeralPR 1)) (by simp)
  have d := hg (eqBit (LPR (RPR (RPR (LPR (.proj 2))))) (labelReplyPR (.proj 1))) (by simp)
  rw [eqBitModel] at a b c d
  simp only [oneE,lModel,rModel,numeralModel,Equations.proj,Aperture.PRA.push] at a b c d
  refine ⟨a,b,c,?_⟩
  rw [labelReplyPR,twoE,addE,numeralModel,Equations.proj] at d
  unfold at1 labelReplyPR
  rw [twoE,addE,numeralModel,Equations.proj]
  exact d

theorem macroAllPrefixesLive (qu src : PR 1) (t n mc i : X)
    (h : at3 (macroPR qu src) t n mc ≠ Z) (hi : i ≤ₚ l (r mc)) :
    G (run (silentStepPR src) i (at3 (macroInitPR qu src) t n mc)) ≠ Z := by
  obtain ⟨hout,_,_⟩ := macroLive qu src t n mc h
  obtain ⟨k,hinit,_⟩ := macroInitShape qu src t n mc
  rw [macroOutModel,hinit] at hout
  rw [hinit]
  exact silentPrefixLive src _ _ _ _ hi hout

#print axioms macroInitialGuard
#print axioms macroAllPrefixesLive
end NativeLongAsk.FinitePlan.Numeric

namespace NativeLongAsk.FinitePlan.Numeric
open Aperture.PRA Aperture.Bridge Aperture.Code
variable {X : Type} [Ops X] [Aperture.PRA.Model X]

def silentGuardPR (src : PR 1) : PR 1 :=
  let rs := one first (.proj 0 : PR 1)
  let status := one second (.proj 0 : PR 1)
  let raw := LPR rs
  allPR [eqBit (LPR raw) (one pred status),eqBit (one src raw) (numeralPR 1),
    eqBit (LPR (RPR (RPR raw))) .zero]

theorem silentStep_unfold (src : PR 1) :
    silentStepPR src =
      chooseZero (one second (.proj 0)) (.proj 0)
        (chooseZero (one first (.proj 0)) (.proj 0)
          (pair (LPR (RPR (one first (.proj 0))))
            (eqIf (silentGuardPR src) (numeralPR 1)
              (inc (LPR (RPR (LPR (one first (.proj 0)))))) .zero))) := rfl

theorem silentStepModel (src : PR 1) (w k : X) (hw : w ≠ Z) (hk : k ≠ Z)
    (h : G (at1 (silentStepPR src) (pairN w k)) ≠ Z) :
    l (l w) = P k ∧ at1 src (l w) = O ∧
    l (r (r (l w))) = Z ∧
    at1 (silentStepPR src) (pairN w k) = pairN (l (r w)) (S (l (r (l w)))) := by
  classical
  have e : at1 (silentStepPR src) (pairN w k) =
    pairN (l (r w)) (if at1 (silentGuardPR src) (pairN w k) = O then S (l (r (l w))) else Z) := by
    rw [silentStep_unfold]
    unfold at1
    simp only [chooseE,oneE,Equations.proj,gE,fE,Aperture.PRA.push,Fin.cases_zero,sndPair,fstPair,
      condNZ hk,condNZ hw,pairE,eqIfModel,lModel,rModel,numeralModel,incE,Equations.zero]
    rfl
  rw [e,sndPair] at h
  by_cases hg : at1 (silentGuardPR src) (pairN w k) = O
  · have hgOrig := hg
    unfold at1 silentGuardPR at hg
    rw [allModel] at hg
    have a := hg (eqBit (LPR (LPR (one first (.proj 0)))) (one pred (one second (.proj 0)))) (by simp)
    have b := hg (eqBit (one src (LPR (one first (.proj 0)))) (numeralPR 1)) (by simp)
    have c := hg (eqBit (LPR (RPR (RPR (LPR (one first (.proj 0)))))) .zero) (by simp)
    rw [eqBitModel] at a b c
    simp only [oneE,lModel,rModel,numeralModel,Equations.proj,Aperture.PRA.push,Fin.cases_zero,
      fE,gE,fstPair,sndPair,predE,Equations.zero] at a b c
    refine ⟨a,b,c,?_⟩
    rw [e,ite_eq_left hgOrig]
  · exact False.elim (h (ite_eq_right hg))

#print axioms silentStepModel
end NativeLongAsk.FinitePlan.Numeric

namespace NativeLongAsk.FinitePlan.Numeric.ObjectProof
open Aperture.PRA Aperture.PRA.Object Aperture.Bridge Aperture.Code

/-- Exact arithmetic first-reply guard of the actual historical macro.
Free variables t,n,mc (initial term, reply, macro certificate). -/
def firstGuardMatrix (qu src : PR 1) : Fm :=
  let t := Tm.var 0
  let n := Tm.var 1
  let mc := Tm.var 2
  let first := Tm.one leftPR mc
  let one := Tm.succ Tm.zero
  .imp (Fm.eq (.three (macroPR qu src) t n mc) .zero).neg
    (Fm.conj (.eq (.one qu t) one)
      (Fm.conj (.eq (.one leftPR first) t)
        (Fm.conj (.eq (.one src first) one)
          (.eq (.one leftPR (.one rightPR (.one rightPR first))) (.one (labelReplyPR (.proj 0)) n)))))

theorem firstGuardProof (qu src : PR 1) : Derives plain [] (firstGuardMatrix qu src) := by
  apply Aperture.PRA.Object.complete
  intro X ox mx sat ν ass
  simp only [firstGuardMatrix,Fm.holds,Fm.holdsNeg,Fm.holdsConj,Tm.valThree,Tm.valOne,Tm.valSucc,Tm.valZero,Tm.val]
  exact macroInitialGuard qu src (ν 0) (ν 1) (ν 2)

/-- No rejection can occur at any internal prefix of a successful actual
macro scan. This statement includes nonstandard model indices. -/
def macroPrefixMatrix (qu src : PR 1) : Fm :=
  let t := Tm.var 0
  let n := Tm.var 1
  let mc := Tm.var 2
  let i := Tm.var 3
  let rs := Tm.one leftPR (Tm.one rightPR mc)
  let init := Tm.three (macroInitPR qu src) t n mc
  .imp (Fm.eq (.three (macroPR qu src) t n mc) .zero).neg
    (.imp (.eq (.two (sub (.proj 0) (.proj 1)) i rs) .zero)
      (Fm.eq (.one second (.two (iterate (silentStepPR src)) i init)) .zero).neg)

theorem macroPrefixProof (qu src : PR 1) : Derives plain [] (macroPrefixMatrix qu src) := by
  apply Aperture.PRA.Object.complete
  intro X ox mx sat ν ass
  simp only [macroPrefixMatrix,Fm.holds,Fm.holdsNeg,Tm.valThree,Tm.valTwo,Tm.valOne,Tm.valZero,Tm.val]
  intro h hi
  change G (run (silentStepPR src) (ν 3) (at3 (macroInitPR qu src) (ν 0) (ν 1) (ν 2))) ≠ Z
  apply macroAllPrefixesLive qu src _ _ _ _ h
  unfold at2 at hi
  rw [subE] at hi
  simp only [Equations.proj,Aperture.PRA.push,Fin.cases_zero] at hi
  exact hi

/-- A successful nonempty silent scan step verifies the literal
underlying source certificate, exact source state and zero label. -/
def silentGuardMatrix (src : PR 1) : Fm :=
  let w := Tm.var 0
  let k := Tm.var 1
  let p := Tm.two (pair (.proj 0) (.proj 1)) w k
  let raw := Tm.one leftPR w
  let one := Tm.succ Tm.zero
  .imp (Fm.eq w .zero).neg
    (.imp (Fm.eq k .zero).neg
      (.imp (Fm.eq (.one second (.one (silentStepPR src) p)) .zero).neg
        (Fm.conj (.eq (.one leftPR raw) (.one pred k))
          (Fm.conj (.eq (.one src raw) one)
            (.eq (.one leftPR (.one rightPR (.one rightPR raw))) .zero)))))

theorem silentGuardProof (src : PR 1) : Derives plain [] (silentGuardMatrix src) := by
  apply Aperture.PRA.Object.complete
  intro X ox mx sat ν ass
  simp only [silentGuardMatrix,Fm.holds,Fm.holdsNeg,Fm.holdsConj,Tm.valOne,Tm.valTwo,Tm.valSucc,Tm.valZero,Tm.val]
  intro hw hk hs
  have hp : at2 (pair (.proj 0) (.proj 1)) (ν 0) (ν 1) = pairN (ν 0) (ν 1) := by
    unfold at2
    rw [pairE]
    simp only [Equations.proj,Aperture.PRA.push,Fin.cases_zero]
    rfl
  rw [hp] at hs
  obtain ⟨a,b,c,_⟩ := silentStepModel src _ _ hw hk hs
  exact ⟨a,b,c⟩

#print axioms firstGuardProof
#print axioms macroPrefixProof
#print axioms silentGuardProof
end NativeLongAsk.FinitePlan.Numeric.ObjectProof

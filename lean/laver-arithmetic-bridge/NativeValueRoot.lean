import NativeTreeFieldsModel
import NativeMarkerMacroSound

namespace NativeLongAsk.FinitePlan.Numeric
open Aperture.PRA Aperture.Bridge Aperture.Code
open Aperture.PRA.Rows
open Aperture.MarkerAddress Aperture.MarkerAddress.Model
variable {X : Type} [Ops X] [Aperture.PRA.Model X]

def packN : List X → X
  | [] => Z
  | x::xs => consN x (packN xs)

theorem packModel {n : Nat} (ps : List (PR n)) (xs : Fin n → X) :
    Aperture.PRA.eval (packPR ps) xs = packN (ps.map (fun p => Aperture.PRA.eval p xs)) := by
  induction ps with
  | nil => exact Equations.zero _
  | cons p ps ih => rw [packPR,incE,pairE,ih]; rfl

def initTask (z : X) := packN [lit 7, l z, l (r z), l (r (r (r z))), l (r (r z)), Z, Z, Z]

theorem initRelModel (z : X) : at1 initRelPR z = S (consN (initTask z) Z) := by
  unfold at1 initRelPR
  rw [incE,packModel]
  simp only [List.map_cons,List.map_nil,packModel,numeralModel,oneE,Equations.proj,Equations.zero]
  rfl

theorem fieldModel (w : X) (i : Nat) :
    at1 (fieldPR (.proj 0) i) w = slot (lit i) w := by
  unfold at1 fieldPR wordAt slot Exec.getAt
  simp only [pra_eval,numeralModel,Equations.proj]

theorem initTaskTag (z : X) : at1 (fieldPR (.proj 0) 0) (initTask z) = lit 7 := by
  rw [fieldModel]
  exact slotZ _ _

theorem initTaskSource (z : X) : at1 (fieldPR (.proj 0) 1) (initTask z) = l z := by
  rw [fieldModel]
  change slot (S Z) (consN (lit 7) (consN (l z) _)) = l z
  rw [slotS,slotZ]

theorem litInj {a b : Nat} (h : (lit a : X) = lit b) : a = b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => rfl
    | succ b => exact False.elim (Equations.nz _ h.symm)
  | succ a ih =>
    cases b with
    | zero => exact False.elim (Equations.nz _ h)
    | succ b => exact congrArg Nat.succ (ih (Equations.inj _ _ h))

/-- Every one of the actual seven selected step shapes has input
term tag application, specialization, or ask. The cases are not
abstractly assumed to reject values. -/
theorem stepCaseInputTag (c : LCase) (hc : c ∈ stepCases) :
    ∃ k ∈ [2,4,5], tagEq aL k ∈ c.guards := by
  simp [stepCases] at hc
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first
    | (refine ⟨2,by simp,?_⟩; solve | simp [RC])
    | (refine ⟨4,by simp,?_⟩; solve | simp [RC])
    | (refine ⟨5,by simp,?_⟩; solve | simp [RC])

theorem tagGuardModel (z : X) (k : Nat)
    (h : LG.holdsModel (initTask z) (tagEq aL k)) :
    tagN (l z) = lit k := by
  change at1 (tagPR (fieldPR (.proj 0) 1)) (initTask z) =
    at1 (numeralPR k) (initTask z) at h
  rw [ObjectProof.modelNum] at h
  have h' : at1 (tagPR (fieldPR (.proj 0) 1)) (initTask z) = tagN (l z) := by
    rw [tagN_eq]
    unfold at1 tagPR
    simp only [oneE,chooseE]
    rw [show Aperture.PRA.eval (fieldPR (.proj 0) 1) (Aperture.PRA.push (initTask z) Fin.elim0) = l z from initTaskSource z]
    rfl
  rwa [h'] at h

/-- An arbitrary internal source receipt whose before-term has a
value tag cannot pass the real source-relational checker. -/
theorem rejectsValueSource (z : X) (hv : tagN (l z) = lit 3) :
    at1 sourceRelPR z ≠ O := by
  intro h
  have hi : S Z ≤ₚ at1 budgetRelPR z := by
    rcases casesZS (at1 budgetRelPR z) with e|⟨j,e⟩
    · have he := (sourceRelModel z).mp h
      rw [e,runZ,initRelModel] at he
      exact False.elim (Equations.nz _ (Equations.inj _ _ he))
    · rw [e]; exact leSucc (leZ _)
  have hn : run relWorkStepPR Z (at1 initRelPR z) ≠ O := by
    rw [runZ,initRelModel]
    intro e
    exact Equations.nz _ (Equations.inj _ _ e)
  obtain ⟨g,hg,c,hc,hord,hguard,_⟩ := sourceRelPrefixCase z Z h hi hn
  rw [runZ,initRelModel,predS,headCons] at hord hguard
  rw [initTaskTag] at hord
  have he := litInj hord
  subst g
  change c ∈ stepCases at hc
  obtain ⟨k,hk,hkg⟩ := stepCaseInputTag c hc
  have htag := tagGuardModel z k (hguard _ hkg)
  rw [hv] at htag
  have eq := litInj htag
  subst k
  simp at hk

/-- Actual macro input cannot be a type-abstraction value. -/
theorem rejectsValueMacro (qu tf cf : PR 1) (q i c : X)
    (hv : tagN q = lit 3) :
    at3 (statusPR (Aperture.MarkerAddress.nativeInterface (macroPR qu sourceRelPR) tf cf)) q i c = Z := by
  by_cases e : at3 (statusPR (Aperture.MarkerAddress.nativeInterface (macroPR qu sourceRelPR) tf cf)) q i c = Z
  · exact e
  exfalso
  have h := e
  obtain ⟨_,_,e⟩ := nativeStatusModel (macroPR qu sourceRelPR) tf cf _ _ _ h
  rw [e] at h
  obtain ⟨_,he,hs,_⟩ := macroInitialGuard qu sourceRelPR _ _ _ h
  exact rejectsValueSource (l c) (by rw [he,hv]) hs

#print axioms rejectsValueSource
#print axioms rejectsValueMacro
end NativeLongAsk.FinitePlan.Numeric

namespace NativeLongAsk.FinitePlan.Numeric
open Aperture.PRA Aperture.Bridge Aperture.Code
variable {X : Type} [Ops X] [Aperture.PRA.Model X]

omit [Aperture.PRA.Model X] in
theorem litCons {m : Nat} (i : Nat) (v : Fin m → Nat) :
    (fun j => (lit (Aperture.Bridge.cons i v j) : X)) =
      Aperture.PRA.push (lit i) (fun j => lit (v j)) := by
  funext j
  cases j using Fin.cases <;> rfl

theorem evalLiteral {n : Nat} (p : PR n) (xs : Fin n → Nat) :
    Aperture.PRA.eval p (fun j => (lit (xs j) : X)) =
      lit (p.eval xs) := by
  induction p with
  | zero => exact Equations.zero _
  | succ =>
    have e : (fun j => (lit (xs j):X)) = Aperture.PRA.push (lit (xs 0)) Fin.elim0 := by
      funext j; cases j using Fin.cases with
      | zero => rfl
      | succ j => exact Fin.elim0 j
    rw [e]; rfl
  | proj i => exact Equations.proj _ _
  | comp f g hf hg =>
    rw [Equations.comp]
    have e : (fun j => Aperture.PRA.eval (g j) (fun i => (lit (xs i) : X))) =
        fun j => lit ((g j).eval xs) := by funext j; exact hg j xs
    rw [e,hf]
    rfl
  | @recN n b step hb hs =>
    obtain ⟨i,v,rfl⟩ : ∃ i v, xs = Aperture.Bridge.cons i v := ⟨xs 0,fun j => xs j.succ,by funext j; cases j using Fin.cases <;> rfl⟩
    induction i with
    | zero =>
      rw [litCons]
      change Aperture.PRA.eval (.recN b step) (Aperture.PRA.push Z (fun j => lit (v j))) = _
      rw [Equations.recZ,hb]
      rfl
    | succ i ih =>
      rw [litCons]
      change Aperture.PRA.eval (.recN b step) (Aperture.PRA.push (S (lit i)) (fun j => lit (v j))) = _
      rw [Equations.recS]
      have he : Aperture.PRA.eval (.recN b step) (Aperture.PRA.push (lit i : X) (fun j => lit (v j))) =
          lit ((PR.recN b step).eval (Aperture.Bridge.cons i v)) := by rw [← litCons]; exact ih
      rw [he]
      have hstep := hs (Aperture.Bridge.cons ((PR.recN b step).eval (Aperture.Bridge.cons i v)) (Aperture.Bridge.cons i v))
      rw [litCons,litCons] at hstep
      exact hstep

def forkLit (a b : Nat) : Nat := test forkPR a b
def atomLit (n : Nat) := unary atomPR n

theorem modelForkLit (a b : Nat) : forkN (lit a : X) (lit b) = lit (forkLit a b) := by
  have e := evalLiteral (X:=X) forkPR (Aperture.Bridge.cons a (Aperture.Bridge.cons b Fin.elim0))
  rw [litCons,litCons] at e
  have e0 : (fun j : Fin 0 => (lit (Fin.elim0 j):X)) = Fin.elim0 := by funext j; exact Fin.elim0 j
  rw [e0] at e
  exact e

theorem modelAtomLit (n : Nat) : dbl (lit n : X) = lit (atomLit n) := by
  have e := evalLiteral (X:=X) atomPR (Aperture.Bridge.cons n Fin.elim0)
  rw [litCons] at e
  have e0 : (fun j : Fin 0 => (lit (Fin.elim0 j):X)) = Fin.elim0 := by funext j; exact Fin.elim0 j
  rw [e0] at e
  change at1 atomPR (lit n : X) = _ at e
  unfold at1 atomPR at e
  rw [addE,Equations.proj] at e
  exact e

/-- The exact tree coding of the Church zero value. All constructors
are the historical fork/atom numeric encoding, not an invented root. -/
def var0Code : Nat := forkLit 0 0
def arrow0Code : Nat := forkLit var0Code (forkLit var0Code (atomLit 1))
def inner0Code : Nat := forkLit var0Code (forkLit var0Code (atomLit 1))
def numeral0Body : Nat := forkLit arrow0Code (forkLit inner0Code (atomLit 1))
def numeral0Code : Nat := forkLit 0 (forkLit numeral0Body (atomLit 3))

theorem numeral0Tag : tagN (lit numeral0Code : X) = lit 3 := by
  unfold numeral0Code
  rw [← modelForkLit,← modelForkLit,← modelAtomLit,binaryTag]

#print axioms evalLiteral
#print axioms numeral0Tag
end NativeLongAsk.FinitePlan.Numeric

namespace NativeLongAsk.FinitePlan.Numeric
open Aperture.PRA Aperture.Bridge Aperture.Code
open Aperture.MarkerAddress Aperture.MarkerAddress.Model Aperture.PRA.Rows
variable {X : Type} [Ops X] [Aperture.PRA.Model X]

theorem ckEmpty (I : Interface) (q : X) : ck I Z q = S q := by
  rw [ckWidth,widthNil]
  simp [ckAt,ckRun,runZ,sndPair]

theorem ckNoChild (I : Interface) (q w : X)
    (h : ∀ i c, at3 (statusPR I) q i c = Z) (hp : ck I w q ≠ Z) :
    w = Z := by
  by_cases e : w = Z
  · exact e
  exfalso
  have hi : Z <ₚ width w := bounds.mpr (by rwa [dropZ])
  have hr := ckPrefixRawStep I w q Z hi hp
  have hz := ckPrefixLive I w q (S Z) hi hp
  have e0 : ckAt I Z w q = S q := by simp [ckAt,ckRun,runZ,sndPair]
  rw [hr,e0,predS,h] at hz
  exact hz rfl

noncomputable local instance propDec (p : Prop) : Decidable p := Classical.propDecidable p

theorem valueValid (qu tf cf : PR 1) (a : X) :
    at1 (validCodePR (nativeInterface (macroPR qu sourceRelPR) tf cf) numeral0Code) a =
      if @LEq X _ (a) (S (S Z)) then O else Z := by
  classical
  let I := nativeInterface (macroPR qu sourceRelPR) tf cf
  have hv : ∀ i c : X, at3 (statusPR I) (lit numeral0Code) i c = Z :=
    fun i c => rejectsValueMacro qu tf cf _ _ _ numeral0Tag
  have hck : ck I (a ⊖ₚ S (S Z)) (lit numeral0Code) ≠ Z ↔ a ≤ₚ S (S Z) := by
    constructor
    · intro h
      exact ckNoChild I _ _ hv h
    · intro h
      change a ⊖ₚ S (S Z) = Z at h
      rw [h,ckEmpty]
      exact Equations.nz _
  change at1 (validCodePR I numeral0Code) a = _
  unfold at1 validCodePR
  rw [Exec.lessE]
  simp only [Equations.proj,Equations.zero,constModel,chooseE,twoE,subE]
  change Exec.less a (S (S Z)) O
    (cond (ck I (a ⊖ₚ S (S Z)) (lit numeral0Code)) Z O) = _
  rcases Exec.leOrLt (S (S Z)) a with ha|ha
  · rw [Exec.large ha]
    by_cases e : a ≤ₚ S (S Z)
    · rw [ite_eq_left e,condNZ (hck.mpr e)]
    · have h : ck I (a ⊖ₚ S (S Z)) (lit numeral0Code) = Z := by
        by_cases z : ck I (a ⊖ₚ S (S Z)) (lit numeral0Code) = Z
        · exact z
        · exact False.elim (e (hck.mp z))
      rw [ite_eq_right e,h,condZ]
  · rw [Exec.small ha]
    exact (ite_eq_left (leTrans (leStep _) ha)).symm

theorem indexCompareZero :
    at2 indexComparePR (Z:X) Z = Z := by
  have e := evalLiteral (X:=X) indexComparePR (Aperture.Bridge.cons 0 (Aperture.Bridge.cons 0 Fin.elim0))
  have he : (fun j => (lit ((Aperture.Bridge.cons 0 (Aperture.Bridge.cons 0 Fin.elim0)) j) : X)) =
    Aperture.PRA.push Z (Aperture.PRA.push Z Fin.elim0) := by
    funext j
    refine Fin.cases rfl (fun j => Fin.cases rfl (fun k=>Fin.elim0 k) j) j
  rw [he] at e
  have h : indexComparePR.eval (Aperture.Bridge.cons 0 (Aperture.Bridge.cons 0 Fin.elim0)) = 0 := by decide
  rw [h] at e
  exact e

/-- The padded marker order for a closed numeral is the ordinary
invalid-code block followed by the three actual valid codes. -/
theorem valueBefore (qu tf cf : PR 1) (a b : X)
    (h : at2 (beforeCodePR (nativeInterface (macroPR qu sourceRelPR) tf cf) numeral0Code) a b = O) :
    (a ≤ₚ S (S Z) ↔ b ≤ₚ S (S Z)) ∧ a <ₚ b ∨
      ¬ a ≤ₚ S (S Z) ∧ b ≤ₚ S (S Z) := by
  classical
  let I := nativeInterface (macroPR qu sourceRelPR) tf cf
  change at2 (beforeCodePR I numeral0Code) a b = O at h
  unfold at2 beforeCodePR at h
  simp only [chooseE,oneE,Exec.lessE,twoE,constModel,subE,Equations.proj,Equations.zero] at h
  change cond (at1 (validCodePR I numeral0Code) a)
    (cond (at1 (validCodePR I numeral0Code) b) (Exec.less a b O Z) O)
    (cond (at1 (validCodePR I numeral0Code) b) Z
      (Exec.less a (S (S Z)) (Exec.less a b O Z)
       (Exec.less b (S (S Z)) Z (at2 indexComparePR (a ⊖ₚ S (S Z)) (b ⊖ₚ S (S Z)))))) = O at h
  dsimp [I] at h
  rw [valueValid,valueValid] at h
  by_cases ha : a ≤ₚ S (S Z) <;> by_cases hb : b ≤ₚ S (S Z)
  · rw [ite_eq_left ha,ite_eq_left hb,show (O:X)=S Z from rfl,condS,condS] at h
    rcases Exec.leOrLt b a with hba|hab
    · exfalso
      rcases Exec.leOrLt (S (S Z)) a with h₂a|ha₂
      · rw [Exec.large h₂a] at h
        rcases Exec.leOrLt (S (S Z)) b with h₂b|hb₂
        · rw [Exec.large h₂b] at h
          change a ⊖ₚ S (S Z) = Z at ha
          change b ⊖ₚ S (S Z) = Z at hb
          rw [ha,hb,indexCompareZero] at h
          exact Equations.nz _ h.symm
        · rw [Exec.small hb₂] at h
          exact Equations.nz _ h.symm
      · rw [Exec.small ha₂,Exec.large hba] at h
        exact Equations.nz _ h.symm
    · exact .inl ⟨iff_of_true ha hb,hab⟩
  · rw [ite_eq_left ha,ite_eq_right hb,show (O:X)=S Z from rfl,condS,condZ] at h
    exact False.elim (Equations.nz _ h.symm)
  · exact .inr ⟨ha,hb⟩
  · rw [ite_eq_right ha,ite_eq_right hb,condZ,condZ] at h
    rcases Exec.leOrLt b a with hba|hab
    · rw [Exec.large hba] at h
      exact False.elim (Equations.nz _ h.symm)
    · exact .inl ⟨iff_of_false ha hb,hab⟩

#print axioms ckNoChild
#print axioms valueBefore
end NativeLongAsk.FinitePlan.Numeric

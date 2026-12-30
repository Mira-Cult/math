import FiniteOrderCollapsing.Numeric.LazyCostCheckNumeric
import FiniteOrderCollapsing.Numeric.LazyNumericDescent
namespace FiniteTrace.LazyNumeric
open Aperture.Bridge Aperture.Code Aperture.KB Aperture.Batch
open StructuralMajorant (Expr)
def expressionStep : PR 2 :=
  let c : PR 2 := .proj 0
  let a := field 1 c
  let b := field 2 c
  let oneP : PR 2 := numPR 1
  eqIf c (mkPR 0 [a]) oneP
    (eqIf c (mkPR 1 [a]) (PRCourse.prev a)
      (eqIf c (mkPR 2 [a,b]) (chooseZero (PRCourse.prev a) .zero (PRCourse.prev b))
        (eqIf c (mkPR 3 []) oneP .zero)))
def expressionPR : PR 1 := PRCourse.course expressionStep

theorem exprShape {t u : Nat} {l m : Word} (h : node t l=node u m) :
    t=u ∧ l=m := by
  have hh := congrArg unpack h
  simpa [node,unpack_pack] using hh

theorem exprNodeTag {t u : Nat} {l m : Word} (h : t≠u) : node t l≠node u m := by
  intro he
  exact h (exprShape he).1

theorem expressionEquation (c : Nat) :
    unary expressionPR c =
      let a := ((unpack c)[1]?).getD 0
      let b := ((unpack c)[2]?).getD 0
      if c=node 0 [a] then 1
      else if c=node 1 [a] then unary expressionPR a
      else if c=node 2 [a,b] then
        if unary expressionPR a=0 then 0 else unary expressionPR b
      else if c=node 3 [] then 1 else 0 := by
  unfold expressionPR
  rw [PRCourse.courseCorrect]
  let tab := pack (PRCourse.values expressionStep c)
  let a := ((unpack c)[1]?).getD 0
  let b := ((unpack c)[2]?).getD 0
  have ha : test (field 1 (.proj 0)) c tab=a := by
    exact fieldAll _ _ _
  have hb : test (field 2 (.proj 0)) c tab=b := by
    exact fieldAll _ _ _
  unfold expressionStep
  unfold test
  simp only [runEq,runChoose,mkPRRun,List.map_cons,List.map_nil,numPRRun]
  change (if c=node 0 [test (field 1 (.proj 0)) c tab] then 1 else
    if c=node 1 [test (field 1 (.proj 0)) c tab] then test (PRCourse.prev (field 1 (.proj 0))) c tab
    else if c=node 2 [test (field 1 (.proj 0)) c tab,test (field 2 (.proj 0)) c tab] then
      if test (PRCourse.prev (field 1 (.proj 0))) c tab=0 then 0 else test (PRCourse.prev (field 2 (.proj 0))) c tab
    else if c=node 3 [] then 1 else 0)=_
  rw [ha,hb]
  change _ = (if c=node 0 [a] then 1 else if c=node 1 [a] then unary (PRCourse.course expressionStep) a
    else if c=node 2 [a,b] then if unary (PRCourse.course expressionStep) a=0 then 0 else unary (PRCourse.course expressionStep) b
    else if c=node 3 [] then 1 else 0)
  by_cases h0 : c=node 0 [a]
  · simp only [h0,ite_true]
  · by_cases h1 : c=node 1 [a]
    · have hlt : a<c := by rw [h1]; exact packChild _ _ (by simp)
      have he := PRCourse.prevCorrect expressionStep (field 1 (.proj 0)) c (by rw [ha]; exact hlt)
      change test (PRCourse.prev (field 1 (.proj 0))) c tab = _ at he
      rw [ha] at he
      rw [he]
      simp only [h1,ite_true]
    · by_cases h2 : c=node 2 [a,b]
      · have hlt : a<c := by rw [h2]; exact packChild _ _ (by simp)
        have hlb : b<c := by rw [h2]; exact packChild _ _ (by simp)
        have he := PRCourse.prevCorrect expressionStep (field 1 (.proj 0)) c (by rw [ha]; exact hlt)
        have hf := PRCourse.prevCorrect expressionStep (field 2 (.proj 0)) c (by rw [hb]; exact hlb)
        change test (PRCourse.prev (field 1 (.proj 0))) c tab = _ at he
        change test (PRCourse.prev (field 2 (.proj 0))) c tab = _ at hf
        rw [ha] at he
        rw [hb] at hf
        rw [he,hf]
      · simp only [h0,h1,h2,ite_false]

theorem expressionBit (c : Nat) : unary expressionPR c=0 ∨ unary expressionPR c=1 := by
  induction c using Nat.strongRecOn with
  | ind c ih =>
    rw [expressionEquation]
    dsimp only
    split
    · exact Or.inr rfl
    · split
      · rename_i h
        have hlt : ((unpack c)[1]?).getD 0 < c := by
          calc
            _ < _ := packChild [1,((unpack c)[1]?).getD 0] _ (by simp)
            _ = c := h.symm
        exact ih _ hlt
      · split
        · rename_i h
          have hlt : ((unpack c)[2]?).getD 0 < c := by
            calc
              _ < _ := packChild [2,((unpack c)[1]?).getD 0,((unpack c)[2]?).getD 0] (((unpack c)[2]?).getD 0) (by simp)
              _ = c := h.symm
          split
          · exact Or.inl rfl
          · exact ih _ hlt
        · split <;> simp

theorem expressionAccept (c : Nat) :
    unary expressionPR c=1 ↔ ∃ e : Expr, exprCode e=c := by
  induction c using Nat.strongRecOn with
  | ind c ih =>
    rw [expressionEquation]
    let a := ((unpack c)[1]?).getD 0
    let b := ((unpack c)[2]?).getD 0
    change (if c=node 0 [a] then 1 else if c=node 1 [a] then unary expressionPR a
      else if c=node 2 [a,b] then if unary expressionPR a=0 then 0 else unary expressionPR b
      else if c=node 3 [] then 1 else 0)=1 ↔ _
    by_cases h0 : c=node 0 [a]
    · constructor
      · intro _; exact ⟨.var a,h0.symm⟩
      · intro _; simp only [h0,ite_true]
    · by_cases h1 : c=node 1 [a]
      · have hlt : a<c := by rw [h1]; exact packChild _ _ (by simp)
        constructor
        · intro h
          have ha : unary expressionPR a=1 := by
            simp only [h0,ite_false] at h
            simpa only [h1,ite_true] using h
          obtain ⟨e,he⟩ := (ih a hlt).mp ha
          exact ⟨.lam e,by simp [exprCode,he,h1]⟩
        · rintro ⟨e,he⟩
          rw [h1] at he
          cases e with
          | lam e =>
            have ha : exprCode e=a := by
              have hh := (exprShape he).2
              simpa using hh
            have hp := (ih a hlt).mpr ⟨e,ha⟩
            simp only [h0,ite_false]
            simp only [h1,ite_true,hp]
          | var i => exact False.elim ((exprNodeTag (by decide : 0≠1)) he)
          | app f x => exact False.elim ((exprNodeTag (by decide : 2≠1)) he)
          | draw => exact False.elim ((exprNodeTag (by decide : 3≠1)) he)
      · by_cases h2 : c=node 2 [a,b]
        · have hlt : a<c := by rw [h2]; exact packChild _ _ (by simp)
          have hlb : b<c := by rw [h2]; exact packChild _ _ (by simp)
          constructor
          · intro h
            simp only [h0,h1,ite_false] at h
            simp only [h2,ite_true] at h
            have ha : unary expressionPR a=1 := by
              rcases expressionBit a with h0'|h1'
              · simp [h0'] at h
              · exact h1'
            have hb : unary expressionPR b=1 := by simpa [ha] using h
            obtain ⟨f,hf⟩ := (ih a hlt).mp ha
            obtain ⟨x,hx⟩ := (ih b hlb).mp hb
            exact ⟨.app f x,by simp [exprCode,hf,hx,h2]⟩
          · rintro ⟨e,he⟩
            rw [h2] at he
            cases e with
            | app f x =>
              have hh := (exprShape he).2
              simp only [List.cons.injEq, and_true] at hh
              have hfa := (ih a hlt).mpr ⟨f,hh.1⟩
              have hxb := (ih b hlb).mpr ⟨x,hh.2⟩
              simp only [h0,h1,ite_false]
              simp [h2,hfa,hxb]
            | var i => exact False.elim ((exprNodeTag (by decide : 0≠2)) he)
            | lam b => exact False.elim ((exprNodeTag (by decide : 1≠2)) he)
            | draw => exact False.elim ((exprNodeTag (by decide : 3≠2)) he)
        · simp only [h0,h1,h2,ite_false]
          by_cases h3 : c=node 3 []
          · simp only [h3,ite_true,true_iff]
            exact ⟨.draw,rfl⟩
          · simp only [h3,ite_false,Nat.zero_ne_one,false_iff]
            rintro ⟨e,he⟩
            cases e with
            | var i =>
              have ha : a=i := by simp [a,←he,exprCode,node,unpack_pack]
              exact h0 (by rw [ha,←he];rfl)
            | lam e =>
              have ha : a=exprCode e := by simp [a,←he,exprCode,node,unpack_pack]
              exact h1 (by rw [ha,←he];rfl)
            | app f x =>
              have ha : a=exprCode f := by simp [a,←he,exprCode,node,unpack_pack]
              have hb : b=exprCode x := by simp [b,←he,exprCode,node,unpack_pack]
              exact h2 (by rw [ha,hb,←he];rfl)
            | draw => exact h3 he.symm

def closedSourcePR : PR 1 :=
  chooseZero expressionPR .zero (chooseZero widthPR (numPR 1) .zero)

theorem closedSourceRun (c : Nat) :
    unary closedSourcePR c = if unary expressionPR c=0 then 0 else if unary widthPR c=0 then 1 else 0 := by
  unfold closedSourcePR unary
  rw [runChoose,runChoose,numPRRun]
  rfl

theorem closedBool (a b : Nat) (h : a=0 ∨ a=1) :
    (if a=0 then 0 else if b=0 then 1 else 0)=1 ↔ a=1 ∧ b=0 := by
  rcases h with rfl|rfl <;> simp

theorem closedSourceEq (c : Nat) :
    unary closedSourcePR c=1 ↔ ∃ e : Expr, exprCode e=c ∧ StructuralMajorant.width e=0 := by
  rw [closedSourceRun,closedBool _ _ (expressionBit c)]
  constructor
  · rintro ⟨ha,hb⟩
    obtain ⟨e,he⟩ := (expressionAccept c).mp ha
    refine ⟨e,he,?_⟩
    calc
      StructuralMajorant.width e = unary widthPR (exprCode e) := (widthParity e).symm
      _ = unary widthPR c := congrArg (unary widthPR) he
      _ = 0 := hb
  · rintro ⟨e,he,hw⟩
    refine ⟨(expressionAccept c).mpr ⟨e,he⟩,?_⟩
    calc
      unary widthPR c = unary widthPR (exprCode e) := congrArg (unary widthPR) he.symm
      _ = StructuralMajorant.width e := widthParity e
      _ = 0 := hw

def unemit : Expr → Aperture.Pure.S
  | .var i => .var i
  | .lam b => .lam (unemit b)
  | .app f x => .app (unemit f) (unemit x)
  | .draw => .draw

theorem emitUnemit (e : Expr) : StructuralMajorant.emit (unemit e)=e := by
  induction e <;> simp_all [unemit,StructuralMajorant.emit]

theorem closedSourcePure (c : Nat) :
    unary closedSourcePR c=1 ↔ ∃ e : Aperture.Pure.S, exprCode (StructuralMajorant.emit e)=c ∧ StructuralMajorant.width (StructuralMajorant.emit e)=0 := by
  rw [closedSourceEq]
  constructor
  · rintro ⟨e,he,hw⟩
    exact ⟨unemit e,by rw [emitUnemit];exact he,by rw [emitUnemit];exact hw⟩
  · rintro ⟨e,he,hw⟩
    exact ⟨_,he,hw⟩

/-- Every natural code is the canonical packed representation of one word. -/
theorem everyWord (r : Nat) : ∃ w : Word, pack w=r := ⟨unpack r,pack_unpack r⟩

theorem monitorAllCodes (c r n : Nat) (h : unary closedSourcePR c=1) :
    test legalityMonitorPR c r=1 ∧ descentMonitorPR.eval (cons c (cons r (cons n Fin.elim0)))=1 := by
  obtain ⟨e,rfl,hw⟩ := (closedSourcePure c).mp h
  obtain ⟨w,rfl⟩ := everyWord r
  exact ⟨legalityMonitorCorrect e hw w,monitorCorrect e hw w n⟩

#print axioms expressionAccept
#print axioms closedSourcePure
#print axioms monitorAllCodes
#print axioms expressionEquation
end FiniteTrace.LazyNumeric

import FiniteOrderAnalysis.Internal.ApertureDiagramConcatenation

/-! A source-visible scan of the leading repetitions of a fixed symbol in
an internally coded finite word. The repeated symbol is an arbitrary
model number, not a standard numeral. -/
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinWordPrefix
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
noncomputable section
variable {B : Base}

def stripStep : PR 1 :=
  let z : PR 1 := .proj 0
  let w := Aperture.Code.one Aperture.Code.first z
  let s := Aperture.Code.one Aperture.Code.second z
  let a := Aperture.Code.one Aperture.Code.first s
  let c := Aperture.Code.one Aperture.Code.second s
  Aperture.Code.chooseZero w z
    (Aperture.Code.eqIf (Aperture.Code.hd w) a
      (Aperture.Code.pair (Aperture.Code.tl w) (Aperture.Code.pair a (Aperture.Code.inc c))) z)

theorem stepModel (a w c : Q B) : one stripStep (encode w (encode a c)) =
    if w=0 then encode w (encode a c)
    else if head w=a then encode (tail w) (encode a (S c)) else encode w (encode a c) := by
  unfold stripStep one
  simp only [choose,eqIf,evOne,evProj,slot0,viewF,viewS,evPair,evHd,evTl,evInc,
    first_pair,second_pair]

/-- Code scans stop either at an empty rest or at the first different symbol. -/
theorem stripShort (B : Base) : Shortens B stripStep := by
  intro w s
  rw [←encoded s]
  rcases word w with rfl|⟨i,t,rfl⟩
  · exact Or.inl (by simp [stepModel])
  · by_cases h : i=first s
    · exact Or.inr ⟨t,encode (first s) (S (second s)),tail_lt _ _,by simp [stepModel,h]⟩
    · exact Or.inl (by simp [stepModel,h])

def rest (a w c : Q B) := first (scan stripStep w (encode a c))
def count (a w c : Q B) := second (second (scan stripStep w (encode a c)))

def countCode : PR 2 :=
  let a : PR 2 := .proj 0
  let w : PR 2 := .proj 1
  Aperture.Code.one Aperture.Code.second (Aperture.Code.one Aperture.Code.second
    (Aperture.Code.two (Aperture.Code.iterate stripStep) w
       (Aperture.Code.pair w (Aperture.Code.pair a .zero))))

def restCode : PR 2 :=
  let a : PR 2 := .proj 0
  let w : PR 2 := .proj 1
  Aperture.Code.one Aperture.Code.first
    (Aperture.Code.two (Aperture.Code.iterate stripStep) w
       (Aperture.Code.pair w (Aperture.Code.pair a .zero)))

theorem countAt (a w : Q B) : two countCode a w = count a w 0 := by
  unfold countCode count scan loop two
  simp only [evOne,evTwo,evProj,evPair,evZero,slot0,slot1]
  rfl

theorem restAt (a w : Q B) : two restCode a w = rest a w 0 := by
  unfold restCode rest scan loop two
  simp only [evOne,evTwo,evProj,evPair,evZero,slot0,slot1]
  rfl

theorem scanSame (a w c : Q B) :
    scan stripStep (push a w) (encode a c) = scan stripStep w (encode a (S c)) := by
  apply scan_step (stripShort B)
  simp [stepModel]

theorem scanDiff (a i w c : Q B) (h : i≠a) :
    scan stripStep (push i w) (encode a c) = encode (push i w) (encode a c) := by
  apply frozen
  simp [stepModel,h]

theorem countZero (a c : Q B) : count a 0 c=c := by simp [count,scan]
theorem restZero (a c : Q B) : rest a 0 c=0 := by simp [rest,scan]
theorem countDiff (a i w c : Q B) (h : i≠a) : count a (push i w) c=c := by
  simp [count,scanDiff _ _ _ _ h]
theorem restDiff (a i w c : Q B) (h : i≠a) : rest a (push i w) c=push i w := by
  simp [rest,scanDiff _ _ _ _ h]

theorem termCount {Y : Type} {a : Y → Assign.Map} {i w c : Y → Q B}
    (ti : Term a i) (tw : Term a w) (tc : Term a c) :
    Term a (fun y=>count (i y) (w y) (c y)) :=
  (Term.scan stripStep tw (ti.encode tc)).second.second

theorem termRest {Y : Type} {a : Y → Assign.Map} {i w c : Y → Q B}
    (ti : Term a i) (tw : Term a w) (tc : Term a c) :
    Term a (fun y=>rest (i y) (w y) (c y)) :=
  (Term.scan stripStep tw (ti.encode tc)).first

theorem countInit (a : Q B) : ∀ w c, count a w c=count a w 0+c := by
  let P (w : Q B) := ∀ c, count a w c=count a w 0+c
  have vis : Predicate B P := by
    apply allQ
    have h := (root.next .nat).next .nat
    have x := Term.old (s:=.nat) (Term.here B base)
    have c := Term.here B (ext .nat base)
    exact same (termCount (Term.fixed h a) x c)
      ((termCount (Term.fixed h a) x (Term.fixed h 0)).add c)
  apply wordInd vis
  · intro c; simp [countZero]
  · intro i w ih c
    by_cases e : i=a
    · subst i
      change count a (push a w) c = count a (push a w) 0 + c
      have e (d : Q B) : count a (push a w) d = count a w (S d) := by
        unfold count; rw [scanSame]
      rw [e,e,ih (S c),ih (S 0),add_s,add_s,add_zero,s_add]
    · simp [countDiff _ _ _ _ e]

theorem restInit (a : Q B) : ∀ w c, rest a w c=rest a w 0 := by
  let P (w : Q B) := ∀ c, rest a w c=rest a w 0
  have vis : Predicate B P := by
    apply allQ
    have h := (root.next .nat).next .nat
    have x := Term.old (s:=.nat) (Term.here B base)
    have c := Term.here B (ext .nat base)
    exact same (termRest (Term.fixed h a) x c) (termRest (Term.fixed h a) x (Term.fixed h 0))
  apply wordInd vis
  · intro c; simp [restZero]
  · intro i w ih c
    by_cases e : i=a
    · subst i
      change rest a (push a w) c = rest a (push a w) 0
      have e (d : Q B) : rest a (push a w) d = rest a w (S d) := by
        unfold rest; rw [scanSame]
      rw [e,e,ih (S c),ih (S 0)]
    · simp [restDiff _ _ _ _ e]

theorem countCons (a w : Q B) : count a (push a w) 0 = S (count a w 0) := by
  have e : count a (push a w) 0 = count a w (S 0) := by unfold count; rw [scanSame]
  rw [e]
  rw [countInit,add_s,add_zero]

theorem restCons (a w : Q B) : rest a (push a w) 0 = rest a w 0 := by
  have e : rest a (push a w) 0 = rest a w (S 0) := by unfold rest; rw [scanSame]
  rw [e,restInit]

#print axioms countAt
#print axioms restAt
#print axioms countCons
#print axioms restCons
end
end FiniteOrderAnalysis.HenkinWordPrefix

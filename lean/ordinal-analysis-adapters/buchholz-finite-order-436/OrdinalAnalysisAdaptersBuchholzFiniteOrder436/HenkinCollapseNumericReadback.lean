import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinCollapseNumericRules
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinPRAModel FiniteOrderAnalysis.HenkinNumericRecursion
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinOrderProduct
open FiniteOrderAnalysis.HenkinCollapseWellFounded FiniteOrderAnalysis.HenkinCollapseInsertion
open FiniteOrderAnalysis.HenkinCollapseNumericRows
open FiniteOrderAnalysis.HenkinCollapseNumericRules
open FiniteOrderAnalysis.HenkinBoundedPR
open ClassicalBuchholz.FullObject.Compare
open ClassicalBuchholz.FullNumeric.ModelSyntax (at4)
open Aperture.PRA (at2 at3)
noncomputable section
variable {B : Base} {L : Parameter B}
abbrev RBank (L : Parameter B) := (L.evaluator).Bank
variable (C : NumericInterpretation L) (R : RBank L)

def codeRule := rulePR C.supportCode (C.validCode basePR) (C.beforeCode basePR)

def oldEntry (G : Nat) (n a b : Q B) := Old G n a∧Old G n b∧VGraph B G (prev n) (join a b)
def Matches (G : Nat) (n p : Q B) := left p=n∧∀ a b,at3 lookupPR p a b=Aperture.PRA.O↔oldEntry G n a b

theorem oldEntryDiag (G : Nat) (n a : Q B) : oldEntry G n a a↔Old G n a := by
  exact ⟨fun h=>h.1,fun h=>⟨h,h,h.2⟩⟩
theorem oldEntryStrict (G : Nat) (n a b : Q B) : a≠b∧oldEntry G n a b↔oldBefore G n a b :=
  ⟨fun h=>⟨h.2.1,h.2.2.1,h.1,h.2.2.2⟩,fun h=>⟨h.2.2.1,h.1,h.2.1,h.2.2.2⟩⟩

theorem liveExact {n p : Q B} (h : Matches R.G n p) (a : Q B) :
    at2 livePR p a=Aperture.PRA.O↔Old R.G n a :=
  by rw [HenkinCollapseNumericRules.Model.liveEval,h.2,oldEntryDiag]

theorem oldBeforeExact {n p : Q B} (h : Matches R.G n p) (a b : Q B) :
    at3 beforePR p a b=Aperture.PRA.O↔oldBefore R.G n a b := by
  rw [HenkinCollapseNumericRules.Model.beforeEval]
  have nz : (Aperture.PRA.Z:Q B)≠Aperture.PRA.O:=HenkinCollapseNumericRules.Model.zeroNotOne
  by_cases e:a=b
  · rw [ite_eq_left e,←oldEntryStrict]
    simp [e,nz]
  · rw [ite_eq_right e,h.2,←oldEntryStrict]
    simp [e]

theorem baseExact {n p : Q B} (h : Matches R.G n p) (a b : Q B) :
    at3 basePR p a b=Aperture.PRA.O↔HenkinVisiblePadding.padded (Old R.G n) (oldBefore R.G n) a b := by
  rw [HenkinCollapseNumericRules.Model.baseEval,packedLT]
  have nz:(Aperture.PRA.Z:Q B)≠Aperture.PRA.O:=HenkinCollapseNumericRules.Model.zeroNotOne
  rw [liveExact R h,liveExact R h]
  unfold HenkinVisiblePadding.padded
  by_cases x:Old R.G n a <;> by_cases y:Old R.G n b
  · simp [x,y,oldBeforeExact R h]
  · simp [x,y,nz]
  · simp [x,y]
  · by_cases z:a<b <;> simp [x,y,z,nz]

theorem priorLinear {n : Q B} {H : Nat} (h : BaseSpec R.G H n) :
    RelativeCompare.LinearBase (BaseRel (B:=B) H) where
  trans:=by
    intro a b c x y
    apply (h a c).mpr
    refine HenkinVisiblePadding.trans (P:=Old R.G n) (r:=oldBefore R.G n) ?_ a b c ((h _ _).mp x) ((h _ _).mp y)
    intro a b c x y
    have nz:=x.1.1
    exact (R.priorExact nz).mpr ((R.linearAll (prev n)).1 _ _ _ ((R.priorExact nz).mp x) ((R.priorExact nz).mp y))
  irrefl:=by
    intro a h'
    exact HenkinVisiblePadding.irrefl (P:=Old R.G n) (r:=oldBefore R.G n)
      (fun x p=>p.2.2.1 rfl) a ((h _ _).mp h')
  total:=by
    intro a b
    by_cases ha:Old R.G n a <;> by_cases hb:Old R.G n b
    · rcases (R.linearAll (prev n)).2 a b ha.2 hb.2 with e|e|e
      · exact .inl ((h _ _).mpr (.inl ⟨ha,hb,(R.priorExact ha.1).mpr e⟩))
      · exact .inr (.inl e)
      · exact .inr (.inr ((h _ _).mpr (.inl ⟨hb,ha,(R.priorExact ha.1).mpr e⟩)))
    · exact .inr (.inr ((h _ _).mpr (.inr ⟨hb,.inl ha⟩)))
    · exact .inl ((h _ _).mpr (.inr ⟨ha,.inl hb⟩))
    · rcases Numerics.trichotomy a b with e|e|e
      · exact .inl ((h _ _).mpr (.inr ⟨ha,.inr ⟨hb,e⟩⟩))
      · exact .inr (.inl e)
      · exact .inr (.inr ((h _ _).mpr (.inr ⟨hb,.inr ⟨ha,e⟩⟩)))

theorem argumentValid {n p : Q B} (h : Matches R.G n p) :
    L.evaluator.valid R.G n↔at2 (C.validCode basePR) p n=Aperture.PRA.O := by
  obtain ⟨H,hH⟩:=baseExists R.G n
  exact (Parameter.evalValidExact L hH).trans (C.validExact basePR H p (priorLinear R hH)
    (fun a b=>(hH a b).trans (baseExact R h a b).symm) n)

theorem argumentBefore {n p : Q B} (h : Matches R.G n p) (a b : Q B) :
    L.evaluator.arg R.G n a b↔at3 (C.beforeCode basePR) p a b=Aperture.PRA.O := by
  obtain ⟨H,hH⟩:=baseExists R.G n
  exact (Parameter.evalArgExact L hH).trans (C.beforeExact basePR H p (priorLinear R hH)
    (fun a b=>(hH a b).trans (baseExact R h a b).symm) a b)

theorem admitExact {n p : Q B} (h : Matches R.G n p) :
    at2 (admitPR C.supportCode (C.validCode basePR)) p n=Aperture.PRA.O↔L.evaluator.admit R.G n := by
  rw [HenkinCollapseNumericRules.Model.admitEval,←argumentValid C R h]
  unfold Evaluator.admit
  have oe:(Aperture.PRA.O:Q B)=S 0 := by unfold Aperture.PRA.O;rw [succExact,zeroExact]
  let args : Fin 2→Q B := Aperture.PRA.push p (Aperture.PRA.push n Fin.elim0)
  have allE := (allExact (admitCheck C.supportCode) args n).2
  change (_∧allValue (admitCheck C.supportCode) n args=Aperture.PRA.O)↔_
  rw [oe,allE]
  apply and_congr_right
  intro _
  have loc (q : Q B) : val (admitCheck C.supportCode) q args=S 0↔(L.support q n→Old R.G n q) := by
    change at3 (admitCheck C.supportCode) q p n=S 0↔_
    rw [HenkinCollapseNumericRules.Model.admitCheckEval,←oe,←C.supportExact]
    by_cases x:L.support q n <;> simp [x,liveExact R h]
  exact ⟨fun a q hq=>(loc q).mp (a q (C.supportBound _ _ hq)) hq,fun a q _=>(loc q).mpr (a q)⟩

theorem upperExact {n p : Q B} (h : Matches R.G n p) (b : Q B) :
    at3 (upperPR C.supportCode (C.beforeCode basePR)) p n b=Aperture.PRA.O↔L.evaluator.Upper R.G n b := by
  rw [HenkinCollapseNumericRules.Model.upperEval,liveExact R h,←argumentBefore C R h]
  unfold Evaluator.Upper
  have oe:(Aperture.PRA.O:Q B)=S 0 := by unfold Aperture.PRA.O;rw [succExact,zeroExact]
  let args : Fin 3→Q B := Aperture.PRA.push p (Aperture.PRA.push n (Aperture.PRA.push b Fin.elim0))
  have allE := (allExact (upperCheck C.supportCode) args n).2
  change (_∧_∧allValue (upperCheck C.supportCode) n args=Aperture.PRA.O)↔_
  rw [oe,allE]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  have loc (q : Q B) : val (upperCheck C.supportCode) q args=S 0↔(L.support q n→ oldBefore R.G n q b) := by
    change at4 (upperCheck C.supportCode) q p n b=S 0↔_
    rw [HenkinCollapseNumericRules.Model.upperCheckEval,←oe,←C.supportExact]
    by_cases x:L.support q n <;> simp [x,oldBeforeExact R h]
  exact ⟨fun a q hq=>(loc q).mp (a q (C.supportBound _ _ hq)) hq,fun a q _=>(loc q).mpr (a q)⟩

theorem cutExact {n p : Q B} (h : Matches R.G n p) (a : Q B) :
    at3 (cutPR C.supportCode (C.beforeCode basePR)) p n a=Aperture.PRA.O↔L.evaluator.Cut R.G n a := by
  rw [HenkinCollapseNumericRules.Model.cutEval]
  unfold Evaluator.Cut
  have oe:(Aperture.PRA.O:Q B)=S 0 := by unfold Aperture.PRA.O;rw [succExact,zeroExact]
  let args : Fin 3→Q B := Aperture.PRA.push p (Aperture.PRA.push n (Aperture.PRA.push a Fin.elim0))
  have allE := (allExact (cutCheck C.supportCode (C.beforeCode basePR)) args n).2
  change (allValue (cutCheck C.supportCode (C.beforeCode basePR)) n args≠Aperture.PRA.O)↔_
  rw [oe,ne_eq,allE]
  have loc (q : Q B) : val (cutCheck C.supportCode (C.beforeCode basePR)) q args=S 0↔
      ¬(L.evaluator.Upper R.G n q∧(q=a∨oldBefore R.G n q a)) := by
    change at4 (cutCheck C.supportCode (C.beforeCode basePR)) q p n a=S 0↔_
    rw [←oe,HenkinCollapseNumericRules.Model.cutCheckEval,upperExact C R h,oldBeforeExact R h]
  constructor
  · intro bad
    apply Classical.byContradiction
    intro no
    apply bad
    intro q _
    exact (loc q).mpr (fun hq=>no ⟨q,hq⟩)
  · intro ⟨q,hq,ha⟩ good
    exact (loc q).mp (good q (R.oldBound hq.1)) ⟨hq,ha⟩

theorem ruleExact {n p : Q B} (h : Matches R.G n p) (a b : Q B) :
    at3 C.codeRule p a b=Aperture.PRA.O↔L.evaluator.rule R.G n (join a b) := by
  unfold codeRule
  rw [HenkinCollapseNumericRules.Model.ruleEval]
  rw [show Aperture.PRA.Packed.F p=n from h.1,admitExact C R h,cutExact C R h,ne_eq,cutExact C R h]
  simp only [liveExact R h,h.2,oldEntry,Evaluator.rule,leftJoin,rightJoin]
  constructor
  · rintro (⟨ha,hb,_,_,hab⟩|h)
    · exact .inl ⟨ha,hb,hab⟩
    · exact .inr h
  · rintro (⟨ha,hb,hab⟩|h)
    · exact .inl ⟨ha,hb,ha,hb,hab⟩
    · exact .inr h

#print axioms ruleExact
end
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation


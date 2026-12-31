import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinCollapseNumericReadback
set_option autoImplicit false
open scoped Classical Aperture.PRA.Packed
namespace FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinPRAModel FiniteOrderAnalysis.HenkinNumericRecursion
open FiniteOrderAnalysis.HenkinDefinableOrders FiniteOrderAnalysis.HenkinOrderProduct
open FiniteOrderAnalysis.HenkinCollapseWellFounded FiniteOrderAnalysis.HenkinCollapseInsertion
open FiniteOrderAnalysis.HenkinCollapseNumericRows FiniteOrderAnalysis.HenkinCollapseNumericRules
open ClassicalBuchholz.FullObject.Compare
open ParameterFreeReaders.Buchholz (three)
open Aperture.PRA (at2 at3)
noncomputable section
variable {B : Base} {L : Parameter B}
variable (C : NumericInterpretation L) (R : RBank L)

theorem leftParam (rule : PR 3) (n : Q B) :
    left (HenkinCollapseNumericRows.Model.param rule n)=n := by
  unfold left
  rw [HenkinCollapseNumericRows.Model.paramExact,Aperture.PRA.Packed.fstPair]

theorem entryLive {n a b : Q B} (h : VGraph B R.G n (join a b)) :
    R.live n a∧R.live n b := by
  have e:=(R.spec n (join a b)).mp h
  simp only [Evaluator.rule,leftJoin,rightJoin] at e
  rw [R.liveIff,R.liveIff]
  rcases e with ⟨ha,hb,_⟩|⟨ad,⟨ea,eb⟩|⟨ea,hb,_⟩|⟨ha,eb,_⟩⟩
  · exact ⟨.inl ha,.inl hb⟩
  · exact ⟨.inr ⟨ad,ea⟩,.inr ⟨ad,eb⟩⟩
  · exact ⟨.inr ⟨ad,ea⟩,.inl hb⟩
  · exact ⟨.inl ha,.inr ⟨ad,eb⟩⟩

theorem entryNext (n a b : Q B) : oldEntry R.G (S n) a b↔VGraph B R.G n (join a b) := by
  constructor
  · intro h
    simpa only [prevSucc] using h.2.2
  · intro h
    obtain ⟨ha,hb⟩:=entryLive R h
    exact ⟨⟨S_ne_zero _,by simpa only [prevSucc,Evaluator.Bank.live] using ha⟩,
      ⟨S_ne_zero _,by simpa only [prevSucc,Evaluator.Bank.live] using hb⟩,by simpa only [prevSucc] using h⟩

theorem stateMatches (n : Q B) : Matches R.G n (HenkinCollapseNumericRows.Model.param C.codeRule n) := by
  refine ⟨leftParam _ _,?_⟩
  have all : ∀ n a b : Q B,at3 lookupPR (HenkinCollapseNumericRows.Model.param C.codeRule n) a b=Aperture.PRA.O↔
      oldEntry R.G n a b := by
    apply inductionQ (P:=fun n=>∀ a b,at3 lookupPR (HenkinCollapseNumericRows.Model.param C.codeRule n) a b=Aperture.PRA.O↔oldEntry R.G n a b)
    · apply allQ;apply allQ
      let h:=((root.next .nat).next .nat).next .nat
      let n:=(Term.here B base).old (s:=.nat) |>.old (s:=.nat)
      let a:=(Term.here B (ext .nat base)).old (s:=.nat)
      let b:=Term.here B (ext .nat (ext .nat base))
      let p:=Term.one (parameterPR C.codeRule) n
      let v:=same (termAt3 lookupPR p a b) (Term.fixed h (Aperture.PRA.O : Q B))
      let g:=h .real R.G
      let q:=Form.conj (oldSeen h g n a)
        (Form.conj (oldSeen h g n b) (graphSeen g (prevVis h n) (joinSeen a b)))
      exact (Form.conj (Form.arr v q) (Form.arr q v)).iffOf (fun _=>⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩)
    · intro a b
      change HenkinCollapseNumericRows.Model.lookup (HenkinCollapseNumericRows.Model.param C.codeRule 0) a b=Aperture.PRA.O↔_
      rw [←zeroExact B,HenkinCollapseNumericRows.Model.lookupZero,zeroExact]
      have nz:(0:Q B)≠Aperture.PRA.O := by unfold Aperture.PRA.O;rw [succExact,zeroExact];exact (S_ne_zero _).symm
      simp [oldEntry,Old,nz]
    · intro n ih a b
      have mat : Matches R.G n (HenkinCollapseNumericRows.Model.param C.codeRule n) := ⟨leftParam _ _,ih⟩
      change HenkinCollapseNumericRows.Model.lookup (HenkinCollapseNumericRows.Model.param C.codeRule (S n)) a b=Aperture.PRA.O↔_
      by_cases ha : a < S n <;> by_cases hb : b < S n
      · have pa : a <ₚ Aperture.PRA.S n := (packedLT _ _).mpr (by rw [succExact];exact ha)
        have pb : b <ₚ Aperture.PRA.S n := (packedLT _ _).mpr (by rw [succExact];exact hb)
        rw [←succExact B,HenkinCollapseNumericRows.Model.lookupSucc C.codeRule n a b pa pb,succExact,entryNext]
        exact (ruleExact C R mat a b).trans (R.spec n _).symm
      · rw [HenkinCollapseNumericRows.Model.paramExact,HenkinCollapseNumericRows.Model.lookupExact,packedLT,packedLT]
        rw [ite_eq_left ha,ite_eq_right hb]
        exact ⟨fun z=>(HenkinCollapseNumericRules.Model.zeroNotOne z).elim,fun e=>(hb (R.oldBound e.2.1)).elim⟩
      · rw [HenkinCollapseNumericRows.Model.paramExact,HenkinCollapseNumericRows.Model.lookupExact,packedLT,packedLT]
        rw [ite_eq_right ha]
        exact ⟨fun z=>(HenkinCollapseNumericRules.Model.zeroNotOne z).elim,fun e=>(ha (R.oldBound e.1)).elim⟩
      · rw [HenkinCollapseNumericRows.Model.paramExact,HenkinCollapseNumericRows.Model.lookupExact,packedLT,packedLT]
        rw [ite_eq_right ha]
        exact ⟨fun z=>(HenkinCollapseNumericRules.Model.zeroNotOne z).elim,fun e=>(ha (R.oldBound e.1)).elim⟩
  exact all n

open Aperture.Code in
def finalPR (rule : PR 3) : PR 2 :=
  let a : PR 2 := .proj 0
  let b : PR 2 := .proj 1
  let n := inc (ltIf a b b a)
  three basePR (one (parameterPR rule) n) a b

open Aperture.PRA Aperture.PRA.Packed Aperture.PRA.Packed.Rows in
theorem finalEval (rule : PR 3) (a b : Q B) :
    at2 (finalPR rule) a b=
      if a<b then at3 basePR (HenkinCollapseNumericRows.Model.param rule (Numerics.S b)) a b
        else at3 basePR (HenkinCollapseNumericRows.Model.param rule (Numerics.S a)) a b := by
  unfold finalPR at2
  rw [ClassicalBuchholz.FullNumeric.ModelSyntax.threeE]
  simp only [oneE,incE,ClassicalBuchholz.RelativeNumeric.ModelSyntax.ltIfM,Equations.proj,Aperture.PRA.push,
    Fin.cases_zero,Fin.cases_succ,show (1:Fin 2)=Fin.succ 0 by rfl,packedLT,succExact]
  by_cases h : a < b <;> simp [h,HenkinCollapseNumericRows.Model.param]

theorem oldAt {n a : Q B} (h : a≤n) : Old R.G (S n) a↔R.carrier a := by
  constructor
  · intro e
    exact ⟨n,by simpa only [prevSucc,Evaluator.Bank.live] using e.2⟩
  · rintro ⟨i,hi⟩
    exact ⟨S_ne_zero _,by rw [prevSucc];exact R.stableLive n a a h (R.born i a hi)⟩

theorem priorGlobal {n a b : Q B} (ha : a≤n) (hb : b≤n) :
    HenkinVisiblePadding.padded (Old R.G (S n)) (oldBefore R.G (S n)) a b↔
      HenkinVisiblePadding.padded R.carrier R.less a b := by
  have ea:=oldAt R ha
  have eb:=oldAt R hb
  unfold HenkinVisiblePadding.padded
  rw [ea,eb]
  apply or_congr_left
  constructor
  · rintro ⟨ha,hb,h⟩
    have la: R.live n a:=by have := (ea.mpr ha).2;simpa only [prevSucc,Evaluator.Bank.live] using this
    have lb: R.live n b:=by have := (eb.mpr hb).2;simpa only [prevSucc,Evaluator.Bank.live] using this
    exact ⟨ha,hb,(R.stageExact la lb).mpr (by simpa only [prevSucc] using (R.priorExact (S_ne_zero n)).mp h)⟩
  · rintro ⟨ha,hb,h⟩
    have la: R.live n a:=by have := (ea.mpr ha).2;simpa only [prevSucc,Evaluator.Bank.live] using this
    have lb: R.live n b:=by have := (eb.mpr hb).2;simpa only [prevSucc,Evaluator.Bank.live] using this
    exact ⟨ha,hb,(R.priorExact (S_ne_zero n)).mpr (by simpa only [prevSucc] using (R.stageExact la lb).mp h)⟩

theorem finalExact (a b : Q B) :
    at2 (finalPR C.codeRule) a b=Aperture.PRA.O↔HenkinVisiblePadding.padded R.carrier R.less a b := by
  rw [finalEval]
  by_cases h : a < b
  · rw [ite_eq_left h,baseExact R (stateMatches C R (S b))]
    exact priorGlobal R (lt_le h) (Numerics.le_refl _)
  · rw [ite_eq_right h,baseExact R (stateMatches C R (S a))]
    exact priorGlobal R (Numerics.le_refl _) ((Numerics.dichotomy b a).resolve_right h)

theorem finalNoBad (C : NumericInterpretation L) : NoBad B (below (finalPR C.codeRule)) := by
  obtain ⟨R⟩:=L.evaluator.existsBank
  have fw := Parameter.Bank.wellFounded R
  have pw := HenkinVisiblePadding.wellFounded R.carrierVis fw
  apply NoBad.mono pw
  intro a b h
  have oe : (Aperture.PRA.O : Q B)=S 0 := by unfold Aperture.PRA.O;rw [succExact,zeroExact]
  apply (finalExact C R a b).mp
  rw [oe]
  exact h


open Aperture.Code in
def admissionPR (rule : PR 3) : PR 1 :=
  let t : PR 1 := .proj 0
  three lookupPR (one (parameterPR rule) (inc t)) t t

theorem admissionExact (t : Q B) :
    Aperture.PRA.at1 (admissionPR C.codeRule) t=Aperture.PRA.O↔R.carrier t := by
  have eq : Aperture.PRA.at1 (admissionPR C.codeRule) t=
      at3 lookupPR (HenkinCollapseNumericRows.Model.param C.codeRule (S t)) t t := by
    unfold admissionPR Aperture.PRA.at1
    rw [ClassicalBuchholz.FullNumeric.ModelSyntax.threeE]
    simp only [Aperture.PRA.oneE,Aperture.PRA.incE,Aperture.PRA.Equations.proj,
      Aperture.PRA.push,Fin.cases_zero,succExact,HenkinCollapseNumericRows.Model.param]
  rw [eq,(stateMatches C R (S t)).2,oldEntryDiag]
  exact oldAt R (Numerics.le_refl _)

include C in
/-- Exact raw term formation: the argument is valid over the final padded
order and every one of its finite support label codes is an earlier legal term. -/
theorem carrierGrammar {H : Nat} (hg : Parameter.Bank.globalSpec R H) (t : Q B) :
    R.carrier t↔L.valid H t∧Supports L.support R.carrier t := by
  constructor
  · intro h
    exact ⟨Parameter.Bank.validGlobal R hg h,fun a ha=>(R.fullSupportBelow h ha).1⟩
  · rintro ⟨hv,hs⟩
    have old : Supports L.support (Old R.G t) t := by
      intro a ha
      rcases split t with rfl|⟨n,rfl⟩
      · exact (no_lt_zero _ (C.supportBound _ _ ha)).elim
      · exact (oldAt R (le_of_lt_s (C.supportBound _ _ ha))).mpr (hs a ha)
    obtain ⟨H',hp⟩:=baseExists R.G t
    have pv : UnaryVisible B (Old R.G t) := fun hr u=>oldSeen hr (hr .real R.G) (Term.fixed hr t) u
    have v := (L.validCongr H' H pv (Parameter.Bank.baseAgreement R hg hp) t old).mpr hv
    have ad : L.evaluator.admit R.G t := ⟨(Parameter.evalValidExact L hp).mpr v,old⟩
    exact ⟨t,(R.liveIff t t).mpr (.inr ⟨ad,rfl⟩)⟩

/-- Exact Bachmann--Howard structural comparison on the admitted raw terms,
not merely a well-order of coincidentally sufficient type. -/
theorem rawComparison {H : Nat} (hg : Parameter.Bank.globalSpec R H) {a b : Q B}
    (ha : R.carrier a) (hb : R.carrier b) :
    R.less a b↔(L.before H a b∧∀ s,L.support s a→R.less s b)∨
      ∃ s,L.support s b∧(a=s∨R.less a s) := by
  have h:=R.fullLaw (Parameter.Bank.argLaws R hg) ha hb
  refine h.trans ?_
  constructor
  · rintro (⟨⟨_,_,h⟩,g⟩|⟨s,hs,h⟩)
    · exact .inl ⟨h,g⟩
    · exact .inr ⟨s,hs,h⟩
  · rintro (⟨h,g⟩|⟨s,hs,h⟩)
    · exact .inl ⟨⟨ha,hb,h⟩,g⟩
    · exact .inr ⟨s,hs,h⟩


/-- Literal comparator + admission and their exact recursive mathematical
meaning for the same represented argument language. Invalid codes are
padded below the admitted raw term order. -/
theorem literalGrammar {H : Nat} (hg : Parameter.Bank.globalSpec R H) :
    (∀ t,Aperture.PRA.at1 (admissionPR C.codeRule) t=Aperture.PRA.O↔
      L.valid H t∧∀ a,L.support a t→Aperture.PRA.at1 (admissionPR C.codeRule) a=Aperture.PRA.O) ∧
    (∀ a b,Aperture.PRA.at1 (admissionPR C.codeRule) a=Aperture.PRA.O→
      Aperture.PRA.at1 (admissionPR C.codeRule) b=Aperture.PRA.O→
      (at2 (finalPR C.codeRule) a b=Aperture.PRA.O↔
        (L.before H a b∧∀ s,L.support s a→at2 (finalPR C.codeRule) s b=Aperture.PRA.O)∨
        ∃ s,L.support s b∧(a=s∨at2 (finalPR C.codeRule) a s=Aperture.PRA.O))) := by
  constructor
  · intro t
    simp only [admissionExact C R]
    exact carrierGrammar C R hg t
  · intro a b ha hb
    have ca:=(admissionExact C R a).mp ha
    have cb:=(admissionExact C R b).mp hb
    rw [finalExact C R,HenkinVisiblePadding.agrees ca cb,rawComparison R hg ca cb]
    constructor
    · rintro (⟨h,g⟩|⟨s,hs,e|l⟩)
      · exact .inl ⟨h,fun s hs=>(finalExact C R s b).mpr
          ((HenkinVisiblePadding.agrees (R.fullSupportBelow ca hs).1 cb).mpr (g s hs))⟩
      · exact .inr ⟨s,hs,.inl e⟩
      · exact .inr ⟨s,hs,.inr ((finalExact C R a s).mpr
          ((HenkinVisiblePadding.agrees ca (R.fullSupportBelow cb hs).1).mpr l))⟩
    · rintro (⟨h,g⟩|⟨s,hs,e|l⟩)
      · exact .inl ⟨h,fun s hs=>(HenkinVisiblePadding.agrees (R.fullSupportBelow ca hs).1 cb).mp
          ((finalExact C R s b).mp (g s hs))⟩
      · exact .inr ⟨s,hs,.inl e⟩
      · exact .inr ⟨s,hs,.inr ((HenkinVisiblePadding.agrees ca (R.fullSupportBelow cb hs).1).mp
          ((finalExact C R a s).mp l))⟩

#print axioms literalGrammar
#print axioms finalExact
#print axioms finalNoBad
end
end FiniteOrderAnalysis.HenkinRelativeWordOrder.NumericInterpretation


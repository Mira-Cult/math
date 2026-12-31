import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.DecoratedWordNumeric
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.HenkinNumericParameter
set_option autoImplicit false
open scoped Classical
namespace FiniteOrderAnalysis.HenkinDecoratedWords
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinPRAModel
open FiniteOrderAnalysis.HenkinOrderClosure FiniteOrderAnalysis.HenkinWordOrder
open FiniteOrderAnalysis.HenkinRelativeWordOrder
open ClassicalBuchholz.FullObject.Compare
open ClassicalBuchholz.FullObject.Words (packedPush)
open ClassicalBuchholz.DecoratedWordNumeric
open Aperture.PRA (at3)
noncomputable section
variable {B : Base}

theorem exactLex {top : Bool} {R : Q B→Q B→Prop} (L : Lex top R)
    (r : PR 3) (p : Q B) (hbase : ∀ a b,R a b↔at3 r p a b=Aperture.PRA.O)
    (irr : ∀ a,¬R a a) : ∀ a b,L.lt a b↔ModelSyntax.lex top r p a b=Aperture.PRA.O := by
  let cmp := ModelSyntax.lex top r p
  have nz : (Aperture.PRA.Z : Q B)≠Aperture.PRA.O := by
    rw [Aperture.PRA.O,succExact,zeroExact]
    exact (S_ne_zero _).symm
  apply strongInduction (P:=fun a=>∀ b,L.lt a b↔cmp a b=Aperture.PRA.O)
  · apply allQ
    let h:=(root.next .nat).next .nat
    let a:=(Term.here B base).old (s:=.nat)
    let b:=Term.here B (ext .nat base)
    let c:=same (termAt3 (lexPR top r) (Term.fixed h p) a b) (Term.fixed h (Aperture.PRA.O : Q B))
    let v:=L.visible h a b
    exact (Form.conj (Form.arr v c) (Form.arr c v)).iffOf (fun _=>⟨fun h=>⟨h.1,h.2⟩,fun h=>⟨h.mp,h.mpr⟩⟩)
  · intro a ih b
    rcases word a with e|⟨a,t,rfl⟩
    · subst a
      unfold cmp
      rw [L.zeroLeft,←zeroExact B,ModelSyntax.lexZeroLeft]
      split <;> simp_all
    · rcases word b with e|⟨b,u,rfl⟩
      · subst b
        unfold cmp
        rw [L.zeroRight,←zeroExact B,ModelSyntax.lexZeroRight]
        split <;> simp_all
      · unfold cmp
        rw [←packedPush,←packedPush,ModelSyntax.lexCons,packedPush,packedPush,L.cons]
        have hrec := ih t (tail_lt a t) u
        by_cases he:a=b
        · subst b
          simp [irr,hrec,cmp]
        · simp [he,hbase]

theorem paramLexExact {F : Nat→Q B→Q B→Prop} (top : Bool) (fv : RealVisible B F)
    (r : PR 3) (H : Nat) (p : Q B) (hbase : ∀ a b,F H a b↔at3 r p a b=Aperture.PRA.O)
    (irr : ∀ a,¬F H a a) (a b : Q B) :
    ParamLex.lt F top H a b↔at3 (lexPR top r) p a b=Aperture.PRA.O := by
  obtain ⟨C,hc⟩:=ParamLex.existsSpec F top fv H
  exact (ParamLex.exactCmp F top hc a b).trans
    (exactLex (ParamLex.ofSpec F top hc) r p hbase irr a b)

/-- Length-first alphabet and extension-top history comparison. -/
def alphaPR (r : PR 3) : PR 3 :=
  let a := Aperture.Code.one lengthCode (.proj 1 : PR 3)
  let b := Aperture.Code.one lengthCode (.proj 2 : PR 3)
  Aperture.Code.ltIf a b (Aperture.Code.inc .zero)
    (Aperture.Code.eqIf a b (lexPR false r) .zero)

set_option linter.unusedSimpArgs false in
theorem alphaExact (r : PR 3) (H : Nat) (p : Q B)
    (lin : RelativeCompare.LinearBase (BaseRel (B:=B) H))
    (hb : ∀ a b,BaseRel H a b↔at3 r p a b=Aperture.PRA.O)
    (a b : Q B) : alphaBefore H a b↔at3 (alphaPR r) p a b=Aperture.PRA.O := by
  have hlex := paramLexExact false baseSeen r H p hb lin.irrefl a b
  have len (a : Q B) : Aperture.PRA.at1 lengthCode a=length a := rfl
  have one : (Aperture.PRA.O : Q B)=S 0 := by rw [Aperture.PRA.O,succExact,zeroExact]
  have zero : (Aperture.PRA.Z : Q B)≠Aperture.PRA.O := by rw [one,zeroExact];exact (S_ne_zero _).symm
  unfold alphaBefore alphaPR at3
  rw [ClassicalBuchholz.RelativeNumeric.ModelSyntax.ltIfM]
  simp only [Aperture.PRA.oneE,Aperture.PRA.Equations.proj,Aperture.PRA.push,Fin.cases_zero,
    Fin.cases_succ,show (1 : Fin 3)=Fin.succ 0 by rfl,show (2 : Fin 3)=Fin.succ (Fin.succ 0) by rfl,
    len,packedLT,Aperture.PRA.incE,Aperture.PRA.Equations.zero]
  by_cases h:length a<length b
  · simp [h,Aperture.PRA.O]
  · rw [ite_eq_right h,Aperture.PRA.Packed.eqIfE']
    simp only [Aperture.PRA.oneE,Aperture.PRA.Equations.proj,Aperture.PRA.push,Fin.cases_zero,
      Fin.cases_succ,show (1 : Fin 3)=Fin.succ 0 by rfl,show (2 : Fin 3)=Fin.succ (Fin.succ 0) by rfl,len]
    by_cases e:length a=length b
    · simp only [h,false_or]
      rw [ite_eq_left e]
      exact ⟨fun x=>hlex.mp x.2,fun x=>⟨e,hlex.mpr x⟩⟩
    · simp [h,e,Aperture.PRA.Equations.zero,zero]

def historyPR (r : PR 3) : PR 3 := lexPR true (alphaPR r)

theorem historyExact (r : PR 3) (H : Nat) (p : Q B)
    (lin : RelativeCompare.LinearBase (BaseRel (B:=B) H))
    (hb : ∀ a b,BaseRel H a b↔at3 r p a b=Aperture.PRA.O)
    (a b : Q B) : historyBefore H a b↔at3 (historyPR r) p a b=Aperture.PRA.O :=
  paramLexExact true alphaSeen (alphaPR r) H p (alphaExact r H p lin hb)
    (alphaLinear lin).irrefl a b

#print axioms historyExact
#print axioms exactLex
#print axioms paramLexExact
end
end FiniteOrderAnalysis.HenkinDecoratedWords

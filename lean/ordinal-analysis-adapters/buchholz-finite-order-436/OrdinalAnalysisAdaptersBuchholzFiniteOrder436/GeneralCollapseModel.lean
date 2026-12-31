import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.GeneralWordWF
import OrdinalAnalysisAdaptersBuchholzFiniteOrder436.GeneralPadModel
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
open scoped Classical
namespace ClassicalBuchholz.GeneralObject.Collapse
open Z3Source Z3Source.Diagram
open Aperture.Bridge Aperture.Formula Aperture.Names Aperture.Names.Mixed
open Aperture.Names.Mixed.Numerics
open FiniteOrderAnalysis.HenkinPRAModel
open FiniteOrderAnalysis.HenkinOrderClosure FiniteOrderAnalysis.HenkinNumericRecursion
open FiniteOrderAnalysis.HenkinOrderProduct FiniteOrderAnalysis.HenkinDefinableOrders
open FiniteOrderAnalysis.HenkinCollapseWellFounded
open ClassicalBuchholz.GeneralNumeric.ModelSyntax
open ClassicalBuchholz.GeneralObject.Compare ClassicalBuchholz.GeneralObject.Generators
open ClassicalBuchholz.GeneralObject.Legality ClassicalBuchholz.GeneralObject.Padding
open scoped Aperture.PRA.Packed
noncomputable section
variable {B : Base} [TagInput (Q B)] [TagLaws B]
local notation "cmp" => TagInput.cmp (M:=Q B)
local notation "valid" => TagInput.valid (M:=Q B)
local notation "predM" => Aperture.PRA.P

theorem rawCmp (a b : Q B) :
    below (GeneralNumeric.collapsedRawCmp cmp) a b ↔
      a≠0 ∧ (b=0 ∨ Less (predM a) (predM b)) := by
  change Aperture.PRA.at2 (GeneralNumeric.collapsedRawCmp cmp) a b=S 0 ↔ _
  unfold Aperture.PRA.at2 GeneralNumeric.collapsedRawCmp
  simp only [Aperture.PRA.chooseE,Aperture.PRA.Equations.proj,Aperture.PRA.push,
    Fin.cases_zero,show (1:Fin 2)=Fin.succ 0 by rfl,Fin.cases_succ]
  by_cases ha : a=0
  · rw [←zeroExact B] at ha
    rw [ha,Aperture.PRA.condZ, Aperture.PRA.Equations.zero,zeroExact]
    simp [Ne.symm (S_ne_zero (0 : Q B))]
  · have ha' : a≠Aperture.PRA.Z := by rwa [zeroExact]
    rw [Aperture.PRA.condNZ ha']
    by_cases hb : b=0
    · rw [←zeroExact B] at hb
      rw [hb,Aperture.PRA.condZ,Aperture.PRA.incE,Aperture.PRA.Equations.zero,succExact,zeroExact]
      simp [ha]
    · have hb' : b≠Aperture.PRA.Z := by rwa [zeroExact]
      rw [Aperture.PRA.condNZ hb',Aperture.PRA.twoE]
      simp only [Aperture.PRA.oneE,Aperture.PRA.predE,Aperture.PRA.Equations.proj,
        Aperture.PRA.push,Fin.cases_zero,show (1:Fin 2)=Fin.succ 0 by rfl,Fin.cases_succ,
        ha,hb,not_false_eq_true,false_or,true_and]
      exact ⟨fun h=>⟨ha,h⟩,fun h=>h.2⟩

theorem collapseValidZero (bottom : Nat) :
    Valid (GeneralNumeric.collapsedValid cmp valid bottom) (0 : Q B) := by
  change Aperture.PRA.at1 (GeneralNumeric.collapsedValid cmp valid bottom) 0=S 0
  unfold Aperture.PRA.at1 GeneralNumeric.collapsedValid
  simp only [Aperture.PRA.chooseE,Aperture.PRA.Equations.proj,Aperture.PRA.push,
    Fin.cases_zero,show (1:Fin 2)=Fin.succ 0 by rfl,Fin.cases_succ]
  rw [←zeroExact B,Aperture.PRA.condZ,Aperture.PRA.incE,Aperture.PRA.Equations.zero,succExact]

theorem collapseValidLegal (bottom : Nat) (a : Q B)
    (ha : a≠0) (h : Valid (GeneralNumeric.collapsedValid cmp valid bottom) a) :
    Legal (predM a) := by
  change Aperture.PRA.at1 (GeneralNumeric.collapsedValid cmp valid bottom) a=S 0 at h
  unfold Aperture.PRA.at1 GeneralNumeric.collapsedValid at h
  simp only [Aperture.PRA.chooseE,Aperture.PRA.Equations.proj,Aperture.PRA.push,
    Fin.cases_zero,show (1:Fin 2)=Fin.succ 0 by rfl,Fin.cases_succ] at h
  have ha' : a≠Aperture.PRA.Z := by rwa [zeroExact]
  rw [Aperture.PRA.condNZ ha',Aperture.PRA.Packed.eqIfE'] at h
  simp only [Aperture.PRA.oneE,Aperture.PRA.predE,Aperture.PRA.Equations.proj,
    Aperture.PRA.incE,Aperture.PRA.Equations.zero,succExact,zeroExact] at h
  change (if legal (predM a)=S 0 then _ else 0)=S 0 at h
  by_cases e : Legal (predM a)
  · exact e
  · have e' : ¬legal (predM a)=S 0 := e
    rw [ite_eq_right e'] at h
    exact False.elim (S_ne_zero _ h.symm)

theorem collapseRawWF (bottom : Nat) : NoBad B
    (Restrict (Valid (GeneralNumeric.collapsedValid cmp valid bottom))
      (below (GeneralNumeric.collapsedRawCmp cmp))) := by
  rintro ⟨A,⟨a,ha⟩,step⟩
  obtain ⟨b,hb,hbV,_,hbA⟩ := step a ha
  let keep (x : Q B) := x≠0 ∧ Valid (GeneralNumeric.collapsedValid cmp valid bottom) x
  have kv : UnaryVisible B keep := fun hr t=>Form.conj (same t (Term.fixed hr 0)).neg
    (validSeen (GeneralNumeric.collapsedValid cmp valid bottom) hr t)
  have pv : VisibleMap B predM := fun _ t=>Term.one Aperture.Code.pred t
  obtain ⟨C,hC⟩ := (unaryPredicate (mapImageVisible A (keep:=keep) kv pv)).comprehension B.enough
  have cv (x : Q B) : Mem B C x ↔ mapImage B A keep predM x := by
    simpa only [Mem,lit_raw] using hC (raw x)
  apply allWordWF B
  refine ⟨C,⟨predM b,(cv _).mpr ⟨b,hb,⟨(rawCmp _ _).mp hbA |>.1,hbV⟩,rfl⟩⟩,?_⟩
  intro x hx
  obtain ⟨p,hp,hkp,rfl⟩ := (cv x).mp hx
  obtain ⟨q,hq,hqV,_,hqp⟩ := step p hp
  have hqP := (rawCmp _ _).mp hqp
  have hl : Less (predM q) (predM p) := hqP.2.elim (fun h=>False.elim (hkp.1 h)) id
  exact ⟨predM q,(cv _).mpr ⟨q,hq,⟨hqP.1,hqV⟩,rfl⟩,
    collapseValidLegal bottom q hqP.1 hqV,collapseValidLegal bottom p hkp.1 hkp.2,hl⟩

theorem predInjective {a b : Q B} (ha : a≠0) (hb : b≠0) (h : predM a=predM b) : a=b := by
  have ha' : a≠Aperture.PRA.Z := by rwa [zeroExact]
  have hb' : b≠Aperture.PRA.Z := by rwa [zeroExact]
  rw [←Aperture.PRA.pos ha',←Aperture.PRA.pos hb',h]

theorem collapseOrdered (bottom : Nat) : Ordered (GeneralNumeric.collapsedRawCmp cmp)
    (GeneralNumeric.collapsedValid cmp valid bottom) B where
  irrefl a _ h := by
    obtain ⟨ha,h⟩ := (rawCmp _ _).mp h
    exact h.elim ha (lessIrrefl _)
  trans a b c _ _ _ h g := by
    obtain ⟨ha,h⟩ := (rawCmp _ _).mp h
    obtain ⟨hb,g⟩ := (rawCmp _ _).mp g
    refine (rawCmp _ _).mpr ⟨ha,g.elim Or.inl ?_⟩
    intro hbc
    exact Or.inr (lessTrans _ _ _ (h.elim (fun h=>False.elim (hb h)) id) hbc)
  total a b _ _ := by
    by_cases ha : a=0
    · subst a
      by_cases hb : b=0
      · exact Or.inr (Or.inl hb.symm)
      · exact Or.inr (Or.inr ((rawCmp _ _).mpr ⟨hb,Or.inl rfl⟩))
    · by_cases hb : b=0
      · exact Or.inl ((rawCmp _ _).mpr ⟨ha,Or.inl hb⟩)
      · rcases triAll (predM a) (predM b) with ⟨e,_,_⟩|⟨h,_⟩|⟨_,h⟩
        · exact Or.inr (Or.inl (predInjective ha hb e))
        · exact Or.inl ((rawCmp _ _).mpr ⟨ha,Or.inr h⟩)
        · exact Or.inr (Or.inr ((rawCmp _ _).mpr ⟨hb,Or.inr h⟩))
  topValid := collapseValidZero bottom
  top a _ h := (rawCmp _ _).mpr ⟨h,Or.inl rfl⟩
  wf := collapseRawWF bottom

#print axioms collapseRawWF
#print axioms collapseOrdered
end
end ClassicalBuchholz.GeneralObject.Collapse

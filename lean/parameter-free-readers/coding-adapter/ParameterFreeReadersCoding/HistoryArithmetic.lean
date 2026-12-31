import ParameterFreeReadersCoding.HistoryDownward
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.ND
open Aperture.Bridge ParameterFreeReaders.Numeric
open HistoryCone PRSource
variable {B : Bank} {truth : Nat → List Nat → Bool}

/-- Signed arithmetic literal inventory. Every derived clause invokes
the finite literal source axiom with an explicit universal Boolean
fact, not arbitrary quantified truth. -/
structure Atom where
  symbol : Nat
  args : List NTerm

def Atom.form (a : Atom) (b : Bool := true) : Formula := .arith a.symbol a.args b

def Atom.holds (truth : Nat → List Nat → Bool) (env : Nat → Nat) (a : Atom) : Prop :=
  truth a.symbol (a.args.map (NTerm.eval env))=true

def graphLiteral {n : Nat} (p : PR n) (args : List NTerm) (out : NTerm) : Atom :=
  ⟨graphSymbol p,out::args⟩

def relationLiteral {n : Nat} (p : PR n) (args : List NTerm) : Atom :=
  graphLiteral p args (.num 1)

def clause (ps ns : List Atom)
    (h : ∀ env,(∀ a∈ns,a.holds truth env) → ∃ a∈ps,a.holds truth env) :
    StandardProof B truth (ps.map (fun a=>a.form true) ++ ns.map (fun a=>a.form false)) :=
  .arithmeticClause _ (by
    intro p hp; rcases List.mem_append.mp hp with hp|hp <;>
      obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hp <;> trivial)
    (by
      intro env
      classical
      by_cases hn : ∀ a∈ns,a.holds truth env
      · obtain ⟨a,ha,ht⟩:=h env hn
        exact ⟨a.symbol,a.args,true,List.mem_append.mpr (Or.inl (List.mem_map.mpr ⟨a,ha,rfl⟩)),ht⟩
      · have hw : ∃ a∈ns,¬a.holds truth env := by
          apply Classical.byContradiction
          intro hh
          apply hn
          intro a ha
          apply Classical.byContradiction
          intro ht
          exact hh ⟨a,ha,ht⟩
        obtain ⟨a,ha,ht⟩:=hw
        have hf : truth a.symbol (a.args.map (NTerm.eval env))=false := by
          unfold Atom.holds at ht
          cases he : truth a.symbol (a.args.map (NTerm.eval env)) <;> simp_all
        exact ⟨a.symbol,a.args,false,List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨a,ha,rfl⟩)),hf⟩)

theorem graphLiteralExact {n : Nat} (parity : GraphParity truth) (p : PR n)
    (xs : List NTerm) (hxs : xs.length=n) (y : NTerm) (env : Nat → Nat) :
    (graphLiteral p xs y).holds truth env ↔ y.eval env=p.eval (valuation xs env n) :=
  parity p _ _ (by simpa using hxs)

theorem relationLiteralExact {n : Nat} (parity : GraphParity truth) (p : PR n)
    (xs : List NTerm) (hxs : xs.length=n) (env : Nat → Nat) :
    (relationLiteral p xs).holds truth env ↔ p.eval (valuation xs env n)=1 := by
  rw [relationLiteral,graphLiteralExact parity p xs hxs]
  exact eq_comm

def good (h : NTerm) (p : PR 3) (t : ParameterFreeReaders.Term) : Formula :=
  .all (.disj ((relationLiteral (outsidePR p t) [h.rename Nat.succ,.var 0]).form false)
    (.row 0 (.var 0) true))

def accessCone (p : PR 3) (t : ParameterFreeReaders.Term) (h : NTerm) : Formula :=
  .disj (good h p t).neg (.row 0 h true)

def reachOK (p : PR 3) (t : ParameterFreeReaders.Term) : Formula :=
  .all (.disj ((relationLiteral (reachPR p t) [.var 0,.var 1]).form false)
    (accessCone p t (.var 0)))

def childOK (p : PR 3) (t : ParameterFreeReaders.Term) (h : NTerm) : Formula :=
  .all (.disj ((graphLiteral childPR [h.rename Nat.succ,.var 1] (.var 0)).form false)
    (.disj ((relationLiteral (validPR p t) [.var 0]).form false)
      (.row 0 (.var 0) true)))
-- Child label is the free variable 0 after substituting the outer template;
-- h is understood in that template's context (free indices ≥1).

theorem valuationNil (env : Nat → Nat) : valuation [] env 0=Fin.elim0 := by
  funext i
  exact Fin.elim0 i

theorem coneAtom (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (h z : NTerm) (env : Nat → Nat) :
    (relationLiteral (conePR p t) [h,z]).holds truth env ↔ cone p t (h.eval env) (z.eval env) := by
  rw [relationLiteralExact parity (conePR p t) [h,z] (by rfl) env]
  rw [valuationCons, valuationCons, valuationNil]
  exact coneExact _ _ _ _

theorem outsideAtom (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (h z : NTerm) (env : Nat → Nat) :
    (relationLiteral (outsidePR p t) [h,z]).holds truth env ↔ outside p t (h.eval env) (z.eval env) := by
  rw [relationLiteralExact parity (outsidePR p t) [h,z] (by rfl) env]
  rw [valuationCons, valuationCons, valuationNil]
  exact outsideExact _ _ _ _

theorem validAtom (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (h : NTerm) (env : Nat → Nat) :
    (relationLiteral (validPR p t) [h]).holds truth env ↔ HistoryCone.valid p t (h.eval env) := by
  rw [relationLiteralExact parity (validPR p t) [h] (by rfl) env]
  rw [valuationCons, valuationNil]
  exact validExact _ _ _

theorem reachAtom (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (h c : NTerm) (env : Nat → Nat) :
    (relationLiteral (reachPR p t) [h,c]).holds truth env ↔ reach p t (h.eval env) (c.eval env) := by
  rw [relationLiteralExact parity (reachPR p t) [h,c] (by rfl) env]
  rw [valuationCons, valuationCons, valuationNil]
  exact reachExact _ _ _ _

theorem childAtom (parity : GraphParity truth) (h i w : NTerm) (env : Nat → Nat) :
    (graphLiteral childPR [h,i] w).holds truth env ↔ w.eval env=Aperture.Bridge.test childPR (h.eval env) (i.eval env) :=
  by rw [graphLiteralExact parity childPR [h,i] (by rfl) w env]; rw [valuationCons,valuationCons,valuationNil]; rfl

theorem labelAtom (parity : GraphParity truth) (h z j : NTerm) (env : Nat → Nat) :
    (graphLiteral firstLabelPR [h,z] j).holds truth env ↔ j.eval env=Aperture.Bridge.test firstLabelPR (h.eval env) (z.eval env) :=
  by rw [graphLiteralExact parity firstLabelPR [h,z] (by rfl) j env]; rw [valuationCons,valuationCons,valuationNil]; rfl

theorem endpointAtom (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (h c : NTerm) (env : Nat → Nat) :
    (graphLiteral (endpointPR p t) [h] c).holds truth env ↔ c.eval env=Aperture.Code.unary (endpointPR p t) (h.eval env) :=
  by rw [graphLiteralExact parity (endpointPR p t) [h] (by rfl) c env]; rw [valuationCons,valuationNil]; rfl

theorem branchAtom (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (h z j : NTerm) (env : Nat → Nat) :
    (relationLiteral (branchPR p t) [h,z,j]).holds truth env ↔ branch p t (h.eval env) (z.eval env) (j.eval env) := by
  rw [relationLiteralExact parity (branchPR p t) [h,z,j] (by rfl) env]
  rw [valuationCons, valuationCons, valuationCons, valuationNil]
  exact branchExact _ _ _ _ _

def HistParity (truth : Nat → List Nat → Bool) (p : PR 3) (t : ParameterFreeReaders.Term) : Prop :=
  ∀ y x,truth 0 [y,x]=true ↔ lower p t y x

def coneToRow (parity : GraphParity truth) (p : PR 3) (t : ParameterFreeReaders.Term)
    (hHist : HistParity truth p t) (eq : Nat) (hEq : ∀ x y,truth eq [x,y]=true ↔ x=y)
    (hB : B.operator 0=accessibilityOperatorAt 0 0) (hi : 0<B.operators.length)
    (w z : NTerm) : StandardProof B truth [.row 0 z true,
      (relationLiteral (conePR p t) [w,z]).form false,.row 0 w false] := by
  let C := relationLiteral (conePR p t) [w,z]
  let E : Atom := ⟨eq,[w,z]⟩
  let L : Atom := ⟨0,[z,w]⟩
  let Γ := [Formula.row 0 z true,C.form false,Formula.row 0 w false]
  change StandardProof B truth Γ
  apply StandardProof.cut Γ (E.form true)
  · apply StandardProof.cut _ (L.form true)
    · have d : StandardProof B truth [L.form true,E.form true,C.form false] :=
        clause [L,E] [C] (by
          intro env h
          have hc := (coneAtom parity p t w z env).mp (h C (by simp))
          by_cases he : w.eval env=z.eval env
          · exact ⟨E,by simp,(hEq _ _).mpr he⟩
          · exact ⟨L,by simp,(hHist _ _).mpr (coneLower hc (Ne.symm he))⟩)
      exact .weaken (by simp [Sequent.Sub,Γ]) d
    · exact .weaken (by simp [Sequent.Sub,Γ,L,Atom.form,Formula.neg])
        (downwardPoint (truth:=truth) 0 0 hB hi w z)
  · have d := StandardProof.equalityTransport (B:=B) (truth:=truth) eq hEq (.row 0 (.var 0) true) w z
    have d' : StandardProof B truth [.row 0 w false,.row 0 z true,.arith eq [w,z] false] := by cases w <;> cases z <;> exact d
    exact .weaken (by simp [Sequent.Sub,Γ,E,Atom.form,Formula.neg]) d'

#print axioms coneToRow
#print axioms clause
end ParameterFreeReaders.Buchholz.ID.ND

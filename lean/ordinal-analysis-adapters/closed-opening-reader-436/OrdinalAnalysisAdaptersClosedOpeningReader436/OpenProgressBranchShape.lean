import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressLeastPath
import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressNativeRows
import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressSkolemTagged

/-! In the ordinary native-table term model, nonmembership of an
inductive row produces a canonical path of genuine tagged Skolem
nodes. Each internal extension preserves the tag and parameter and
appends exactly one assignment entry. -/
set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1000000
namespace ParameterFreeReaders.Buchholz.ID.OpenProgress
open PRSource Aperture.Bridge Aperture.PRA UniformHenkin
open Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.PRA.ParameterFreePathModel
open scoped Aperture.PRA.Packed
noncomputable section
variable {R : Nat→Nat→Prop} {base : Nat→List Nat→Bool}
variable (n d m : Nat) (parity : GraphParity base)
variable (s : Seed (nativeBank n d m) (thresholdTruth R base 1))
local notation "M" => ModelNumber parity s
local notation "HE" => eqGraphParity (R:=R) parity
local notation "ES" => eqGraphSymbol
local instance instOpsOpenProgressBranchShape : Ops M := modelOps parity s
local instance instModelOpenProgressBranchShape : Model M := modelPRA parity s
local notation "D" => s.Definable ES HE
local notation "E" => ModelExpr parity s

def outside (i : Nat) (x : M) := ¬row n d m parity s i x
def outsideChild (i : Nat) (y x : M) :=
  childRel n d m parity s i y x ∧ outside n d m parity s i y

def outsideDef (i : Nat) : D (fun xs : Fin 1→M=>outside n d m parity s i (xs 0)) := by
  refine ⟨.row i (.var 0) false,fun _=>s.zero ES HE,?_⟩
  intro xs
  rw [s.evalRowNeg,s.termValueVar]
  change (¬s.rowRel ES HE i (xs 0)) ↔ _
  rfl

def outsideChildDef (i : Nat) :
    D (fun xs : Fin 2→M=>outsideChild n d m parity s i (xs 0) (xs 1)) :=
  ((childDef n d m parity s i).conj ((outsideDef n d m parity s i).reindex (fun _=>0))).congr (fun _=>Iff.rfl)

theorem outsideNext (i : Nat) (hi : i<m) (x : M) (hx : outside n d m parity s i x) :
    ∃ y,outsideChild n d m parity s i y x := by
  by_contra hn
  apply hx
  apply rowClosed n d m parity s i hi
  intro y hy
  by_contra h
  exact hn ⟨y,hy,h⟩

/-- Explicit numerical fields of the actual node representation (not a
new coding). -/
def nodeTagM (x : M) := Aperture.PRA.Packed.F x
def nodeParamM (x : M) := Aperture.PRA.Packed.F (Aperture.PRA.Packed.G x)
def nodeWordM (x : M) := Aperture.PRA.Packed.G (Aperture.PRA.Packed.G x)

theorem taggedChild (i : Nat) (j : Fin (layerTests n d i).length)
    (x y : M) (tag : nodeTagM n d m parity s x=lit (1+j.val))
    (h : childRel n d m parity s i y x) :
    nodeTagM n d m parity s y=lit (1+j.val) ∧ nodeParamM n d m parity s y=nodeParamM n d m parity s x ∧
    nodeWordM n d m parity s y=pathPush parity s (nodeWordM n d m parity s x)
      (slot (width (nodeWordM n d m parity s x)) (nodeWordM n d m parity s y)) ∧
    Skolem.modelValid parity s i (Prenex.convert ((layerTests n d i)[j]).neg)
      (nodeWordM n d m parity s y) (nodeParamM n d m parity s y) ∧
    Skolem.modelValid parity s i (Prenex.convert ((layerTests n d i)[j]).neg)
      (nodeWordM n d m parity s x) (nodeParamM n d m parity s x) := by
  let ρ := Seed.bindEnv y (Seed.bindEnv x (fun _=>s.zero ES HE))
  have hb := (childEval n d m parity s i (row n d m parity s i) (fun _=>s.zero ES HE) y x).2 h
  have ht := (Skolem.bankChildFixed parity s i 1 (layerTests n d i) j (row n d m parity s i) ρ tag).1 hb
  have hr := (Skolem.treeChildRead parity s i (1+j.val) _ (row n d m parity s i) ρ).1 ht
  have h0 : (Aperture.PRA.O : M)=eval (Skolem.childShapePR (1+j.val)) (Skolem.vec2 parity s y x) := by
    rw [modelOne]
    exact hr.1
  have hh := (Skolem.childShapeRead (1+j.val) _).1 h0.symm
  refine ⟨hh.1,hh.2.2.1,?_,?_,?_⟩
  · have he := hh.2.2.2
    simp only [Skolem.appendOne,twoE,Skolem.lookup,Skolem.len,oneE,
      Skolem.nodeWordEval,Equations.proj,pathLookupM,lengthM] at he
    exact he
  · have he := hr.2.1
    change Skolem.modelValid parity s i _ (eval (Skolem.nodeWord (.proj 0)) (push y Fin.elim0))
      (eval (Skolem.nodeParameter (.proj 0)) (push y Fin.elim0)) at he
    rw [Skolem.nodeWordEval,Skolem.nodeParameterEval,Equations.proj] at he
    exact he
  · have he := hr.2.2
    change Skolem.modelValid parity s i _ (eval (Skolem.nodeWord (.proj 0)) (push x Fin.elim0))
      (eval (Skolem.nodeParameter (.proj 0)) (push x Fin.elim0)) at he
    rw [Skolem.nodeWordEval,Skolem.nodeParameterEval,Equations.proj] at he
    exact he

def nodeInvariant (tag : Nat) (z a v : M) : Prop :=
  nodeTagM n d m parity s v=lit tag ∧ nodeParamM n d m parity s v=z ∧ width (nodeWordM n d m parity s v)=a

namespace ModelExpr
variable {n d m parity s}
def tagTerm {k : Nat} (a : ModelExpr parity s k) : ModelExpr parity s k :=
  one Aperture.Code.first a
def paramTerm {k : Nat} (a : ModelExpr parity s k) : ModelExpr parity s k :=
  one Aperture.Code.first (one Aperture.Code.second a)
def wordTerm {k : Nat} (a : ModelExpr parity s k) : ModelExpr parity s k :=
  one Aperture.Code.second (one Aperture.Code.second a)
end ModelExpr

def nodeInvDef (tag : Nat) (z : M) : D (fun xs : Fin 2→M=>nodeInvariant n d m parity s tag z (xs 0) (xs 1)) :=
  let a : E 2 := ModelExpr.arg 0
  let v : E 2 := ModelExpr.arg 1
  ((v.tagTerm.eq (ModelExpr.param (lit tag))).conj
    ((v.paramTerm.eq (ModelExpr.param z)).conj ((ModelExpr.widthTerm parity s v.wordTerm).eq a))).congr
      (fun _=>Iff.rfl)

def branchRoot (j : Nat) (z : M) : M := at1 (Skolem.rootPR (1+j)) z

theorem branchRootInv (j : Nat) (z : M) : nodeInvariant n d m parity s (1+j) z Z (branchRoot n d m parity s j z) := by
  unfold nodeInvariant nodeTagM nodeParamM nodeWordM branchRoot
  rw [Skolem.rootEval,fstPair,sndPair,fstPair,sndPair,widthNil]
  exact ⟨rfl,rfl,rfl⟩

theorem branchNodeInvariant (i : Nat) (j : Fin (layerTests n d i).length) (z a w : M)
    (hw : pathOK parity s (outsideChild n d m parity s i) (outside n d m parity s i)
      (branchRoot n d m parity s j.val z) a w) :
    ∀ b,b≤ₚ a→nodeInvariant n d m parity s (1+j.val) z b (slot b w) := by
  let b : E 1 := ModelExpr.arg 0
  let q := ModelExpr.slotTerm parity s b (ModelExpr.param w)
  have hd : D (fun xs : Fin 1→M=>mLe parity s (xs 0) a→nodeInvariant n d m parity s (1+j.val) z (xs 0) (mSlot parity s (xs 0) w)) := by
    apply ((b.le (ModelExpr.param a)).neg.disj (b.binary q (nodeInvDef n d m parity s _ z))).congr
    intro xs
    change (¬mLe parity s (xs 0) a ∨ nodeInvariant n d m parity s (1+j.val) z (xs 0) (mSlot parity s (xs 0) w)) ↔ _
    constructor
    · intro h hle
      exact h.resolve_left (fun h=>h hle)
    · intro h
      by_cases hle : mLe parity s (xs 0) a
      · exact Or.inr (h hle)
      · exact Or.inl hle
  apply definableInduction parity s (fun b=>b≤ₚ a→nodeInvariant n d m parity s (1+j.val) z b (slot b w)) hd
  · intro _
    rw [hw.2.1]
    exact branchRootInv n d m parity s j.val z
  · intro b ih hb
    have hprev := ih (leTrans (leStep _) hb)
    have hc := hw.2.2.2 b hb
    have h := taggedChild n d m parity s i j _ _ hprev.1 hc.1.1
    refine ⟨h.1,h.2.1.trans hprev.2.1,?_⟩
    rw [h.2.2.1,pathPushWidth parity s,hprev.2.2]

def branchEndpoint (i j : Nat) (z a v : M) : Prop :=
  pathEndpoint parity s (outsideChild n d m parity s i) (outside n d m parity s i) (branchRoot n d m parity s j z) a v

def branchEndpointDef (i j : Nat) (z : M) :
    D (fun xs : Fin 2→M=>branchEndpoint n d m parity s i j z (xs 0) (xs 1)) :=
  pathEndpointDef parity s _ _ (outsideChildDef n d m parity s i) (outsideDef n d m parity s i) _

theorem branchEndpointTotal (i : Nat) (hi : i<m) (j : Nat) (z : M)
    (hroot : outside n d m parity s i (branchRoot n d m parity s j z)) (a : M) :
    ∃ v,branchEndpoint n d m parity s i j z a v :=
  pathEndpointTotal parity s _ _ (outsideChildDef n d m parity s i) (outsideDef n d m parity s i)
    _ hroot (outsideNext n d m parity s i hi) (fun _ _ h=>h.2) a

theorem branchEndpointInvariant (i : Nat) (j : Fin (layerTests n d i).length) (z a v : M)
    (hv : branchEndpoint n d m parity s i j.val z a v) :
    nodeInvariant n d m parity s (1+j.val) z a v := by
  obtain ⟨w,hw,hv⟩:=hv
  rw [←hv]
  exact branchNodeInvariant n d m parity s i j z a w hw a (leR _)

#print axioms outsideNext
#print axioms taggedChild
#print axioms branchEndpointInvariant
#print axioms branchEndpointTotal
end
end ParameterFreeReaders.Buchholz.ID.OpenProgress

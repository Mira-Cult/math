import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressModelTerms
import ParameterFreeReadersCoding.PathWordModel

/-! Canonical finite paths through an arbitrary definable relation in an
actual ordinary-ID Henkin model. The numerical lengths, elements and
word codes may all be nonstandard. -/
set_option autoImplicit false
set_option maxRecDepth 2048
set_option maxHeartbeats 1000000
namespace ParameterFreeReaders.Buchholz.ID.OpenProgress
open PRSource Aperture.Bridge Aperture.Code Aperture.PRA UniformHenkin
open Aperture.PRA.Packed Aperture.PRA.Packed.Rows Aperture.PRA.ParameterFreePathModel
open scoped Aperture.PRA.Packed
noncomputable section
variable {R : Nat→Nat→Prop} {base : Nat→List Nat→Bool} {B : Bank}
variable (parity : GraphParity base) (s : Seed B (thresholdTruth R base 1))
local notation "M" => ModelNumber parity s
local notation "HE" => eqGraphParity (R:=R) parity
local notation "ES" => eqGraphSymbol
local instance instOpsOpenProgressLeastPath : Ops M := modelOps parity s
local instance instModelOpenProgressLeastPath : Model M := modelPRA parity s
local notation "D" => s.Definable ES HE
local notation "E" => ModelExpr parity s

def mLt (x y : M) := x<ₚ y
def mLe (x y : M) := x≤ₚ y
def mSlot (j w : M) := slot j w
def mWidth (w : M) := width w
def mSucc (x : M) := S x
def mZero : M := Z

namespace ModelExpr

/-- Change the semantic value along equality, keeping the literal graph formula. -/
def revalue {n : Nat} (t : E n) (f : (Fin n→M)→M) (he : t.value=f) : E n :=
  ⟨f,t.graph.congr (fun _=>by rw [he])⟩

theorem revalueFormula {n : Nat} (t : E n) (f : (Fin n→M)→M) (he : t.value=f) :
    (revalue parity s t f he).graph.formula = t.graph.formula := rfl

def slotTerm {n : Nat} (j w : E n) : E n :=
  let t := two ND.pathLookupPR w j
  have he : t.value = fun xs=>slot (j.value xs) (w.value xs) := funext (fun _=>pathLookupM _ _)
  revalue parity s t _ he

theorem slotTermValue {n : Nat} (j w : E n) (xs : Fin n→M) :
    (slotTerm parity s j w).value xs=slot (j.value xs) (w.value xs) :=
  rfl

def widthTerm {n : Nat} (w : E n) : E n := one widthCode w

theorem widthTermValue {n : Nat} (w : E n) (xs : Fin n→M) :
    (widthTerm parity s w).value xs=width (w.value xs) := rfl

end ModelExpr

def leastBelowDef (P : M→Prop) (d : D (fun xs : Fin 1→M=>P (xs 0))) :
    D (fun xs : Fin 1→M=>∀ z,z<ₚ xs 0→¬P z) := by
  let j : E 2 := ModelExpr.arg 0
  let n : E 2 := ModelExpr.arg 1
  exact ((j.lt n).neg.disj (j.unary d).neg).all.congr (fun xs=>by
    constructor
    · intro h z hz
      rcases h z with h|h
      · exact False.elim (h hz)
      · exact h
    · intro h z
      by_cases hz : mLt parity s z (xs 0)
      · exact Or.inr (h z hz)
      · exact Or.inl hz)

theorem definableMinimum (P : M→Prop) (d : D (fun xs : Fin 1→M=>P (xs 0)))
    (h : ∃ z,P z) : ∃ z,P z ∧ ∀ y,y<ₚ z→¬P y := by
  by_contra hn
  have hq : ∀ n : M, (∀ z,z<ₚ n→¬P z) := by
    apply definableInduction parity s (fun n=>∀ z,z<ₚ n→¬P z) (leastBelowDef parity s P d)
    · intro z hz
      exact False.elim (noSuccZ z hz)
    · intro n ih z hz
      have hzn : z≤ₚ n := lePred hz
      rcases ltOrEq hzn with hlt|he
      · exact ih z hlt
      · subst z
        intro hp
        exact hn ⟨n,hp,ih⟩
  obtain ⟨z,hz⟩:=h
  exact hq (S z) z (leR _) hz

/-- Least child under the literal numerical order of the model. -/
def leastChild (C : M→M→Prop) (y x : M) : Prop :=
  C y x ∧ ∀ z,z<ₚ y→¬C z x

def leastChildDef (C : M→M→Prop) (d : D (fun xs : Fin 2→M=>C (xs 0) (xs 1))) :
    D (fun xs : Fin 2→M=>leastChild parity s C (xs 0) (xs 1)) := by
  let z : E 3 := ModelExpr.arg 0
  let y : E 3 := ModelExpr.arg 1
  let x : E 3 := ModelExpr.arg 2
  let L := ((z.lt y).neg.disj (z.binary x d).neg).all
  exact (d.conj L).congr (fun xs=>by
    constructor
    · rintro ⟨hc,h⟩
      refine ⟨hc,?_⟩
      intro z hz
      rcases h z with h|h
      · exact False.elim (h hz)
      · exact h
    · rintro ⟨hc,h⟩
      refine ⟨hc,?_⟩
      intro z
      by_cases hz : mLt parity s z (xs 0)
      · exact Or.inr (h z hz)
      · exact Or.inl hz)

theorem leastChildTotal (C : M→M→Prop) (d : D (fun xs : Fin 2→M=>C (xs 0) (xs 1)))
    (x : M) (h : ∃ y,C y x) : ∃ y,leastChild parity s C y x := by
  let a : E 1 := ModelExpr.arg 0
  let b : E 1 := ModelExpr.param x
  exact definableMinimum parity s (fun y=>C y x) ((a.binary b d).congr (fun _=>Iff.rfl)) h

theorem leastChildUnique {C : M→M→Prop} {a b x : M}
    (ha : leastChild parity s C a x) (hb : leastChild parity s C b x) : a=b := by
  rcases leOrLt a b with h|h
  · rcases ltOrEq h with h|h
    · exact False.elim (hb.2 a h ha.1)
    · exact h
  · exact False.elim (ha.2 b h hb.1)

/-- The same packed finite word used by the actual executable path code.
All its entries lie in the domain, and each successive entry is the
least legal child. -/
def pathOK (C : M→M→Prop) (O : M→Prop) (root n w : M) : Prop :=
  width w=S n ∧ slot Z w=root ∧
  (∀ j,j≤ₚ n→O (slot j w)) ∧
  ∀ j,j<ₚ n→leastChild parity s C (slot (S j) w) (slot j w)

def pathOKDef (C : M→M→Prop) (O : M→Prop) (dc : D (fun xs : Fin 2→M=>C (xs 0) (xs 1)))
    (dO : D (fun xs : Fin 1→M=>O (xs 0))) (root : M) :
    D (fun xs : Fin 2→M=>pathOK parity s C O root (xs 0) (xs 1)) := by
  let n : E 2 := ModelExpr.arg 0
  let w : E 2 := ModelExpr.arg 1
  let j' : E 3 := ModelExpr.arg 0
  let n' : E 3 := ModelExpr.arg 1
  let w' : E 3 := ModelExpr.arg 2
  let f := ModelExpr.slotTerm parity s (ModelExpr.param Z) w
  let g := ModelExpr.slotTerm parity s j' w'
  let h := ModelExpr.slotTerm parity s j'.succ w'
  let d1 := ((ModelExpr.widthTerm parity s w).eq n.succ)
  let d2 := f.eq (ModelExpr.param root)
  let d3 := ((j'.le n').neg.disj (g.unary dO)).all
  let d4 := ((j'.lt n').neg.disj (h.binary g (leastChildDef parity s C dc))).all
  apply (d1.conj (d2.conj (d3.conj d4))).congr
  intro xs
  change (mWidth parity s (xs 1)=mSucc parity s (xs 0) ∧ mSlot parity s (mZero parity s) (xs 1)=root ∧
    (∀ j,¬mLe parity s j (xs 0)∨O (mSlot parity s j (xs 1))) ∧
    (∀ j,¬mLt parity s j (xs 0)∨leastChild parity s C (mSlot parity s (mSucc parity s j) (xs 1)) (mSlot parity s j (xs 1)))) ↔ _
  unfold pathOK
  constructor
  · rintro ⟨hw,hr,ho,hc⟩
    refine ⟨hw,hr,?_,?_⟩
    · intro j hj
      exact (ho j).resolve_left (fun h=>h hj)
    · intro j hj
      exact (hc j).resolve_left (fun h=>h hj)
  · rintro ⟨hw,hr,ho,hc⟩
    refine ⟨hw,hr,?_,?_⟩
    · intro j
      by_cases hj : mLe parity s j (xs 0)
      · exact Or.inr (ho j hj)
      · exact Or.inl hj
    · intro j
      by_cases hj : mLt parity s j (xs 0)
      · exact Or.inr (hc j hj)
      · exact Or.inl hj

/-- The existing literal path extension has the exact append-at-end
semantics, including for arbitrary internal word lengths. -/
def pathPush (w y : M) := at2 ND.pathExtendPR w y

theorem pathPushWidth (w y : M) : width (pathPush parity s w y)=S (width w) := by
  unfold pathPush
  rw [pathExtendM,appendWidthM,widthCons,widthNil,addS,addZ]

theorem pathPushOld (w y j : M) (h : j<ₚ width w) :
    slot j (pathPush parity s w y)=slot j w := by
  unfold pathPush
  rw [pathExtendM,appendSlotL h]

theorem pathPushLast (w y : M) : slot (width w) (pathPush parity s w y)=y := by
  unfold pathPush
  rw [pathExtendM,appendSlotR (leR _),subSelf,slotZ]

theorem pathSingleton (C : M→M→Prop) (O : M→Prop) (root : M) (hroot : O root) :
    pathOK parity s C O root Z (at1 ND.pathSingletonPR root) := by
  rw [pathSingletonM]
  refine ⟨by rw [widthCons,widthNil],slotZ _ _,?_,?_⟩
  · intro j hj
    rcases ltOrEq hj with h|h
    · exact False.elim (noSuccZ j h)
    · rw [h,slotZ]
      exact hroot
  · intro j hj
    exact False.elim (noSuccZ j hj)

theorem pathExtend (C : M→M→Prop) (O : M→Prop) (root n w y : M)
    (h : pathOK parity s C O root n w)
    (hy : leastChild parity s C y (slot n w)) (hO : O y) :
    pathOK parity s C O root (S n) (pathPush parity s w y) := by
  obtain ⟨hw,hr,ho,hc⟩:=h
  have hold (j : M) (hj : j≤ₚ n) : slot j (pathPush parity s w y)=slot j w := by
    apply pathPushOld parity s
    rw [hw]
    exact leSucc hj
  have hlast : slot (S n) (pathPush parity s w y)=y := by
    rw [←hw,pathPushLast parity s]
  refine ⟨by rw [pathPushWidth parity s,hw],(hold Z (leZ n)).trans hr,?_,?_⟩
  · intro j hj
    rcases ltOrEq hj with hj|hj
    · rw [hold j (lePred hj)]
      exact ho j (lePred hj)
    · rw [hj,hlast]
      exact hO
  · intro j hj
    have hle : j≤ₚ n := lePred hj
    rcases ltOrEq hle with hlt|he
    · rw [hold _ hlt,hold _ hle]
      exact hc j hlt
    · subst j
      rw [hlast,hold _ (leR _)]
      exact hy

theorem pathExists (C : M→M→Prop) (O : M→Prop) (dc : D (fun xs : Fin 2→M=>C (xs 0) (xs 1)))
    (dO : D (fun xs : Fin 1→M=>O (xs 0))) (root : M) (hroot : O root)
    (next : ∀ x,O x→∃ y,C y x) (domain : ∀ y x,C y x→O y) :
    ∀ n,∃ w,pathOK parity s C O root n w := by
  let p := pathOKDef parity s C O dc dO root
  -- Existential quantification over the internal word code.
  have d : D (fun xs : Fin 1→M=>∃ w,pathOK parity s C O root (xs 0) w) :=
    (p.reindex (Fin.cases 1 (fun _=>0) : Fin 2→Fin 2)).ex.congr (fun _=>Iff.rfl)
  apply definableInduction parity s (fun n=>∃ w,pathOK parity s C O root n w) d
  · exact ⟨_,pathSingleton parity s C O root hroot⟩
  · intro n hn
    obtain ⟨w,hw⟩:=hn
    have hO := hw.2.2.1 n (leR _)
    obtain ⟨y,hy⟩:=leastChildTotal parity s C dc (slot n w) (next _ hO)
    exact ⟨_,pathExtend parity s C O root n w y hw hy (domain y _ hy.1)⟩

/-- Two internally finite canonical paths agree wherever both are
defined, even if their lengths are nonstandard and unequal. -/
theorem pathCoherent (C : M→M→Prop) (O : M→Prop) (root n m w v : M)
    (hw : pathOK parity s C O root n w) (hv : pathOK parity s C O root m v) :
    ∀ j,j≤ₚ n→j≤ₚ m→slot j w=slot j v := by
  let j : E 1 := ModelExpr.arg 0
  let a := ModelExpr.slotTerm parity s j (ModelExpr.param w)
  let b := ModelExpr.slotTerm parity s j (ModelExpr.param v)
  have d : D (fun xs : Fin 1→M=>mLe parity s (xs 0) n→mLe parity s (xs 0) m→
      mSlot parity s (xs 0) w=mSlot parity s (xs 0) v) := by
    apply ((j.le (ModelExpr.param n)).neg.disj ((j.le (ModelExpr.param m)).neg.disj (a.eq b))).congr
    intro xs
    change (¬mLe parity s (xs 0) n ∨ ¬mLe parity s (xs 0) m ∨
      mSlot parity s (xs 0) w=mSlot parity s (xs 0) v) ↔ _
    constructor
    · intro h hn hm
      exact (h.resolve_left (fun h=>h hn)).resolve_left (fun h=>h hm)
    · intro h
      by_cases hn : mLe parity s (xs 0) n
      · by_cases hm : mLe parity s (xs 0) m
        · exact Or.inr (Or.inr (h hn hm))
        · exact Or.inr (Or.inl hm)
      · exact Or.inl hn
  apply definableInduction parity s (fun j=>j≤ₚ n→j≤ₚ m→slot j w=slot j v) d
  · intro _ _
    exact hw.2.1.trans hv.2.1.symm
  · intro j ih hn hm
    have eq := ih (leTrans (leStep _) hn) (leTrans (leStep _) hm)
    have a := hw.2.2.2 j hn
    have b := hv.2.2.2 j hm
    rw [eq] at a
    exact leastChildUnique parity s a b

def pathEndpoint (C : M→M→Prop) (O : M→Prop) (root n z : M) : Prop :=
  ∃ w,pathOK parity s C O root n w ∧ slot n w=z

def pathEndpointDef (C : M→M→Prop) (O : M→Prop) (dc : D (fun xs : Fin 2→M=>C (xs 0) (xs 1)))
    (dO : D (fun xs : Fin 1→M=>O (xs 0))) (root : M) :
    D (fun xs : Fin 2→M=>pathEndpoint parity s C O root (xs 0) (xs 1)) := by
  let w : E 3 := ModelExpr.arg 0
  let n : E 3 := ModelExpr.arg 1
  let z : E 3 := ModelExpr.arg 2
  let p := (pathOKDef parity s C O dc dO root).reindex (Fin.cases 1 (fun _=>0) : Fin 2→Fin 3)
  exact (p.conj ((ModelExpr.slotTerm parity s n w).eq z)).ex.congr (fun _=>Iff.rfl)

theorem pathEndpointTotal (C : M→M→Prop) (O : M→Prop) (dc : D (fun xs : Fin 2→M=>C (xs 0) (xs 1)))
    (dO : D (fun xs : Fin 1→M=>O (xs 0))) (root : M) (hroot : O root)
    (next : ∀ x,O x→∃ y,C y x) (domain : ∀ y x,C y x→O y) (n : M) :
    ∃ z,pathEndpoint parity s C O root n z := by
  obtain ⟨w,hw⟩ := pathExists parity s C O dc dO root hroot next domain n
  exact ⟨slot n w,w,hw,rfl⟩

theorem pathEndpointUnique {C : M→M→Prop} {O : M→Prop} {root n a b : M}
    (ha : pathEndpoint parity s C O root n a) (hb : pathEndpoint parity s C O root n b) : a=b := by
  obtain ⟨w,hw,ha⟩ := ha
  obtain ⟨v,hv,hb⟩ := hb
  rw [←ha,←hb]
  exact pathCoherent parity s C O root n n w v hw hv n (leR _) (leR _)

theorem pathEndpointRoot {C : M→M→Prop} {O : M→Prop} {root a : M}
    (ha : pathEndpoint parity s C O root Z a) : a=root := by
  obtain ⟨w,hw,ha⟩:=ha
  exact ha.symm.trans hw.2.1

theorem pathEndpointDomain {C : M→M→Prop} {O : M→Prop} {root n a : M}
    (ha : pathEndpoint parity s C O root n a) : O a := by
  obtain ⟨w,hw,ha⟩:=ha
  rw [←ha]
  exact hw.2.2.1 n (leR _)

theorem pathEndpointNext {C : M→M→Prop} {O : M→Prop} {root n a b : M}
    (ha : pathEndpoint parity s C O root n a) (hb : pathEndpoint parity s C O root (S n) b) :
    leastChild parity s C b a := by
  obtain ⟨w,hw,ha⟩:=ha
  obtain ⟨v,hv,hb⟩:=hb
  have e := pathCoherent parity s C O root n (S n) w v hw hv n (leR _) (leStep _)
  have hc := hv.2.2.2 n (leR (S n))
  rw [←e,ha,hb] at hc
  exact hc

#print axioms pathExists
#print axioms pathCoherent
#print axioms pathEndpointDef
#print axioms pathEndpointNext
#print axioms definableMinimum
#print axioms pathOKDef
end
end ParameterFreeReaders.Buchholz.ID.OpenProgress

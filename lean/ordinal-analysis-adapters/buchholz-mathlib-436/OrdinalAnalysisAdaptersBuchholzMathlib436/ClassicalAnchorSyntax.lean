import CollapsingOrdinals.Marker
import OrdinalAnalysisAdaptersBuchholzMathlib436.GoodsteinA4Map
set_option autoImplicit false
namespace OrdinalAnalysis.ClassicalAnchors
open ClassicalPolynomial HereditaryGoodstein

/-- Numeric traces for the actual four finite-support operators. A support
slot is the position in the increasing finite support of the generated node. -/
inductive Trace
  | poly (l : RawLabel Nat)
  | separator
  | good (t : Tree Nat)
  deriving Repr

def Trace.weight : Trace→Nat
  | .poly l=>l.tag
  | .separator=>7
  | .good _=>8

def Trace.indices : Trace→List Nat
  | .poly l=>l.support
  | .separator=>[]
  | .good t=>support t

/-- Literal lex comparison of hereditary exponent/coefficient words. -/
def treeCmp (cross : Nat→Nat→Ordering) : Tree Nat→Tree Nat→Ordering
  | .nil,.nil=>.eq
  | .nil,.cons ..=>.lt
  | .cons ..,.nil=>.gt
  | .cons a x t,.cons b y u=>
    match treeCmp cross a b with
    | .eq=>match cross x y with
      | .eq=>treeCmp cross t u
      | c=>c
    | c=>c

def treeCheck : Tree Nat→Bool
  | .nil=>true
  | .cons a _ t=>treeCheck a && treeCheck t &&
    match t with
    | .nil=>true
    | .cons b _ _=>treeCmp StagedBH.natCmp b a == .lt

def Trace.shapeCheck : Trace→Bool
  | .good t=>treeCheck t
  | _=>true

def Trace.coverage (a : Trace) (n : Nat) : Bool :=
  a.indices.all (fun i=>i<n) && (List.range n).all (fun i=>a.indices.contains i)
def Trace.legal (g : Nat) (a : Trace) (n : Nat) : Bool :=
  decide (a.weight≤g) && a.shapeCheck && a.coverage n

def polyCmp (cross : Nat→Nat→Ordering) : RawLabel Nat→RawLabel Nat→Ordering
  | .unaryU x,.unaryU y | .unaryV x,.unaryV y=>cross x y
  | .pair a b,.pair c d | .vpair a b,.vpair c d=>
    match cross a c with
    | .eq=>cross b d
    | e=>e
  | a,b=>StagedBH.natCmp a.tag b.tag

def Trace.cmp (a b : Trace) (cross : Nat→Nat→Ordering) : Ordering :=
  match a,b with
  | .poly l,.poly m=>polyCmp cross l m
  | .good t,.good u=>treeCmp cross t u
  | _,_=>StagedBH.natCmp a.weight b.weight

def config : SingleBH.Config Trace where
  weight := Trace.weight
  legal := Trace.legal
  cmp := Trace.cmp
  atCut := by
    intro g h a n hw hv
    simp only [Trace.legal,Bool.and_eq_true,decide_eq_true_eq] at hv ⊢
    exact ⟨⟨hw,hv.1.2⟩,hv.2⟩

def markerOmega : config.Marker 2 where
  label := .poly .mω
  freshWeight := rfl
  admitted := by intro g h; simp [config,Trace.legal,Trace.weight,RawLabel.tag,Trace.shapeCheck,Trace.coverage,Trace.indices,RawLabel.support,h]
  self := by intro c;rfl
  only := by
    intro g l ar h hw
    cases l with
    | separator=>simp [config,Trace.weight] at hw
    | good=>simp [config,Trace.weight] at hw
    | poly l=>
      cases l <;> simp [config,Trace.weight,RawLabel.tag] at hw
      simp [config,Trace.legal,Trace.coverage,Trace.indices,RawLabel.support,Trace.shapeCheck] at h
      refine ⟨rfl,?_⟩
      cases ar with
      | zero=>rfl
      | succ a=>simp at h;have bad:=h.2 0;omega

def markerEpsilon : config.Marker 4 where
  label := .poly .mε
  freshWeight := rfl
  admitted := by intro g h; simp [config,Trace.legal,Trace.weight,RawLabel.tag,Trace.shapeCheck,Trace.coverage,Trace.indices,RawLabel.support,h]
  self := by intro c;rfl
  only := by
    intro g l ar h hw
    cases l with
    | separator=>simp [config,Trace.weight] at hw
    | good=>simp [config,Trace.weight] at hw
    | poly l=>
      cases l <;> simp [config,Trace.weight,RawLabel.tag] at hw
      simp [config,Trace.legal,Trace.coverage,Trace.indices,RawLabel.support,Trace.shapeCheck] at h
      refine ⟨rfl,?_⟩
      cases ar with
      | zero=>rfl
      | succ a=>simp at h;have bad:=h.2 0;omega

def markerGamma : config.Marker 6 where
  label := .separator
  freshWeight := rfl
  admitted := by intro g h; simp [config,Trace.legal,Trace.weight,Trace.shapeCheck,Trace.coverage,Trace.indices,h]
  self := by intro c;rfl
  only := by
    intro g l ar h hw
    cases l with
    | good=>simp [config,Trace.weight] at hw
    | poly l=>cases l <;> simp [config,Trace.weight,RawLabel.tag] at hw
    | separator=>
      simp [config,Trace.legal,Trace.coverage,Trace.indices,Trace.shapeCheck] at h
      refine ⟨rfl,?_⟩
      cases ar with
      | zero=>rfl
      | succ a=>simp at h;have bad:=h.2 0;omega

/-- No extraneous ω constant block: all terms are actual collapsed labels. -/
def noOmega : StagedBH.Term Trace→Prop
  | .omega _ _=>False
  | .psi _ _ xs=>listNoOmega xs
where
  listNoOmega : List (StagedBH.Term Trace)→Prop
    | []=>True
    | t::ts=>noOmega t ∧ listNoOmega ts

def Valid (cut : Nat) (t : StagedBH.Term Trace) : Prop := config.valid cut t=true ∧ noOmega t

theorem boundedOfValid (g : Nat) (t : StagedBH.Term Trace) (h : config.valid g t=true) :
    config.bounded g t := by
  have aux : ∀ k (t : StagedBH.Term Trace),t.size≤k→config.valid g t=true→config.bounded g t := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih=>
      intro t hk ht
      cases t with
      | omega=>trivial
      | psi stage a xs=>
        have st:=config.validStage ht
        change stage=0 at st
        subst stage
        have hv:=ht
        simp only [SingleBH.Config.valid,StagedBH.Term.stage,beq_self_eq_true,Bool.true_and] at hv
        rw [StagedBH.psiLegalEquation] at hv
        have hb : a.weight≤g := by
          simp only [Bool.and_eq_true] at hv
          have hh:=hv.1.1
          change a.legal g xs.length = true at hh
          simp only [Trace.legal,Bool.and_eq_true,decide_eq_true_eq] at hh
          exact hh.1.1
        rw [config.boundedPsi]
        refine ⟨hb,?_⟩
        intro x hx
        have hs:=StagedBH.Term.supportSmaller (.psi 0 a xs) x hx
        exact ih _ (by omega) x (Nat.le_refl _) (config.validSupport ht hx)
  exact aux _ _ (Nat.le_refl _) h

theorem validCutIff {g n : Nat} {t : StagedBH.Term Trace} (h : Valid g t) :
    Valid n t ↔ config.bounded n t := by
  constructor
  · intro ht;exact boundedOfValid n t ht.1
  · intro ht;exact ⟨config.gradeAtCut t g n ht h.1,h.2⟩

abbrev cut1 := 2
abbrev cut2 := 4
abbrev cut3 := 6
abbrev cut4 := 8

theorem markerOmegaBefore {g : Nat} {t : StagedBH.Term Trace} (hg : 3≤g) (ht : Valid g t) :
    config.compare t (SingleBH.Config.markerTerm markerOmega.label)=.lt ↔ Valid cut1 t :=
  (config.markerPredecessor markerOmega g t ht.1 hg).trans (validCutIff ht).symm
theorem markerEpsilonBefore {g : Nat} {t : StagedBH.Term Trace} (hg : 5≤g) (ht : Valid g t) :
    config.compare t (SingleBH.Config.markerTerm markerEpsilon.label)=.lt ↔ Valid cut2 t :=
  (config.markerPredecessor markerEpsilon g t ht.1 hg).trans (validCutIff ht).symm
theorem markerGammaBefore {g : Nat} {t : StagedBH.Term Trace} (hg : 7≤g) (ht : Valid g t) :
    config.compare t (SingleBH.Config.markerTerm markerGamma.label)=.lt ↔ Valid cut3 t :=
  (config.markerPredecessor markerGamma g t ht.1 hg).trans (validCutIff ht).symm

#print axioms markerOmegaBefore
#print axioms markerEpsilonBefore
#print axioms markerGammaBefore
end OrdinalAnalysis.ClassicalAnchors

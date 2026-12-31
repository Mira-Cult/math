import ParameterFreeReadersCoding.TaggedBadLogic
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open PRSource (GraphParity graphBody)
open _root_.ParameterFreeReaders.Buchholz.ID.ND (relAt relationPersistent)
open _root_.ParameterFreeReaders.Buchholz.ID.Candidates.ND (Derives hyp andIntro andLeft andRight existsIntro existsElim)
variable {B : Bank} {truth : Nat→List Nat→Bool}

theorem sourceAtRename (F : Formula) (v : NTerm) (r : Nat→Nat) :
    (F.at v).rename r=(F.rename (renLift r)).at (v.rename r) := by
  rw [Formula.rename_as_subst,Formula.at_subst,←NTerm.rename_as_subst,Formula.rename_as_subst]
  have h : subLift (NTerm.var ∘ r)=NTerm.var ∘ renLift r := by funext n; cases n <;> rfl
  rw [h]

theorem persistentChildRename (R F : Formula) (hR : ∀ n∈R.free,n<2) (z : NTerm) (r : Nat→Nat) :
    (persistentChild R F z).rename r=persistentChild R (F.rename (renLift r)) (z.rename r) := by
  simp only [persistentChild,Formula.rename,relAtRename _ hR]
  cases z <;> rfl

theorem relAtGroupEdge (eq : Nat) (cs : List (Nat×Formula)) (hS : EdgeScope cs)
    (a b : NTerm) : relAt (groupEdge eq cs (.var 0) (.var 1)) a b=groupEdge eq cs a b := by
  unfold relAt
  rw [groupEdgeSubst _ _ hS]
  rfl

noncomputable def groupEdgeIntro {Γ : Sequent} (eq : Nat) (cs : List (Nat×Formula))
    (i : Nat) (R : Formula) (hR : ∀ n∈R.free,n<2) (hm : (i,R)∈cs)
    (a b x y : NTerm) (h1 : Derives B truth Γ (tagGraph i y a))
    (h2 : Derives B truth Γ (tagGraph i x b)) (h3 : Derives B truth Γ (relAt R y x)) :
    Derives B truth Γ (groupEdge eq cs a b) := by
  apply finiteDisjIntro _ _ (tagEdge i R a b) (List.mem_map.mpr ⟨(i,R),hm,rfl⟩)
  exact tagEdgeIntro i R hR a b x y h1 h2 h3

/-- A genuine old bad child produces a tagged bad child in its
group, via the actual PR pairing graph, with no arbitrary new edge. -/
noncomputable def groupChildIntro (parity : GraphParity truth) (eq : Nat)
    (cs : List (Nat×Formula)) (hS : EdgeScope cs) (i : Nat) (R F : Formula)
    (hR : ∀ n∈R.free,n<2) (hm : (i,R)∈cs) (z x y : NTerm) :
    Derives B truth [tagGraph i x z,relAt R y x,F.at y]
      (persistentChild (groupEdge eq cs (.var 0) (.var 1)) (taggedBadTemplate i F) z) := by
  apply withGraph parity tagPairPR [.num i,y] rfl
  rw [persistentChildRename _ _ (groupEdgeScope eq cs hS),←Formula.shiftParams,taggedBadShift]
  simp only [List.map_cons,List.map_nil,tagGraphRename,relAtRename _ hR,sourceAtRename]
  let Y:=y.rename Nat.succ
  let X:=x.rename Nat.succ
  let Z:=z.rename Nat.succ
  let G:=tagGraph i Y (.var 0)
  let Γ:=[G,tagGraph i X Z,relAt R Y X,F.shiftParams.at Y]
  change Derives B truth Γ (persistentChild (groupEdge eq cs (.var 0) (.var 1))
      (taggedBadTemplate i F.shiftParams) Z)
  unfold persistentChild
  apply existsIntro (.var 0)
  have he : ((Formula.conj (relAt (groupEdge eq cs (.var 0) (.var 1)) (.var 0) (Z.rename Nat.succ))
      (taggedBadTemplate i F.shiftParams))).at (.var 0)=
      .conj (groupEdge eq cs (.var 0) Z) (taggedBad i F.shiftParams (.var 0)) := by
    simp only [Formula.at,Formula.subst,relAtSubst _ (groupEdgeScope eq cs hS)]
    have hZ : (Z.rename Nat.succ).subst (argSub (.var 0))=Z := by rw [NTerm.rename_subst];exact NTerm.subst_var _
    rw [hZ,show (NTerm.var 0).subst (argSub (.var 0))=.var 0 from rfl,relAtGroupEdge _ _ hS]
    rw [←Formula.at,taggedBadTemplateAt]
  rw [he]
  apply andIntro
  · exact groupEdgeIntro eq cs i R hR hm (.var 0) Z X Y (hyp List.mem_cons_self)
      (hyp (by simp [Γ])) (hyp (by simp [Γ]))
  · exact taggedBadIntro i F.shiftParams (.var 0) Y (hyp List.mem_cons_self) (hyp (by simp [Γ]))

#print axioms groupChildIntro
end ParameterFreeReaders.Buchholz.ID.Candidates

import NativeTySub
namespace NativeLongAsk.FinitePlan.Numeric
open Aperture.PRA Aperture.Bridge Aperture.Code
variable {X : Type} [Ops X] [Aperture.PRA.Model X]

def tmTySubVarCase : LCase := RC (matching 4 0++[.eq (.left aL) (.left bL)]) []
def tmTySubLamCase : LCase := RC (matching 4 1) [tySu sL (.left aL) (.left bL) dL,tmTySu sL (.right aL) (.right bL) dL]
def tmTySubAppCase : LCase := RC (matching 4 2) [tmTySu sL (.left aL) (.left bL) dL,tmTySu sL (.right aL) (.right bL) dL]
def tmTySubGenCase : LCase := RC (matching 4 3++[.eq (.left aL) (.left bL)]) [tmTySu sL (.right aL) (.right bL) (nextL dL)]
def tmTySubSpecCase : LCase := RC (matching 4 4) [tmTySu sL (.left aL) (.left bL) dL,tySu sL (.right aL) (.right bL) dL]
def tmTySubAskCase : LCase := RC (matching 4 5) [tmTySu sL (.left aL) (.left bL) dL]

theorem tmTySubVarGuard (i s d : X) :
    ∀ g ∈ tmTySubVarCase.guards, LG.holdsModel (task8 4 (varN i) (varN i) s d Z Z Z) g := by
  intro g hg
  simp [tmTySubVarCase,RC,matching] at hg
  rcases hg with rfl|rfl|rfl|rfl
  all_goals task8_guards
  all_goals first | rfl | exact varTag _

theorem tmTySubLamGuard (a b a' b' s d : X) :
    let w := task8 4 (ctor2 a b 1) (ctor2 a' b' 1) s d Z Z Z
    (∀ g ∈ tmTySubLamCase.guards, LG.holdsModel w g) ∧
      (∀ es ∈ tmTySubLamCase.children, packN (es.map (fun t => at1 t.compile w)) = task8 1 a a' s d Z Z Z ∨
        packN (es.map (fun t => at1 t.compile w)) = task8 4 b b' s d Z Z Z) := by
  dsimp only
  refine ⟨?_,?_⟩
  · intro g hg
    simp [tmTySubLamCase,matching,RC] at hg
    rcases hg with rfl|rfl|rfl
    all_goals task8_guards
    all_goals first | rfl | exact ctor2Tag _ _ _
  · intro es he
    simp [tmTySubLamCase,RC] at he
    rcases he with rfl|rfl
    · left
      simp only [tySu,mk,List.map_cons,List.map_nil]
      task8_guards
      rw [ctor2Left,ctor2Left]; rfl
    · right
      simp only [tmTySu,mk,List.map_cons,List.map_nil]
      task8_guards
      rw [ctor2Right,ctor2Right]; rfl

theorem tmTySubAppGuard (a b a' b' s d : X) :
    let w := task8 4 (ctor2 a b 2) (ctor2 a' b' 2) s d Z Z Z
    (∀ g ∈ tmTySubAppCase.guards, LG.holdsModel w g) ∧
      (∀ es ∈ tmTySubAppCase.children, packN (es.map (fun t => at1 t.compile w)) =
        task8 4 a a' s d Z Z Z ∨ packN (es.map (fun t => at1 t.compile w)) = task8 4 b b' s d Z Z Z) := by
  dsimp only
  refine ⟨?_,?_⟩
  · intro g hg
    simp [tmTySubAppCase,matching,RC] at hg
    rcases hg with rfl|rfl|rfl
    all_goals task8_guards
    all_goals first | rfl | exact ctor2Tag _ _ _
  · intro es he
    simp [tmTySubAppCase,RC] at he
    rcases he with rfl|rfl
    · left
      simp only [tmTySu,mk,List.map_cons,List.map_nil]
      task8_guards
      rw [ctor2Left,ctor2Left]; rfl
    · right
      simp only [tmTySu,mk,List.map_cons,List.map_nil]
      task8_guards
      rw [ctor2Right,ctor2Right]; rfl

theorem tmTySubGenGuard (a b b' s d : X) :
    let w := task8 4 (ctor2 a b 3) (ctor2 a b' 3) s d Z Z Z
    (∀ g ∈ tmTySubGenCase.guards, LG.holdsModel w g) ∧
      (∀ es ∈ tmTySubGenCase.children, packN (es.map (fun t => at1 t.compile w)) =
        task8 4 b b' s (S d) Z Z Z) := by
  dsimp only
  refine ⟨?_,?_⟩
  · intro g hg
    simp [tmTySubGenCase,matching,RC] at hg
    rcases hg with rfl|rfl|rfl|rfl
    all_goals task8_guards
    all_goals first | rfl | exact ctor2Tag _ _ _ | rw [ctor2Left,ctor2Left]
  · intro es he
    simp [tmTySubGenCase,RC] at he
    subst es
    simp only [tmTySu,mk,List.map_cons,List.map_nil]
    task8_guards
    rw [ctor2Right,ctor2Right,show (lit 1:X)=S Z from rfl,addS,addZ]; rfl

theorem tmTySubSpecGuard (a b a' b' s d : X) :
    let w := task8 4 (ctor2 a b 4) (ctor2 a' b' 4) s d Z Z Z
    (∀ g ∈ tmTySubSpecCase.guards, LG.holdsModel w g) ∧
      (∀ es ∈ tmTySubSpecCase.children, packN (es.map (fun t => at1 t.compile w)) =
        task8 4 a a' s d Z Z Z ∨ packN (es.map (fun t => at1 t.compile w)) = task8 1 b b' s d Z Z Z) := by
  dsimp only
  refine ⟨?_,?_⟩
  · intro g hg
    simp [tmTySubSpecCase,matching,RC] at hg
    rcases hg with rfl|rfl|rfl
    all_goals task8_guards
    all_goals first | rfl | exact ctor2Tag _ _ _
  · intro es he
    simp [tmTySubSpecCase,RC] at he
    rcases he with rfl|rfl
    · left
      simp only [tmTySu,mk,List.map_cons,List.map_nil]
      task8_guards
      rw [ctor2Left,ctor2Left]; rfl
    · right
      simp only [tySu,mk,List.map_cons,List.map_nil]
      task8_guards
      rw [ctor2Right,ctor2Right]; rfl

theorem tmTySubAskGuard (a a' s d : X) :
    let w := task8 4 (askN a) (askN a') s d Z Z Z
    (∀ g ∈ tmTySubAskCase.guards, LG.holdsModel w g) ∧
      (∀ es ∈ tmTySubAskCase.children, packN (es.map (fun t => at1 t.compile w)) =
        task8 4 a a' s d Z Z Z) := by
  dsimp only
  refine ⟨?_,?_⟩
  · intro g hg
    simp [tmTySubAskCase,matching,RC] at hg
    rcases hg with rfl|rfl|rfl
    all_goals task8_guards
    all_goals first | rfl | exact (askShape _).1
  · intro es he
    simp [tmTySubAskCase,RC] at he
    subst es
    simp only [tmTySu,mk,List.map_cons,List.map_nil]
    task8_guards
    rw [(askShape a).2,(askShape a').2]; rfl

end NativeLongAsk.FinitePlan.Numeric

namespace NativeLongAsk.FinitePlan.Numeric
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.Bridge Aperture.Code Aperture.Formula
noncomputable section
variable {B : Base}

def TmTySubN (s a b d : Q B) := TaskValid (task8 4 a b s d Aperture.PRA.Z Aperture.PRA.Z Aperture.PRA.Z)

theorem witnessTmTySub {Y : Type} {a : Y → Assign.Map} {s f g d : Y → Q B}
    (rich : Rich a) (ts : Term a s) (tf : Term a f) (tg : Term a g) (td : Term a d) :
    Form B.table a (fun y => TmTySubN (s y) (f y) (g y) (d y)) :=
  witnessTaskValid rich (termTask8 4 rich tf tg ts td (Term.fixed rich Aperture.PRA.Z)
    (Term.fixed rich Aperture.PRA.Z) (Term.fixed rich Aperture.PRA.Z))

theorem tmTySubVar (s i d : Q B) : TmTySubN s (varN i) (varN i) d := by
  refine taskRule _ tmTySubVarCase (groupCase 4 (by simp) _ (by simp [tmTySubVarCase,relGroup,tmTySubCases])) (tmTySubVarGuard _ _ _) ?_
  intro es he; simp [tmTySubVarCase,RC] at he

theorem tmTySubLam (s a b a' b' d : Q B) (ha : TySubN s a a' d) (hb : TmTySubN s b b' d) :
    TmTySubN s (ctor2 a b 1) (ctor2 a' b' 1) d := by
  obtain ⟨hg,hc⟩ := tmTySubLamGuard a b a' b' s d
  refine taskRule _ tmTySubLamCase (groupCase 4 (by simp) _ (by simp [tmTySubLamCase,relGroup,tmTySubCases])) hg ?_
  intro es he
  unfold childN
  rcases hc es he with eq|eq <;> rw [eq]
  · exact ha
  · exact hb

theorem tmTySubApp (s a b a' b' d : Q B) (ha : TmTySubN s a a' d) (hb : TmTySubN s b b' d) :
    TmTySubN s (ctor2 a b 2) (ctor2 a' b' 2) d := by
  obtain ⟨hg,hc⟩ := tmTySubAppGuard a b a' b' s d
  refine taskRule _ tmTySubAppCase (groupCase 4 (by simp) _ (by simp [tmTySubAppCase,relGroup,tmTySubCases])) hg ?_
  intro es he
  unfold childN
  rcases hc es he with eq|eq <;> rw [eq]
  · exact ha
  · exact hb

theorem tmTySubGen (s a b b' d : Q B) (hb : TmTySubN s b b' (Numerics.S d)) :
    TmTySubN s (ctor2 a b 3) (ctor2 a b' 3) d := by
  obtain ⟨hg,hc⟩ := tmTySubGenGuard a b b' s d
  refine taskRule _ tmTySubGenCase (groupCase 4 (by simp) _ (by simp [tmTySubGenCase,relGroup,tmTySubCases])) hg ?_
  intro es he
  unfold childN; rw [hc es he,praSucc]; exact hb

theorem tmTySubSpec (s a b a' b' d : Q B) (ha : TmTySubN s a a' d) (hb : TySubN s b b' d) :
    TmTySubN s (ctor2 a b 4) (ctor2 a' b' 4) d := by
  obtain ⟨hg,hc⟩ := tmTySubSpecGuard a b a' b' s d
  refine taskRule _ tmTySubSpecCase (groupCase 4 (by simp) _ (by simp [tmTySubSpecCase,relGroup,tmTySubCases])) hg ?_
  intro es he
  unfold childN
  rcases hc es he with eq|eq <;> rw [eq]
  · exact ha
  · exact hb

theorem tmTySubAsk (s a a' d : Q B) (ha : TmTySubN s a a' d) :
    TmTySubN s (askN a) (askN a') d := by
  obtain ⟨hg,hc⟩ := tmTySubAskGuard a a' s d
  refine taskRule _ tmTySubAskCase (groupCase 4 (by simp) _ (by simp [tmTySubAskCase,relGroup,tmTySubCases])) hg ?_
  intro es he
  unfold childN; rw [hc es he]; exact ha

theorem tmTySubTotal (s a : Q B) (hs : Canon .ty s) (ha : Canon .term a) (d : Q B) :
    ∃ b, Canon .term b ∧ TmTySubN s a b d := by
  let P (a : Q B) := Canon .term a → ∀ d : Q B, ∃ b, Canon .term b ∧ TmTySubN s a b d
  have hP : Predicate B P := by
    apply Form.arr
    · exact witnessCanon (root.next _) .term (Term.here B _)
    · apply allQ
      apply someQ
      apply Form.conj
      · exact witnessCanon (((root.next _).next _).next _) .term (Term.here B _)
      · exact witnessTmTySub (((root.next _).next _).next _) (Term.fixed (((root.next _).next _).next _) s)
          ((Term.here B base).old.old) (Term.here B _) ((Term.here B (ext .nat base)).old)
  have H : ∀ a, P a := by
    apply strongQ hP
    intro a ih ha d
    rcases canonTermShape a ha with ⟨i,h⟩|⟨x,y,hx,hy,h⟩|⟨x,y,hx,hy,h⟩|⟨x,y,hx,hy,h⟩|⟨x,y,hx,hy,h⟩|⟨x,hx,h⟩
    · have eq : a = varN i := by
        rw [h]; unfold varN; rw [show (dbl (Aperture.PRA.Z:Q B))=Aperture.PRA.Z from by unfold dbl; rw [Aperture.PRA.addZ]]
      rw [eq]
      exact ⟨varN i,canonTermVar _,tmTySubVar _ _ _⟩
    · change a = ctor2 x y 1 at h
      subst a
      have h2 := (ctor2ChildrenLess x y 1).2
      obtain ⟨u,hu,hu'⟩ := tySubTotal s x hs hx d
      obtain ⟨v,hv,hv'⟩ := ih y ((praLtBridge _ _).mp h2) hy d
      exact ⟨ctor2 u v 1,canonTermLam _ _ hu hv,tmTySubLam _ _ _ _ _ _ hu' hv'⟩
    · change a = ctor2 x y 2 at h
      subst a
      obtain ⟨h1,h2⟩ := ctor2ChildrenLess x y 2
      obtain ⟨u,hu,hu'⟩ := ih x ((praLtBridge _ _).mp h1) hx d
      obtain ⟨v,hv,hv'⟩ := ih y ((praLtBridge _ _).mp h2) hy d
      exact ⟨ctor2 u v 2,canonTermApp _ _ hu hv,tmTySubApp _ _ _ _ _ _ hu' hv'⟩
    · change a = ctor2 x y 3 at h
      subst a
      have h2 := (ctor2ChildrenLess x y 3).2
      obtain ⟨b,hb,hb'⟩ := ih y ((praLtBridge _ _).mp h2) hy (Numerics.S d)
      exact ⟨ctor2 x b 3,canonTermGen _ _ hx hb,tmTySubGen _ _ _ _ _ hb'⟩
    · change a = ctor2 x y 4 at h
      subst a
      have h1 := (ctor2ChildrenLess x y 4).1
      obtain ⟨u,hu,hu'⟩ := ih x ((praLtBridge _ _).mp h1) hx d
      obtain ⟨v,hv,hv'⟩ := tySubTotal s y hs hy d
      exact ⟨ctor2 u v 4,canonTermSpec _ _ hu hv,tmTySubSpec _ _ _ _ _ _ hu' hv'⟩
    · change a = askN x at h
      subst a
      have ho : parity (askN x) ≠ Aperture.PRA.Z := by unfold askN; rw [forkN_eq,parityOdd]; exact Aperture.PRA.Equations.nz _
      have h1 := (oddChildrenLess _ ho).1
      rw [(askShape x).2] at h1
      obtain ⟨u,hu,hu'⟩ := ih x ((praLtBridge _ _).mp h1) hx d
      exact ⟨askN u,canonTermAsk _ hu,tmTySubAsk _ _ _ _ hu'⟩
  exact H a ha d

#print axioms tmTySubTotal
end
end NativeLongAsk.FinitePlan.Numeric

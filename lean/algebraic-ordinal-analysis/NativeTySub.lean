import NativeCanonicalAsk
namespace NativeLongAsk.FinitePlan.Numeric
open Aperture.PRA Aperture.Bridge Aperture.Code
variable {X : Type} [Ops X] [Aperture.PRA.Model X]

def tySubLessCase : LCase := RC ([opEq 1,tagEq aL 0,.lt (.half (.left aL)) dL]++atVar bL (.half (.left aL))) []
def tySubEqCase : LCase := RC [opEq 1,tagEq aL 0,.eq (.half (.left aL)) dL] [tySh sL bL zeroL dL]
def tySubGreaterCase : LCase := RC ([opEq 1,tagEq aL 0,.lt dL (.half (.left aL))]++atVar bL (.pred (.half (.left aL)))) []
def tySubBinaryCase (k : Nat) : LCase := RC (matching 1 k) [tySu sL (.left aL) (.left bL) dL,tySu sL (.right aL) (.right bL) dL]
def tySubBinderCase (k : Nat) : LCase := RC (matching 1 k++[.eq (.left aL) (.left bL)]) [tySu sL (.right aL) (.right bL) (nextL dL)]

theorem tySubLessGuard (i d s : X) (hi : i <ₚ d) :
    ∀ g ∈ tySubLessCase.guards, LG.holdsModel (task8 1 (varN i) (varN i) s d Z Z Z) g := by
  intro g hg
  simp [tySubLessCase,RC,atVar] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl
  all_goals task8_guards
  all_goals first | rfl | exact varTag _ | rw [varIndex]; exact hi | rw [varIndex]

theorem tySubEqGuard (b d s : X) :
    let w := task8 1 (varN d) b s d Z Z Z
    (∀ g ∈ tySubEqCase.guards, LG.holdsModel w g) ∧
      (∀ es ∈ tySubEqCase.children, packN (es.map (fun t => at1 t.compile w)) =
        task8 0 s b Z Z d Z Z) := by
  dsimp only
  refine ⟨?_,?_⟩
  · intro g hg
    simp [tySubEqCase,RC] at hg
    rcases hg with rfl|rfl|rfl
    all_goals task8_guards
    all_goals first | rfl | exact varTag _ | exact varIndex _
  · intro es he
    simp [tySubEqCase,RC] at he
    subst es
    simp only [tySh,mk,List.map_cons,List.map_nil]
    task8_guards
    rfl

theorem tySubGreaterGuard (i d s : X) (hi : d <ₚ i) :
    ∀ g ∈ tySubGreaterCase.guards, LG.holdsModel (task8 1 (varN i) (varN (P i)) s d Z Z Z) g := by
  intro g hg
  simp [tySubGreaterCase,RC,atVar] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl
  all_goals task8_guards
  all_goals first | rfl | exact varTag _ | rw [varIndex]; exact hi | rw [varIndex,varIndex]

theorem tySubBinaryGuard (k : Nat) (a b a' b' s d : X) :
    let w := task8 1 (ctor2 a b k) (ctor2 a' b' k) s d Z Z Z
    (∀ g ∈ (tySubBinaryCase k).guards, LG.holdsModel w g) ∧
      (∀ es ∈ (tySubBinaryCase k).children, packN (es.map (fun t => at1 t.compile w)) =
        task8 1 a a' s d Z Z Z ∨ packN (es.map (fun t => at1 t.compile w)) = task8 1 b b' s d Z Z Z) := by
  dsimp only
  refine ⟨?_,?_⟩
  · intro g hg
    simp [tySubBinaryCase,matching,RC] at hg
    rcases hg with rfl|rfl|rfl
    all_goals task8_guards
    all_goals first | rfl | exact ctor2Tag _ _ _
  · intro es he
    simp [tySubBinaryCase,RC] at he
    rcases he with rfl|rfl
    · left
      simp only [tySu,mk,List.map_cons,List.map_nil]
      task8_guards
      rw [ctor2Left,ctor2Left]; rfl
    · right
      simp only [tySu,mk,List.map_cons,List.map_nil]
      task8_guards
      rw [ctor2Right,ctor2Right]; rfl

theorem tySubBinderGuard (k : Nat) (a b b' s d : X) :
    let w := task8 1 (ctor2 a b k) (ctor2 a b' k) s d Z Z Z
    (∀ g ∈ (tySubBinderCase k).guards, LG.holdsModel w g) ∧
      (∀ es ∈ (tySubBinderCase k).children, packN (es.map (fun t => at1 t.compile w)) =
        task8 1 b b' s (S d) Z Z Z) := by
  dsimp only
  refine ⟨?_,?_⟩
  · intro g hg
    simp [tySubBinderCase,matching,RC] at hg
    rcases hg with rfl|rfl|rfl|rfl
    all_goals task8_guards
    all_goals first | rfl | exact ctor2Tag _ _ _ | rw [ctor2Left,ctor2Left]
  · intro es he
    simp [tySubBinderCase,RC] at he
    subst es
    simp only [tySu,mk,List.map_cons,List.map_nil]
    task8_guards
    rw [ctor2Right,ctor2Right,show (lit 1:X)=S Z from rfl,addS,addZ]; rfl

end NativeLongAsk.FinitePlan.Numeric
namespace NativeLongAsk.FinitePlan.Numeric
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.Bridge Aperture.Code Aperture.Formula
noncomputable section
variable {B : Base}

def TySubN (s a b d : Q B) := TaskValid (task8 1 a b s d Aperture.PRA.Z Aperture.PRA.Z Aperture.PRA.Z)

theorem witnessTySub {Y : Type} {a : Y → Assign.Map} {s f g d : Y → Q B}
    (rich : Rich a) (ts : Term a s) (tf : Term a f) (tg : Term a g) (td : Term a d) :
    Form B.table a (fun y => TySubN (s y) (f y) (g y) (d y)) :=
  witnessTaskValid rich (termTask8 1 rich tf tg ts td (Term.fixed rich Aperture.PRA.Z)
      (Term.fixed rich Aperture.PRA.Z) (Term.fixed rich Aperture.PRA.Z))

theorem tySubLess (s i d : Q B) (hi : i < d) : TySubN s (varN i) (varN i) d := by
  refine taskRule _ tySubLessCase (groupCase 1 (by simp) _ (by simp [tySubLessCase,relGroup,tySubCases,atVar])) (tySubLessGuard _ _ _ ((praLtBridge _ _).mpr hi)) ?_
  intro es he
  simp [tySubLessCase,RC] at he

theorem tySubEq (s b d : Q B) (h : TyShiftN s b Aperture.PRA.Z d) : TySubN s (varN d) b d := by
  obtain ⟨hg,hc⟩ := tySubEqGuard b d s
  refine taskRule _ tySubEqCase (groupCase 1 (by simp) _ (by simp [tySubEqCase,relGroup,tySubCases])) hg ?_
  intro es he
  unfold childN; rw [hc es he]; exact h

theorem tySubGreater (s i d : Q B) (hi : d < i) : TySubN s (varN i) (varN (Aperture.PRA.P i)) d := by
  refine taskRule _ tySubGreaterCase (groupCase 1 (by simp) _ (by simp [tySubGreaterCase,relGroup,tySubCases,atVar])) (tySubGreaterGuard _ _ _ ((praLtBridge _ _).mpr hi)) ?_
  intro es he
  simp [tySubGreaterCase,RC] at he

theorem tySubBinary (k : Nat) (hk : k=1 ∨ k=4) (s a b a' b' d : Q B)
    (ha : TySubN s a a' d) (hb : TySubN s b b' d) :
    TySubN s (ctor2 a b k) (ctor2 a' b' k) d := by
  have hm : tySubBinaryCase k ∈ relGroup 1 := by rcases hk with rfl|rfl <;> simp [tySubBinaryCase,relGroup,tySubCases]
  obtain ⟨hg,hc⟩ := tySubBinaryGuard k a b a' b' s d
  refine taskRule _ (tySubBinaryCase k) (groupCase 1 (by simp) _ hm) hg ?_
  intro es he
  unfold childN
  rcases hc es he with eq|eq <;> rw [eq]
  · exact ha
  · exact hb

theorem tySubBinder (k : Nat) (hk : k=2 ∨ k=3) (s a b b' d : Q B)
    (h : TySubN s b b' (Numerics.S d)) : TySubN s (ctor2 a b k) (ctor2 a b' k) d := by
  have hm : tySubBinderCase k ∈ relGroup 1 := by rcases hk with rfl|rfl <;> simp [tySubBinderCase,relGroup,tySubCases]
  obtain ⟨hg,hc⟩ := tySubBinderGuard k a b b' s d
  refine taskRule _ (tySubBinderCase k) (groupCase 1 (by simp) _ hm) hg ?_
  intro es he
  unfold childN; rw [hc es he,praSucc]; exact h

theorem tySubTotal (s a : Q B) (hs : Canon .ty s) (ha : Canon .ty a) (d : Q B) :
    ∃ b, Canon .ty b ∧ TySubN s a b d := by
  let P (a : Q B) := Canon .ty a → ∀ d : Q B, ∃ b, Canon .ty b ∧ TySubN s a b d
  have hP : Predicate B P := by
    apply Form.arr
    · exact witnessCanon (root.next _) .ty (Term.here B _)
    · apply allQ
      apply someQ
      apply Form.conj
      · exact witnessCanon (((root.next _).next _).next _) .ty (Term.here B _)
      · exact witnessTySub (((root.next _).next _).next _) (Term.fixed (((root.next _).next _).next _) s)
          ((Term.here B base).old.old) (Term.here B _) ((Term.here B (ext .nat base)).old)
  have H : ∀ a, P a := by
    apply strongQ hP
    intro a ih ha d
    rcases canonTyShape a ha with ⟨i,rfl⟩|⟨x,y,hx,hy,rfl⟩|⟨x,y,hx,hy,rfl⟩|⟨x,y,hx,hy,rfl⟩|⟨x,y,hx,hy,rfl⟩
    · rcases trichotomy i d with h|h|h
      · exact ⟨varN i,canonTyVar _,tySubLess _ _ _ h⟩
      · subst i
        obtain ⟨b,hb,hb'⟩ := tyShiftTotal s hs Aperture.PRA.Z d
        exact ⟨b,hb,tySubEq _ _ _ hb'⟩
      · exact ⟨varN (Aperture.PRA.P i),canonTyVar _,tySubGreater _ _ _ h⟩
    · obtain ⟨h1,h2⟩ := ctor2ChildrenLess x y 1
      obtain ⟨u,hu,hu'⟩ := ih x ((praLtBridge _ _).mp h1) hx d
      obtain ⟨v,hv,hv'⟩ := ih y ((praLtBridge _ _).mp h2) hy d
      exact ⟨ctor2 u v 1,canonTyArrow _ _ hu hv,tySubBinary 1 (.inl rfl) _ _ _ _ _ _ hu' hv'⟩
    · have h2 := (ctor2ChildrenLess x y 2).2
      obtain ⟨v,hv,hv'⟩ := ih y ((praLtBridge _ _).mp h2) hy (Numerics.S d)
      exact ⟨ctor2 x v 2,canonTyAll _ _ hx hv,tySubBinder 2 (.inl rfl) _ _ _ _ _ hv'⟩
    · have h2 := (ctor2ChildrenLess x y 3).2
      obtain ⟨v,hv,hv'⟩ := ih y ((praLtBridge _ _).mp h2) hy (Numerics.S d)
      exact ⟨ctor2 x v 3,canonTyLam _ _ hx hv,tySubBinder 3 (.inr rfl) _ _ _ _ _ hv'⟩
    · obtain ⟨h1,h2⟩ := ctor2ChildrenLess x y 4
      obtain ⟨u,hu,hu'⟩ := ih x ((praLtBridge _ _).mp h1) hx d
      obtain ⟨v,hv,hv'⟩ := ih y ((praLtBridge _ _).mp h2) hy d
      exact ⟨ctor2 u v 4,canonTyApp _ _ hu hv,tySubBinary 4 (.inr rfl) _ _ _ _ _ _ hu' hv'⟩
  exact H a ha d

#print axioms tySubTotal
end
end NativeLongAsk.FinitePlan.Numeric

import NativeTaskFields
namespace NativeLongAsk.FinitePlan.Numeric
open Aperture.PRA Aperture.Bridge Aperture.Code
variable {X : Type} [Ops X] [Aperture.PRA.Model X]

def shiftedIndex (d δ i : X) := Exec.less i d i (i ⊕ₚ δ)

def tyVarShiftCase : LCase := RC ([opEq 0,tagEq aL 0]++atVar bL (.shift dL deltaL (.half (.left aL)))) []
def tyBinaryShiftCase (k : Nat) : LCase :=
  RC (matching 0 k) [tySh (.left aL) (.left bL) dL deltaL,tySh (.right aL) (.right bL) dL deltaL]
def tyBinderShiftCase (k : Nat) : LCase :=
  RC (matching 0 k++[.eq (.left aL) (.left bL)]) [tySh (.right aL) (.right bL) (nextL dL) deltaL]

theorem tyVarShiftGuard (i d δ : X) :
    ∀ g ∈ tyVarShiftCase.guards,
      LG.holdsModel (task8 0 (varN i) (varN (shiftedIndex d δ i)) Z d δ Z Z) g := by
  intro g hg
  simp [tyVarShiftCase,RC,atVar] at hg
  rcases hg with rfl|rfl|rfl|rfl
  all_goals task8_guards
  all_goals first | rfl | exact varTag _ | rw [varIndex,varIndex]; rfl

theorem tyBinaryShiftGuard (a b a' b' d δ : X) (k : Nat) :
    let w := task8 0 (ctor2 a b k) (ctor2 a' b' k) Z d δ Z Z
    (∀ g ∈ (tyBinaryShiftCase k).guards, LG.holdsModel w g) ∧
      (∀ es ∈ (tyBinaryShiftCase k).children, packN (es.map (fun e => at1 e.compile w)) =
        task8 0 a a' Z d δ Z Z ∨ packN (es.map (fun e => at1 e.compile w)) = task8 0 b b' Z d δ Z Z) := by
  dsimp only
  refine ⟨?_,?_⟩
  · intro g hg
    simp [tyBinaryShiftCase,matching,RC] at hg
    rcases hg with rfl|rfl|rfl
    all_goals task8_guards
    all_goals first | rfl | exact ctor2Tag _ _ _
  · intro es he
    simp [tyBinaryShiftCase,RC] at he
    rcases he with rfl|rfl
    · left
      simp only [tySh,mk,List.map_cons,List.map_nil]
      task8_guards
      rw [ctor2Left,ctor2Left]
      rfl
    · right
      simp only [tySh,mk,List.map_cons,List.map_nil]
      task8_guards
      rw [ctor2Right,ctor2Right]
      rfl

theorem tyBinderShiftGuard (a b b' d δ : X) (k : Nat) :
    let w := task8 0 (ctor2 a b k) (ctor2 a b' k) Z d δ Z Z
    (∀ g ∈ (tyBinderShiftCase k).guards, LG.holdsModel w g) ∧
      (∀ es ∈ (tyBinderShiftCase k).children, packN (es.map (fun e => at1 e.compile w)) =
        task8 0 b b' Z (S d) δ Z Z) := by
  dsimp only
  refine ⟨?_,?_⟩
  · intro g hg
    simp [tyBinderShiftCase,matching,RC] at hg
    rcases hg with rfl|rfl|rfl|rfl
    all_goals task8_guards
    all_goals first | rfl | exact ctor2Tag _ _ _ | rw [ctor2Left,ctor2Left]
  · intro es he
    simp [tyBinderShiftCase,RC] at he
    subst es
    simp only [tySh,mk,List.map_cons,List.map_nil]
    task8_guards
    rw [ctor2Right,ctor2Right,show (lit 1:X) = S Z from rfl,addS,addZ]
    rfl

end NativeLongAsk.FinitePlan.Numeric

namespace NativeLongAsk.FinitePlan.Numeric
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.Bridge Aperture.Code Aperture.Formula
noncomputable section
variable {B : Base}

theorem tyShiftVar (i d δ : Q B) :
    TyShiftN (varN i) (varN (shiftedIndex d δ i)) d δ := by
  refine taskRule _ tyVarShiftCase (groupCase 0 (by simp) _ (by simp [tyVarShiftCase,relGroup,tyShiftCases,atVar])) (tyVarShiftGuard _ _ _) ?_
  intro es he
  simp [tyVarShiftCase,RC] at he

theorem tyShiftBinary (k : Nat) (hk : k=1 ∨ k=4) (a b a' b' d δ : Q B)
    (ha : TyShiftN a a' d δ) (hb : TyShiftN b b' d δ) :
    TyShiftN (ctor2 a b k) (ctor2 a' b' k) d δ := by
  have hm : tyBinaryShiftCase k ∈ relGroup 0 := by
    rcases hk with rfl|rfl <;> simp [tyBinaryShiftCase,relGroup,tyShiftCases]
  obtain ⟨hg,hc⟩ := tyBinaryShiftGuard a b a' b' d δ k
  refine taskRule _ (tyBinaryShiftCase k) (groupCase 0 (by simp) _ hm) hg ?_
  intro es he
  unfold childN
  rcases hc es he with eq|eq <;> rw [eq]
  · exact ha
  · exact hb

theorem tyShiftBinder (k : Nat) (hk : k=2 ∨ k=3) (a b b' d δ : Q B)
    (hb : TyShiftN b b' (Numerics.S d) δ) :
    TyShiftN (ctor2 a b k) (ctor2 a b' k) d δ := by
  have hm : tyBinderShiftCase k ∈ relGroup 0 := by
    rcases hk with rfl|rfl <;> simp [tyBinderShiftCase,relGroup,tyShiftCases]
  obtain ⟨hg,hc⟩ := tyBinderShiftGuard a b b' d δ k
  refine taskRule _ (tyBinderShiftCase k) (groupCase 0 (by simp) _ hm) hg ?_
  intro es he
  unfold childN
  rw [hc es he,praSucc]
  exact hb

/-- Genuine totality of the internal type-shift relation for every
canonical type code, every internal cutoff and every internal shift.
The induction is a witnessed formula in the source theory. -/
theorem tyShiftTotal (a : Q B) (ha : Canon .ty a) (d δ : Q B) :
    ∃ b, Canon .ty b ∧ TyShiftN a b d δ := by
  let P (a : Q B) := Canon .ty a → ∀ d δ : Q B, ∃ b, Canon .ty b ∧ TyShiftN a b d δ
  have hP : Predicate B P := by
    apply Form.arr
    · exact witnessCanon (root.next _) .ty (Term.here B _)
    · apply allQ
      apply allQ
      apply someQ
      apply Form.conj
      · exact witnessCanon ((((root.next _).next _).next _).next _) .ty (Term.here B _)
      · exact witnessTyShift ((((root.next _).next _).next _).next _)
          ((Term.here B base).old.old.old) (Term.here B _)
          ((Term.here B (ext .nat base)).old.old) ((Term.here B (ext .nat (ext .nat base))).old)
  have H : ∀ a, P a := by
    apply strongQ hP
    intro a ih ha d δ
    rcases canonTyShape a ha with ⟨i,rfl⟩|⟨x,y,hx,hy,rfl⟩|⟨x,y,hx,hy,rfl⟩|⟨x,y,hx,hy,rfl⟩|⟨x,y,hx,hy,rfl⟩
    · exact ⟨varN (shiftedIndex d δ i),canonTyVar _,tyShiftVar i d δ⟩
    · obtain ⟨h1,h2⟩ := ctor2ChildrenLess x y 1
      obtain ⟨u,hu,hu'⟩ := ih x ((praLtBridge _ _).mp h1) hx d δ
      obtain ⟨v,hv,hv'⟩ := ih y ((praLtBridge _ _).mp h2) hy d δ
      exact ⟨ctor2 u v 1,canonTyArrow _ _ hu hv,tyShiftBinary 1 (.inl rfl) _ _ _ _ _ _ hu' hv'⟩
    · have h2 := (ctor2ChildrenLess x y 2).2
      obtain ⟨v,hv,hv'⟩ := ih y ((praLtBridge _ _).mp h2) hy (Numerics.S d) δ
      exact ⟨ctor2 x v 2,canonTyAll _ _ hx hv,tyShiftBinder 2 (.inl rfl) _ _ _ _ _ hv'⟩
    · have h2 := (ctor2ChildrenLess x y 3).2
      obtain ⟨v,hv,hv'⟩ := ih y ((praLtBridge _ _).mp h2) hy (Numerics.S d) δ
      exact ⟨ctor2 x v 3,canonTyLam _ _ hx hv,tyShiftBinder 3 (.inr rfl) _ _ _ _ _ hv'⟩
    · obtain ⟨h1,h2⟩ := ctor2ChildrenLess x y 4
      obtain ⟨u,hu,hu'⟩ := ih x ((praLtBridge _ _).mp h1) hx d δ
      obtain ⟨v,hv,hv'⟩ := ih y ((praLtBridge _ _).mp h2) hy d δ
      exact ⟨ctor2 u v 4,canonTyApp _ _ hu hv,tyShiftBinary 4 (.inr rfl) _ _ _ _ _ _ hu' hv'⟩
  exact H a ha d δ

#print axioms tyShiftTotal
end
end NativeLongAsk.FinitePlan.Numeric

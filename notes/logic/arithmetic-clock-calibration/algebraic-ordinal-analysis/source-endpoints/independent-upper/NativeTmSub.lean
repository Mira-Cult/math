import NativeTmShiftSound
namespace NativeLongAsk.FinitePlan.Numeric
open Aperture.PRA Aperture.Bridge Aperture.Code
variable {X : Type} [Ops X] [Aperture.PRA.Model X]

def tmSubLessCase : LCase := RC ([opEq 3,tagEq aL 0,.lt (.half (.left aL)) dL]++atVar bL (.half (.left aL))) []
def tmSubEqCase : LCase := RC [opEq 3,tagEq aL 0,.eq (.half (.left aL)) dL] [tmSh sL bL zeroL dL zeroL eL]
def tmSubGreaterCase : LCase := RC ([opEq 3,tagEq aL 0,.lt dL (.half (.left aL))]++atVar bL (.pred (.half (.left aL)))) []
def tmSubLamCase : LCase := RC (matching 3 1++[.eq (.left aL) (.left bL)]) [tmSu sL (.right aL) (.right bL) (nextL dL) eL]
def tmSubAppCase : LCase := RC (matching 3 2) [tmSu sL (.left aL) (.left bL) dL eL,tmSu sL (.right aL) (.right bL) dL eL]
def tmSubGenCase : LCase := RC (matching 3 3++[.eq (.left aL) (.left bL)]) [tmSu sL (.right aL) (.right bL) dL (nextL eL)]
def tmSubSpecCase : LCase := RC (matching 3 4++[.eq (.right aL) (.right bL)]) [tmSu sL (.left aL) (.left bL) dL eL]
def tmSubAskCase : LCase := RC (matching 3 5) [tmSu sL (.left aL) (.left bL) dL eL]

theorem tmSubLessGuard (i d e s : X) (hi : i <ₚ d) :
    ∀ g ∈ tmSubLessCase.guards, LG.holdsModel (task8 3 (varN i) (varN i) s d Z e Z) g := by
  intro g hg
  simp [tmSubLessCase,RC,atVar] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl
  all_goals task8_guards
  all_goals first | rfl | exact varTag _ | rw [varIndex]; exact hi | rw [varIndex]

theorem tmSubEqGuard (b d e s : X) :
    let w := task8 3 (varN d) b s d Z e Z
    (∀ g ∈ tmSubEqCase.guards, LG.holdsModel w g) ∧
      (∀ es ∈ tmSubEqCase.children, packN (es.map (fun t => at1 t.compile w)) =
        task8 2 s b Z Z d Z e) := by
  dsimp only
  refine ⟨?_,?_⟩
  · intro g hg
    simp [tmSubEqCase,RC] at hg
    rcases hg with rfl|rfl|rfl
    all_goals task8_guards
    all_goals first | rfl | exact varTag _ | exact varIndex _
  · intro es he
    simp [tmSubEqCase,RC] at he
    subst es
    simp only [tmSh,mk,List.map_cons,List.map_nil]
    task8_guards
    rfl

theorem tmSubGreaterGuard (i d e s : X) (hi : d <ₚ i) :
    ∀ g ∈ tmSubGreaterCase.guards, LG.holdsModel (task8 3 (varN i) (varN (P i)) s d Z e Z) g := by
  intro g hg
  simp [tmSubGreaterCase,RC,atVar] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl
  all_goals task8_guards
  all_goals first | rfl | exact varTag _ | rw [varIndex]; exact hi | rw [varIndex,varIndex]

theorem tmSubLamGuard (a b b' s d e : X) :
    let w := task8 3 (ctor2 a b 1) (ctor2 a b' 1) s d Z e Z
    (∀ g ∈ tmSubLamCase.guards, LG.holdsModel w g) ∧
      (∀ es ∈ tmSubLamCase.children, packN (es.map (fun t => at1 t.compile w)) =
        task8 3 b b' s (S d) Z e Z) := by
  dsimp only
  refine ⟨?_,?_⟩
  · intro g hg
    simp [tmSubLamCase,matching,RC] at hg
    rcases hg with rfl|rfl|rfl|rfl
    all_goals task8_guards
    all_goals first | rfl | exact ctor2Tag _ _ _ | rw [ctor2Left,ctor2Left]
  · intro es he
    simp [tmSubLamCase,RC] at he
    subst es
    simp only [tmSu,mk,List.map_cons,List.map_nil]
    task8_guards
    rw [ctor2Right,ctor2Right,show (lit 1:X)=S Z from rfl,addS,addZ]; rfl

theorem tmSubAppGuard (a b a' b' s d e : X) :
    let w := task8 3 (ctor2 a b 2) (ctor2 a' b' 2) s d Z e Z
    (∀ g ∈ tmSubAppCase.guards, LG.holdsModel w g) ∧
      (∀ es ∈ tmSubAppCase.children, packN (es.map (fun t => at1 t.compile w)) =
        task8 3 a a' s d Z e Z ∨ packN (es.map (fun t => at1 t.compile w)) = task8 3 b b' s d Z e Z) := by
  dsimp only
  refine ⟨?_,?_⟩
  · intro g hg
    simp [tmSubAppCase,matching,RC] at hg
    rcases hg with rfl|rfl|rfl
    all_goals task8_guards
    all_goals first | rfl | exact ctor2Tag _ _ _
  · intro es he
    simp [tmSubAppCase,RC] at he
    rcases he with rfl|rfl
    · left
      simp only [tmSu,mk,List.map_cons,List.map_nil]
      task8_guards
      rw [ctor2Left,ctor2Left]; rfl
    · right
      simp only [tmSu,mk,List.map_cons,List.map_nil]
      task8_guards
      rw [ctor2Right,ctor2Right]; rfl

theorem tmSubGenGuard (a b b' s d e : X) :
    let w := task8 3 (ctor2 a b 3) (ctor2 a b' 3) s d Z e Z
    (∀ g ∈ tmSubGenCase.guards, LG.holdsModel w g) ∧
      (∀ es ∈ tmSubGenCase.children, packN (es.map (fun t => at1 t.compile w)) =
        task8 3 b b' s d Z (S e) Z) := by
  dsimp only
  refine ⟨?_,?_⟩
  · intro g hg
    simp [tmSubGenCase,matching,RC] at hg
    rcases hg with rfl|rfl|rfl|rfl
    all_goals task8_guards
    all_goals first | rfl | exact ctor2Tag _ _ _ | rw [ctor2Left,ctor2Left]
  · intro es he
    simp [tmSubGenCase,RC] at he
    subst es
    simp only [tmSu,mk,List.map_cons,List.map_nil]
    task8_guards
    rw [ctor2Right,ctor2Right,show (lit 1:X)=S Z from rfl,addS,addZ]; rfl

theorem tmSubSpecGuard (a a' b s d e : X) :
    let w := task8 3 (ctor2 a b 4) (ctor2 a' b 4) s d Z e Z
    (∀ g ∈ tmSubSpecCase.guards, LG.holdsModel w g) ∧
      (∀ es ∈ tmSubSpecCase.children, packN (es.map (fun t => at1 t.compile w)) =
        task8 3 a a' s d Z e Z) := by
  dsimp only
  refine ⟨?_,?_⟩
  · intro g hg
    simp [tmSubSpecCase,matching,RC] at hg
    rcases hg with rfl|rfl|rfl|rfl
    all_goals task8_guards
    all_goals first | rfl | exact ctor2Tag _ _ _ | rw [ctor2Right,ctor2Right]
  · intro es he
    simp [tmSubSpecCase,RC] at he
    subst es
    simp only [tmSu,mk,List.map_cons,List.map_nil]
    task8_guards
    rw [ctor2Left,ctor2Left]; rfl

theorem tmSubAskGuard (a a' s d e : X) :
    let w := task8 3 (askN a) (askN a') s d Z e Z
    (∀ g ∈ tmSubAskCase.guards, LG.holdsModel w g) ∧
      (∀ es ∈ tmSubAskCase.children, packN (es.map (fun t => at1 t.compile w)) =
        task8 3 a a' s d Z e Z) := by
  dsimp only
  refine ⟨?_,?_⟩
  · intro g hg
    simp [tmSubAskCase,matching,RC] at hg
    rcases hg with rfl|rfl|rfl
    all_goals task8_guards
    all_goals first | rfl | exact (askShape _).1
  · intro es he
    simp [tmSubAskCase,RC] at he
    subst es
    simp only [tmSu,mk,List.map_cons,List.map_nil]
    task8_guards
    rw [(askShape a).2,(askShape a').2]; rfl

end NativeLongAsk.FinitePlan.Numeric

namespace NativeLongAsk.FinitePlan.Numeric
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.Bridge Aperture.Code Aperture.Formula
noncomputable section
variable {B : Base}

def TmSubN (s a b d e : Q B) := TaskValid (task8 3 a b s d Aperture.PRA.Z e Aperture.PRA.Z)

theorem witnessTmSub {Y : Type} {a : Y → Assign.Map} {s f g d e : Y → Q B}
    (rich : Rich a) (ts : Term a s) (tf : Term a f) (tg : Term a g) (td : Term a d) (te : Term a e) :
    Form B.table a (fun y => TmSubN (s y) (f y) (g y) (d y) (e y)) :=
  witnessTaskValid rich (termTask8 3 rich tf tg ts td (Term.fixed rich Aperture.PRA.Z) te (Term.fixed rich Aperture.PRA.Z))

theorem tmSubLess (s i d e : Q B) (hi : i < d) :
    TmSubN s (varN i) (varN i) d e := by
  refine taskRule _ tmSubLessCase (groupCase 3 (by simp) _ (by simp [tmSubLessCase,relGroup,tmSubCases,atVar])) (tmSubLessGuard _ _ _ _ ((praLtBridge _ _).mpr hi)) ?_
  intro es he
  simp [tmSubLessCase,RC] at he

theorem tmSubEq (s b d e : Q B) (h : TmShiftN s b Aperture.PRA.Z d Aperture.PRA.Z e) :
    TmSubN s (varN d) b d e := by
  obtain ⟨hg,hc⟩ := tmSubEqGuard b d e s
  refine taskRule _ tmSubEqCase (groupCase 3 (by simp) _ (by simp [tmSubEqCase,relGroup,tmSubCases])) hg ?_
  intro es he
  unfold childN
  rw [hc es he]
  exact h

theorem tmSubGreater (s i d e : Q B) (hi : d < i) :
    TmSubN s (varN i) (varN (Aperture.PRA.P i)) d e := by
  refine taskRule _ tmSubGreaterCase (groupCase 3 (by simp) _ (by simp [tmSubGreaterCase,relGroup,tmSubCases,atVar])) (tmSubGreaterGuard _ _ _ _ ((praLtBridge _ _).mpr hi)) ?_
  intro es he
  simp [tmSubGreaterCase,RC] at he

theorem tmSubLam (s a b b' d e : Q B) (h : TmSubN s b b' (Numerics.S d) e) :
    TmSubN s (ctor2 a b 1) (ctor2 a b' 1) d e := by
  obtain ⟨hg,hc⟩ := tmSubLamGuard a b b' s d e
  refine taskRule _ tmSubLamCase (groupCase 3 (by simp) _ (by simp [tmSubLamCase,relGroup,tmSubCases])) hg ?_
  intro es he
  unfold childN; rw [hc es he,praSucc]; exact h

theorem tmSubApp (s a b a' b' d e : Q B) (ha : TmSubN s a a' d e) (hb : TmSubN s b b' d e) :
    TmSubN s (ctor2 a b 2) (ctor2 a' b' 2) d e := by
  obtain ⟨hg,hc⟩ := tmSubAppGuard a b a' b' s d e
  refine taskRule _ tmSubAppCase (groupCase 3 (by simp) _ (by simp [tmSubAppCase,relGroup,tmSubCases])) hg ?_
  intro es he
  unfold childN
  rcases hc es he with eq|eq <;> rw [eq]
  · exact ha
  · exact hb

theorem tmSubGen (s a b b' d e : Q B) (h : TmSubN s b b' d (Numerics.S e)) :
    TmSubN s (ctor2 a b 3) (ctor2 a b' 3) d e := by
  obtain ⟨hg,hc⟩ := tmSubGenGuard a b b' s d e
  refine taskRule _ tmSubGenCase (groupCase 3 (by simp) _ (by simp [tmSubGenCase,relGroup,tmSubCases])) hg ?_
  intro es he
  unfold childN; rw [hc es he,praSucc]; exact h

theorem tmSubSpec (s a a' b d e : Q B) (h : TmSubN s a a' d e) :
    TmSubN s (ctor2 a b 4) (ctor2 a' b 4) d e := by
  obtain ⟨hg,hc⟩ := tmSubSpecGuard a a' b s d e
  refine taskRule _ tmSubSpecCase (groupCase 3 (by simp) _ (by simp [tmSubSpecCase,relGroup,tmSubCases])) hg ?_
  intro es he
  unfold childN; rw [hc es he]; exact h

theorem tmSubAsk (s a a' d e : Q B) (h : TmSubN s a a' d e) :
    TmSubN s (askN a) (askN a') d e := by
  obtain ⟨hg,hc⟩ := tmSubAskGuard a a' s d e
  refine taskRule _ tmSubAskCase (groupCase 3 (by simp) _ (by simp [tmSubAskCase,relGroup,tmSubCases])) hg ?_
  intro es he
  unfold childN; rw [hc es he]; exact h

/-- All canonical source terms admit literal internal de Bruijn term
substitution, including nonstandard source codes and binder depths. -/
theorem tmSubTotal (s a : Q B) (hs : Canon .term s) (ha : Canon .term a) (d e : Q B) :
    ∃ b, Canon .term b ∧ TmSubN s a b d e := by
  let P (a : Q B) := Canon .term a → ∀ d e : Q B, ∃ b, Canon .term b ∧ TmSubN s a b d e
  have hP : Predicate B P := by
    apply Form.arr
    · exact witnessCanon (root.next _) .term (Term.here B _)
    · apply allQ
      apply allQ
      apply someQ
      apply Form.conj
      · exact witnessCanon (root.next _ |>.next _ |>.next _ |>.next _) .term (Term.here B _)
      · exact witnessTmSub (root.next _ |>.next _ |>.next _ |>.next _)
          (Term.fixed (root.next _ |>.next _ |>.next _ |>.next _) s)
          ((Term.here B base).old.old.old) (Term.here B _)
          ((Term.here B (ext .nat base)).old.old)
          ((Term.here B (ext .nat (ext .nat base))).old)
  have H : ∀ a, P a := by
    apply strongQ hP
    intro a ih ha d e
    rcases canonTermShape a ha with ⟨i,h⟩|⟨x,y,hx,hy,h⟩|⟨x,y,hx,hy,h⟩|⟨x,y,hx,hy,h⟩|⟨x,y,hx,hy,h⟩|⟨x,hx,h⟩
    · have eq : a = varN i := by
        rw [h]; unfold varN; rw [show (dbl (Aperture.PRA.Z:Q B))=Aperture.PRA.Z from by unfold dbl; rw [Aperture.PRA.addZ]]
      rw [eq]
      rcases trichotomy i d with h|h|h
      · exact ⟨varN i,canonTermVar _,tmSubLess _ _ _ _ h⟩
      · subst i
        obtain ⟨b,hb,hb'⟩ := tmShiftTotal s hs Aperture.PRA.Z d Aperture.PRA.Z e
        exact ⟨b,hb,tmSubEq _ _ _ _ hb'⟩
      · exact ⟨varN (Aperture.PRA.P i),canonTermVar _,tmSubGreater _ _ _ _ h⟩
    · change a = ctor2 x y 1 at h
      subst a
      have h2 := (ctor2ChildrenLess x y 1).2
      obtain ⟨b,hb,hb'⟩ := ih y ((praLtBridge _ _).mp h2) hy (Numerics.S d) e
      exact ⟨ctor2 x b 1,canonTermLam _ _ hx hb,tmSubLam _ _ _ _ _ _ hb'⟩
    · change a = ctor2 x y 2 at h
      subst a
      obtain ⟨h1,h2⟩ := ctor2ChildrenLess x y 2
      obtain ⟨u,hu,hu'⟩ := ih x ((praLtBridge _ _).mp h1) hx d e
      obtain ⟨v,hv,hv'⟩ := ih y ((praLtBridge _ _).mp h2) hy d e
      exact ⟨ctor2 u v 2,canonTermApp _ _ hu hv,tmSubApp _ _ _ _ _ _ _ hu' hv'⟩
    · change a = ctor2 x y 3 at h
      subst a
      have h2 := (ctor2ChildrenLess x y 3).2
      obtain ⟨b,hb,hb'⟩ := ih y ((praLtBridge _ _).mp h2) hy d (Numerics.S e)
      exact ⟨ctor2 x b 3,canonTermGen _ _ hx hb,tmSubGen _ _ _ _ _ _ hb'⟩
    · change a = ctor2 x y 4 at h
      subst a
      have h1 := (ctor2ChildrenLess x y 4).1
      obtain ⟨b,hb,hb'⟩ := ih x ((praLtBridge _ _).mp h1) hx d e
      exact ⟨ctor2 b y 4,canonTermSpec _ _ hb hy,tmSubSpec _ _ _ _ _ _ hb'⟩
    · change a = askN x at h
      subst a
      have hodd : parity (askN x) ≠ Aperture.PRA.Z := by unfold askN; rw [forkN_eq,parityOdd]; exact Aperture.PRA.Equations.nz _
      have h1 := (oddChildrenLess _ hodd).1
      rw [(askShape x).2] at h1
      obtain ⟨u,hu,hu'⟩ := ih x ((praLtBridge _ _).mp h1) hx d e
      exact ⟨askN u,canonTermAsk _ hu,tmSubAsk _ _ _ _ _ hu'⟩
  exact H a ha d e

#print axioms tmSubTotal
end
end NativeLongAsk.FinitePlan.Numeric

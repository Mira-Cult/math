import NativeTyShiftSound
namespace NativeLongAsk.FinitePlan.Numeric
open Aperture.PRA Aperture.Bridge Aperture.Code
variable {X : Type} [Ops X] [Aperture.PRA.Model X]

def tmVarShiftCase : LCase := RC ([opEq 2,tagEq aL 0]++atVar bL (.shift dL deltaL (.half (.left aL)))) []
def tmLamShiftCase : LCase := RC (matching 2 1) [tySh (.left aL) (.left bL) eL epsL,tmSh (.right aL) (.right bL) (nextL dL) deltaL eL epsL]
def tmAppShiftCase : LCase := RC (matching 2 2) [tmSh (.left aL) (.left bL) dL deltaL eL epsL,tmSh (.right aL) (.right bL) dL deltaL eL epsL]
def tmGenShiftCase : LCase := RC (matching 2 3++[.eq (.left aL) (.left bL)]) [tmSh (.right aL) (.right bL) dL deltaL (nextL eL) epsL]
def tmSpecShiftCase : LCase := RC (matching 2 4) [tmSh (.left aL) (.left bL) dL deltaL eL epsL,tySh (.right aL) (.right bL) eL epsL]
def tmAskShiftCase : LCase := RC (matching 2 5) [tmSh (.left aL) (.left bL) dL deltaL eL epsL]

theorem tmVarShiftGuard (i d δ e ε : X) :
    ∀ g ∈ tmVarShiftCase.guards,
      LG.holdsModel (task8 2 (varN i) (varN (shiftedIndex d δ i)) Z d δ e ε) g := by
  intro g hg
  simp [tmVarShiftCase,RC,atVar] at hg
  rcases hg with rfl|rfl|rfl|rfl
  all_goals task8_guards
  all_goals first | rfl | exact varTag _ | rw [varIndex,varIndex]; rfl

theorem tmLamShiftGuard (a b a' b' d δ e ε : X) :
    let w := task8 2 (ctor2 a b 1) (ctor2 a' b' 1) Z d δ e ε
    (∀ g ∈ tmLamShiftCase.guards, LG.holdsModel w g) ∧
      (∀ es ∈ tmLamShiftCase.children, packN (es.map (fun e => at1 e.compile w)) = task8 0 a a' Z e ε Z Z ∨
        packN (es.map (fun e => at1 e.compile w)) = task8 2 b b' Z (S d) δ e ε) := by
  dsimp only
  refine ⟨?_,?_⟩
  · intro g hg
    simp [tmLamShiftCase,matching,RC] at hg
    rcases hg with rfl|rfl|rfl
    all_goals task8_guards
    all_goals first | rfl | exact ctor2Tag _ _ _
  · intro es he
    simp [tmLamShiftCase,RC] at he
    rcases he with rfl|rfl
    · left
      simp only [tySh,mk,List.map_cons,List.map_nil]
      task8_guards
      rw [ctor2Left,ctor2Left]; rfl
    · right
      simp only [tmSh,mk,List.map_cons,List.map_nil]
      task8_guards
      rw [ctor2Right,ctor2Right,show (lit 1:X)=S Z from rfl,addS,addZ]; rfl

theorem tmAppShiftGuard (a b a' b' d δ e ε : X) :
    let w := task8 2 (ctor2 a b 2) (ctor2 a' b' 2) Z d δ e ε
    (∀ g ∈ tmAppShiftCase.guards, LG.holdsModel w g) ∧
      (∀ es ∈ tmAppShiftCase.children, packN (es.map (fun e => at1 e.compile w)) =
        task8 2 a a' Z d δ e ε ∨ packN (es.map (fun e => at1 e.compile w)) = task8 2 b b' Z d δ e ε) := by
  dsimp only
  refine ⟨?_,?_⟩
  · intro g hg
    simp [tmAppShiftCase,matching,RC] at hg
    rcases hg with rfl|rfl|rfl
    all_goals task8_guards
    all_goals first | rfl | exact ctor2Tag _ _ _
  · intro es he
    simp [tmAppShiftCase,RC] at he
    rcases he with rfl|rfl
    · left
      simp only [tmSh,mk,List.map_cons,List.map_nil]
      task8_guards
      rw [ctor2Left,ctor2Left]; rfl
    · right
      simp only [tmSh,mk,List.map_cons,List.map_nil]
      task8_guards
      rw [ctor2Right,ctor2Right]; rfl

theorem tmGenShiftGuard (a b b' d δ e ε : X) :
    let w := task8 2 (ctor2 a b 3) (ctor2 a b' 3) Z d δ e ε
    (∀ g ∈ tmGenShiftCase.guards, LG.holdsModel w g) ∧
      (∀ es ∈ tmGenShiftCase.children, packN (es.map (fun e => at1 e.compile w)) =
        task8 2 b b' Z d δ (S e) ε) := by
  dsimp only
  refine ⟨?_,?_⟩
  · intro g hg
    simp [tmGenShiftCase,matching,RC] at hg
    rcases hg with rfl|rfl|rfl|rfl
    all_goals task8_guards
    all_goals first | rfl | exact ctor2Tag _ _ _ | rw [ctor2Left,ctor2Left]
  · intro es he
    simp [tmGenShiftCase,RC] at he
    subst es
    simp only [tmSh,mk,List.map_cons,List.map_nil]
    task8_guards
    rw [ctor2Right,ctor2Right,show (lit 1:X)=S Z from rfl,addS,addZ]; rfl

theorem tmSpecShiftGuard (a b a' b' d δ e ε : X) :
    let w := task8 2 (ctor2 a b 4) (ctor2 a' b' 4) Z d δ e ε
    (∀ g ∈ tmSpecShiftCase.guards, LG.holdsModel w g) ∧
      (∀ es ∈ tmSpecShiftCase.children, packN (es.map (fun e => at1 e.compile w)) =
        task8 2 a a' Z d δ e ε ∨ packN (es.map (fun e => at1 e.compile w)) = task8 0 b b' Z e ε Z Z) := by
  dsimp only
  refine ⟨?_,?_⟩
  · intro g hg
    simp [tmSpecShiftCase,matching,RC] at hg
    rcases hg with rfl|rfl|rfl
    all_goals task8_guards
    all_goals first | rfl | exact ctor2Tag _ _ _
  · intro es he
    simp [tmSpecShiftCase,RC] at he
    rcases he with rfl|rfl
    · left
      simp only [tmSh,mk,List.map_cons,List.map_nil]
      task8_guards
      rw [ctor2Left,ctor2Left]; rfl
    · right
      simp only [tySh,mk,List.map_cons,List.map_nil]
      task8_guards
      rw [ctor2Right,ctor2Right]; rfl

theorem tmAskShiftGuard (a a' d δ e ε : X) :
    let w := task8 2 (askN a) (askN a') Z d δ e ε
    (∀ g ∈ tmAskShiftCase.guards, LG.holdsModel w g) ∧
      (∀ es ∈ tmAskShiftCase.children, packN (es.map (fun e => at1 e.compile w)) =
        task8 2 a a' Z d δ e ε) := by
  dsimp only
  refine ⟨?_,?_⟩
  · intro g hg
    simp [tmAskShiftCase,matching,RC] at hg
    rcases hg with rfl|rfl|rfl
    all_goals task8_guards
    all_goals first | rfl | exact (askShape _).1
  · intro es he
    simp [tmAskShiftCase,RC] at he
    subst es
    simp only [tmSh,mk,List.map_cons,List.map_nil]
    task8_guards
    rw [(askShape a).2,(askShape a').2]; rfl

end NativeLongAsk.FinitePlan.Numeric

namespace NativeLongAsk.FinitePlan.Numeric
open Z3Source Z3Source.Diagram
open Aperture.Names Aperture.Names.Mixed Aperture.Names.Mixed.Numerics
open Aperture.Bridge Aperture.Code Aperture.Formula
noncomputable section
variable {B : Base}

def TmShiftN (a b d δ e ε : Q B) := TaskValid (task8 2 a b Aperture.PRA.Z d δ e ε)

theorem witnessTmShift {Y : Type} {a : Y → Assign.Map} {f g d δ e ε : Y → Q B}
    (rich : Rich a) (tf : Term a f) (tg : Term a g) (td : Term a d) (tδ : Term a δ) (te : Term a e) (tε : Term a ε) :
    Form B.table a (fun y => TmShiftN (f y) (g y) (d y) (δ y) (e y) (ε y)) :=
  witnessTaskValid rich (termTask8 2 rich tf tg (Term.fixed rich Aperture.PRA.Z) td tδ te tε)

theorem tmShiftVar (i d δ e ε : Q B) : TmShiftN (varN i) (varN (shiftedIndex d δ i)) d δ e ε := by
  refine taskRule _ tmVarShiftCase (groupCase 2 (by simp) _ (by simp [tmVarShiftCase,relGroup,tmShiftCases,atVar])) (tmVarShiftGuard _ _ _ _ _) ?_
  intro es he
  simp [tmVarShiftCase,RC] at he

theorem tmShiftLam (a b a' b' d δ e ε : Q B)
    (ha : TyShiftN a a' e ε) (hb : TmShiftN b b' (Numerics.S d) δ e ε) :
    TmShiftN (ctor2 a b 1) (ctor2 a' b' 1) d δ e ε := by
  obtain ⟨hg,hc⟩ := tmLamShiftGuard a b a' b' d δ e ε
  refine taskRule _ tmLamShiftCase (groupCase 2 (by simp) _ (by simp [tmLamShiftCase,relGroup,tmShiftCases])) hg ?_
  intro es he
  unfold childN
  rcases hc es he with eq|eq <;> rw [eq]
  · exact ha
  · rw [praSucc]; exact hb

theorem tmShiftApp (a b a' b' d δ e ε : Q B)
    (ha : TmShiftN a a' d δ e ε) (hb : TmShiftN b b' d δ e ε) :
    TmShiftN (ctor2 a b 2) (ctor2 a' b' 2) d δ e ε := by
  obtain ⟨hg,hc⟩ := tmAppShiftGuard a b a' b' d δ e ε
  refine taskRule _ tmAppShiftCase (groupCase 2 (by simp) _ (by simp [tmAppShiftCase,relGroup,tmShiftCases])) hg ?_
  intro es he
  unfold childN
  rcases hc es he with eq|eq <;> rw [eq]
  · exact ha
  · exact hb

theorem tmShiftGen (a b b' d δ e ε : Q B)
    (hb : TmShiftN b b' d δ (Numerics.S e) ε) :
    TmShiftN (ctor2 a b 3) (ctor2 a b' 3) d δ e ε := by
  obtain ⟨hg,hc⟩ := tmGenShiftGuard a b b' d δ e ε
  refine taskRule _ tmGenShiftCase (groupCase 2 (by simp) _ (by simp [tmGenShiftCase,relGroup,tmShiftCases])) hg ?_
  intro es he
  unfold childN
  rw [hc es he,praSucc]
  exact hb

theorem tmShiftSpec (a b a' b' d δ e ε : Q B)
    (ha : TmShiftN a a' d δ e ε) (hb : TyShiftN b b' e ε) :
    TmShiftN (ctor2 a b 4) (ctor2 a' b' 4) d δ e ε := by
  obtain ⟨hg,hc⟩ := tmSpecShiftGuard a b a' b' d δ e ε
  refine taskRule _ tmSpecShiftCase (groupCase 2 (by simp) _ (by simp [tmSpecShiftCase,relGroup,tmShiftCases])) hg ?_
  intro es he
  unfold childN
  rcases hc es he with eq|eq <;> rw [eq]
  · exact ha
  · exact hb

theorem tmShiftAsk (a a' d δ e ε : Q B)
    (ha : TmShiftN a a' d δ e ε) :
    TmShiftN (askN a) (askN a') d δ e ε := by
  obtain ⟨hg,hc⟩ := tmAskShiftGuard a a' d δ e ε
  refine taskRule _ tmAskShiftCase (groupCase 2 (by simp) _ (by simp [tmAskShiftCase,relGroup,tmShiftCases])) hg ?_
  intro es he
  unfold childN
  rw [hc es he]
  exact ha

/-- Total canonical term shifting, including both term and type
cutoffs. Each recursive source child is strictly numerically smaller. -/
theorem tmShiftTotal (a : Q B) (ha : Canon .term a) (d δ e ε : Q B) :
    ∃ b, Canon .term b ∧ TmShiftN a b d δ e ε := by
  let P (a : Q B) := Canon .term a → ∀ d δ e ε : Q B, ∃ b, Canon .term b ∧ TmShiftN a b d δ e ε
  have hP : Predicate B P := by
    apply Form.arr
    · exact witnessCanon (root.next _) .term (Term.here B _)
    · apply allQ
      apply allQ
      apply allQ
      apply allQ
      apply someQ
      apply Form.conj
      · exact witnessCanon (root.next _ |>.next _ |>.next _ |>.next _ |>.next _ |>.next _) .term (Term.here B _)
      · exact witnessTmShift (root.next _ |>.next _ |>.next _ |>.next _ |>.next _ |>.next _)
          ((Term.here B base).old.old.old.old.old) (Term.here B _)
          ((Term.here B (ext .nat base)).old.old.old.old)
          ((Term.here B (ext .nat (ext .nat base))).old.old.old)
          ((Term.here B (ext .nat (ext .nat (ext .nat base)))).old.old)
          ((Term.here B (ext .nat (ext .nat (ext .nat (ext .nat base))))).old)
  have H : ∀ a, P a := by
    apply strongQ hP
    intro a ih ha d δ e ε
    rcases canonTermShape a ha with ⟨i,h⟩|⟨x,y,hx,hy,h⟩|⟨x,y,hx,hy,h⟩|⟨x,y,hx,hy,h⟩|⟨x,y,hx,hy,h⟩|⟨x,hx,h⟩
    · have eq : a = varN i := by
        rw [h]; unfold varN; rw [show (dbl (Aperture.PRA.Z:Q B))=Aperture.PRA.Z from by unfold dbl; rw [Aperture.PRA.addZ]]
      rw [eq]
      exact ⟨varN (shiftedIndex d δ i),canonTermVar _,tmShiftVar i d δ e ε⟩
    · change a = ctor2 x y 1 at h
      subst a
      have h2 := (ctor2ChildrenLess x y 1).2
      obtain ⟨u,hu,hu'⟩ := tyShiftTotal x hx e ε
      obtain ⟨v,hv,hv'⟩ := ih y ((praLtBridge _ _).mp h2) hy (Numerics.S d) δ e ε
      exact ⟨ctor2 u v 1,canonTermLam _ _ hu hv,tmShiftLam _ _ _ _ _ _ _ _ hu' hv'⟩
    · change a = ctor2 x y 2 at h
      subst a
      obtain ⟨h1,h2⟩ := ctor2ChildrenLess x y 2
      obtain ⟨u,hu,hu'⟩ := ih x ((praLtBridge _ _).mp h1) hx d δ e ε
      obtain ⟨v,hv,hv'⟩ := ih y ((praLtBridge _ _).mp h2) hy d δ e ε
      exact ⟨ctor2 u v 2,canonTermApp _ _ hu hv,tmShiftApp _ _ _ _ _ _ _ _ hu' hv'⟩
    · change a = ctor2 x y 3 at h
      subst a
      have h2 := (ctor2ChildrenLess x y 3).2
      obtain ⟨v,hv,hv'⟩ := ih y ((praLtBridge _ _).mp h2) hy d δ (Numerics.S e) ε
      exact ⟨ctor2 x v 3,canonTermGen _ _ hx hv,tmShiftGen _ _ _ _ _ _ _ hv'⟩
    · change a = ctor2 x y 4 at h
      subst a
      have h1 := (ctor2ChildrenLess x y 4).1
      obtain ⟨u,hu,hu'⟩ := ih x ((praLtBridge _ _).mp h1) hx d δ e ε
      obtain ⟨v,hv,hv'⟩ := tyShiftTotal y hy e ε
      exact ⟨ctor2 u v 4,canonTermSpec _ _ hu hv,tmShiftSpec _ _ _ _ _ _ _ _ hu' hv'⟩
    · change a = askN x at h
      subst a
      have hodd : parity (askN x) ≠ Aperture.PRA.Z := by unfold askN; rw [forkN_eq,parityOdd]; exact Aperture.PRA.Equations.nz _
      have h1 := (oddChildrenLess _ hodd).1
      rw [(askShape x).2] at h1
      obtain ⟨u,hu,hu'⟩ := ih x ((praLtBridge _ _).mp h1) hx d δ e ε
      exact ⟨askN u,canonTermAsk _ hu,tmShiftAsk _ _ _ _ _ _ hu'⟩
  exact H a ha d δ e ε

#print axioms tmShiftTotal
end
end NativeLongAsk.FinitePlan.Numeric

import FiniteOrderAnalysis.Internal.ApertureDiagramExact

/-! Scope independent of the number of parameters. A shape checks
only allowed sorts and term typing. It holds exactly on formulas that
fit some finite context of the given ceiling. -/
namespace Z3Source.Diagram
variable {k : Nat} {x : Fm} {s : SortTy} {u : Tm} {c : Ctx}

def Shape (k : Nat) : Fm → Prop
  | .bot => True
  | .eq a p q => a.level < k ∧ p.ty = a ∧ q.ty = a
  | .mem a p q => a.level+1 < k ∧ p.ty = a ∧ q.ty = .set a
  | .neg z => Shape k z
  | .imp z b | .and z b | .or z b => Shape k z ∧ Shape k b
  | .all a z | .ex a z => a.level < k ∧ Shape k z

theorem fitsShape (l : c.length = k) (a : x.wf c = true) : Shape k x := by
  induction x generalizing c with
  | bot => trivial
  | eq | mem =>
    simp only [Fm.wf,tm_has,Bool.and_eq_true,Ctx.allows,decide_eq_true_eq,SortTy.level,l] at a
    exact ⟨a.1.1,a.1.2.2,a.2.2⟩
  | neg _ h => exact h l a
  | imp _ _ h i | and _ _ h i | or _ _ h i =>
    simp only [Fm.wf,Bool.and_eq_true] at a
    exact ⟨h l a.1,i l a.2⟩
  | all _ _ h | ex _ _ h =>
    simp only [Fm.wf,Bool.and_eq_true,Ctx.allows,decide_eq_true_eq,l] at a
    exact ⟨a.1,h ((Ctx.push_length _ _).trans l) a.2⟩

theorem Shape.assign (a : Shape k x) (r : Assign.Map) : Shape k (Assign.fm r x) := by
  induction x generalizing r <;> simp_all [Shape,Assign.fm,Assign.tm_ty]

theorem Shape.sub (a : Shape k x) (e : u.ty = s) (i : Nat) : Shape k (x.subst s i u) := by
  rw [←Assign.fm_pick e]
  exact a.assign _

theorem moreSpace (c : Ctx) {i j : Nat} (h : i ≤ j) :
    Ren.Sound (large c i) (large c j) Ren.idMap := by
  refine ⟨(larger c i).1.symm.trans (larger c j).1,?_⟩
  intro t g z e
  have a := (Ren.ok (larger c i).1 _).trans g
  rw [largeEq a] at e ⊢
  unfold Ren.idMap
  omega

theorem Shape.fit (a : Shape k x) (l : c.length = k) :
    ∃ i, x.wf (large c i) = true := by
  induction x with
  | bot => exact ⟨0,rfl⟩
  | eq t p q =>
    obtain ⟨b,h,e⟩ := a
    have g : c.allows t = true := by simp [Ctx.allows,l,b]
    obtain ⟨i,s⟩ := largeTerm g h
    obtain ⟨j,w⟩ := largeTerm g e
    have v := (moreSpace c (Nat.le_max_left i j)).tmOK s
    have u := (moreSpace c (Nat.le_max_right i j)).tmOK w
    rw [Ren.id_tm] at v u
    exact ⟨max i j,by simp [Fm.wf,v,u,←Ren.ok (larger c (max i j)).1,g]⟩
  | mem t p q =>
    obtain ⟨b,h,e⟩ := a
    have g : c.allows (.set t) = true := by simp [Ctx.allows,l,SortTy.level,b]
    obtain ⟨i,s⟩ := largeTerm (below g) h
    obtain ⟨j,w⟩ := largeTerm g e
    have v := (moreSpace c (Nat.le_max_left i j)).tmOK s
    have u := (moreSpace c (Nat.le_max_right i j)).tmOK w
    rw [Ren.id_tm] at v u
    exact ⟨max i j,by simp [Fm.wf,v,u,←Ren.ok (larger c (max i j)).1,g]⟩
  | neg _ h => exact h a
  | imp _ _ h l | and _ _ h l | or _ _ h l =>
    obtain ⟨i,s⟩ := h a.1
    obtain ⟨j,w⟩ := l a.2
    have v := (moreSpace c (Nat.le_max_left i j)).fmOK s
    have u := (moreSpace c (Nat.le_max_right i j)).fmOK w
    rw [Ren.id_fm] at v u
    exact ⟨max i j,by simp [Fm.wf,v,u]⟩
  | ex s y h | all s y h =>
    obtain ⟨i,v⟩ := h a.2
    have g : (large c i).allows s = true := by
      simp only [Ctx.allows,←(larger c i).1,l,decide_eq_true_eq]; exact a.1
    have b : Ren.Sound (large c i) ((large c i).push s) Ren.idMap := by
      refine ⟨(Ctx.push_length _ _).symm,?_⟩
      intro t e z u
      rw [depth e]
      unfold Ren.idMap under; split <;> omega
    have w := b.fmOK v
    rw [Ren.id_fm] at w
    exact ⟨i,by simp [Fm.wf,g,w]⟩

theorem Shape.ready (a : Shape k x) : Ready k x := by
  have l : (Ctx.empty k).length = k := by simp [Ctx.empty]
  obtain ⟨i,h⟩ := a.fit l
  exact ⟨_,(larger _ i).1.symm.trans l,h⟩

theorem shapeIff : Shape k x ↔ Ready k x :=
  ⟨Shape.ready, by rintro ⟨c,l,h⟩; exact fitsShape l h⟩

end Z3Source.Diagram


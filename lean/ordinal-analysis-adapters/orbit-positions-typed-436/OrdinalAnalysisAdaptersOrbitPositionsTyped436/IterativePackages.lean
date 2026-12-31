import OrdinalAnalysisAdaptersOrbitPositionsTyped436.IterativeChurchTrees
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 1000000
namespace NativeLongAsk.IterativeCollapseTerms
open OrderPotential OrderFormation OrderGradedTyping IterativeCollapseTypes
variable {g : Nat} {Δ : List Kind} {Γ : List Ty} {P A R : Ty}

theorem mFieldsG (hp : Graded g Δ P .star) (ha : Graded g Δ A .star) : ∀ b ∈ MFields P A, Graded g Δ b .star := by
  intro a h
  simp only [MFields,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact cnGraded _ _
  · exact .arr (cnGraded _ _) (cnGraded _ _)
  · exact .arr (cnGraded _ _) (JG _ _)
  · exact ha
  · exact .arr ha ha
  · exact .arr (.arr (cnGraded _ _) ha) ha
  · exact .arr ha (.arr ha ha)
  · exact foldTypeG hp ha
  · exact .arr (cnGraded _ _) (.arr (.arr hp ha) ha)
  · exact .arr ha hp
  · exact .arr (cnGraded _ _) (.arr hp ha)
  · exact .arr (cnGraded _ _) ha

/-- Typed view of the twelve fields. -/
structure Package (g : Nat) (Δ : List Kind) (Γ : List Ty) (P A : Ty) where
  tag : Tm g Δ Γ CN
  contains : Tm g Δ Γ (.arr CN CN)
  index : Tm g Δ Γ (.arr CN J)
  zero : Tm g Δ Γ A
  succ : Tm g Δ Γ (.arr A A)
  num : Tm g Δ Γ (.arr (.arr CN A) A)
  add : Tm g Δ Γ (arrows [A,A] A)
  fold : Tm g Δ Γ (foldType P A)
  high : Tm g Δ Γ (arrows [CN,.arr P A] A)
  vec : Tm g Δ Γ (.arr A P)
  extract : Tm g Δ Γ (arrows [CN,P] A)
  seed : Tm g Δ Γ (.arr CN A)

def Package.pack (p : Package g Δ Γ P A) (hp : Graded g Δ P .star) (ha : Graded g Δ A .star) : Tm g Δ Γ (M P A) :=
  mkRecord (.cons p.tag (.cons p.contains (.cons p.index (.cons p.zero (.cons p.succ (.cons p.num
    (.cons p.add (.cons p.fold (.cons p.high (.cons p.vec (.cons p.extract (.cons p.seed .nil)))))))))))) (mFieldsG hp ha)

def Package.unpack (m : Tm g Δ Γ (M P A)) (hp : Graded g Δ P .star) (ha : Graded g Δ A .star) : Package g Δ Γ P A := by
  let get {b : Ty} (i : Field (MFields P A) b) := project m i (mFieldsG hp ha)
  exact {
    tag := get (.first _ _)
    contains := get (.next (.first _ _))
    index := get (.next (.next (.first _ _)))
    zero := get (.next (.next (.next (.first _ _))))
    succ := get (.next (.next (.next (.next (.first _ _)))))
    num := get (.next (.next (.next (.next (.next (.first _ _))))))
    add := get (.next (.next (.next (.next (.next (.next (.first _ _)))))))
    fold := get (.next (.next (.next (.next (.next (.next (.next (.first _ _))))))))
    high := get (.next (.next (.next (.next (.next (.next (.next (.next (.first _ _)))))))))
    vec := get (.next (.next (.next (.next (.next (.next (.next (.next (.next (.first _ _))))))))))
    extract := get (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.first _ _)))))))))))
    seed := get (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.next (.first _ _)))))))))))) }

theorem plFieldsG : ∀ b ∈ [.arr CN W,L], Graded g Δ b .star := by
  intro b h; simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact .arr (cnGraded _ _) (WG _ _)
  · exact LG _ _
def plPair (bank : Tm g Δ Γ (.arr CN W)) (top : Tm g Δ Γ L) : Tm g Δ Γ PL :=
  mkRecord (.cons bank (.cons top .nil)) plFieldsG
def plBank (p : Tm g Δ Γ PL) : Tm g Δ Γ (.arr CN W) := project p (.first _ _) plFieldsG
def plTop (p : Tm g Δ Γ PL) : Tm g Δ Γ L := project p (.next (.first _ _)) plFieldsG

/-- A general type substitution lemma for the record package syntax. -/
theorem arrowsSub (s : Nat → Ty) (l : List Ty) (r : Ty) :
    (arrows l r).sub s = arrows (l.map (fun a => a.sub s)) (r.sub s) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [arrows,Ty.sub,ih]

theorem recordSub (s : Nat → Ty) (l : List Ty) :
    (record l).sub s = record (l.map (fun a => a.sub s)) := by
  unfold record
  simp only [Ty.sub,arrowsSub,Ty.upSub,List.map_map,Function.comp_def]
  congr 3
  apply List.map_congr_left
  intro a _
  rw [Ty.sub_ren,Ty.ren_sub]
  rfl

theorem foldTypeSub (s : Nat → Ty) (P A : Ty) :
    (foldType P A).sub s = foldType (P.sub s) (A.sub s) := by
  have lift (a : Ty) : (a.ren (·+1)).sub (Ty.upSub s) = (a.sub s).ren (·+1) := by
    rw [Ty.sub_ren,Ty.ren_sub]; rfl
  have cn (f : Nat → Ty) : CN.sub f = CN := Ty.subClosed Ty.cnClosed (fun _ h => by omega)
  unfold foldType
  simp [Ty.sub,arrowsSub,Ty.upSub,Ty.sub,cn,lift]

theorem mSub (s : Nat → Ty) (P A : Ty) :
    (M P A).sub s = M (P.sub s) (A.sub s) := by
  have cn (f : Nat → Ty) : CN.sub f = CN := Ty.subClosed Ty.cnClosed (fun _ h => by omega)
  have jc : Ty.ClosedAt 0 J := by simp [J,arrows,CN,Ty.ClosedAt]
  have j (f : Nat → Ty) : J.sub f = J := Ty.subClosed jc (fun _ h => by omega)
  simp [M,recordSub,MFields,Ty.sub,arrowsSub,cn,j,foldTypeSub]

#print axioms Package.pack
#print axioms Package.unpack
#print axioms plPair
#print axioms plBank
#print axioms plTop
#print axioms mSub
end NativeLongAsk.IterativeCollapseTerms

import ParameterFreeReadersCoding.GroupedAnalyticPlan
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace ParameterFreeReaders.Buchholz.ID.Candidates
open ParameterFreeReaders

def maxList : List Nat→Nat
  | []=>0
  | a::as=>max a (maxList as)

theorem maxListUpper (xs : List Nat) (a : Nat) (h : a∈xs) : a≤maxList xs := by
  induction xs with
  | nil=>cases h
  | cons b bs ih=>
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem maxListWitness (xs : List Nat) (h : xs≠[]) : maxList xs∈xs := by
  induction xs with
  | nil=>contradiction
  | cons a as ih=>
    by_cases he:as=[]
    · subst as; simp [maxList]
    · by_cases hle:a≤maxList as
      · simp [maxList,Nat.max_eq_right hle,ih he]
      · simp [maxList,Nat.max_eq_left (Nat.le_of_not_ge hle)]

def nextDepth (ds : List Nat) (A : NamedTy) : Nat :=
  1+maxList (A.references.map (fun i=>ds[i]?.getD 0))

def depthTable (D : List NamedTy) : List Nat :=
  D.foldl (fun ds A=>ds++[nextDepth ds A]) []

def aliasDepth (D : List NamedTy) (i : Nat) : Nat := (depthTable D)[i]?.getD 0
def dependencyHeight (D : List NamedTy) : Nat := maxList (depthTable D)

theorem depthTableSnoc (D : List NamedTy) (A : NamedTy) :
    depthTable (D++[A])=depthTable D++[nextDepth (depthTable D) A] := by
  simp [depthTable,List.foldl_append]

theorem depthTableLength (D : List NamedTy) : (depthTable D).length=D.length := by
  have aux : ∀ (D : List NamedTy) (ds : List Nat),
      (D.foldl (fun ds A=>ds++[nextDepth ds A]) ds).length=ds.length+D.length := by
    intro D
    induction D with
    | nil=>simp
    | cons A D ih=>
      intro ds
      simp [List.foldl_cons,ih,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  simpa [depthTable] using aux D []

theorem aliasDepthOld (D : List NamedTy) (A : NamedTy) (j : Nat) (hj:j<D.length) :
    aliasDepth (D++[A]) j=aliasDepth D j := by
  unfold aliasDepth
  rw [depthTableSnoc,List.getElem?_append_left (by simpa [depthTableLength] using hj)]

theorem aliasDepthNew (D : List NamedTy) (A : NamedTy) :
    aliasDepth (D++[A]) D.length=nextDepth (depthTable D) A := by
  unfold aliasDepth
  rw [depthTableSnoc,List.getElem?_append_right (by simp [depthTableLength])]
  simp [depthTableLength]

theorem aliasDepthPositiveAndStrict {D : List NamedTy} (bank : Acyclic D) :
    ∀ j A,D[j]?=some A → 0<aliasDepth D j ∧ ∀ k∈A.references,aliasDepth D k<aliasDepth D j := by
  induction bank with
  | nil=>intro j A he; simp at he
  | @snoc D C bank hg hc hh ih=>
    intro j A he
    by_cases hj:j<D.length
    · rw [List.getElem?_append_left hj] at he
      have hd:=ih j A he
      constructor
      · rw [aliasDepthOld _ _ _ hj]; exact hd.1
      · intro k hk
        have hN := acyclicLookup bank he
        have hlt:=refsBelow A j hN.2.2 k hk
        rw [aliasDepthOld _ _ _ (by omega),aliasDepthOld _ _ _ hj]
        exact hd.2 k hk
    · have hl:=List.getElem?_eq_some_iff.mp he |>.1
      simp only [List.length_append,List.length_singleton] at hl
      have e:j=D.length:=by omega
      subst j
      have e':A=C:=by simpa using he.symm
      subst A
      rw [aliasDepthNew]
      constructor
      · unfold nextDepth; omega
      · intro k hk
        have hlt:=refsBelow C D.length hh k hk
        rw [aliasDepthOld _ _ _ hlt]
        have hM:=maxListUpper (C.references.map (fun i=>(depthTable D)[i]?.getD 0))
          ((depthTable D)[k]?.getD 0) (List.mem_map.mpr ⟨k,hk,rfl⟩)
        unfold nextDepth aliasDepth
        omega

theorem aliasDepthBound (D : List NamedTy) (j : Nat) (hj:j<D.length) :
    aliasDepth D j≤dependencyHeight D := by
  have he:j<(depthTable D).length:=by simpa [depthTableLength] using hj
  unfold aliasDepth dependencyHeight
  rw [List.getElem?_eq_getElem he]
  exact maxListUpper _ _ (List.getElem_mem _)

theorem actualDepthSchedule {D : List NamedTy} (bank : Acyclic D) :
    AliasDepthSchedule D (aliasDepth D) (dependencyHeight D) := by
  intro j A he
  have h:=aliasDepthPositiveAndStrict bank j A he
  exact ⟨h.1,aliasDepthBound D j (List.getElem?_eq_some_iff.mp he |>.1),h.2⟩

/-- A dependency chain of length n ending at declaration j. -/
inductive DependencyChain (D : List NamedTy) : Nat→Nat→Prop where
  | singleton {j A} : D[j]?=some A → DependencyChain D j 1
  | extend {j A k n} : D[j]?=some A → k∈A.references →
      DependencyChain D k n → DependencyChain D j (n+1)

theorem dependencyChainBound {D : List NamedTy} (bank : Acyclic D)
    {j n : Nat} (C : DependencyChain D j n) : n≤aliasDepth D j := by
  induction C with
  | singleton he=>have h:=aliasDepthPositiveAndStrict bank _ _ he;omega
  | extend he hk C ih=>
    have h:=aliasDepthPositiveAndStrict bank _ _ he
    have hl:=h.2 _ hk
    omega

theorem dependencyChainAttain {D : List NamedTy} (bank : Acyclic D) :
    ∀ j A,D[j]?=some A → DependencyChain D j (aliasDepth D j) := by
  intro j
  induction j using Nat.strongRecOn with
  | ind j ih=>
    intro A he
    have hJ:=List.getElem?_eq_some_iff.mp he |>.1
    have hA:=acyclicLookup bank he
    -- The j-th table entry was formed from the prefix of declarations.
    have hDepth : aliasDepth D j = 1+maxList (A.references.map (aliasDepth D)) := by
      have aux : ∀ (D : List NamedTy) (bank : Acyclic D) j A,
          D[j]?=some A → aliasDepth D j=1+maxList (A.references.map (aliasDepth D)) := by
        intro E hE
        induction hE with
        | nil=>intro j A he; simp at he
        | @snoc E C hE hg hc hh ihE=>
          intro k A he
          by_cases hk:k<E.length
          · rw [List.getElem?_append_left hk] at he
            rw [aliasDepthOld _ _ _ hk,ihE k A he]
            congr 2
            apply List.map_congr_left
            intro q hq
            have hA:=acyclicLookup hE he
            have hlt:=refsBelow A k hA.2.2 q hq
            exact (aliasDepthOld _ _ _ (by omega)).symm
          · have hL:=List.getElem?_eq_some_iff.mp he |>.1
            simp only [List.length_append,List.length_singleton] at hL
            have e:k=E.length:=by omega
            subst k
            have e':A=C:=by simpa using he.symm
            subst A
            rw [aliasDepthNew]
            unfold nextDepth
            congr 2
            apply List.map_congr_left
            intro q hq
            exact (aliasDepthOld _ _ _ (refsBelow C E.length hh q hq)).symm
      exact aux D bank j A he
    rw [hDepth]
    by_cases hEmpty:A.references=[]
    · simp [hEmpty,maxList]
      exact .singleton he
    · have hMap : A.references.map (aliasDepth D)≠[] := by simpa using hEmpty
      obtain ⟨k,hk,heK⟩:=List.mem_map.mp (maxListWitness _ hMap)
      have hlt:=refsBelow A j hA.2.2 k hk
      have hkD:k<D.length:=by omega
      have heD:D[k]?=some D[k]:=List.getElem?_eq_some_iff.mpr ⟨hkD,rfl⟩
      have hchild:=ih k hlt D[k] heD
      rw [←heK]
      simpa [Nat.add_comm] using DependencyChain.extend he hk hchild

theorem dependencyHeightBound {D : List NamedTy} (bank : Acyclic D)
    {j n : Nat} (C : DependencyChain D j n) : n≤dependencyHeight D := by
  have hJ:j<D.length:=by cases C with
    | singleton he=>exact List.getElem?_eq_some_iff.mp he |>.1
    | extend he hk C=>exact List.getElem?_eq_some_iff.mp he |>.1
  exact Nat.le_trans (dependencyChainBound bank C) (aliasDepthBound D j hJ)

theorem dependencyHeightAttain {D : List NamedTy} (bank : Acyclic D) (h : D≠[]) :
    ∃ j,DependencyChain D j (dependencyHeight D) := by
  have hT:depthTable D≠[]:=by
    intro he
    have hl:=depthTableLength D
    rw [he] at hl
    exact h (List.eq_nil_iff_length_eq_zero.mpr hl.symm)
  obtain ⟨j,hj,he⟩:=List.mem_iff_getElem.mp (maxListWitness _ hT)
  have hj':j<D.length:=by simpa [depthTableLength] using hj
  have heD:D[j]?=some D[j]:=List.getElem?_eq_some_iff.mpr ⟨hj',rfl⟩
  refine ⟨j,?_⟩
  have hC:=dependencyChainAttain bank j D[j] heD
  have hE:aliasDepth D j=dependencyHeight D:=by
    unfold aliasDepth dependencyHeight
    rw [List.getElem?_eq_getElem hj]
    simpa using he
  rwa [hE] at hC

#print axioms actualDepthSchedule
#print axioms dependencyHeightBound
#print axioms dependencyHeightAttain
end ParameterFreeReaders.Buchholz.ID.Candidates

import ParameterFreeReaders.Positive

namespace ParameterFreeReaders

namespace Ty

/-- All universal subexpressions, including nested ones. -/
def universals : Ty → List Ty
  | .nat | .var _ => []
  | .arr a b => a.universals++b.universals
  | .all a => a.universals++[.all a]

theorem universalLevel {a u : Ty} (h : u∈a.universals) : u.level≤a.level := by
  induction a with
  | nat | var => cases h
  | arr a b ia ib =>
    rcases List.mem_append.mp h with h|h
    · exact Nat.le_trans (ia h) (Nat.le_max_left _ _)
    · exact Nat.le_trans (ib h) (Nat.le_max_right _ _)
  | all a ih =>
    rcases List.mem_append.mp h with h|h
    · exact Nat.le_trans (ih h) (Nat.le_succ _)
    · have he := List.mem_singleton.mp h; subst u; exact Nat.le_refl _

theorem universalShape {a u : Ty} (h : u∈a.universals) :
    ∃ b,u=.all b := by
  induction a with
  | nat | var => cases h
  | arr a b ia ib => rcases List.mem_append.mp h with h|h; exact ia h; exact ib h
  | all a ih =>
    rcases List.mem_append.mp h with h|h
    · exact ih h
    · exact ⟨a,List.mem_singleton.mp h⟩

theorem universalPF {a u : Ty} (ha : a.parameterFree) (h : u∈a.universals) : u.parameterFree := by
  induction a with
  | nat | var => cases h
  | arr a b ia ib =>
    rcases List.mem_append.mp h with h|h
    · exact ia ha.1 h
    · exact ib ha.2 h
  | all a ih =>
    rcases List.mem_append.mp h with h|h
    · exact ih ha.2 h
    · have he := List.mem_singleton.mp h; subst u; exact ha

theorem universalNested {a u v : Ty} (hu : u∈a.universals) (hv : v∈u.universals) :
    v∈a.universals := by
  induction a with
  | nat | var => cases hu
  | arr a b ia ib =>
    rcases List.mem_append.mp hu with hu|hu
    · exact List.mem_append.mpr (Or.inl (ia hu))
    · exact List.mem_append.mpr (Or.inr (ib hu))
  | all a ih =>
    rcases List.mem_append.mp hu with hu|hu
    · exact List.mem_append.mpr (Or.inl (ih hu))
    · have he := List.mem_singleton.mp hu; subst u; exact hv

theorem pfRename (a : Ty) (h : a.parameterFree) (r : Nat → Nat) : (a.rename r).parameterFree := by
  induction a generalizing r with
  | nat | var => trivial
  | arr a b ia ib => exact ⟨ia h.1 r,ib h.2 r⟩
  | all a ih =>
    have he : (Ty.all a).rename r=.all a := Ty.rename_closed (.all a) h.1 r
    rw [he]
    exact h

theorem universalsRename (a : Ty) (h : a.parameterFree) (r : Nat → Nat) :
    (a.rename r).universals=a.universals := by
  induction a generalizing r with
  | nat | var => rfl
  | arr a b ia ib => simp [Ty.rename,universals,ia h.1,ib h.2]
  | all a ih => rw [Ty.rename_closed (.all a) h.1 r]

/-- Replace each universal by a name from the finite roster; all
translated types are local. The actual type opening/gen rule later
unfolds/folds the corresponding closed declaration. -/
def localize (E : List Ty) : Ty → NamedTy
  | .nat => .nat
  | .var i => .var i
  | .arr a b => .arr (localize E a) (localize E b)
  | .all a => .named (E.idxOf (.all a))

theorem localizeLocal (E : List Ty) (a : Ty) : (a.localize E).localType := by
  induction a <;> simp [localize,NamedTy.localType, *]

theorem localizeGeneral (E : List Ty) (a : Ty) : (a.localize E).general := by
  induction a <;> simp [localize,NamedTy.general,localizeLocal, *]

theorem localizeClosed (E : List Ty) (a : Ty) {n : Nat} (h : a.closedAt n) :
    (a.localize E).closedAt n := by
  induction a with
  | nat | var => exact h
  | arr a b ia ib => exact ⟨ia h.1,ib h.2⟩
  | all => trivial

theorem localizeNames (E : List Ty) (a : Ty) (n : Nat)
    (h : ∀ u∈a.universals,E.idxOf u<n) : (a.localize E).namesBelow n := by
  induction a with
  | nat | var => trivial
  | arr a b ia ib =>
    exact ⟨ia (fun u hu=>h u (List.mem_append.mpr (Or.inl hu))),
      ib (fun u hu=>h u (List.mem_append.mpr (Or.inr hu)))⟩
  | all a => exact h (.all a) (List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)))

def Covered (E : List Ty) (a : Ty) : Prop := ∀ u∈a.universals,u∈E

theorem localizeValid (E : List Ty) (D : List NamedTy) (hD : D.length=E.length)
    (a : Ty) (ha : a.Covered E) : (a.localize E).Valid D :=
  ⟨localizeGeneral E a,localizeNames E a D.length (fun u hu=>by rw [hD]; exact List.idxOf_lt_length_of_mem (ha u hu))⟩

theorem localizeRename (E : List Ty) (a : Ty) (h : a.parameterFree) (r : Nat → Nat) :
    (a.rename r).localize E=(a.localize E).rename r := by
  induction a generalizing r with
  | nat | var => rfl
  | arr a b ia ib => simp [Ty.rename,localize,NamedTy.rename,ia h.1,ib h.2]
  | all a => rw [Ty.rename_closed (.all a) h.1 r]; rfl

theorem localizeSubst (E : List Ty) (a : Ty) (h : a.parameterFree) (s : Nat → Ty) :
    (a.subst s).localize E=(a.localize E).subst (fun i=>(s i).localize E) := by
  induction a generalizing s with
  | nat | var => rfl
  | arr a b ia ib => simp [Ty.subst,localize,NamedTy.subst,ia h.1,ib h.2]
  | all a => rw [Ty.subst_closed (.all a) h.1 s]; rfl

theorem localizeInstantiate (E : List Ty) (a b : Ty) (h : b.parameterFree) :
    (b.instantiate a).localize E=(b.localize E).instantiate (a.localize E) := by
  unfold Ty.instantiate NamedTy.instantiate
  rw [localizeSubst E b h]
  congr 1
  funext n
  cases n <;> rfl

end Ty

def aliasDecl (E : List Ty) : Ty → NamedTy
  | .all a => .all (a.localize E)
  | _ => .nat

def namedBank (E : List Ty) : List NamedTy := E.map (aliasDecl E)

structure AliasRoster (E : List Ty) : Prop where
  shape : ∀ a∈E,∃ b,a=.all b ∧ a.parameterFree
  earlier : ∀ i b,E[i]?=some (.all b) → ∀ u∈b.universals,E.idxOf u<i

theorem AliasRoster.bankAcyclic {E : List Ty} (h : AliasRoster E) : Acyclic (namedBank E) := by
  have aux : ∀ n,n≤E.length → Acyclic ((namedBank E).take n) := by
    intro n
    induction n with
    | zero => intro _; exact .nil
    | succ n ih =>
      intro hn
      have hlt : n<(namedBank E).length := by simp [namedBank]; omega
      rw [List.take_succ_eq_append_getElem hlt]
      have hmem : E[n]∈E := List.getElem_mem _
      obtain ⟨b,hb,hpf⟩ := h.shape _ hmem
      have he : (namedBank E)[n]=.all (b.localize E) := by simp [namedBank,hb,aliasDecl]
      rw [he]
      refine .snoc (ih (by omega)) ?_ ?_ ?_
      · exact Ty.localizeGeneral E b
      · have hc : b.closedAt 1 := by rw [hb] at hpf; exact hpf.1
        exact Ty.localizeClosed E b hc
      · apply Ty.localizeNames
        intro u hu
        have hidx : E[n]?=some (.all b) := by rw [List.getElem?_eq_getElem (by omega),hb]
        simpa [namedBank,List.length_take,Nat.min_eq_left (by omega : n≤E.length)] using h.earlier n b hidx u hu
  have h' := aux E.length (Nat.le_refl _)
  have he : (namedBank E).length≤E.length := by simp [namedBank]
  rwa [List.take_of_length_le he] at h'

theorem AliasRoster.lookupUniversal {E : List Ty} (_h : AliasRoster E)
    (b : Ty) (hb : .all b∈E) :
    (namedBank E)[E.idxOf (.all b)]?=some (.all (b.localize E)) := by
  rw [namedBank,List.getElem?_map]
  rw [List.getElem?_eq_getElem (List.idxOf_lt_length_of_mem hb),List.getElem_idxOf (List.idxOf_lt_length_of_mem hb)]
  rfl

def aliasOrder (a b : Ty) : Bool := a.level≤b.level

def aliasPool (pool : List Ty) : List Ty := (pool.flatMap Ty.universals).mergeSort aliasOrder

theorem aliasPoolMem (pool : List Ty) (a : Ty) :
    a∈aliasPool pool ↔ ∃ b∈pool,a∈b.universals := by
  rw [aliasPool,(List.mergeSort_perm _ _).mem_iff,List.mem_flatMap]

theorem aliasPoolCovers (pool : List Ty) {a : Ty} (ha : a∈pool) : a.Covered (aliasPool pool) :=
  fun u hu=>(aliasPoolMem pool u).mpr ⟨a,ha,hu⟩

theorem aliasPoolRoster (pool : List Ty) (hp : ∀ a∈pool,a.parameterFree) :
    AliasRoster (aliasPool pool) := by
  refine ⟨?_,?_⟩
  · intro a ha
    obtain ⟨b,hb,hu⟩ := (aliasPoolMem pool a).mp ha
    obtain ⟨c,hc⟩ := Ty.universalShape hu
    exact ⟨c,hc,Ty.universalPF (hp b hb) hu⟩
  · intro i b hi u hu
    let E := aliasPool pool
    have hbi : .all b∈E := List.mem_of_getElem? hi
    obtain ⟨a,ha,hb⟩ := (aliasPoolMem pool (.all b)).mp hbi
    have hu' : u∈E := (aliasPoolMem pool u).mpr ⟨a,ha,Ty.universalNested hb (List.mem_append.mpr (Or.inl hu))⟩
    have hpw : E.Pairwise (fun a b=>aliasOrder a b=true) := by
      change (aliasPool pool).Pairwise (fun a b=>aliasOrder a b=true)
      unfold aliasPool
      exact List.pairwise_mergeSort
        (le:=aliasOrder) (fun a b c h₁ h₂=>by
          simp [aliasOrder] at h₁ h₂ ⊢
          omega)
        (fun a b=>by simp [aliasOrder]; omega) (pool.flatMap Ty.universals)
    have hidx := List.idxOf_lt_length_of_mem hu'
    have hi' : i<E.length := by obtain ⟨h,_⟩ := List.getElem?_eq_some_iff.mp hi; exact h
    have huval := List.getElem_idxOf hidx
    obtain ⟨hi'',hbval⟩ := List.getElem?_eq_some_iff.mp hi
    have hl := Ty.universalLevel hu
    by_cases hgood : E.idxOf u<i
    · exact hgood
    · exfalso
      have hge : i≤E.idxOf u := by omega
      rcases Nat.eq_or_lt_of_le hge with he|he
      · subst i
        have he' : u=.all b := huval.symm.trans hbval
        rw [he'] at hl
        change b.level+1≤b.level at hl
        omega
      · have hc := hpw.rel_getElem_of_lt hi' hidx he
        change decide ((E[i]).level≤(E[E.idxOf u]).level)=true at hc
        rw [hbval,huval] at hc
        have hval : b.level+1≤u.level := of_decide_eq_true hc
        omega

#print axioms aliasPoolRoster
#print axioms AliasRoster.bankAcyclic
#print axioms Ty.localizeInstantiate

end ParameterFreeReaders

namespace ParameterFreeReaders

def NamedTy.references : NamedTy → List Nat
  | .nat | .var _ => []
  | .named i => [i]
  | .arr a b => a.references++b.references
  | .all a => a.references

theorem Ty.localizeReference (E : List Ty) (a : Ty) {i : Nat}
    (h : i∈(a.localize E).references) :
    ∃ u∈a.universals,i=E.idxOf u := by
  induction a with
  | nat | var => cases h
  | arr a b ia ib =>
    rcases List.mem_append.mp h with h|h
    · obtain ⟨u,hu,he⟩ := ia h
      exact ⟨u,List.mem_append.mpr (Or.inl hu),he⟩
    · obtain ⟨u,hu,he⟩ := ib h
      exact ⟨u,List.mem_append.mpr (Or.inr hu),he⟩
  | all a =>
    exact ⟨.all a,List.mem_append.mpr (Or.inr (List.mem_singleton.mpr rfl)),List.mem_singleton.mp h⟩

def aliasLevel (E : List Ty) (i : Nat) : Nat := ((E[i]?).getD .nat).level

/-- The genuine dependency grade of a closed universal is its
original nesting level. Every actually referenced declaration
has strictly smaller grade, so same-grade rows can be grouped. -/
theorem aliasPoolLevel (pool : List Ty) (hpf : ∀ a∈pool,a.parameterFree) (m : Nat)
    (hl : ∀ a∈pool,a.level≤m) :
    ∀ i A,(namedBank (aliasPool pool))[i]?=some A →
      0<aliasLevel (aliasPool pool) i ∧ aliasLevel (aliasPool pool) i≤m ∧
        ∀ j∈A.references,aliasLevel (aliasPool pool) j<aliasLevel (aliasPool pool) i := by
  let E := aliasPool pool
  intro i A hi
  have hR := aliasPoolRoster pool hpf
  change (E.map (aliasDecl E))[i]?=some A at hi
  rw [List.getElem?_map] at hi
  cases he : E[i]? with
  | none => simp [he] at hi
  | some a =>
    simp [he] at hi
    subst A
    obtain ⟨b,rfl,_⟩ := hR.shape a (List.mem_of_getElem? he)
    obtain ⟨c,hc,hsub⟩ := (aliasPoolMem pool (.all b)).mp (List.mem_of_getElem? he)
    have hlev := Nat.le_trans (Ty.universalLevel hsub) (hl c hc)
    change 0<aliasLevel E i ∧ aliasLevel E i≤m ∧
      ∀ j∈(aliasDecl E (.all b)).references,aliasLevel E j<aliasLevel E i
    refine ⟨?_,?_,?_⟩
    · unfold aliasLevel; rw [he]; simp [Ty.level]
    · unfold aliasLevel; rw [he]; exact hlev
    intro j hj
    obtain ⟨u,hu,rfl⟩ := Ty.localizeReference E b hj
    have hji := hR.earlier i b he u hu
    have hi' : i<E.length := by obtain ⟨h,_⟩ := List.getElem?_eq_some_iff.mp he; exact h
    have hj' : E.idxOf u<E.length := Nat.lt_trans hji hi'
    have hej : E[E.idxOf u]?=some u := by rw [List.getElem?_eq_getElem hj',List.getElem_idxOf hj']
    have hu' := Ty.universalLevel hu
    unfold aliasLevel; rw [hej,he]
    change u.level<b.level+1
    omega

#print axioms aliasPoolLevel

end ParameterFreeReaders

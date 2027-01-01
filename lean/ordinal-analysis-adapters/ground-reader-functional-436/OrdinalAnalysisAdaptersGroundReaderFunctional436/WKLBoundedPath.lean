import OrdinalAnalysisAdaptersGroundReaderFunctional436.FiniteBranch
import OrdinalAnalysisAdaptersGroundReaderFunctional436.WKLSimple
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Ground.Elementary.WKLFinite
open Ground.RelativeFrontend L2Logic.WKL0

abbrev F := Nat→Nat
def treeCheck (T : F) (m : Nat) : Prop :=
  T 0≠0 ∧ (0<m→(T (m+m)=0 ∨ T (m+m+1)=0)→T m=0)
def reachCheck (T : F) (m n : Nat) : Prop := m<n ∧ T n=0
def antecedent (T a : F) (m : Nat) : Prop := treeCheck T m ∧ reachCheck T m (a m)
def consequent (T B g : F) (m : Nat) : Prop :=
  treeCheck B m ∧ (B m=0→T m=0) ∧ ¬(B (m+m)=0 ∧ B (m+m+1)=0) ∧ reachCheck B m (g m)

theorem ancestorLe (k i : Nat) : ancestor k i≤k := by
  induction i with
  | zero=>exact Nat.le_refl _
  | succ i ih=>simp only [ancestor]; omega

theorem localParent {T : F} {k L : Nat}
    (h : ∀ m≤L,treeCheck T m) (hk : 2≤k) (hL : k≤L) (mem : T k=0) :
    T (k/2)=0 := by
  have z:= (h (k/2) (by omega)).2 (by omega)
  apply z
  by_cases e:k%2=0
  · left; rw [show k/2+k/2=k by omega]; exact mem
  · right; rw [show k/2+k/2+1=k by omega]; exact mem

theorem boundedLayer {T : F} {k L N : Nat}
    (h : ∀ m≤L,treeCheck T m) (hm : T k=0) (hl : k≤L) (large : 2^N≤k) :
    ∃ j≤k,T j=0 ∧ InLayer N j := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases small : k<2^(N+1)
    · exact ⟨k,Nat.le_refl _,hm,large,small⟩
    · have pos : 0<2^N := Nat.pow_pos (by decide)
      rw [Nat.pow_succ] at small
      have z : 2≤k:=by omega
      obtain ⟨j,hj,hT,layer⟩:=ih (k/2) (by omega)
        (localParent h z hl hm) (by omega) (by omega)
      exact ⟨j,by omega,hT,layer⟩

theorem boundedAncestor {T : F} {k L N : Nat}
    (h : ∀ m≤L,treeCheck T m) (hm : T k=0) (hl : k≤L) (layer : InLayer N k) :
    ∀ i≤N,T (ancestor k i)=0 ∧ InLayer (N-i) (ancestor k i) := by
  intro i
  induction i with
  | zero=>intro _; simpa [ancestor] using And.intro hm layer
  | succ i ih=>
    intro hi
    obtain ⟨mem,l⟩:=ih (by omega)
    have de : N-i=(N-(i+1))+1 := by omega
    rw [de] at l
    have pos : 0<2^(N-(i+1)):=Nat.pow_pos (by decide)
    have large : 2≤ancestor k i := by
      have v:=l.1
      rw [Nat.pow_succ] at v
      omega
    exact ⟨localParent h large (Nat.le_trans (ancestorLe k i) hl) mem,layerParent l⟩

/-- A finite ancestor path of an explicitly supplied positive heap node.
This function is only used in the host witness; no infinite branch is
claimed computable. The eventual output is a bounded numerical search. -/
def selected (N k m : Nat) := ancestor k (N-m)
noncomputable def branchBits (N k : Nat) : F := fun j=>
  if ∃ m≤N,selected N k m=j then 0 else 1
def branchReach (N k : Nat) : F := fun m=>if m<N then selected N k (m+1) else 0
def reachBound (m : Nat) := 2^(m+2)

theorem selectedLayer {N k m : Nat} (layer : InLayer N k) (hm : m≤N) :
    InLayer m (selected N k m) := by
  have aux : ∀ i≤N, InLayer (N-i) (ancestor k i) := by
    intro i
    induction i with
    | zero=>intro _; simpa [ancestor] using layer
    | succ i ih=>
      intro hi
      have e:=ih (by omega)
      rw [show N-i=(N-(i+1))+1 by omega] at e
      exact layerParent e
  simpa only [selected,show N-(N-m)=m by omega] using aux (N-m) (by omega)

theorem selectedParent {N k m : Nat} (hm : m<N) :
    selected N k m=selected N k (m+1)/2 := by
  unfold selected
  rw [show N-m=N-(m+1)+1 by omega]
  rfl

theorem branchBitsRead (N k j : Nat) :
    branchBits N k j=0↔∃ m≤N,selected N k m=j := by
  classical
  unfold branchBits
  split <;> simp_all

theorem branchBitsBound (N k j : Nat) : branchBits N k j≤1 := by
  classical
  unfold branchBits
  split <;> omega

theorem branchReachBound {N k : Nat} (layer : InLayer N k) (m : Nat) :
    branchReach N k m≤reachBound m := by
  unfold branchReach reachBound
  split
  · rename_i hm
    have h:=(selectedLayer layer (show m+1≤N by omega)).2
    change selected N k (m+1)<2^(m+2) at h
    exact Nat.le_of_lt h
  · exact Nat.zero_le _

theorem powExceeds (m : Nat) : m<2^(m+1) := by
  induction m with
  | zero=>decide
  | succ m ih=>rw [Nat.pow_succ]; omega

theorem branchLocal {T : F} {N k L : Nat} (tree : ∀ m≤L,treeCheck T m)
    (layer : InLayer N k) (mem : T k=0) (hk : k≤L) :
    ∀ m<N, consequent T (branchBits N k) (branchReach N k) m := by
  have hsel (i : Nat) (hi : i≤N) : T (selected N k i)=0 :=
    (boundedAncestor tree mem hk layer (N-i) (by omega)).1
  have hzero : branchBits N k 0≠0 := by
    intro h
    obtain ⟨i,hi,e⟩:=(branchBitsRead _ _ _).mp h
    have l:=(selectedLayer layer hi).1
    rw [e] at l
    have pos : 0<2^i:=Nat.pow_pos (by decide)
    omega
  have hedge (x : Nat) (pos : 0<x) (children :
      branchBits N k (x+x)=0 ∨ branchBits N k (x+x+1)=0) : branchBits N k x=0 := by
    have ex : ∃ i≤N,selected N k i=x+x ∨ selected N k i=x+x+1 := by
      rcases children with c|c
      · obtain ⟨i,hi,e⟩:=(branchBitsRead _ _ _).mp c
        exact ⟨i,hi,.inl e⟩
      · obtain ⟨i,hi,e⟩:=(branchBitsRead _ _ _).mp c
        exact ⟨i,hi,.inr e⟩
    obtain ⟨i,hi,e⟩:=ex
    have ip : 0<i := by
      by_cases z:i=0
      · subst i
        have l:=selectedLayer layer hi
        simp [InLayer] at l
        rcases e with e|e <;> omega
      · omega
    apply (branchBitsRead _ _ _).mpr
    refine ⟨i-1,by omega,?_⟩
    have par:=selectedParent (k:=k) (show i-1<N by omega)
    rw [show i-1+1=i by omega] at par
    rcases e with e|e <;> omega
  have hfork (x : Nat) : ¬(branchBits N k (x+x)=0 ∧ branchBits N k (x+x+1)=0) := by
    intro h
    obtain ⟨i,hi,ei⟩:=(branchBitsRead _ _ _).mp h.1
    obtain ⟨j,hj,ej⟩:=(branchBitsRead _ _ _).mp h.2
    have li:=selectedLayer layer hi
    have lj:=selectedLayer layer hj
    rw [ei] at li
    rw [ej] at lj
    have same : InLayer i (x+x+1) := by
      refine ⟨by have :=li.1; omega,?_⟩
      have upper:=li.2
      rw [Nat.pow_succ] at upper ⊢
      omega
    have e:=layerIndexUnique same lj
    subst j
    omega
  intro m hm
  refine ⟨⟨hzero,hedge m⟩,?_,hfork m,?_⟩
  · intro h
    obtain ⟨i,hi,e⟩:=(branchBitsRead _ _ _).mp h
    rw [←e]
    exact hsel i hi
  · unfold reachCheck branchReach
    rw [ite_eq_left hm]
    refine ⟨Nat.lt_of_lt_of_le (powExceeds m) (selectedLayer layer (show m+1≤N by omega)).1,?_⟩
    exact (branchBitsRead _ _ _).mpr ⟨m+1,by omega,rfl⟩

def testBound (a : F) (N : Nat) : Nat := 2^N+a (2^N)

/-- For every finite depth, either an actual antecedent matrix failure
occurs within the explicit numerical bound, or one finite branch works
for all challenges strictly below that depth. No global tree premise. -/
theorem finiteAlternative (T a : F) (N : Nat) :
    (∃ m≤testBound a N,¬antecedent T a m) ∨
      ∃ B g : F,(∀ j,B j≤1) ∧ (∀ j,g j≤reachBound j) ∧
        ∀ m<N,consequent T B g m := by
  classical
  by_cases fail : ∃ m≤testBound a N,¬antecedent T a m
  · exact Or.inl fail
  · right
    have ha : ∀ m≤testBound a N,antecedent T a m := by
      intro m hm
      apply Classical.byContradiction; intro hn
      exact fail ⟨m,hm,hn⟩
    have htree : ∀ m≤testBound a N,treeCheck T m := fun m hm=>(ha m hm).1
    have hreach := (ha (2^N) (by unfold testBound; omega)).2
    have hab : a (2^N)≤testBound a N := Nat.le_add_left _ _
    obtain ⟨k,hk,mem,layer⟩:=boundedLayer (T:=T) (k:=a (2^N)) (L:=testBound a N) (N:=N) htree hreach.2
      hab (Nat.le_of_lt hreach.1)
    exact ⟨branchBits N k,branchReach N k,branchBitsBound _ _,branchReachBound layer,
      branchLocal htree layer mem (Nat.le_trans hk hab)⟩

#print axioms finiteAlternative
end Ground.Elementary.WKLFinite

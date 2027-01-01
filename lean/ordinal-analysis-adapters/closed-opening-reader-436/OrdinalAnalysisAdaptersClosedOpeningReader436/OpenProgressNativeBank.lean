import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressRelationScope
import OrdinalAnalysisAdaptersClosedOpeningReader436.OpenProgressSkolemScope
import GradedClockArithmetic.ClosedOpening.Layers
set_option autoImplicit false
namespace ParameterFreeReaders.Buchholz.ID.OpenProgress
open Aperture.Bridge PRSource
open Aperture.Graded.Port.Numerical
open L2Logic.Pi11CA0.Tests (Layer)
open L2Logic.Arithmetized (Relation)

def tableGuard (l : Layer) (k : Nat) (F : Formula) : Formula :=
  .all (.disj (graphAtom (Layers.address l k (.proj 0 : PR 1)) [.var 0] (.var 1)).neg F)
def rootTest (i k : Nat) : Formula :=
  .ex (.conj (graphBody (Skolem.rootPR k) [.var 0]) (.row i (.var 0) true))
def tableRows (l : Layer) (i k : Nat) : Nat→Formula
  | 0=>.disj (.arith 0 [] true) (.arith 0 [] false)
  | s+1=>.conj (tableGuard l k (rootTest i k)) (tableRows l i (k+1) s)
def nextTable (l : Layer) (i : Nat) (old : Formula) : Formula :=
  .conj (tableGuard l 0 old) (tableRows l i 1 l.ps.length)

/-- The free initial set is the complement of the distinguished
progress predicate on the shifted numerical history order. -/
def inputTable : Formula := .arith 1 [NTerm.shifted 0 0] false

def table (n d : Nat) : Nat→Formula
  | 0 => inputTable
  | i+1=> nextTable (Layers.bank n d i (Layers.level n d 1 i)) i (table n d i)

def layerTests (n d i : Nat) : List Formula :=
  let s := Layers.level n d 1 i
  (Layers.bodies d i).map fun a =>
    relationCode (fun X=>if X=s.I then table n d i else .row i (.var 0) true)
      (Logical.opening s.T (Layers.value n d s (fun _=>s.I+1) a))

def layerOperator (n d i : Nat) : Formula :=
  Skolem.operator i i (layerTests n d i)

theorem tableGuardLower (l : Layer) (k i : Nat) (F : Formula) (h : F.lower i) :
    (tableGuard l k F).lower i := ⟨True.intro,h⟩

theorem rootTestLower (i : Nat) (k : Nat) : (rootTest i k).lower (i+1) :=
  ⟨True.intro,Nat.lt_succ_self i⟩

theorem tableRowsLower (l : Layer) (i k s : Nat) : (tableRows l i k s).lower (i+1) := by
  induction s generalizing k with
  | zero=>trivial
  | succ s ih=>exact ⟨tableGuardLower l k _ _ (rootTestLower i k),ih (k+1)⟩

theorem tableLower (n d i : Nat) : (table n d i).lower i := by
  induction i with
  | zero=>trivial
  | succ i ih=>
    exact ⟨tableGuardLower _ _ _ _ ((table n d i).lower_mono (Nat.le_succ i) ih), tableRowsLower _ i _ _⟩

theorem tableGuardUnary (l : Layer) (k : Nat) (F : Formula) (hF : ∀ n∈F.free,n=0) :
    ∀ n∈(tableGuard l k F).free,n=0 := by
  intro n hn
  have h := mem_bindFree.mp hn
  rcases List.mem_append.mp h with hg|hf
  · simp [graphAtom,Formula.free_neg,Formula.free,NTerm.free] at hg
    omega
  · have := hF _ hf
    omega

theorem rootTestUnary (i k : Nat) : ∀ n∈(rootTest i k).free,n=0 := by
  intro n hn
  have h := mem_bindFree.mp hn
  simp [graphBody,graphAtom,Formula.free,NTerm.free,NTerm.rename] at h
  omega

theorem tableRowsUnary (l : Layer) (i k s : Nat) : ∀ n∈(tableRows l i k s).free,n=0 := by
  induction s generalizing k with
  | zero=>simp [tableRows,Formula.free]
  | succ s ih=>
    intro n hn
    rcases List.mem_append.mp hn with h|h
    · exact tableGuardUnary _ _ _ (rootTestUnary i k) n h
    · exact ih (k+1) n h

theorem tableUnary (n d i : Nat) : ∀ j∈(table n d i).free,j=0 := by
  induction i with
  | zero=>simp [table,inputTable,Formula.free,NTerm.free]
  | succ i ih=>
    intro j hj
    rcases List.mem_append.mp hj with h|h
    · exact tableGuardUnary _ _ _ ih j h
    · exact tableRowsUnary _ _ _ _ j h

theorem layerTestsLower (n d i : Nat) : ∀ t∈layerTests n d i,t.lower (i+1) := by
  intro t ht
  unfold layerTests at ht
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp ht
  apply relationCodeLower
  intro X _
  split
  · exact (table n d i).lower_mono (Nat.le_succ i) (tableLower n d i)
  · exact Nat.lt_succ_self i

def nativeBank (n d m : Nat) : Bank where
  operators := (List.range m).map (layerOperator n d)
  positive := by
    intro i A h
    rw [List.getElem?_map] at h
    have hi : i<m := by
      by_contra hn
      have he : (List.range m)[i]?=none := List.getElem?_eq_none_iff.mpr (by simp; omega)
      simp [he] at h
    rw [List.getElem?_range hi] at h
    simp at h
    subst A
    exact Skolem.operatorPositive i _ (layerTestsLower n d i)

theorem nativeBankScoped (n d m : Nat) : (nativeBank n d m).scoped := by
  intro i A h
  change ((List.range m).map (layerOperator n d))[i]?=some A at h
  rw [List.getElem?_map] at h
  have hi : i<m := by
    by_contra hn
    have he : (List.range m)[i]?=none := List.getElem?_eq_none_iff.mpr (by simp; omega)
    simp [he] at h
  rw [List.getElem?_range hi] at h
  simp at h
  subst A
  exact Skolem.operatorUnary i _

theorem nativeBankLength (n d m : Nat) : (nativeBank n d m).operators.length=m := by
  simp [nativeBank]

#print axioms nativeBank
#print axioms nativeBankScoped
#print axioms nativeBankLength
end ParameterFreeReaders.Buchholz.ID.OpenProgress

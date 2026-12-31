import OrdinalAnalysis.OrdinaryBHEmbedding
set_option autoImplicit false
namespace OrdinalAnalysis.OrdinaryBH.Syntax
universe u
open Capability.Operator
variable {G : OrderFunctor.{u}} {SG : FiniteSupport G} {B : RelationalOrder.{u}}
variable (UG : Syntax SG B) (ontoG : Function.Surjective UG.label)
variable {F : Nat → OrderFunctor.{u}} {A : Nat → RelationalOrder.{u}}
variable (SF : ∀ n, FiniteSupport (F n)) (TF : ∀ n, Syntax (SF n) (A n))

variable (I : ∀ n, FunctorEmbedding (F n) G)
variable (hs : ∀ n, PreservesSupport (I n) (SF n) SG)

/-- An increasing exhaustive sequence of actual finite-support label
subfunctors exhausts the admitted BH terms, not just their order types.
The finite support of each term is contained in a common sufficiently
large source cut, where the exact label can be reconstructed. -/
theorem inducedDirectedExhaust (ontoF : ∀ n, Function.Surjective (TF n).label)
    (labels : ∀ x : (G.obj B).Carrier, ∃ n, ∀ m, n≤m →
      ∃ y, ((I m).component B).embed y=x)
    (nested : ∀ n m, n≤m → ∀ a : (A n).Carrier,
      ∃ b : (A m).Carrier,
        ((TF m).induced UG (I m) (hs m) ontoG).embed b =
        ((TF n).induced UG (I n) (hs n) ontoG).embed a)
    (b : B.Carrier) :
    ∃ n, ∃ a : (A n).Carrier, ((TF n).induced UG (I n) (hs n) ontoG).embed a=b := by
  let E (n : Nat) := (TF n).induced UG (I n) (hs n) ontoG
  generalize hsz : UG.size b = k
  induction k using Nat.strongRecOn generalizing b with
  | ind k ih =>
    let P (n : Nat) (x : B.Carrier) := ∃ a : (A n).Carrier, (E n).embed a = x
    have increase (n m : Nat) (h : n≤m) (x : B.Carrier) : P n x → P m x := by
      rintro ⟨a,ha⟩
      obtain ⟨a',ha'⟩ := nested n m h a
      exact ⟨a',ha'.trans ha⟩
    have small (x : B.Carrier) (hx : x∈SG.support B (UG.label b)) : ∃ n,P n x := by
      have hlt : UG.size x < k := hsz ▸ UG.smaller b x hx
      exact ih _ hlt x rfl
    have finite (l : List B.Carrier)
        (hl : ∀ x∈l, ∃ n, P n x) : ∃ n, ∀ x∈l, P n x := by
      induction l with
      | nil => exact ⟨0,by simp⟩
      | cons x l il =>
        obtain ⟨n,hn⟩ := hl x (by simp)
        obtain ⟨m,hm⟩ := il (fun y hy=>hl y (List.mem_cons_of_mem _ hy))
        refine ⟨max n m,?_⟩
        intro y hy
        rcases List.mem_cons.mp hy with rfl|h
        · exact increase n _ (Nat.le_max_left _ _) y hn
        · exact increase m _ (Nat.le_max_right _ _) y (hm y h)
    obtain ⟨n,hn⟩ := finite _ small
    obtain ⟨m,hm⟩ := labels (UG.label b)
    let N := max n m
    obtain ⟨z,hz⟩ := hm N (Nat.le_max_right _ _)
    obtain ⟨z',hz'⟩ := ((SF N).range (E N) z).mpr (by
      intro x hx
      apply increase n N (Nat.le_max_left _ _) x
      apply hn x
      rw [←hz,hs]
      exact hx)
    obtain ⟨a,ha⟩ := ontoF N z'
    refine ⟨N,a,UG.labelInjective ?_⟩
    change UG.label ((E N).embed a)=UG.label b
    rw [show UG.label ((E N).embed a)=
      ((I N).component B).embed (((F N).map (E N)).embed ((TF N).label a)) from
      (TF N).inducedLabel UG (I N) (hs N) ontoG a,ha,hz',hz]

#print axioms inducedDirectedExhaust
end OrdinalAnalysis.OrdinaryBH.Syntax

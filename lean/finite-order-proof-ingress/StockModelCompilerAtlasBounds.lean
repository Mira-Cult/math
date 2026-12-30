import StockModelCompilerAtlas

/-! Pure QF arithmetic for finite reverse atlas allocation. A live address
j with source rank r uses at most the initial cap once the shifted index
S j is expanded by r repeated doublings. No host Nat indexing is used. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.PRA.StockModelCompilerAtlasBounds
open Bridge Code
open StockIndexedSourcePRHeap (halves)
open StockModelScopeHalves (input_succ)
open StockModelReverseHeap (child)
variable {M : Type} [Ops M] [Model M]

def dn : PR 1 := add (.proj 0) (.proj 0)
def spread (n x : M) := run dn n x
def cap (p : M) := spread p (S (S Z))

theorem dn_eval (x : M) : at1 dn x = x ⊕ₚ x := by
  unfold at1 dn
  rw [addE,Equations.proj]
  rfl

theorem spread_zero (x : M) : spread Z x = x := by rw [spread,runZ]
theorem spread_last (n x : M) : spread (S n) x = spread n x ⊕ₚ spread n x := by
  unfold spread
  rw [runS,dn_eval]
theorem spread_first (n x : M) : spread (S n) x = spread n (x ⊕ₚ x) := by
  unfold spread
  have eq : O ⊕ₚ n = S n := by rw [O,addSucc,addZero]
  rw [← eq,runPlus,O,runS,runZ,dn_eval]

theorem mono_index (n x y : M) (h : x ≤ₚ y) : spread n x ≤ₚ spread n y := by
  refine Model.induction (fun j => spread j x ≤ₚ spread j y) ?_ ?_ ?_ n
  · unfold spread run LEq
    pra_matrix
  · rw [spread_zero,spread_zero]; exact h
  · intro j q
    rw [spread_last,spread_last]
    exact leTrans (leAddLeft _ q) (leAddRight q _)

theorem mono_rank (a b x : M) (h : a ≤ₚ b) : spread a x ≤ₚ spread b x := by
  have aux (d : M) : spread a x ≤ₚ spread (a ⊕ₚ d) x := by
    refine Model.induction (fun r => spread a x ≤ₚ spread (a ⊕ₚ r) x) ?_ ?_ ?_ d
    · unfold spread run LEq
      pra_matrix
    · rw [addZ]; exact leR _
    · intro r e
      rw [addS,spread_last]
      exact leTrans e (leParts _ _)
  have q := aux (b ⊖ₚ a)
  rw [invSub _ _ h] at q
  exact q

theorem address_fits (K j rank : M) (h : spread rank (S j) ≤ₚ K) : S j ≤ₚ K := by
  have z := mono_rank Z rank (S j) (leZ _)
  rw [spread_zero] at z
  exact leTrans z h

theorem child_fits (K j rank r a : M) (q : a = Z ∨ a = O)
    (h : spread rank (S j) ≤ₚ K) (low : S r ≤ₚ rank) :
    spread r (S (child j a)) ≤ₚ K := by
  have k : S (child j a) ≤ₚ S j ⊕ₚ S j := by
    unfold child
    rw [addS,addSucc]
    rcases q with e|e
    · rw [e,addZ]; exact leStep _
    · rw [e,O,addS,addZ]; exact leR _
  have b := mono_index r _ _ k
  rw [← spread_first] at b
  exact leTrans b (leTrans (mono_rank _ _ _ low) h)

theorem split (i : M) :
    let x := at1 halves i
    (G x = Z ∨ G x = O) ∧ i = child (F x) (G x) := by
  refine Model.induction (fun j => (G (at1 halves j) = Z ∨ G (at1 halves j) = O) ∧
    j = child (F (at1 halves j)) (G (at1 halves j))) ?_ ?_ ?_ i
  · unfold child
    pra_matrix
  · have h : at1 halves (Z : M) = Z := by unfold at1 halves; rw [Equations.recZ,Equations.zero]
    rw [h,sndZ,fstZ,child,addZ,addZ]
    exact ⟨.inl rfl,rfl⟩
  · intro j h
    rw [input_succ]
    rcases h.1 with q|q
    · rw [q,condZ,sndPair,fstPair]
      refine ⟨.inr rfl,?_⟩
      have z := h.2
      rw [q] at z
      conv => lhs; arg 1; rw [z]
      unfold child
      rw [addZ,O,addS,addZ]
    · rw [q,condNZ StockSponsor.PRA.oneNeZero,sndPair,fstPair]
      refine ⟨.inl rfl,?_⟩
      have z := h.2
      rw [q] at z
      conv => lhs; arg 1; rw [z]
      unfold child
      rw [addZ,O,addS,addZ,addS,addSucc]

theorem parent (i : M) (ni : i ≠ Z) (nr : i ≠ O) :
    let w := at1 halves i
    F w ≠ Z ∧ (G w = Z ∨ G w = O) ∧ i = child (F w) (G w) := by
  intro w
  have e := split i
  refine ⟨?_,e.1,e.2⟩
  intro z
  have ih := e.2
  rw [show F (at1 halves i) = Z from z,child,addZ,addZero] at ih
  rcases e.1 with l|r
  · exact ni (ih.trans l)
  · exact nr (ih.trans r)

#print axioms split
#print axioms parent
#print axioms child_fits
end Aperture.PRA.StockModelCompilerAtlasBounds

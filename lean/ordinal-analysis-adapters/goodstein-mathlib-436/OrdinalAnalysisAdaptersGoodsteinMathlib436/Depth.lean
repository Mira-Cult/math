import OrdinalAnalysisAdaptersGoodsteinMathlib436.Tower

/-! Exact finite alphabet of the actual Goodstein marker in Article 1
Proposition 7.5. D_0 is the singleton zero; D_(j+1) is the finite
weakly decreasing list alphabet over D_j. All depth checks use the
published raw PA CNF, not an unrelated ordinal notation. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein
open BeeperPA.Ordinal BlockTerm
open _root_.Ordinal
open scoped _root_.Ordinal

def depth : RawE0→Nat
  | .zero => 0
  | .cons e r => max (depth e+1) (depth r)

def exponents : RawE0→List RawE0
  | .zero => []
  | .cons e r => e::exponents r

def ofExponents : List RawE0→RawE0
  | [] => .zero
  | e::r => .cons e (ofExponents r)

theorem exponentsInverse (a : RawE0) : ofExponents (exponents a)=a := by
  induction a with
  | zero => rfl
  | cons e r _ ih => simp [exponents,ofExponents,ih]

theorem ofExponentsInverse (p : List RawE0) : exponents (ofExponents p)=p := by
  induction p with
  | nil => rfl
  | cons e r ih => simp [exponents,ofExponents,ih]

theorem depthLists (a : RawE0) (j : Nat) : depth a≤j+1 ↔ ∀ e∈exponents a, depth e≤j := by
  induction a with
  | zero => simp [depth,exponents]
  | cons e r ie ir =>
    simp only [depth,exponents,max_le_iff,Nat.add_le_add_iff_right,ir,List.mem_cons]
    constructor
    · rintro ⟨he,hr⟩ f (rfl|mem)
      · exact he
      · exact hr f mem
    · intro h; exact ⟨h e (Or.inl rfl),fun f mem => h f (Or.inr mem)⟩

/-- Depth is precisely membership in the next exponential alphabet.
The proof uses the PA CNF's own ordinary ordinal denotation. -/
theorem depthExact (a : RawE0) (j : Nat) : depth a≤j ↔ a.value<(termTower j).ord := by
  induction a generalizing j with
  | zero =>
    have pos : 0<(termTower j).ord := by
      cases j with
      | zero => simp [termTower,ord_block]
      | succ j => simp [termTower,ord_block,opow_pos,omega0_pos]
    simp [depth,RawE0.value,pos]
  | cons e r ie ir =>
    cases j with
    | zero =>
      constructor
      · intro h; simp [depth] at h
      · intro h
        have z : (RawE0.cons e r).value<1 := by simpa [termTower,ord_block] using h
        have np := RawE0.value_pos e r
        exact False.elim ((not_lt_of_ge ((Order.one_le_iff_ne_zero).mpr (ne_of_gt np))) z)
    | succ j =>
      simp only [depth,max_le_iff,Nat.add_le_add_iff_right,termTower,ord_block,Nat.cast_one,mul_one,ord_zero,add_zero]
      constructor
      · rintro ⟨he,hr⟩
        apply isPrincipal_add_omega0_opow _
        · exact (opow_lt_opow_iff_right one_lt_omega0).mpr ((ie j).mp he)
        · simpa [termTower,ord_block] using (ir (j+1)).mp hr
      · intro h
        refine ⟨(ie j).mpr ?_,(ir (j+1)).mpr ?_⟩
        · exact (opow_lt_opow_iff_right one_lt_omega0).mp ((RawE0.head_lower e r).trans_lt h)
        · have tail : r.value < ω^(termTower j).ord :=
            (show r.value≤(RawE0.cons e r).value from le_add_self).trans_lt h
          simpa [termTower,ord_block] using tail

theorem actualDepthBound (n i : Nat) : depth (rawMarker n i)≤n+2 :=
  (depthExact _ _).mpr (markerBound n i)

#print axioms exponentsInverse
#print axioms depthExact
#print axioms actualDepthBound
end OrdinalProperties.Goodstein

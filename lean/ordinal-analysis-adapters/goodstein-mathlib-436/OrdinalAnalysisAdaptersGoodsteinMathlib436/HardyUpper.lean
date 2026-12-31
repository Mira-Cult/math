import OrdinalAnalysisAdaptersGoodsteinMathlib436.FundBound

/-! Upper Hardy half of the literal Goodstein length comparison.
The upper iterate starts at the next numerical argument, so the current
Goodstein readout and upper iterate fit the same base at every step. -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein
open BeeperPA.Ordinal
open BlockTerm
open _root_.Ordinal
open scoped _root_.Ordinal

theorem hardyExact (a : E0) (x : Nat) :
    ∃ i, hardyRun a.val x i=.zero ∧ hardyAll a x=x+i := by
  induction a using E0.wf_lt.induction generalizing x with
  | h a ih =>
    by_cases z : a=0
    · refine ⟨0,?_ ,?_⟩
      · exact congrArg Subtype.val z
      · rw [hardyAll]
        simp only [z,dite_true,Nat.add_zero]
    · have decrease := E0.fund_lt z (x-1)
      obtain ⟨i,zero,exactValue⟩ := ih _ decrease (x+1)
      have nf : (E0.fund a (x-1)).val=E0.rawFund (x-1) a.val := by simp [E0.fund,z]
      refine ⟨i+1,?_ ,?_⟩
      · rw [hardyShift,←nf]
        exact zero
      · rw [hardyAll]
        simp only [z,dite_false,exactValue]
        omega

theorem upperRunAbove (n i : Nat) :
    ∃ t : BlockTerm, Valid (n+3+i) t ∧
      t.raw=hardyRun (rawMarker n 0) (n+3) i ∧ marker n i≤t.ord := by
  induction i with
  | zero =>
    exact ⟨readout (n+2) (run n 0),validGrow (by omega : n+2≤n+3+0) _
      (readoutCorrect _ (by omega) _).1,rfl,le_rfl⟩
  | succ i ih =>
    obtain ⟨t,ht,eq,le⟩ := ih
    let c := n+3+i
    let k := c+1
    have hc : 1<c := by dsimp [c]; omega
    obtain ⟨u,hu,eu⟩ := fundRepresented c k (c-1) (Nat.le_succ _) (by dsimp [k,c]; omega) t ht
    have raws : u.raw=hardyRun (rawMarker n 0) (n+3) (i+1) := by
      change u.raw=E0.rawFund (c-1) (hardyRun (rawMarker n 0) (n+3) i)
      rw [←eq,eu]
    refine ⟨u,hu,raws,?_⟩
    by_cases z : run n i=0
    · rw [markerAtZero n (i+1) (freezeZero n i z)]
      exact zero_le
    · let q := readout (n+2+(i+1)) (run n (i+1))
      have vq₀ := (readoutCorrect (n+2+(i+1)) (by omega) (run n (i+1))).1
      have vq : Valid c q := by
        have same : n+2+(i+1)=c := by dsimp [c]; omega
        exact same ▸ vq₀
      have strict : q.ord<t.ord := (strictStep n i (Nat.pos_of_ne_zero z)).trans_le le
      have up := boundedBelowFund c hc t q ht vq strict
      change q.ord≤u.raw.value
      rw [eu]
      exact up

theorem upperRunZero (n i : Nat) (z : hardyRun (rawMarker n 0) (n+3) i=.zero) : run n i=0 := by
  obtain ⟨t,vt,eq,le⟩ := upperRunAbove n i
  change marker n i≤t.raw.value at le
  rw [eq,z,RawE0.value] at le
  have zero : marker n i=0 := le_antisymm le zero_le
  let b := n+2+i
  have hb : 1<b := by dsimp [b]; omega
  have v := readoutCorrect b hb (run n i)
  have e : (readout b (run n i)).eval b = (BlockTerm.zero : BlockTerm).eval b :=
    (exactComparison hb _ BlockTerm.zero v.1 trivial).2.mpr zero
  rw [v.2,eval] at e
  exact e

theorem hardyUpper (n : Nat) : goodsteinLength n+(n+2)≤hardyAll (initialE0 n) (n+3) := by
  obtain ⟨i,z,h⟩ := hardyExact (initialE0 n) (n+3)
  have g := upperRunZero n i z
  have le := Nat.find_min' (terminates n) g
  change goodsteinLength n ≤ i at le
  omega

theorem hardySandwich (n : Nat) :
    hardyAll (initialE0 n) (n+2)≤goodsteinLength n+(n+2) ∧
    goodsteinLength n+(n+2)≤hardyAll (initialE0 n) (n+3) :=
  ⟨hardyLower n,hardyUpper n⟩

#print axioms hardyExact
#print axioms upperRunAbove
#print axioms hardyUpper
#print axioms hardySandwich
end OrdinalProperties.Goodstein

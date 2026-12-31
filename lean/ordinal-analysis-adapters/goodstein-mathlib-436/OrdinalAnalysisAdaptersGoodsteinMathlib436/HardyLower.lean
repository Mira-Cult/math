import OrdinalAnalysisAdaptersGoodsteinMathlib436.Fundamental

/-! The lower half of the exact Hardy length bound in Proposition 7.5.
The all-step Hardy convention incrementing at successors AND limits
is Definition 7.4 of Fernández-Duque--Weiermann, A Walk with Goodstein,
BSL 30 (2024), doi:10.1017/bsl.2024.1. Their coefficient x in the
fundamental sequence corresponds to index x-1 in the public PA
Buchholz-Wainer convention (for x≥1). -/
set_option autoImplicit false
set_option warningAsError true
namespace OrdinalProperties.Goodstein
open BeeperPA.Ordinal
open BlockTerm
open _root_.Ordinal
open scoped _root_.Ordinal

def hardyAll (a : E0) (x : Nat) : Nat :=
  if h : a=0 then x else hardyAll (E0.fund a (x-1)) (x+1)
termination_by a
decreasing_by exact E0.fund_lt h _

def hardyRun (a : RawE0) (x : Nat) : Nat→RawE0
  | 0 => a
  | i+1 => E0.rawFund (x+i-1) (hardyRun a x i)

theorem hardyShift (a : RawE0) (x i : Nat) :
    hardyRun a x (i+1)=hardyRun (E0.rawFund (x-1) a) (x+1) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change E0.rawFund (x+(i+1)-1) (hardyRun a x (i+1)) =
      E0.rawFund (x+1+i-1) (hardyRun (E0.rawFund (x-1) a) (x+1) i)
    rw [ih,show x+(i+1)-1=x+1+i-1 by omega]

theorem hardyOfZeroBound (i : Nat) (a : E0) (x : Nat) (zero : hardyRun a.val x i=.zero) :
    hardyAll a x≤x+i := by
  induction i generalizing a x with
  | zero =>
    have eq : a=0 := Subtype.ext zero
    rw [hardyAll]
    simp only [eq,dite_true]
    omega
  | succ i ih =>
    rw [hardyAll]
    split
    · omega
    · rename_i nz
      have nf : (E0.fund a (x-1)).val=E0.rawFund (x-1) a.val := by simp [E0.fund,nz]
      rw [hardyShift,←nf] at zero
      exact (ih (E0.fund a (x-1)) (x+1) zero).trans (by omega)

/-- At every time the actual Hardy iterate admits a bounded block
representation at that very base and is below the Goodstein marker.
The proof uses only the actual maximality and the published fundamental
sequence, not global monotonicity of Hardy functions. -/
theorem hardyRunBelow (n i : Nat) :
    ∃ t : BlockTerm, Valid (n+2+i) t ∧
      t.raw=hardyRun (rawMarker n 0) (n+2) i ∧ t.ord≤marker n i := by
  induction i with
  | zero => exact ⟨readout (n+2) (run n 0),(readoutCorrect _ (by omega) _).1,rfl,le_rfl⟩
  | succ i ih =>
    obtain ⟨t,ht,eq,le⟩ := ih
    let b := n+2+i
    let c := b+1
    obtain ⟨u,hu,eu⟩ := fundRepresented b c (b-1) (Nat.le_succ _) (by dsimp [c,b]; omega) t ht
    have raws : u.raw=hardyRun (rawMarker n 0) (n+2) (i+1) := by
      change u.raw=E0.rawFund (b-1) (hardyRun (rawMarker n 0) (n+2) i)
      rw [←eq,eu]
    refine ⟨u,hu,raws,?_⟩
    by_cases z : t.raw=.zero
    · have uz : u.raw=.zero := by rw [eu,z]; rfl
      change u.raw.value≤_
      simp [uz,RawE0.value]
    · have strict : u.ord<t.ord := by
        change u.raw.value<t.raw.value
        rw [eu]
        exact fundStrict _ (validRaw b t ht) z _
      exact maximalMove n i u hu (strict.trans_le le)

theorem hardyRunZero (n i : Nat) (z : run n i=0) : hardyRun (rawMarker n 0) (n+2) i=.zero := by
  obtain ⟨t,ht,raws,le⟩ := hardyRunBelow n i
  rw [markerAtZero n i z] at le
  have zero : t.raw.value=0 := le_antisymm le zero_le
  cases e : t.raw with
  | zero => exact raws.symm.trans e
  | cons f r =>
    rw [e] at zero
    exact False.elim ((ne_of_gt (RawE0.value_pos f r)) zero)

noncomputable def goodsteinLength (n : Nat) : Nat := Nat.find (terminates n)

theorem lengthSpec (n : Nat) : firstHit n (goodsteinLength n)=true := by
  apply (firstHitExact n _).mpr
  exact ⟨Nat.find_spec (terminates n),fun _ h => Nat.find_min (terminates n) h⟩

def initialE0 (n : Nat) : E0 := ⟨rawMarker n 0,rawMarkerCNF n 0⟩

theorem hardyLower (n : Nat) : hardyAll (initialE0 n) (n+2)≤goodsteinLength n+(n+2) := by
  have z := Nat.find_spec (terminates n)
  have hz := hardyRunZero n (goodsteinLength n) z
  exact (hardyOfZeroBound _ (initialE0 n) (n+2) hz).trans (by omega)

theorem initialHardyOrdinal (n : Nat) : (initialE0 n).val.value=(fun o : Ordinal.{0} => ω^o)^[n+1] 1 :=
  (initialMarker n).trans (termTowerValue (n+1))

#print axioms hardyRunBelow
#print axioms hardyRunZero
#print axioms hardyLower
#print axioms initialHardyOrdinal
end OrdinalProperties.Goodstein

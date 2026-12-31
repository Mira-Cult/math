import LaverTools.FiniteLD.Canonical
import NativeOrdinaryCoherentStair
import NativeOmegaOrdinaryObstruction

/-! Literal application of the ordinary inverse-limit obstruction to
the executable dyadic Laver tables. The residue convention here is
the conventional successor recurrence (zero denotes the top label). -/
namespace NativeOrdinaryPeriod
open LaverTools.FiniteLD LaverTools.FiniteLD.Doubling

def toRank (n x : Nat) : Rank (canonicalRank n) :=
  back (natColumn (canonicalRank n) x)
def fromRank (n : Nat) (a : Rank (canonicalRank n)) : Nat := (cycle a).val

theorem fromRankVal (n : Nat) (a : Rank (canonicalRank n)) :
    fromRank n a = (a.val+1)%2^n := by
  have e : cycle a = natColumn (canonicalRank n) (a.val+1) := by
    rw [natColumn_succ,natColumn_val]
  rw [fromRank,e]
  change (a.val+1)%(canonicalRank n+1)=_
  exact congrArg (fun k : Nat=>(a.val+1)%k) (canonical_size n)

theorem fromTo (n x : Nat) : fromRank n (toRank n x)=x%2^n := by
  unfold fromRank toRank
  rw [cycle_back]
  change x%(canonicalRank n+1)=_
  rw [canonical_size]

theorem toFrom (n : Nat) (a : Rank (canonicalRank n)) : toRank n (fromRank n a)=a := by
  unfold toRank fromRank
  rw [natColumn_val,back_cycle]

theorem fromInj (n : Nat) : Function.Injective (fromRank n) :=
  fun _ _ e=>by simpa only [toFrom] using congrArg (toRank n) e

theorem toMod (n x : Nat) : toRank n (x%2^n)=toRank n x := by
  apply fromInj n
  rw [fromTo,fromTo,Nat.mod_mod]

theorem toSucc (n x : Nat) : toRank n ((x+1)%2^n)=cycle (toRank n x) := by
  apply fromInj n
  rw [fromTo,Nat.mod_mod,fromRankVal,←fromRank]
  rw [fromTo]
  rw [Nat.add_mod, Nat.add_mod (x%2^n) 1, Nat.mod_mod]

def canonicalT (n x y : Nat) : Nat :=
  fromRank n (canonical n (toRank n x) (toRank n y))

theorem canonicalRange (n x y : Nat) : canonicalT n x y<2^n := by
  rw [canonicalT,fromRankVal]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

theorem toZero (n : Nat) : toRank n 0=top (canonicalRank n) := by
  unfold toRank
  rw [natColumn_zero]
  rfl

theorem canonicalLeft (n y : Nat) (hy : y<2^n) : canonicalT n 0 y=y := by
  rw [canonicalT,toZero,top_row (canonical_laws n),fromTo,Nat.mod_eq_of_lt hy]

theorem canonicalRightRank (n : Nat) (a : Rank (canonicalRank n)) :
    canonical n a (top (canonicalRank n))=top (canonicalRank n) := by
  obtain ⟨p,pp,pd,_,_,ht⟩ := canonical_has_least_period n a
  have e : canonicalRank n+1=2^n := canonical_size n
  have h : p ∣ canonicalRank n+1 := by rwa [e]
  have hc := (ht (canonicalRank n)).mpr h
  have r : natColumn (canonicalRank n) (canonicalRank n)=top (canonicalRank n) := by
    change natColumn (canonicalRank n) (top (canonicalRank n)).val=top (canonicalRank n)
    exact natColumn_val _
  unfold canonicalRow at hc
  rw [r] at hc
  exact Fin.ext hc
theorem canonicalRight (n x : Nat) : canonicalT n x 0=0 := by
  rw [canonicalT,toZero,canonicalRightRank,fromRankVal,show (top (canonicalRank n)).val=canonicalRank n from rfl,canonical_size,Nat.mod_self]

theorem canonicalSucc (n x j : Nat) :
    canonicalT n x ((j+1)%2^n)=canonicalT n (canonicalT n x (j%2^n)) ((x+1)%2^n) := by
  unfold canonicalT
  rw [toFrom,toSucc,toSucc,toMod,recurrence (canonical_laws n)]

def rankRead (n x y : Nat) : Nat :=
  (canonical n (natColumn (canonicalRank n) x) (natColumn (canonicalRank n) y)).val

theorem columnProj {m n : Nat} (h : m≤n) (x : Nat) :
    natColumn (canonicalRank m) (natColumn (canonicalRank n) x).val = natColumn (canonicalRank m) x := by
  apply Fin.ext
  change x%(canonicalRank n+1)%(canonicalRank m+1)=x%(canonicalRank m+1)
  rw [canonical_size,canonical_size]
  exact Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h)

theorem rankProj {m n : Nat} (h : m≤n) (x y : Nat) :
    rankRead n x y % 2^m=rankRead m x y := by
  induction n with
  | zero =>
    have e : m=0 := by omega
    subst m
    apply Nat.mod_eq_of_lt
    have bd := (canonical 0 (natColumn (canonicalRank 0) x) (natColumn (canonicalRank 0) y)).isLt
    change rankRead 0 x y < canonicalRank 0+1 at bd
    exact Nat.lt_of_lt_of_le bd (Nat.le_of_eq (canonical_size 0))
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le h with eq|lt
    · subst m
      apply Nat.mod_eq_of_lt
      have bd := (canonical (n+1) (natColumn (canonicalRank (n+1)) x) (natColumn (canonicalRank (n+1)) y)).isLt
      change rankRead (n+1) x y < canonicalRank (n+1)+1 at bd
      exact Nat.lt_of_lt_of_le bd (Nat.le_of_eq (canonical_size (n+1)))
    · have le : m≤n := by omega
      rw [←Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 le)]
      have q := canonical_adjacent n (natColumn (canonicalRank (n+1)) x) (natColumn (canonicalRank (n+1)) y)
      rw [columnProj (Nat.le_succ n),columnProj (Nat.le_succ n)] at q
      change rankRead (n+1) x y % (canonicalRank n+1)=rankRead n x y at q
      rw [canonical_size] at q
      rw [show rankRead (n+1) x y % 2^n=rankRead n x y from q,ih le]

theorem rankResidueProj {m n : Nat} (h : m≤n) (a : Rank (canonicalRank n)) :
    natColumn (canonicalRank m) a.val = toRank m (fromRank n a % 2^m) := by
  apply fromInj m
  rw [fromRankVal,fromTo,Nat.mod_mod,fromRankVal]
  change (a.val%(canonicalRank m+1)+1)%2^m=(a.val+1)%2^n%2^m
  have e : a.val % (canonicalRank m+1)=a.val%2^m := congrArg (fun k : Nat=>a.val%k) (canonical_size m)
  rw [e,Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 h),Nat.add_mod (a.val%2^m) 1,Nat.mod_mod]
  exact (Nat.add_mod a.val 1 (2^m)).symm

theorem canonicalProject {m n : Nat} (h : m≤n) (x y : Nat) (hx : x<2^n) (hy : y<2^n) :
    canonicalT n x y%2^m=canonicalT m (x%2^m) (y%2^m) := by
  let a := toRank n x
  let b := toRank n y
  have ha : natColumn (canonicalRank m) a.val=toRank m (x%2^m) := by
    rw [rankResidueProj h,fromTo,Nat.mod_eq_of_lt hx]
  have hb : natColumn (canonicalRank m) b.val=toRank m (y%2^m) := by
    rw [rankResidueProj h,fromTo,Nat.mod_eq_of_lt hy]
  let c := canonical n a b
  have hc : natColumn (canonicalRank m) c.val=canonical m (toRank m (x%2^m)) (toRank m (y%2^m)) := by
    apply Fin.ext
    change c.val%(canonicalRank m+1)=_
    have e : c.val % (canonicalRank m+1)=c.val%2^m := congrArg (fun k : Nat=>c.val%k) (canonical_size m)
    rw [e,←ha,←hb]
    have hp := rankProj h a.val b.val
    unfold rankRead at hp
    rw [natColumn_val,natColumn_val] at hp
    exact hp
  change fromRank n c%2^m=fromRank m _
  rw [←hc,rankResidueProj h,fromTo,Nat.mod_mod]

def canonicalTables : OrdinaryTables where
  T := canonicalT
  range n x y _ _ := canonicalRange n x y
  leftZero := canonicalLeft
  rightZero n x _ := canonicalRight n x
  successor n x j _ := canonicalSucc n x j
  project _ _ h x y hx hy := canonicalProject h x y hx hy

theorem noCanonicalOmegaHom
    (h : NativeFiniteActorLD.ActorQuotient NativeLazyReceipt.Semantic.OmegaMember→LimitRow)
    (hom : ∀ a b, h (NativeFiniteActorLD.mul NativeLazyReceipt.Semantic.omegaGood a b)=limitMul canonicalTables (h a) (h b))
    (terminal : ∀ a, h a=limitZero ↔ a=NativeFiniteActorLD.top NativeLazyReceipt.Semantic.omegaGood) : False :=
  NativeFiniteActorLD.noOrdinaryOmegaHom (actualLimit canonicalTables) h hom terminal
#print axioms canonicalTables
#print axioms noCanonicalOmegaHom
end NativeOrdinaryPeriod

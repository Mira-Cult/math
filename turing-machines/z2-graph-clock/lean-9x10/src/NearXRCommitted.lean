import NearTrailingXR
import NearNumericParents

namespace NearXRCommitted
open NearTrailingXR NearNumericParents

theorem traceAppend (i g : Nat) (xs ys : List Nat) :
    parentTrace i g (xs++ys) =
      parentTrace i g xs ++ parentTrace i (g+xs.count 2) ys := by
  induction xs generalizing g with
  | nil => simp [parentTrace]
  | cons x xs ih =>
    by_cases hx : x=2
    · subst x
      simp [parentTrace,ih,show ∀ n : Nat, g+1+n=g+(n+1) by intro; omega]
    · by_cases hr : x=3 <;> simp [parentTrace,hx,hr,ih]

theorem traceLength (i g : Nat) (w : List Nat) :
    (parentTrace i g w).length=w.count 3 := by
  induction w generalizing g with
  | nil => rfl
  | cons a w ih =>
    by_cases e : a=2
    · subst a; simp [parentTrace,ih]
    · by_cases f : a=3 <;> simp [parentTrace,e,f,ih]

theorem shiftBoth (i g b : Nat) (w : List Nat) :
    parentTrace (i+b) (g+b) w=parentTrace i g w := by
  induction w generalizing g with
  | nil => rfl
  | cons a w ih =>
    by_cases e : a=2
    · simp [parentTrace,e,show g+b+1=g+1+b by omega,ih]
    · by_cases f : a=3 <;> simp [parentTrace,e,f,ih,show i+b-(g+b)=i-g by omega]

theorem shiftColumn (i g b : Nat) (w : List Nat) (bound : g+w.count 2 ≤ i) :
    parentTrace (i+b) g w=(parentTrace i g w).map (·+b) := by
  induction w generalizing g with
  | nil => rfl
  | cons a w ih =>
    by_cases e : a=2
    · subst a
      have ok : g+1+w.count 2 ≤ i := by simp at bound; omega
      simp [parentTrace,ih (g+1) ok]
    · have ok : g+w.count 2 ≤ i := by
        simp [e] at bound
        omega
      by_cases f : a=3 <;>
        simp [parentTrace,e,f,ih g ok,show i+b-g=i-g+b by omega]

theorem traceBounds (i g : Nat) (w : List Nat) {x : Nat}
    (m : x ∈ parentTrace i g w) : i-(g+w.count 2) ≤ x ∧ x ≤ i-g := by
  induction w generalizing g with
  | nil => simp [parentTrace] at m
  | cons a w ih =>
    by_cases e : a=2
    · subst a
      simp only [parentTrace] at m
      have q := ih (g+1) m
      simp; omega
    · by_cases f : a=3
      · subst a
        simp [parentTrace] at m
        rcases m with eq | m
        · subst x; simp; omega
        · simpa using ih g m
      · simp [parentTrace,e,f] at m
        simpa [e] using ih g m

def suppressFirst (n : Nat) : List Nat → List Nat
  | [] => []
  | a::w => if a=3 ∧ n>0 then suppressFirst (n-1) w else a::suppressFirst n w

theorem suppressTrace (i g n : Nat) (w : List Nat) :
    parentTrace i g (suppressFirst n w)=(parentTrace i g w).drop n := by
  induction w generalizing g n with
  | nil => simp [suppressFirst,parentTrace]
  | cons a w ih =>
    by_cases e : a=2
    · subst a; simp [suppressFirst,parentTrace,ih]
    · by_cases f : a=3
      · subst a
        cases n with
        | zero => simp [suppressFirst,parentTrace,ih]
        | succ n => simp [suppressFirst,parentTrace,ih]
      · simp [suppressFirst,parentTrace,e,f,ih]

/-- Physically uncredited insertion is entirely virtual when every explicit
    R lies at or before the j-th gap. -/
theorem implicitLift (p j b : Nat) (xs : List Nat) (bound : xs.count 2 ≤ j) :
    parentTrace (p+j+b) 0 xs =
      (parentTrace (p+j) 0 xs).map (liftBinder p b) := by
  rw [shiftColumn (p+j) 0 b xs (by omega)]
  apply List.map_congr_left
  intro x xh
  have lo := (traceBounds (p+j) 0 xs xh).1
  simp [liftBinder,show ¬x<p by omega]

/-- Exact explicit insertion at the (j+1)-st X, separating physical
    buckets by their original parent lying below p. -/
theorem explicitLift (p j b : Nat) (pPos : 0<p) (xs ys : List Nat) (bound : xs.count 2=j) :
    parentTrace (p+j+b) 0 (xs++List.replicate b 2++2::ys) =
      (parentTrace (p+j) 0 (xs++2::ys)).map (liftBinder p b) := by
  rw [List.append_assoc,traceAppend (p+j+b) 0 xs,traceAppend (p+j) 0 xs,List.map_append]
  have a := implicitLift p j b xs (by omega)
  rw [a]
  simp only [Nat.zero_add,bound]
  congr 1
  have eq :
      parentTrace (p+j+b) j (List.replicate b 2 ++ 2::ys) =
        parentTrace (p+j+b) (j+b) (2::ys) := by
    rw [traceAppend,traceOnlyX]
    simp
  rw [eq,shiftBoth]
  symm
  have m : List.map (liftBinder p b) (parentTrace (p+j) j (2::ys)) =
      List.map id (parentTrace (p+j) j (2::ys)) := by
    apply List.map_congr_left
    intro x xh
    have hh : x∈parentTrace (p+j) (j+1) ys := by
      simpa [parentTrace] using xh
    have hi := (traceBounds (p+j) (j+1) ys hh).2
    simp [liftBinder,show x<p by omega]
  simpa using m

theorem firstSpliceTrace (p b m : Nat) (pre pivot : List Nat) (gaps : pre.count 2=b) :
    parentTrace (p+b) 0 (pre ++ suppressFirst m pivot) =
      parentTrace (p+b) 0 pre ++ (parentTrace p 0 pivot).drop m := by
  rw [traceAppend,Nat.zero_add,gaps]
  have e := shiftBoth p 0 b (suppressFirst m pivot)
  simp only [Nat.zero_add] at e
  rw [e,suppressTrace]

/-- At a source with authentic ordered parent projection, the last physical
    R picks the exact numeric pivot. Its preceding R count is the maximal
    row (zero-based), and the preceding X count is the parent distance. -/
theorem lastRBinding {A : YesMetaZFC.BMS.ValidArray}
    (C : YesMetaZFC.BMS.ExpansionContext A) {W : Nat → List Nat} (rep : Encodes A.raw W)
    (pre : List Nat) (trailingX : Nat)
    (splitAtR : W C.lastIndex=pre++3::List.replicate trailingX 2) :
    pre.count 3=C.maximalRow ∧ C.lastIndex-pre.count 2=C.parentColumn := by
  have within : C.lastIndex<A.raw.length := by rw [C.array_length]; omega
  let old := parentTrace C.lastIndex 0 (W C.lastIndex)
  have site (r : Nat) : old[r]?=YesMetaZFC.BMS.parent r A.raw C.lastIndex := by
    rw [← LegacySeed.Raw.parentEq]
    exact rep _ within r
  have hit : old[C.maximalRow]?=some C.parentColumn :=
    (site _).trans C.parent_eq
  have miss : old[C.maximalRow+1]?=none :=
    (site _).trans (noParentAbove C (by omega))
  have lo := (List.getElem?_eq_some_iff.mp hit).1
  have hi := List.getElem?_eq_none_iff.mp miss
  have oldlen : old.length=C.maximalRow+1 := by omega
  have exact : old=parentTrace C.lastIndex 0 pre ++ [C.lastIndex-pre.count 2] := by
    unfold old
    rw [splitAtR,traceAppend]
    simp [parentTrace,traceOnlyX]
  have count : pre.count 3=C.maximalRow := by
    rw [exact,List.length_append,traceLength] at oldlen
    simpa using oldlen
  refine ⟨count,?_⟩
  rw [exact,List.getElem?_append_right (by rw [traceLength,count]),
    traceLength,count,Nat.sub_self] at hit
  exact Option.some.inj hit

abbrev BMSArray := YesMetaZFC.BMS.BMSArray
open YesMetaZFC.BMS (ExpansionContext ValidArray)

def XRView (a b : List Nat) : Prop :=
  ∃ m n, a++List.replicate m 2=b++List.replicate n 2

theorem XRView.trace {a b : List Nat} (view : XRView a b) (i g : Nat) :
    parentTrace i g a=parentTrace i g b := by
  obtain ⟨m,n,e⟩ := view
  have e' := congrArg (parentTrace i g) e
  simpa only [trailing] using e'

/-- The compact word-level contract for committed output. It licenses
    virtual trailing X only, not hidden X before a later physical R. -/
structure WordPlan {A : ValidArray} (C : ExpansionContext A) (W V : Nat → List Nat)
    (pre : List Nat) : Prop where
  oldLast : ∃ k, W C.lastIndex=pre++3::List.replicate k 2
  retain : ∀ i<C.lastIndex, XRView (V i) (W i)
  first : XRView (V C.lastIndex) (pre++suppressFirst C.maximalRow (W C.parentColumn))
  sourceSlots : ∀ i<A.raw.length, (W i).count 2 ≤ i
  later : ∀ l, 0<l → l<C.blockLength →
    ((W (C.parentColumn+l)).count 2 ≤ l ∧
      XRView (V (C.lastIndex+l)) (W (C.parentColumn+l))) ∨
    ∃ pre post, W (C.parentColumn+l)=pre++2::post ∧ pre.count 2=l ∧
      XRView (V (C.lastIndex+l)) (pre++List.replicate C.blockLength 2++2::post)

/-- Conditional only on exact committed *word shape*. This lemma preserves the
    specific numeric successor, never reconstructing it from a trace. -/
theorem committedEncoding {A : ValidArray} (C : ExpansionContext A) {W V : Nat → List Nat}
    (rep : Encodes A.raw W) {pre : List Nat} (plan : WordPlan C W V pre) :
    Encodes (Z2LexicalBM4Shadow.expand A.raw 1) V := by
  intro z zz r
  let p := C.parentColumn
  let b := C.blockLength
  let i := C.lastIndex
  let m := C.maximalRow
  have pb : p+b=i := by
    have lt := C.parentColumn_lt_lastIndex
    dsimp [p,b,i,ExpansionContext.blockLength]
    omega
  have oldlen : A.raw.length=i+1 := C.array_length
  obtain ⟨tail,split⟩ := plan.oldLast
  have ⟨preRows,piv⟩ := lastRBinding C rep pre tail split
  have gap : pre.count 2=b := by
    have bounds := plan.sourceSlots i (by omega)
    rw [split,List.count_append] at bounds
    dsimp [b,i]
    omega
  have row := NearNumericParents.Copy.atCopiedRow C r
  by_cases h : z < i
  · rw [(plan.retain z h).trace z 0,row.1 z h]
    exact rep z (by omega) r
  by_cases eq : z=i
  · subst z
    have view := plan.first.trace i 0
    have sp : parentTrace i 0 (pre++suppressFirst m (W p)) =
        parentTrace i 0 pre ++ (parentTrace p 0 (W p)).drop m := by
      rw [← pb]
      exact firstSpliceTrace p b m pre (W p) gap
    have plen : (parentTrace i 0 pre).length=m := by rw [traceLength,preRows]
    have oldTrace : parentTrace i 0 (W i)=parentTrace i 0 pre ++ [p] := by
      rw [split,traceAppend]
      have pi : i-pre.count 2=p := piv
      simp [parentTrace,traceOnlyX,pi]
    rw [view,sp,row.2.1]
    by_cases rm : r<m
    · rw [if_pos rm,List.getElem?_append_left (by omega)]
      have q := rep i (by omega) r
      rw [oldTrace,List.getElem?_append_left (by omega)] at q
      exact q
    · rw [if_neg rm,List.getElem?_append_right (by omega),plen,List.getElem?_drop,
        show m+(r-m)=r by omega]
      exact rep p (by have := C.parentColumn_lt_lastIndex; omega) r
  have gt : i<z := by omega
  let l := z-i
  have ze : z=i+l := by dsimp [l]; omega
  have activeWidth : (Z2LexicalBM4Shadow.expand A.raw 1).length=i+b := by
    have eq := C.length_expand 1
    change (A.expand 1).raw.length=p+2*b at eq
    rw [LegacySeed.Raw.expandEq]
    change (A.expand 1).raw.length=i+b
    omega
  have lb : l<b := by omega
  have lp : 0<l := by dsimp [l]; omega
  have src : p+l<A.raw.length := by omega
  have lift :
      parentTrace z 0 (V z)=
        (parentTrace (p+l) 0 (W (p+l))).map (liftBinder p b) := by
    rcases plan.later l lp lb with ⟨bound,vw⟩ | ⟨u,v,old,nx,vw⟩
    · rw [ze,(vw.trace _ _),show i+l=p+l+b by omega]
      exact implicitLift p l b (W (p+l)) bound
    · have ppos : 0<p := by
        have slot := plan.sourceSlots (p+l) src
        rw [old,List.count_append] at slot
        simp [nx] at slot
        omega
      rw [ze,(vw.trace _ _),old,show i+l=p+l+b by omega]
      exact explicitLift p l b ppos u v nx
  rw [lift,List.getElem?_map,ze,row.2.2 l lp lb]
  rw [rep (p+l) src r]

#print axioms committedEncoding
#print axioms lastRBinding
#print axioms firstSpliceTrace
#print axioms suppressTrace
end NearXRCommitted

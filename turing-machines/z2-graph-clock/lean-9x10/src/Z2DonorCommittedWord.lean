import Z2DonorFold93
namespace Z2DonorCommittedWord
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2DonorBody93Exact
open Z2HeaderWave93Exact Z2DonorSchedule93Exact Z2DonorReach93Exact Z2HeadingCount93Exact
open Z2DonorPivotWord Z2DonorFold93

theorem freshLists {w} (g : FreshRoster w) :
    ∃ ws : List (List Nat), (∀ x∈ws, PlainBody x) ∧ suffix 0 ws=1::w := by
  induction g with
  | @last w clear =>
    exact ⟨[w],by simpa using clear,rfl⟩
  | @more w rest clear _ ih =>
    obtain ⟨ws,p,e⟩ := ih
    refine ⟨w::ws,?_,by rw [suffixSplit,e]; rfl⟩
    intro x hx
    rcases List.mem_cons.mp hx with rfl|hx
    · exact clear
    · exact p x hx

theorem readWindow (t : Tape) (h : Int) (n : Nat) : Reads t h (window t h n) := by
  induction n generalizing h with
  | zero => simp [Reads,window]
  | succ n ih =>
    intro i hi
    cases i with
    | zero => simp [window]
    | succ i =>
      simp only [window,List.getElem_cons_succ] at ⊢
      have q := ih (h+1) i (by simpa [window] using hi)
      simpa only [show h+1+(i:Int)=h+((i+1:Nat):Int) by omega] using q

theorem payloadPlain {t : Tape} {h u c E : Int} (g : Entry t h u c E) :
    PlainBody (payload (window t h (u-h).toNat)) := by
  intro x hx
  obtain ⟨y,hy,atX⟩ := List.mem_flatMap.mp hx
  obtain ⟨i,hi,ey⟩ := List.getElem_of_mem hy
  have v := (readWindow t h (u-h).toNat i hi).symm
  rw [v] at ey
  subst y
  rw [winLen] at hi
  rcases g.pivot (h+(i:Int)) (by omega) (by omega) with a|a|a
  · exact .inl (by simpa [atom,a] using atX)
  · exact .inr (by simpa [atom,a] using atX)
  · simp [atom,a] at atX

theorem pivotCount {t v : Tape} {h u c E U : Int} (g : Entry t h u c E)
    (out : Output t v h u E U) :
    Count v u U=Count t h E := by
  have ord := g.order
  have ue : E≤U := by rw [out.endEq]; omega
  have ch : Count t h u=0 := countNone (by
    intro x lo hi
    rcases g.pivot x lo hi with a|a|a <;> simp [a])
  rw [countSplit t ord.1 (by omega),ch,Nat.zero_add]
  apply countFollow (by omega : u≤E) ue out.after
  intro x lo hi
  have hi' : x<E+((payload (window t h (u-h).toNat)).length:Int) := by rwa [←out.endEq]
  have a := payloadPlain g _ (readIndex out.letters ⟨lo,hi'⟩)
  rcases a with a|a <;> simp [a]

theorem entryLists {t : Tape} {h u c E : Int} (g : Entry t h u c E) :
    ∃ ws, (∀ x∈ws, PlainBody x) ∧ Reads t u (suffix 0 ws) ∧ c=u+((suffix 0 ws).length:Int) := by
  rcases g.strict with same|⟨w,z,read,cut⟩
  · exact ⟨[],by simp,by simp [Reads,suffix],by simpa [suffix] using same.symm⟩
  · obtain ⟨ws,pl,e⟩ := freshLists z
    exact ⟨ws,pl,e.symm ▸ read,by rw [e,cut]⟩

theorem commitRead {v : Tape} {c U : Int} (lane : Lane v c U) :
    ∃ n k : Nat, U=c+(n:Int)+1 ∧ 0<k ∧
      Leg raw (C 23 c v) k (C 19 U (committed v c n)) [] := by
  obtain ⟨n,en⟩ := oldEnd (Int.le_refl c) lane.order
  have b := lane.blank U (by omega)
  have safe := lane.right
  rw [en] at b safe
  obtain ⟨k,positive,run,_⟩ :=
    paidDonorToCut (Schedule.ready (c+(n:Int)+1) v) lane.cutoff b safe
  rw [←en] at run
  exact ⟨n,k,en,positive,run⟩

def canonicalize (x : Nat) := if x=1 then 6 else x

theorem commitBefore {v : Tape} {c x : Int} {n : Nat} (lo : x<c) :
    committed v c n x=v x := by
  unfold committed
  rw [rewriteRightOut (.inl (by omega)),patch,if_neg (by omega)]

theorem commitAfter {v : Tape} {c U x : Int} {n : Nat}
    (endAt : U=c+(n:Int)+1) (lo : c<x) (hi : x<U) :
    committed v c n x=canonicalize (v x) := by
  have bounds : c+1≤x ∧ x<c+1+(n:Int) := by omega
  simp [committed,rewriteRight,bounds,patch,show x≠c by omega,canonicalize]

theorem commitBlank {v : Tape} {c U x : Int} {n : Nat}
    (endAt : U=c+(n:Int)+1) (lo : U≤x) :
    committed v c n x=v x := by
  unfold committed
  rw [rewriteRightOut (.inr (by omega)),patch,if_neg (by omega)]

theorem commitHeading {v : Tape} {c : Int} {n : Nat} : committed v c n c=6 := by
  unfold committed
  rw [rewriteRightOut (.inl (by omega)),patch,if_pos rfl]

theorem commitMappedRead {v : Tape} {c U E : Int} {n : Nat} {w : List Nat}
    (endAt : U=c+(n:Int)+1) (lc : c<E) (bound : E+(w.length:Int)≤U)
    (r : Reads v E w) :
    Reads (committed v c n) E (w.map canonicalize) := by
  intro i hi
  simp only [List.length_map] at hi
  rw [commitAfter endAt (by omega) (by omega),r i hi,List.getElem_map]

structure ExactWord (t z : Tape) (h u c E U : Int) (B : Nat) (ws : List (List Nat)) : Prop where
  input : Reads t u (suffix 0 ws)
  inputEnd : c=u+((suffix 0 ws).length:Int)
  original : Reads z u (restored ws)
  copy : Reads z E ((payload (window t h (u-h).toNat) ++ authored 0 B ws).map canonicalize)
  endEq : U=E+(((payload (window t h (u-h).toNat) ++ authored 0 B ws).length):Int)
  beforePivot : ∀ x,x<h→z x=t x
  pivot : ∀ x,h≤x→x<u→z x=restore (t x)
  cutoff : z c=6
  lastPrefix : ∀ x,c<x→x<E→z x=canonicalize (t x)
  blank : ∀ x,U≤x→z x=0

theorem exactDonorWord {t : Tape} {h u c E : Int} (g : Entry t h u c E) :
    ∃ U z n ws, 0<n ∧ (∀ x∈ws, PlainBody x) ∧
       Leg raw (C 23 h t) n (C 19 U z) [] ∧ ExactWord t z h u c E U (Count t h E) ws := by
  obtain ⟨ws,pl,ir,ie⟩ := entryLists g
  obtain ⟨S,p,a,pre,ad,init⟩ := consumePivot (u-h).toNat t h u c E rfl g
  have cE := g.order.2.2
  have uE := g.order.2.1
  have hu := g.order.1
  have eS : E≤S := by rw [pre.endEq]; omega
  have pr : Reads p u (suffix 0 ws) := transferRead ir (fun x lo hi=>pre.after x lo (by omega))
  obtain ⟨U,v,b,run,endAll,lane,old,copy,left,frame⟩ :=
    fold ws 0 (Count t h E) p u c S pl pr ie (Entry.lane ad) (pivotCount g pre)
  obtain ⟨m,k,eu,pos,fin⟩ := commitRead lane
  let z := committed v c m
  have cut : U=E+(((payload (window t h (u-h).toNat) ++ authored 0 (Count t h E) ws).length):Int) := by
    rw [endAll,pre.endEq,List.length_append]
    omega
  have copyBefore : Reads v E (payload (window t h (u-h).toNat)) := transferRead pre.letters (fun x lo hi=>
    frame x (by omega) (by rwa [pre.endEq]))
  have copies : Reads v E (payload (window t h (u-h).toNat) ++ authored 0 (Count t h E) ws) :=
    readsAppend copyBefore (by rwa [←pre.endEq])
  have restoredLen : (restored ws).length=(suffix 0 ws).length := by
    have lem : ∀ ws j, (restored ws).length=(suffix j ws).length := by
      intro ws
      induction ws with
      | nil => intro j; rfl
      | cons w ws ih =>
        intro j
        rw [suffixStepLen,←ih (j+1)]
        simp [restored]; omega
    exact lem ws 0
  refine ⟨U,z,a+b+k,ws,by omega,pl,(init.comp run).comp fin, ⟨ir,ie,?_,?_,cut,?_,?_,?_,?_,?_⟩⟩
  · apply transferRead old
    intro x lo hi
    exact commitBefore (by omega)
  · exact commitMappedRead eu cE (by omega) copies
  · intro x lo
    change committed v c m x=t x
    rw [commitBefore (by omega),left x (by omega),pre.before x lo]
  · intro x lo hi
    change committed v c m x=restore (t x)
    rw [commitBefore (by omega),left x hi,pre.pivot x lo hi]
  · exact commitHeading
  · intro x lo hi
    change committed v c m x=canonicalize (t x)
    rw [commitAfter eu lo (by omega),frame x (by omega) (by omega),pre.after x (by omega) hi]
  · intro x lo
    change committed v c m x=0
    rw [commitBlank eu lo,lane.blank x lo]

#print axioms exactDonorWord
end Z2DonorCommittedWord

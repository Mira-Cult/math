import Z2Reply97Ownership
import Z2DonorPivotWord
import Z2SingleDonorWord
import Z2DonorRosterWord

namespace Z2Reply97DonorBinding
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2Reply97Local Z2Reply97Ownership
open Z2DonorReach93Exact Z2DonorSchedule93Exact Z2DonorCredit93Exact Z2HeadingCount93Exact
open Z2DonorPivotWord (restore atom payload Output AtomResult readsAppend pivotLength)
open Z2SingleDonorWord (tokenTape tokenOrdinary)
open Z2DonorRosterWord
open Z2HeaderWave93Exact (Reads)

def imageTape (t : Int → Nat) (i : Int) := Z2Prelude94Chart.ink (t i)

def cut (q : Nat) (h : Int) (t : Int→Nat) : Z2Reply97Ownership.Lane :=
  (.ordinary, C q h (imageTape t))

theorem imagePatch (t : Int→Nat) (h : Int) (a : Nat) :
    imageTape (patch t h a) = patch (imageTape t) h (Z2Prelude94Chart.ink a) := by
  funext x
  by_cases xh : x=h <;> simp [imageTape,patch,xh]

theorem ordinaryX (t : Int→Nat) (h : Int) (n : Nat) (atX : t h=2)
    (blank : t (h+(n:Int)+1)=0)
    (corr : Z2DonorBody93Exact.Corridor [1,2,3,5,14,31] t h (h+(n:Int)+1)) :
    Bound (cut 23 h t) (2*n+3) (cut 23 (h+1) (patch t (h+(n:Int)+1) 2)) := by
  unfold cut
  rw [imagePatch]
  apply ordinaryXOwned
  · simp [imageTape,atX,Z2Prelude94Chart.ink]
  · simp [imageTape,blank,Z2Prelude94Chart.ink]
  · intro x lo hi
    have h := corr x lo hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with a|a|a|a|a|a <;> simp [imageTape,a,Z2Prelude94Chart.ink]

theorem ordinaryR (t : Int→Nat) (h : Int) (n : Nat) (atR : t h=3)
    (blank : t (h+(n:Int)+1)=0)
    (corr : Admitted t h (h+(n:Int)+1)) :
    Bound (cut 23 h t) (2*n+3) (cut 23 (h+1) (patch t (h+(n:Int)+1) 3)) := by
  unfold cut
  rw [imagePatch]
  apply ordinaryROwned
  · simp [imageTape,atR,Z2Prelude94Chart.ink]
  · simp [imageTape,blank,Z2Prelude94Chart.ink]
  · intro x lo hi
    have h := corr x lo hi
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with a|a|a|a|a <;> simp [imageTape,a,Z2Prelude94Chart.ink]

theorem suppressedR (t : Int→Nat) (h : Int) (atS : t h=31) :
    Bound (cut 23 h t) 1 (cut 23 (h+1) (patch t h 3)) := by
  unfold cut
  rw [imagePatch]
  apply (Bound.one (m:=.ordinary) (q:=23) (a:=31) (w:=3) (next:=23) (d:=.right) (pre:=none))
  · simp [imageTape,atS,Z2Prelude94Chart.ink]
  · decide
  · decide

private theorem zero {c : Z2Reply97Ownership.Lane} : Bound c 0 c :=
  ⟨rfl,by intro n h; omega⟩

theorem strictTokenR {t : Tape} {h E : Int}
    (he : h<E) (read : t h=3) (blank : ∀ x,E≤x→t x=0)
    (safe : Admitted t h E) (B : Nat) :
    ∃ n, Bound (cut 23 h t) n (cut 23 (h+1) (tokenTape t h E B 3)) := by
  obtain ⟨k,eq⟩ := oldEnd (Int.le_refl h) he
  rw [tokenOrdinary he read (Or.inr rfl)]
  have leg := ordinaryR t h k read (eq ▸ blank E (by omega)) (eq ▸ safe)
  rw [←eq] at leg
  exact ⟨_,leg⟩
theorem consumeAtom {t : Tape} {h u c E : Int}
    (g : Entry t h u c E) (active : h<u) :
    ∃ U v n, AtomResult t v h E U ∧ Entry v (h+1) u c U ∧
      Bound (cut 23 h t) n (cut 23 (h+1) v) := by
  have uc := g.order.2.1
  have ce := g.order.2.2
  obtain ⟨k,eq⟩ := oldEnd (by omega : h≤c) ce
  have blank := g.blank E (by omega)
  rcases g.pivot h (by omega) active with x|r|z
  · let v := patch t E 2
    have act := ordinaryX t h k x (eq ▸ blank) (eq ▸ Entry.suffixAlphabet g)
    rw [←eq] at act
    refine ⟨E+1,v,_,?_,Entry.step g active ?_ ((Entry.lane g).append (by simp)),act⟩
    · exact ⟨by simp [atom,x],by
        intro i ii
        have i0 : i=0 := by simp [atom,x] at ii; omega
        subst i
        simp [v,patch,atom,x],by simp [v,patch,restore,x,show h≠E by omega],
        by intro z zE zh; simp [v,patch,show z≠E by omega]⟩
    · intro x lo hi; simp [v,patch,show x≠E by omega]
  · let v := patch t E 3
    have act := ordinaryR t h k r (eq ▸ blank) (eq ▸ Entry.rodAlphabet g r)
    rw [←eq] at act
    refine ⟨E+1,v,_,?_,Entry.step g active ?_ ((Entry.lane g).append (by simp)),act⟩
    · exact ⟨by simp [atom,r],by
        intro i ii
        have i0 : i=0 := by simp [atom,r] at ii; omega
        subst i
        simp [v,patch,atom,r],by simp [v,patch,restore,r,show h≠E by omega],
        by intro z zE zh; simp [v,patch,show z≠E by omega]⟩
    · intro x lo hi; simp [v,patch,show x≠E by omega]
  · let v := patch t h 3
    have lane : Lane v c E := (Entry.lane g).next (by omega)
      (by intro x lo hi; simp [v,patch,show x≠h by omega])
      (by intro x lo hi; omega)
      (by intro x hi; simp [v,patch,show x≠h by omega,g.blank x hi])
    refine ⟨E,v,1,⟨by simp [atom,z],by simp [Reads,atom,z],by simp [v,patch,restore,z],
      by intro x lo hi; simp [v,patch,hi]⟩,
      Entry.step g active (by intro x lo hi; simp [v,patch,show x≠h by omega]) lane,
      suppressedR t h z⟩


theorem consumePivot (k : Nat) : ∀ (t : Tape) (h u c E : Int),
    (u-h).toNat=k → Entry t h u c E →
    ∃ U v n, Output t v h u E U ∧ Entry v u u c U ∧
      Bound (cut 23 h t) n (cut 23 u v) := by
  refine Nat.strongRecOn k ?_
  intro k ih t h u c E km g
  have hu := g.order.1
  have uc := g.order.2.1
  have ce := g.order.2.2
  by_cases same : h=u
  · subst h
    refine ⟨E,t,0,?_,g,zero⟩
    exact ⟨by simp [payload,window],by simp [Reads,payload,window],
      by intro x _; rfl,by intro x a b; omega,by intro x _ _; rfl,g.blank⟩
  have active : h<u := by omega
  obtain ⟨E1,t1,n1,a,next,step⟩ := consumeAtom g active
  have smaller : (u-(h+1)).toNat<k := by have := pivotLength active; omega
  obtain ⟨E2,v,n2,b,last,rest⟩ := ih _ smaller t1 (h+1) u c E1 rfl next
  have Ege : E≤E1 := by rw [a.endEq]; omega
  have openTail : window t1 (h+1) (u-(h+1)).toNat =
      window t (h+1) (u-(h+1)).toNat :=
    winExt (fun x lo hi=>a.other x (by omega) (by omega))
  have text : payload (window t h (u-h).toNat) =
      atom (t h) ++ payload (window t1 (h+1) (u-(h+1)).toNat) := by
    rw [pivotLength active,window,openTail]
    simp [payload]
  refine ⟨E2,v,n1+n2,?_,last,step.comp rest⟩
  constructor
  · rw [text,List.length_append,b.endEq,a.endEq]; omega
  · rw [text]
    apply readsAppend
    · exact transferRead a.letters (fun x lo hi=> b.after x (by omega) (by rw [a.endEq]; exact hi))
    · rw [←a.endEq]
      exact b.letters
  · intro x lo
    have hb : x<h+1 := by omega
    rw [b.before x hb,a.other x (by omega) (by omega)]
  · intro x lo hi
    by_cases here:x=h
    · subst x
      rw [b.before h (by omega),a.r]
    · rw [b.pivot x (by omega) hi,a.other x (by omega) here]
  · intro x lo hi
    rw [b.after x lo (by omega),a.other x hi (by omega)]
  · exact b.blank



end Z2Reply97DonorBinding
#print axioms Z2Reply97DonorBinding.consumePivot
#print axioms Z2Reply97DonorBinding.strictTokenR

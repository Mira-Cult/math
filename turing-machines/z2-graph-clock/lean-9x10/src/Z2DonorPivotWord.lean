import Z2HeadingCount93Exact

namespace Z2DonorPivotWord
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2DonorBody93Exact Z2DonorCredit93Exact
open Z2HeaderWave93Exact Z2DonorSchedule93Exact Z2DonorReach93Exact Z2HeadingCount93Exact

def restore (v : Nat) : Nat := if v=31 then 3 else v

def atom (v : Nat) : List Nat := if v=31 then [] else [v]

def payload (w : List Nat) : List Nat := w.flatMap atom

structure Output (t v : Tape) (h u E U : Int) : Prop where
  endEq : U=E+((payload (window t h (u-h).toNat)).length:Int)
  letters : Reads v E (payload (window t h (u-h).toNat))
  before : ∀ x,x<h→v x=t x
  pivot : ∀ x,h≤x→x<u→v x=restore (t x)
  after : ∀ x,u≤x→x<E→v x=t x
  blank : ∀ x,U≤x→v x=0

structure AtomResult (t v : Tape) (h E U : Int) : Prop where
  endEq : U=E+((atom (t h)).length:Int)
  letters : Reads v E (atom (t h))
  r : v h=restore (t h)
  other : ∀ x,x<E→x≠h→v x=t x

theorem consumeAtom {t : Tape} {h u c E : Int}
    (g : Entry t h u c E) (active : h<u) :
    ∃ U v n, AtomResult t v h E U ∧ Entry v (h+1) u c U ∧
      Leg raw (C 23 h t) n (C 23 (h+1) v) [] := by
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

theorem readsAppend {t : Tape} {h : Int} {xs ys : List Nat}
    (a : Reads t h xs) (b : Reads t (h+(xs.length:Int)) ys) : Reads t h (xs++ys) := by
  intro i hi
  by_cases less : i<xs.length
  · rw [List.getElem_append_left less]
    exact a i less
  · rw [List.getElem_append_right (by omega)]
    have ib : i-xs.length<ys.length := by simp at hi; omega
    have atX : h+(xs.length:Int)+((i-xs.length:Nat):Int)=h+(i:Int) := by omega
    simpa only [atX] using b _ ib

theorem pivotLength {u h : Int} (active : h<u) :
    (u-h).toNat=(u-(h+1)).toNat+1 := by omega

theorem consumePivot (k : Nat) : ∀ (t : Tape) (h u c E : Int),
    (u-h).toNat=k → Entry t h u c E →
    ∃ U v n, Output t v h u E U ∧ Entry v u u c U ∧
      Leg raw (C 23 h t) n (C 23 u v) [] := by
  refine Nat.strongRecOn k ?_
  intro k ih t h u c E km g
  have hu := g.order.1
  have uc := g.order.2.1
  have ce := g.order.2.2
  by_cases same : h=u
  · subst h
    refine ⟨E,t,0,?_,g,⟨rfl,rfl⟩⟩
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

#print axioms consumeAtom
#print axioms consumePivot
end Z2DonorPivotWord

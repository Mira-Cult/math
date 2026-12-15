import Z2DonorCreditOrdinal
import Z2HeadingCount93Exact
import Z2DonorPivotWord

namespace Z2SingleDonorWord
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2DonorBody93Exact Z2DonorCredit93Exact
open Z2DonorLedger93Exact Z2HeaderWave93Exact Z2DonorReach93Exact Z2HeadingCount93Exact
open Z2DonorSchedule93Exact Z2DonorCreditOrdinal

def restoreMark (a : Nat) := if a=14 then 2 else a

def unitWord (B a : Nat) := emit (B+1) [a]

def tokenTape (t : Tape) (h E : Int) (B a : Nat) : Tape :=
  overlay (patch t h (restoreMark a)) E (unitWord B a)

theorem unitAlphabet (B a : Nat) (valid : a=2 ∨ a=3 ∨ a=14) :
    ∀ x∈unitWord B a, x=2 ∨ x=3 := by
  rcases valid with e|e|e <;> subst a <;> simp [unitWord,emit]

theorem creditTokenShape {t : Tape} {h : Int} {n B : Nat} (ink : t h=14)
    (counts : Count t h (h+(n:Int)+1)=B) :
    creditedOutput t h n=tokenTape t h (h+(n:Int)+1) B 14 := by
  have lc := countHeadings t h n (by omega)
  have L : (headings t h n).length=B := lc.symm.trans counts
  funext x
  let E := h+(n:Int)+1
  have pos : h<E := by dsimp [E]; omega
  have uLen : (unitWord B 14).length=B+2 := by simp [unitWord,emit]
  change (if x=h then 2 else if E≤x ∧ x<h+(n:Int)+3+((headings t h n).length:Int)
      then 2 else t x) = overlay (patch t h (restoreMark 14)) E (unitWord B 14) x
  rw [L]
  by_cases atH:x=h
  · subst x
    rw [if_pos rfl,overlayOutside _ _ _ _ (.inl pos)]
    simp [patch,restoreMark]
  rw [if_neg atH]
  by_cases inside : E≤x ∧ x<E+((unitWord B 14).length:Int)
  · let i := (x-E).toNat
    have iE : E+(i:Int)=x := by dsimp [i]; omega
    have bound : i<(unitWord B 14).length := by dsimp [i]; omega
    rw [←iE,overlayAt _ _ _ bound]
    have e : (unitWord B 14)[i]=2 := by simp [unitWord,emit]
    have hh : E≤E+(i:Int) ∧ E+(i:Int)<h+(n:Int)+3+(B:Int) := by
      rw [uLen] at bound; dsimp [E]; omega
    rw [e,if_pos hh]
  · have outer : x<E ∨ E+((unitWord B 14).length:Int)≤x := by omega
    have no : ¬(E≤x ∧ x<h+(n:Int)+3+(B:Int)) := by rw [uLen] at inside; dsimp [E] at *; omega
    rw [if_neg no,overlayOutside _ _ _ _ outer]
    simp [patch,atH]

theorem tokenOrdinary {t : Tape} {h E : Int} {B a : Nat}
    (_he : h<E) (atH : t h=a) (plain : a=2 ∨ a=3) :
    tokenTape t h E B a = patch t E a := by
  have rep : restoreMark a=t h := by rcases plain with rfl|rfl <;> simp [restoreMark,atH]
  have out : unitWord B a=[a] := by rcases plain with rfl|rfl <;> simp [unitWord,emit]
  rw [tokenTape,rep,patch_self,out]
  funext x
  by_cases e:x=E
  · subst x; simp [patch,overlay]
  · rw [patch,if_neg e,overlayOutside _ _ _ _ (by simp; omega)]

theorem tokenLeg {t : Tape} {h E : Int} {B a : Nat}
    (he : h<E) (read : t h=a) (blank : ∀ x,E≤x→t x=0)
    (valid : a=2∨a=3∨a=14) (safe : Admitted t h E) (cnt : Count t h E=B) :
    ∃ n, Leg raw (C 23 h t) n (C 23 (h+1) (tokenTape t h E B a)) [] ∧
      Count (tokenTape t h E B a) (h+1) (E+((unitWord B a).length:Int))=B := by
  obtain ⟨k,eq⟩ := oldEnd (Int.le_refl h) he
  have vir := blank E (by omega)
  rcases valid with rfl|rfl|rfl
  · rw [tokenOrdinary he read (Or.inl rfl)]
    have x : Corridor [1,2,3,5,14,31] t h E := fun z l r => List.mem_append_left [31] (safe z l r)
    have leg := ordinaryX t h k read (eq ▸ vir) (eq ▸ x)
    rw [←eq] at leg
    exact ⟨_,leg,by simpa [unitWord,emit,cnt] using countSimpleAppend he (show t h≠1 by rw [read]; decide) 2 (by decide)⟩
  · rw [tokenOrdinary he read (Or.inr rfl)]
    have leg := ordinaryR t h k read (eq ▸ vir) (eq ▸ safe)
    rw [←eq] at leg
    exact ⟨_,leg,by simpa [unitWord,emit,cnt] using countSimpleAppend he (show t h≠1 by rw [read]; decide) 3 (by decide)⟩
  · rw [eq] at blank safe cnt ⊢
    have cp := creditTokenShape read cnt
    obtain ⟨j,leg,_⟩ := creditedExact t h k read blank safe
    rw [cp] at leg
    refine ⟨j,leg,?_⟩
    have count := countCredit (n:=k) read
    rw [cnt,cp] at count
    have eqCount := (countHeadings t h k (by omega)).symm.trans cnt
    rw [eqCount] at count
    simp [unitWord,emit]
    rw [show h+(k:Int)+1+((B:Int)+1+1)=h+(k:Int)+3+(B:Int) by omega]
    exact count

def BodyGlyphs (w : List Nat) := ∀ x∈w, x=2∨x=3∨x=14

structure WordResult (t v : Tape) (h E U : Int) (B : Nat) (w : List Nat) : Prop where
  endEq : U=E+((emit (B+1) w).length:Int)
  copied : Reads v E (emit (B+1) w)
  left : ∀ x,x<h→v x=t x
  original : ∀ x,h≤x→x<h+(w.length:Int)→v x=restoreMark (t x)
  unchanged : ∀ x,h+(w.length:Int)≤x→x<E→v x=t x
  blank : ∀ x,U≤x→v x=0

theorem outputOutside {t : Tape} {h E x : Int} {B a : Nat}
    (hx : x≠h) (outside : x<E ∨ E+((unitWord B a).length:Int)≤x) :
    tokenTape t h E B a x=t x := by
  unfold tokenTape
  rw [overlayOutside _ _ _ _ outside,patch,if_neg hx]

theorem outputGlyph {t : Tape} {h E x : Int} {B a : Nat}
    (domain : a=2∨a=3∨a=14) (lo : E≤x) (hi : x<E+((unitWord B a).length:Int)) :
    tokenTape t h E B a x=2 ∨ tokenTape t h E B a x=3 := by
  let i := (x-E).toNat
  have inside : i<(unitWord B a).length := by dsimp [i]; omega
  have e : E+(i:Int)=x := by dsimp [i]; omega
  have rd := overlayAt (patch t h (restoreMark a)) E (unitWord B a) inside
  rw [e] at rd
  rw [tokenTape,rd]
  exact unitAlphabet B a domain _ (List.getElem_mem inside)

/-- Q23's body-only run appends precisely the materialized donor word at
    the constant logical copy width B+1.  The old word keeps its addresses:
    only credited X cells are restored in place. -/
theorem consumeBody (B : Nat) (w : List Nat) (g : BodyGlyphs w)
    (t : Tape) (h E : Int) (sep : h+(w.length:Int)<E)
    (rd : Reads t h w) (safe : Admitted t h E)
    (blank : ∀ x,E≤x→t x=0) (count : Count t h E=B) :
    ∃ U v n, WordResult t v h E U B w ∧
      Leg raw (C 23 h t) n (C 23 (h+(w.length:Int)) v) [] ∧
      Count v (h+(w.length:Int)) U=B := by
  induction w generalizing t h E with
  | nil =>
    refine ⟨E,t,0,?_,by simpa using (show Leg raw (C 23 h t) 0 (C 23 h t) [] from ⟨rfl,rfl⟩),
      by simpa using count⟩
    exact ⟨by simp [emit],by simp [Reads,emit],by intro x _; rfl,
      by intro x lo hi; simp at hi; omega,by intro x _ _; rfl,blank⟩
  | cons a xs ih =>
    have hd := g a (by simp)
    have gd : BodyGlyphs xs := fun x hx=>g x (List.mem_cons_of_mem a hx)
    let W := unitWord B a
    let U := E+(W.length:Int)
    let t1 := tokenTape t h E B a
    have he : h<E := by simp at sep; omega
    obtain ⟨p,leg,ct⟩ := tokenLeg he (headRead rd) blank hd safe count
    have sep' : h+1+(xs.length:Int)<U := by dsimp [U]; simp at sep; omega
    have reads : Reads t1 (h+1) xs := transferRead (tailRead rd) (by
      intro x lo hi
      exact outputOutside (by omega) (.inl (by simp at sep; omega)))
    have safe' : Admitted t1 (h+1) U := by
      intro x lo hi
      by_cases a0:x<E
      · dsimp only [t1]
        rw [outputOutside (t:=t) (h:=h) (E:=E) (B:=B) (a:=a) (by omega) (.inl a0)]
        exact safe x (by omega) a0
      · have v := outputGlyph (t:=t) (h:=h) (E:=E) (B:=B) hd (by omega) hi
        rcases v with v|v <;> simp [t1,v]
    have blank' : ∀ x,U≤x→t1 x=0 := by
      intro x lo
      dsimp only [t1]
      rw [outputOutside (t:=t) (h:=h) (E:=E) (B:=B) (a:=a) (by dsimp [U] at lo; omega) (.inr lo)]
      exact blank x (by dsimp [U] at lo; omega)
    obtain ⟨V,v,q,result,last,endCount⟩ := ih gd t1 (h+1) U sep' reads safe' blank' ct
    let pos := h+((a::xs).length:Int)
    have hp : h+1+(xs.length:Int)=pos := by dsimp [pos]; omega
    rw [hp] at last endCount
    have word : emit (B+1) (a::xs)=W++emit (B+1) xs := by
      by_cases f:a=14 <;> simp [W,unitWord,emit,f]
    refine ⟨V,v,p+q,?_,leg.comp last,endCount⟩
    constructor
    · rw [word,List.length_append,result.endEq]
      dsimp [U]; omega
    · rw [word]
      apply Z2DonorPivotWord.readsAppend
      · apply transferRead (t:=t1)
        · intro i hi
          have o := overlayAt (patch t h (restoreMark a)) E W hi
          exact o
        · intro x lo hi
          exact result.unchanged x (by omega) hi
      · exact result.copied
    · intro x below
      rw [result.left x (by omega)]
      exact outputOutside (by omega) (.inl (by omega))
    · intro x low high
      by_cases here:x=h
      · subst x
        rw [result.left h (by omega)]
        change tokenTape t h E B a h = restoreMark (t h)
        unfold tokenTape
        rw [overlayOutside _ _ _ _ (.inl he),patch,if_pos rfl,headRead rd]
      · rw [result.original x (by omega) (by simp at high; omega)]
        dsimp only [t1]
        rw [outputOutside (t:=t) (h:=h) (E:=E) (B:=B) (a:=a) here
          (.inl (by omega))]
    · intro x low high
      rw [result.unchanged x (by omega) (by dsimp [U]; omega)]
      exact outputOutside (by simp at low; omega) (.inl high)
    · exact result.blank

#print axioms consumeBody
#print axioms tokenLeg
#print axioms creditTokenShape
end Z2SingleDonorWord

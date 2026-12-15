import Z2Prelude94Credit
import Z2Prelude94Header
import Z2DonorCommittedWord
namespace Z2Prelude94Word
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2Prelude94Trace
open Z2DonorReach93Exact Z2DonorCredit93Exact Z2HeadingCount93Exact
open Z2HeaderWave93Exact Z2HeaderCaller93Exact Z2DonorSchedule93Exact
open Z2DonorPivotWord (restore atom payload Output AtomResult readsAppend pivotLength)
open Z2SingleDonorWord (restoreMark unitWord tokenTape unitAlphabet creditTokenShape tokenOrdinary BodyGlyphs WordResult outputOutside outputGlyph)
open Z2DonorFold93 (suffix authored suffixSplit postSplit emitGlyph closeFar closeTwo closeLeft closeMarks restored readsSplit suffixStepLen)
open Z2DonorBody93Exact (Corridor rewriteRight rewriteRightOut)
open Z2DonorCreditOrdinal
open Z2DonorRosterWord
open Z2StrictHeader93Exact (closeTape)
open Z2DonorCommittedWord (ExactWord freshLists readWindow payloadPlain pivotCount entryLists canonicalize commitBefore commitAfter commitBlank commitHeading commitMappedRead)

private theorem zero {c : Config} : Trace c 0 c [] := ⟨⟨rfl,rfl⟩,by intro n h; omega⟩
theorem consumeAtom {t : Tape} {h u c E : Int}
    (g : Entry t h u c E) (active : h<u) :
    ∃ U v n, AtomResult t v h E U ∧ Entry v (h+1) u c U ∧
      Trace (C 23 h t) n (C 23 (h+1) v) [] := by
  have uc := g.order.2.1
  have ce := g.order.2.2
  obtain ⟨k,eq⟩ := oldEnd (by omega : h≤c) ce
  have blank := g.blank E (by omega)
  rcases g.pivot h (by omega) active with x|r|z
  · let v := patch t E 2
    have act := Z2Prelude94DonorBody.ordinaryX t h k x (eq ▸ blank) (eq ▸ Entry.suffixAlphabet g)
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
    have act := Z2Prelude94DonorBody.ordinaryR t h k r (eq ▸ blank) (eq ▸ Entry.rodAlphabet g r)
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
      Z2Prelude94DonorBody.suppressedR t h z⟩


theorem consumePivot (k : Nat) : ∀ (t : Tape) (h u c E : Int),
    (u-h).toNat=k → Entry t h u c E →
    ∃ U v n, Output t v h u E U ∧ Entry v u u c U ∧
      Trace (C 23 h t) n (C 23 u v) [] := by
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


theorem tokenLeg {t : Tape} {h E : Int} {B a : Nat}
    (he : h<E) (read : t h=a) (blank : ∀ x,E≤x→t x=0)
    (valid : a=2∨a=3∨a=14) (safe : Admitted t h E) (cnt : Count t h E=B) :
    ∃ n, Trace (C 23 h t) n (C 23 (h+1) (tokenTape t h E B a)) [] ∧
      Count (tokenTape t h E B a) (h+1) (E+((unitWord B a).length:Int))=B := by
  obtain ⟨k,eq⟩ := oldEnd (Int.le_refl h) he
  have vir := blank E (by omega)
  rcases valid with rfl|rfl|rfl
  · rw [tokenOrdinary he read (Or.inl rfl)]
    have x : Corridor [1,2,3,5,14,31] t h E := fun z l r => List.mem_append_left [31] (safe z l r)
    have leg := Z2Prelude94DonorBody.ordinaryX t h k read (eq ▸ vir) (eq ▸ x)
    rw [←eq] at leg
    exact ⟨_,leg,by simpa [unitWord,emit,cnt] using countSimpleAppend he (show t h≠1 by rw [read]; decide) 2 (by decide)⟩
  · rw [tokenOrdinary he read (Or.inr rfl)]
    have leg := Z2Prelude94DonorBody.ordinaryR t h k read (eq ▸ vir) (eq ▸ safe)
    rw [←eq] at leg
    exact ⟨_,leg,by simpa [unitWord,emit,cnt] using countSimpleAppend he (show t h≠1 by rw [read]; decide) 3 (by decide)⟩
  · rw [eq] at blank safe cnt ⊢
    have cp := creditTokenShape read cnt
    obtain ⟨j,leg,_⟩ := Z2Prelude94Credit.creditedExact t h k read blank safe
    rw [cp] at leg
    refine ⟨j,leg,?_⟩
    have count := countCredit (n:=k) read
    rw [cnt,cp] at count
    have eqCount := (countHeadings t h k (by omega)).symm.trans cnt
    rw [eqCount] at count
    simp [unitWord,emit]
    rw [show h+(k:Int)+1+((B:Int)+1+1)=h+(k:Int)+3+(B:Int) by omega]
    exact count


theorem consumeBody (B : Nat) (w : List Nat) (g : BodyGlyphs w)
    (t : Tape) (h E : Int) (sep : h+(w.length:Int)<E)
    (rd : Reads t h w) (safe : Admitted t h E)
    (blank : ∀ x,E≤x→t x=0) (count : Count t h E=B) :
    ∃ U v n, WordResult t v h E U B w ∧
      Trace (C 23 h t) n (C 23 (h+(w.length:Int)) v) [] ∧
      Count v (h+(w.length:Int)) U=B := by
  induction w generalizing t h E with
  | nil =>
    refine ⟨E,t,0,?_,by simpa using (show Trace (C 23 h t) 0 (C 23 h t) [] from zero),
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


theorem waveBlock {j B : Nat} {w : List Nat} {ws : List (List Nat)}
    {t : Tape} {h c E : Int}
    (plain : ∀ x∈w::ws, PlainBody x)
    (rd : Reads t h (suffix j (w::ws)))
    (endAt : c=h+((suffix j (w::ws)).length:Int))
    (lane : Lane t c E) (count : Count t h E=B) :
    ∃ v n, Trace (C 23 h t) n (C 23 (h+2) v) [] ∧
      Reads v (h+2) (paint j w ++ suffix (j+1) ws) ∧
      Reads v h [6,2] ∧
      Reads v E [1,2] ∧
      Lane v c (E+2) ∧ Count v (h+2) (E+2)=B ∧
      (∀ x,x<h→v x=t x) ∧ (∀ x,c≤x→x<E→v x=t x) := by
  let lhs := roster j (w::ws)
  let rhs := roster (j+1) (w::ws)
  have hrc : Reads t h (1::lhs) := rd
  have end' : c=h+1+(lhs.length:Int) := by change c=h+(((1::lhs).length:Nat):Int) at endAt; simp at endAt; omega
  obtain ⟨ok,m,pas⟩ := rosterPassExact j w ws plain
  have checked := tailRead hrc
  obtain ⟨k,eqE⟩ := oldEnd (Int.le_refl c) lane.order
  have ink := lane.cutoff
  have right := lane.right
  have blank := lane.blank
  rw [eqE,end'] at right blank
  rw [end'] at ink
  obtain ⟨o,⟨f,po⟩,st,len,leg⟩ := Z2Prelude94Header.headerWave t h lhs k ok checked (headRead hrc) ink right blank
  have same : o=rhs := congrArg Prod.snd (Option.some.inj (po.symm.trans pas))
  subst o
  let v := closeTape (overlay (patch t h 7) (h+1) rhs) h E
  have split : rhs=3::(paint j w ++ suffix (j+1) ws) := postSplit j w ws
  have le : h+2≤c := by rw [split] at len; simp at len; omega
  have ord := lane.order
  have nem : h+1<E := by omega
  have vRead : Reads v (h+2) (paint j w ++ suffix (j+1) ws) := by
    unfold v
    rw [split]
    rw [split] at po
    exact closeRest checked po (by omega)
  have vFrame (x : Int) (a : c≤x) (b : x<E) : v x=t x := by
    exact closeFar (.inr (by omega)) (by omega) (by omega) (by omega) (by omega)
  have vLane : Lane v c (E+2) := by
    apply lane.next (by omega) vFrame
    · intro x lo hi
      have rd2 := closeTwo (t:=t) (out:=rhs) nem
      have a := readIndex rd2 ⟨lo,by simpa using hi⟩
      simp at a
      change v x = 1 ∨ v x = 2 at a
      rcases a with a|a <;> simp [a]
    · intro x lo
      rw [show v x=t x from closeFar (.inr (by omega)) (by omega) (by omega) (by omega) (by omega)]
      exact lane.blank x (by omega)
  have e : h+1+(lhs.length:Int)+(k:Int)+1=E := by omega
  rw [e] at leg
  exact ⟨v,_,leg,vRead,closeMarks nem,closeTwo nem,vLane,
    (headerCount checked po st (headRead hrc) ord end').trans count,
    fun _ a=>closeLeft nem a,vFrame⟩


theorem fold (ws : List (List Nat)) :
    ∀ (j B : Nat) (t : Tape) (h c E : Int),
      (∀ x∈ws, PlainBody x) → Reads t h (suffix j ws) →
      c=h+((suffix j ws).length:Int) → Lane t c E → Count t h E=B →
      ∃ U v n, Trace (C 23 h t) n (C 23 c v) [] ∧
        U=E+((authored j B ws).length:Int) ∧ Lane v c U ∧
        Reads v h (restored ws) ∧ Reads v E (authored j B ws) ∧
        (∀ x,x<h→v x=t x) ∧ (∀ x,c≤x→x<E→v x=t x) := by
  induction ws with
  | nil =>
    intro j B t h c E _ _ endAt lane _
    simp [suffix] at endAt
    subst c
    exact ⟨E,t,0,zero,by simp [authored],lane,
      by simp [restored,Reads],by simp [authored,Reads],fun _ _=>rfl,fun _ _ _=>rfl⟩
  | cons w ws ih =>
    intro j B t h c E plain rd endAt lane count
    obtain ⟨v,k,leg,r,first,chunk,lane1,count1,left1,old1⟩ := waveBlock plain rd endAt lane count
    let h' := h+2+((paint j w).length:Int)
    have c' : c=h'+((suffix (j+1) ws).length:Int) := by
      rw [suffixStepLen] at endAt
      dsimp [h']; rw [paintLength]; omega
    have cle := lane.order
    have ok := paintOK j (plain w (by simp))
    have rr := readsSplit r
    have safe : Admitted v (h+2) (E+2) := by
      have ca : c=h+2+(((paint j w++suffix (j+1) ws).length):Int) := by
        rw [List.length_append]; omega
      apply narrow lane1 ca r
      · -- The tail is a stamped roster, with a first authenticated glyph in every column.
        obtain ⟨_,_,p⟩ := rosterPassExact j w ws plain
        obtain ⟨f,o,po,st⟩ := rosterPass (rosterPassExact j w ws plain).1
        have eq : o=roster (j+1) (w::ws) := congrArg Prod.snd (Option.some.inj (po.symm.trans p))
        rw [eq,postSplit] at st
        obtain ⟨rest,re,remain⟩ := stampedRemainder st
        have same : rest=paint j w++suffix (j+1) ws := List.cons.inj re |>.2 |>.symm
        simpa [same] using remain
    obtain ⟨U,u,q,result,move,ct⟩ := consumeBody B (paint j w) (alphabet ok) v (h+2) (E+2)
      (by omega) rr.1 safe lane1.blank count1
    have lane2 : Lane u c U := by
      apply lane1.next (by have := result.endEq; omega)
      · intro x lo hi; exact result.unchanged x (by omega) hi
      · intro x lo hi
        have hix : x<E+2+((emit (B+1) (paint j w)).length:Int) := by rw [←result.endEq]; exact hi
        have e := emitGlyph (alphabet ok) B (u x) (readIndex result.copied ⟨lo,hix⟩)
        rcases e with e|e <;> simp [e]
      · exact result.blank
    have rr' : Reads u h' (suffix (j+1) ws) :=
      transferRead rr.2 (fun x lo hi => result.unchanged x lo (by omega))
    obtain ⟨V,z,p,endRun,ve,finalLane,rs,fs,zleft,zold⟩ :=
      ih (j+1) B u h' c U (fun x hx=>plain x (List.mem_cons_of_mem w hx)) rr' c' lane2 ct
    have front : Reads z h [6,2] := transferRead first (fun x lo hi => by
      have bound : x<h+2 := by simpa using hi
      rw [zleft x (by omega),result.left x bound])
    have oldBody' : Reads z (h+2) w := by
      intro i hi
      have idx : i<(paint j w).length := by rwa [paintLength]
      have xHi : h+2+(i:Int)<h' := by dsimp [h']; omega
      rw [zleft _ xHi,result.original _ (by omega) xHi,rr.1 i idx]
      have Q := congrArg (fun a : List Nat => a[i]?) (paintUndo j (plain w (by simp)))
      simp only [unpaint,List.getElem?_map,List.getElem?_eq_getElem idx,
        List.getElem?_eq_getElem hi,Option.map_some,Option.some.injEq] at Q
      exact Q
    have frameHead : Reads z E [1,2] := transferRead chunk (fun x lo hi => by
      have hi' : x<E+2 := by simpa using hi
      rw [zold x (by omega) (by have := result.endEq; omega),result.unchanged x (by omega) hi'])
    have laneBody : Reads z (E+2) (emit (B+1) (paint j w)) :=
      transferRead result.copied (fun x lo hi=>zold x (by omega) (by rwa [result.endEq]))
    refine ⟨V,z,k+q+p,(leg.comp move).comp endRun,?_,finalLane,?_,?_,?_,?_⟩
    · rw [ve,result.endEq]
      simp [authored]; omega
    · change Reads z h ([6,2] ++ w ++ restored ws)
      have a := readsAppend front (show Reads z (h+([6,2].length:Int)) w by simpa using oldBody')
      apply readsAppend a
      have ar : h+((([6,2] ++ w : List Nat).length):Int)=h' := by
        simp [h',paintLength]; omega
      rwa [ar]
    · change Reads z E ([1,2] ++ emit (B+1) (paint j w) ++ authored (j+1) B ws)
      have a := readsAppend frameHead (show Reads z (E+([1,2].length:Int)) _ by simpa using laneBody)
      apply readsAppend a
      have ar : E+((([1,2] ++ emit (B+1) (paint j w) : List Nat).length):Int)=U := by
        rw [result.endEq]; simp; omega
      rwa [ar]
    · intro x lo
      rw [zleft x (by omega),result.left x (by omega),left1 x lo]
    · intro x lo hi
      rw [zold x lo (by have := result.endEq; omega),result.unchanged x (by omega) (by omega),old1 x lo hi]


theorem commitRead {v : Tape} {c U : Int} (lane : Lane v c U) :
    ∃ n k : Nat, U=c+(n:Int)+1 ∧ 0<k ∧
      Trace (C 23 c v) k (C 19 U (committed v c n)) [] := by
  obtain ⟨n,en⟩ := oldEnd (Int.le_refl c) lane.order
  have b := lane.blank U (by omega)
  have safe := lane.right
  rw [en] at b safe
  obtain ⟨t,leg,_,header,inside,outside⟩ := Z2Prelude94DonorBody.finalCommit v c n lane.cutoff b safe
  have eq : t=committed v c n := by
    funext x
    by_cases atH:x=c
    · subst x
      exact header.trans commitHeading.symm
    by_cases ins : c<x ∧ x<c+(n:Int)+1
    · rw [inside x ins.1 ins.2,commitAfter rfl ins.1 ins.2]
      rfl
    · rw [outside x (by omega)]
      unfold committed
      rw [rewriteRightOut (x:=x) (by omega)]
      simp [patch,atH]
  rw [eq,←en] at leg
  exact ⟨n,n+1,en,by omega,leg⟩

theorem exactDonorWord {t : Tape} {h u c E : Int} (g : Entry t h u c E) :
    ∃ U z n ws, 0<n ∧ (∀ x∈ws, PlainBody x) ∧
       Trace (C 23 h t) n (C 19 U z) [] ∧ ExactWord t z h u c E U (Count t h E) ws := by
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


end Z2Prelude94Word
#print axioms Z2Prelude94Word.exactDonorWord

import Z2DonorRosterWord

namespace Z2DonorFold93
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2DonorBody93Exact Z2DonorCredit93Exact
open Z2HeaderWave93Exact Z2HeaderCaller93Exact Z2StrictHeader93Exact Z2DonorSchedule93Exact
open Z2DonorReach93Exact Z2HeadingCount93Exact Z2DonorPivotWord Z2SingleDonorWord
open Z2DonorRosterWord Z2DonorCreditOrdinal

def suffix (j : Nat) (ws : List (List Nat)) : List Nat :=
  match ws with
  | [] => []
  | w::ws => 1::roster j (w::ws)

def authored (j B : Nat) : List (List Nat) → List Nat
  | [] => []
  | w::ws => [1,2] ++ emit (B+1) (paint j w) ++ authored (j+1) B ws

theorem suffixSplit (j : Nat) (w : List Nat) (ws : List (List Nat)) :
    suffix j (w::ws) = 1::literal j w ++ suffix j ws := by
  cases ws <;> simp [suffix,roster]

theorem postSplit (j : Nat) (w : List Nat) (ws : List (List Nat)) :
    roster (j+1) (w::ws) = 3::paint j w ++ suffix (j+1) ws := by
  cases ws <;> simp [suffix,roster,literal]

theorem emitGlyph {w : List Nat} (ok : BodyGlyphs w) (B : Nat) :
    PlainBody (emit (B+1) w) := by
  induction w with
  | nil => intro x hx; simp [emit] at hx
  | cons a w ih =>
    have tail : BodyGlyphs w := fun x hx => ok x (List.mem_cons_of_mem a hx)
    have a0 := ok a (by simp)
    intro x hx
    rcases a0 with rfl|rfl|rfl
    · have hh : x=2 ∨ x∈emit (B+1) w := by simpa [emit] using hx
      rcases hh with rfl|hh
      · exact .inl rfl
      · exact ih tail x hh
    · have hh : x=3 ∨ x∈emit (B+1) w := by simpa [emit] using hx
      rcases hh with rfl|hh
      · exact .inr rfl
      · exact ih tail x hh
    · have hh : x∈List.replicate (B+2) 2 ∨ x∈emit (B+1) w := by simpa [emit] using hx
      rcases hh with hh|hh
      · exact .inl (List.eq_of_mem_replicate hh)
      · exact ih tail x hh

theorem closeFar {t : Tape} {h E : Int} {out : List Nat} {x : Int}
    (lt : x<h ∨ h+1+(out.length:Int)≤x) (neH : x≠h)
    (neN : x≠h+1) (neE : x≠E) (neF : x≠E+1) :
    closeTape (overlay (patch t h 7) (h+1) out) h E x=t x := by
  rw [closeTape]
  repeat first | rw [patch,if_neg neN] | rw [patch,if_neg neH] |
    rw [patch,if_neg neF] | rw [patch,if_neg neE]
  rw [overlayOutside _ _ _ _ (by omega),patch,if_neg neH]

theorem closeTwo {t : Tape} {h E : Int} {out : List Nat} (_lt : h+1<E) :
    Reads (closeTape (overlay (patch t h 7) (h+1) out) h E) E [1,2] := by
  intro i hi
  have hs : i=0 ∨ i=1 := by simp at hi; omega
  rcases hs with rfl|rfl <;>
    simp [closeTape,patch,show E≠h by omega,show E≠h+1 by omega,
      show E+1≠h by omega,show E+1≠h+1 by omega,show E≠E+1 by omega]

theorem closeLeft {t : Tape} {h E x : Int} {out : List Nat}
    (lt : h+1<E) (hx : x<h) :
    closeTape (overlay (patch t h 7) (h+1) out) h E x=t x :=
  closeFar (.inl hx) (by omega) (by omega) (by omega) (by omega)

theorem closeMarks {t : Tape} {h E : Int} {out : List Nat} (_lt : h+1<E) :
    Reads (closeTape (overlay (patch t h 7) (h+1) out) h E) h [6,2] := by
  intro i hi
  have hs : i=0 ∨ i=1 := by simp at hi; omega
  rcases hs with rfl|rfl <;> simp [closeTape,patch,show h≠h+1 by omega]

theorem waveBlock {j B : Nat} {w : List Nat} {ws : List (List Nat)}
    {t : Tape} {h c E : Int}
    (plain : ∀ x∈w::ws, PlainBody x)
    (rd : Reads t h (suffix j (w::ws)))
    (endAt : c=h+((suffix j (w::ws)).length:Int))
    (lane : Lane t c E) (count : Count t h E=B) :
    ∃ v n, Leg raw (C 23 h t) n (C 23 (h+2) v) [] ∧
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
  obtain ⟨o,⟨f,po⟩,st,len,leg⟩ := headerWave t h lhs k ok checked (headRead hrc) ink right blank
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

def restored : List (List Nat) → List Nat
  | [] => []
  | w::ws => [6,2] ++ w ++ restored ws

theorem readsSplit {t : Tape} {h : Int} {u v : List Nat}
    (r : Reads t h (u++v)) : Reads t h u ∧ Reads t (h+(u.length:Int)) v := by
  constructor
  · intro i hi
    have rr := r i (by simp; omega)
    rwa [List.getElem_append_left hi] at rr
  · intro i hi
    have rr := r (u.length+i) (by simp; omega)
    rw [List.getElem_append_right (by omega)] at rr
    simpa [Int.add_assoc] using rr

theorem suffixStepLen (j : Nat) (w : List Nat) (ws : List (List Nat)) :
    (suffix j (w::ws)).length = 2 + w.length + (suffix (j+1) ws).length := by
  have J : ∀ j, (literal j w).length=1+w.length := by
    intro j; cases j <;> simp [literal,paintLength] <;> omega
  have K : ∀ j ws, (suffix j ws).length=(suffix (j+1) ws).length := by
    intro j ws
    induction ws with
    | nil => rfl
    | cons a ws ih =>
      rw [suffixSplit,suffixSplit]
      simp only [List.length_append,List.length_cons,ih]
      have U : ∀ j, (literal j a).length=1+a.length := by
        intro j; cases j <;> simp [literal,paintLength] <;> omega
      rw [U,U]
  rw [suffixSplit]
  simp only [List.length_append,List.length_cons,J]
  rw [K j ws]
  omega

/-- Ordered physical donor fold: old source columns are restored in place;
    all newly authored chunks follow the original EOF in source order. -/
theorem fold (ws : List (List Nat)) :
    ∀ (j B : Nat) (t : Tape) (h c E : Int),
      (∀ x∈ws, PlainBody x) → Reads t h (suffix j ws) →
      c=h+((suffix j ws).length:Int) → Lane t c E → Count t h E=B →
      ∃ U v n, Leg raw (C 23 h t) n (C 23 c v) [] ∧
        U=E+((authored j B ws).length:Int) ∧ Lane v c U ∧
        Reads v h (restored ws) ∧ Reads v E (authored j B ws) ∧
        (∀ x,x<h→v x=t x) ∧ (∀ x,c≤x→x<E→v x=t x) := by
  induction ws with
  | nil =>
    intro j B t h c E _ _ endAt lane _
    simp [suffix] at endAt
    subst c
    exact ⟨E,t,0,⟨rfl,rfl⟩,by simp [authored],lane,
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

#print axioms fold
#print axioms waveBlock
#print axioms closeTwo
#print axioms emitGlyph
end Z2DonorFold93

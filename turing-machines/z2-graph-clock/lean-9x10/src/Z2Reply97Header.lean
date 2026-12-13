import Z2Reply97Normal
import Z2StrictHeader93Exact
namespace Z2Reply97Header
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2Reply97Normal
open Z2DonorBody93Exact (Corridor rewriteRight rewriteRightOut)
open Z2HeaderWave93Exact (Mode Reads overlay overlayNil overlayOutside overlayAt overlayCons rule pass ruleArm)
open Z2HeaderCaller93Exact
open Z2StrictHeader93Exact (closeTape)

private theorem safeKick {q q' a b : Nat} {h : Int} {t : Int→Nat} {d : Direction}
    (read : t h=a) (row : raw q a=some ⟨b,d,.work q',none⟩)
    (right : ordinaryKey q a := by decide) :
    Trace (C q h t) 1 (C q' (d.move h) (patch t h b)) [] :=
  Z2Reply97Normal.kick read row rfl right
private theorem scan (q : Nat) (h : Int) (t : Int→Nat) (d : Direction) (n : Nat)
    (rows : ∀ i<n, let a:=t (atHead d h i); raw q a=some ⟨a,d,.work q,none⟩) :
    Trace (C q h t) n (C q (atHead d h n) t) [] := Z2Reply97Normal.scan q h t d n rows
theorem passExact (t : Int → Nat) (h : Int) (m m' : Mode) (inWord outWord : List Nat)
    (read : Reads t h inWord) (plan : pass m inWord=some (m',outWord)) :
    outWord.length=inWord.length ∧
    Trace (C m.q h t) inWord.length
      (C m'.q (h+(inWord.length:Int)) (overlay t h outWord)) [] := by
  induction inWord generalizing t h m m' outWord with
  | nil =>
    simp only [pass,Option.some.injEq,Prod.mk.injEq] at plan
    rcases plan with ⟨rfl,rfl⟩
    simp only [List.length_nil,Int.ofNat_zero,Int.add_zero,overlayNil,true_and]
    exact zero _
  | cons x xs ih =>
    cases eval : rule m x with
    | none => simp [pass,eval] at plan
    | some z =>
      obtain ⟨y,s⟩ := z
      cases tail : pass s xs with
      | none => simp [pass,eval,tail] at plan
      | some z =>
        obtain ⟨e,ys⟩ := z
        simp [pass,eval,tail] at plan
        rcases plan with ⟨rfl,rfl⟩
        have hr := read 0 (by simp)
        have hx : t h=x := by simpa using hr
        have first := safeOne hx (ruleArm eval) (regularState (ruleArm eval) (by cases m <;> decide) (by cases m <;> decide) (by cases m <;> decide))
        have more : Reads (patch t h y) (h+1) xs := by
          intro i hi
          have suffix := read (i+1) (by simp; omega)
          simp only [List.getElem_cons_succ] at suffix
          rw [patch,if_neg (show h+1+(i:Int)≠h by omega)]
          simpa only [show h+1+(i:Int)=h+((i+1:Nat):Int) by omega] using suffix
        obtain ⟨len,leg⟩ := ih _ _ _ _ _ more tail
        have run := first.comp leg
        rw [overlayCons] at run
        have he : h+1+(xs.length:Int)=h+(((x::xs).length:Nat):Int) := by simp; omega
        rw [he,show 1+xs.length=(x::xs).length by simp; omega] at run
        exact ⟨by simp [len],run⟩


theorem finishWave (t : Int → Nat) (h c : Int) (m : Mode) (n : Nat)
    (mode : m ≠ .first) (width : h+1<c) (atH : t h=7) (atNext : t (h+1)=3)
    (last : t c=5) (tail : Corridor [1,2,3] t c (c+(n:Int)+1))
    (back : Corridor [1,2,3,5,14] t h (c+(n:Int)+1))
    (blank : ∀ x, c+(n:Int)+1≤x → t x=0) :
    Trace (C m.q c t) (n+(c+(n:Int)+1-h).toNat+5)
      (C 23 (h+2) (closeTape t h (c+(n:Int)+1))) [] := by
  let E := c+(n:Int)+1
  let k := (E-h).toNat
  let a := patch t E 1
  let b := patch a (E+1) 2
  let d := patch b h 6
  have lo : h+1<E := by dsimp [E]; omega
  have nk : (k:Int)=E-h := Int.toNat_of_nonneg (by omega)
  have initial : Trace (C m.q c t) 1 (C 22 (c+1) t) [] := by
    have ra : raw m.q 5=some ⟨5,.right,.work 22,none⟩ := by cases m <;> first | contradiction | decide
    have s := safeOne last ra (by cases m <;> decide)
    rw [←last,patch_self] at s
    exact s
  have forward : Trace (C 22 (c+1) t) n (C 22 E t) [] := by
    have z := scan 22 (c+1) t .right n (by
      intro i hi
      let x := atHead .right (c+1) i
      have l : c<x := by dsimp [x,atHead]; omega
      have u : x<E := by dsimp [x,atHead,E]; omega
      change raw 22 (t x)=some ⟨t x,.right,.work 22,none⟩
      have e := tail x l u
      simp only [List.mem_cons,List.not_mem_nil,or_false] at e
      rcases e with e|e|e <;> rw [e] <;> decide)
    rw [show atHead .right (c+1) n=E by dsimp [atHead,E]; omega] at z
    exact z
  have author : Trace (C 22 E t) 1 (C 28 (E+1) a) [] :=
    safeKick (blank E (by omega)) (show raw 22 0=some ⟨1,.right,.work 28,none⟩ by decide)
  have take : Trace (C 28 (E+1) a) 1 (C 1 E b) [] := by
    have zero : a (E+1)=0 := by simp [a,patch,show E+1≠E by omega,blank (E+1) (by omega)]
    simpa [Direction.move] using safeKick zero (show raw 28 0=some ⟨2,.left,.work 1,none⟩ by decide)
  have reverse : Trace (C 1 E b) k (C 1 h b) [] := by
    have z := scan 1 E b .left k (by
      intro i hi
      let x := atHead .left E i
      have l : h<x := by dsimp [x,atHead]; omega
      have u : x≤E := by dsimp [x,atHead]; omega
      change raw 1 (b x)=some ⟨b x,.left,.work 1,none⟩
      by_cases same:x=E
      · rw [same,show b E=1 by simp [b,a,patch,show E≠E+1 by omega]]; decide
      · rw [show b x=t x by simp [b,a,patch,same,show x≠E+1 by omega]]
        have hl := back x l (by omega)
        simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
        rcases hl with hl|hl|hl|hl|hl <;> rw [hl] <;> decide)
    rw [show atHead .left E k=h by dsimp [atHead]; omega] at z
    exact z
  have redeem : Trace (C 1 h b) 1 (C 42 (h+1) d) [] := by
    have eq : b h=7 := by simp [b,a,patch,atH,show h≠E by omega,show h≠E+1 by omega]
    exact safeKick eq (show raw 1 7=some ⟨6,.right,.work 42,none⟩ by decide)
  have enter : Trace (C 42 (h+1) d) 1 (C 23 (h+2) (closeTape t h E)) [] := by
    have eq : d (h+1)=3 := by
      simp [d,b,a,patch,atNext,show h+1≠h by omega,show h+1≠E by omega,show h+1≠E+1 by omega]
    have z := safeKick eq (show raw 42 3=some ⟨2,.right,.work 23,none⟩ by decide)
    rw [show Direction.right.move (h+1)=h+2 by simp [Direction.move]; omega] at z
    exact z
  have whole := (((((initial.comp forward).comp author).comp take).comp reverse).comp redeem).comp enter
  rw [show 1+n+1+1+k+1+1=n+k+5 by omega] at whole
  exact whole

/-- A strict q23 header consumes precisely its certified original words,
    preserves LAST, emits the next clsafeKick header+first X, and rejoins after
    refunding 7 and restoring exactly the preclaimed first X. -/
theorem headerWave (t : Int → Nat) (h : Int) (w : List Nat) (tailLen : Nat)
    (r : Roster w) (read : Reads t (h+1) w) (atH : t h=1)
    (last : t (h+1+(w.length:Int))=5)
    (tail : Corridor [1,2,3] t (h+1+(w.length:Int))
        (h+1+(w.length:Int)+(tailLen:Int)+1))
    (blank : ∀ x,h+1+(w.length:Int)+(tailLen:Int)+1≤x → t x=0) :
    ∃ out, (∃ f, pass .first w=some (modeOf f,out)) ∧ Stamped out ∧ out.length=w.length ∧
      Trace (C 23 h t) (2*(w.length+tailLen+2)+4)
        (C 23 (h+2) (closeTape (overlay (patch t h 7) (h+1) out)
          h (h+1+(w.length:Int)+(tailLen:Int)+1))) [] := by
  let c := h+1+(w.length:Int)
  let E := c+(tailLen:Int)+1
  let a := patch t h 7
  obtain ⟨mode,out,plan,typed⟩ := rosterPass r
  have r' : Reads a (h+1) w := by
    intro i hi
    simp [a,patch,show h+1+(i:Int)≠h by omega,read i hi]
  obtain ⟨len,s₁⟩ := passExact a (h+1) .first (modeOf mode) w out r' plan
  let b := overlay a (h+1) out
  have bL (x : Int) (lo : h<x) (hi : c≤x) : b x=t x := by
    change overlay a (h+1) out x=t x
    rw [overlayOutside _ _ _ _ (Or.inr (by dsimp [c] at hi; rw [len]; exact hi))]
    simp [a,patch,show x≠h by omega]
  have bH : b h=7 := by
    change overlay a (h+1) out h=7
    rw [overlayOutside _ _ _ _ (.inl (by omega))]
    simp [a,patch]
  obtain ⟨u,outEq⟩ := stampedFirst typed
  have pos : 0<w.length := by rw [←len,outEq]; simp
  have bNext : b (h+1)=3 := by
    change overlay a (h+1) out (h+1)=3
    rw [outEq]
    simp [overlay]
  have bSafe : Corridor [1,2,3,5,14] b h E := by
    intro x lo hi
    by_cases mid:x<c
    · let i := (x-(h+1)).toNat
      have ie : x=h+1+(i:Int) := by dsimp [i]; omega
      have small : i<out.length := by dsimp [i,c] at *; omega
      have mem := stampedAlphabet typed out[i] (List.getElem_mem small)
      change overlay a (h+1) out x∈_
      rw [ie,overlayAt _ _ _ small]
      simp only [List.mem_cons,List.not_mem_nil,or_false]
      rcases mem with k|k|k|k <;> simp [k]
    · rw [bL x lo (by omega)]
      by_cases cx:x=c
      · rw [cx,last]; simp
      · have mem := tail x (by omega) hi
        simp only [List.mem_cons,List.not_mem_nil,or_false] at mem ⊢
        rcases mem with k|k|k <;> simp [k]
  have bTail : Corridor [1,2,3] b c E := by
    intro x lo hi
    rw [bL x (by dsimp [c] at lo; omega) (by omega)]
    exact tail x lo hi
  have virgin : ∀ x, E≤x → b x=0 := by
    intro x hi
    rw [bL x (by dsimp [c,E] at hi; omega) (by dsimp [E] at hi; omega)]
    exact blank x hi
  have s₀ : Trace (C 23 h t) 1 (C 37 (h+1) a) [] :=
    safeKick atH (show raw 23 1=some ⟨7,.right,.work 37,none⟩ by decide)
  have s₂ := finishWave b h c (modeOf mode) tailLen (by cases mode <;> decide)
    (by dsimp [c]; omega) bH bNext (by rw [bL c (by dsimp [c]; omega) (by omega)]; exact last)
    bTail bSafe virgin
  have whole := (s₀.comp s₁).comp s₂
  have eq : (c+(tailLen:Int)+1-h).toNat = w.length+tailLen+2 := by dsimp [c]; omega
  rw [eq,show 1+w.length+(tailLen+(w.length+tailLen+2)+5)=2*(w.length+tailLen+2)+4 by omega] at whole
  exact ⟨out,⟨mode,plan⟩,typed,len,whole⟩

#print axioms finishWave
#print axioms headerWave

end Z2Reply97Header
#print axioms Z2Reply97Header.headerWave

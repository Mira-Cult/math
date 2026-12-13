import Z2HeaderCaller93Exact

namespace Z2StrictHeader93Exact
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2DonorBody93Exact
open Z2HeaderWave93Exact Z2HeaderCaller93Exact

def closeTape (t : Int → Nat) (h E : Int) :=
  patch (patch (patch (patch t E 1) (E+1) 2) h 6) (h+1) 2

theorem finishWave (t : Int → Nat) (h c : Int) (m : Mode) (n : Nat)
    (mode : m ≠ .first) (width : h+1<c) (atH : t h=7) (atNext : t (h+1)=3)
    (last : t c=5) (tail : Corridor [1,2,3] t c (c+(n:Int)+1))
    (back : Corridor [1,2,3,5,14] t h (c+(n:Int)+1))
    (blank : ∀ x, c+(n:Int)+1≤x → t x=0) :
    Leg raw (C m.q c t) (n+(c+(n:Int)+1-h).toNat+5)
      (C 23 (h+2) (closeTape t h (c+(n:Int)+1))) [] := by
  let E := c+(n:Int)+1
  let k := (E-h).toNat
  let a := patch t E 1
  let b := patch a (E+1) 2
  let d := patch b h 6
  have lo : h+1<E := by dsimp [E]; omega
  have nk : (k:Int)=E-h := Int.toNat_of_nonneg (by omega)
  have initial : Leg raw (C m.q c t) 1 (C 22 (c+1) t) [] := by
    have ra : raw m.q 5=some ⟨5,.right,.work 22,none⟩ := by cases m <;> first | contradiction | decide
    have s := one last ra
    rw [←last,patch_self] at s
    exact s
  have forward : Leg raw (C 22 (c+1) t) n (C 22 E t) [] := by
    have z := scan raw 22 (c+1) t .right n (by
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
  have author : Leg raw (C 22 E t) 1 (C 28 (E+1) a) [] :=
    one (blank E (by omega)) (show raw 22 0=some ⟨1,.right,.work 28,none⟩ by decide)
  have take : Leg raw (C 28 (E+1) a) 1 (C 1 E b) [] := by
    have zero : a (E+1)=0 := by simp [a,patch,show E+1≠E by omega,blank (E+1) (by omega)]
    simpa [Direction.move] using one zero (show raw 28 0=some ⟨2,.left,.work 1,none⟩ by decide)
  have reverse : Leg raw (C 1 E b) k (C 1 h b) [] := by
    have z := scan raw 1 E b .left k (by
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
  have redeem : Leg raw (C 1 h b) 1 (C 42 (h+1) d) [] := by
    have eq : b h=7 := by simp [b,a,patch,atH,show h≠E by omega,show h≠E+1 by omega]
    exact one eq (show raw 1 7=some ⟨6,.right,.work 42,none⟩ by decide)
  have enter : Leg raw (C 42 (h+1) d) 1 (C 23 (h+2) (closeTape t h E)) [] := by
    have eq : d (h+1)=3 := by
      simp [d,b,a,patch,atNext,show h+1≠h by omega,show h+1≠E by omega,show h+1≠E+1 by omega]
    have z := one eq (show raw 42 3=some ⟨2,.right,.work 23,none⟩ by decide)
    rw [show Direction.right.move (h+1)=h+2 by simp [Direction.move]; omega] at z
    exact z
  have whole := (((((initial.comp forward).comp author).comp take).comp reverse).comp redeem).comp enter
  rw [show 1+n+1+1+k+1+1=n+k+5 by omega] at whole
  exact whole

/-- A strict q23 header consumes precisely its certified original words,
    preserves LAST, emits the next clone header+first X, and rejoins after
    refunding 7 and restoring exactly the preclaimed first X. -/
theorem headerWave (t : Int → Nat) (h : Int) (w : List Nat) (tailLen : Nat)
    (r : Roster w) (read : Reads t (h+1) w) (atH : t h=1)
    (last : t (h+1+(w.length:Int))=5)
    (tail : Corridor [1,2,3] t (h+1+(w.length:Int))
        (h+1+(w.length:Int)+(tailLen:Int)+1))
    (blank : ∀ x,h+1+(w.length:Int)+(tailLen:Int)+1≤x → t x=0) :
    ∃ out, (∃ f, pass .first w=some (modeOf f,out)) ∧ Stamped out ∧ out.length=w.length ∧
      Leg raw (C 23 h t) (2*(w.length+tailLen+2)+4)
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
  have s₀ : Leg raw (C 23 h t) 1 (C 37 (h+1) a) [] :=
    one atH (show raw 23 1=some ⟨7,.right,.work 37,none⟩ by decide)
  have s₂ := finishWave b h c (modeOf mode) tailLen (by cases mode <;> decide)
    (by dsimp [c]; omega) bH bNext (by rw [bL c (by dsimp [c]; omega) (by omega)]; exact last)
    bTail bSafe virgin
  have whole := (s₀.comp s₁).comp s₂
  have eq : (c+(tailLen:Int)+1-h).toNat = w.length+tailLen+2 := by dsimp [c]; omega
  rw [eq,show 1+w.length+(tailLen+(w.length+tailLen+2)+5)=2*(w.length+tailLen+2)+4 by omega] at whole
  exact ⟨out,⟨mode,plan⟩,typed,len,whole⟩

#print axioms finishWave
#print axioms headerWave
end Z2StrictHeader93Exact

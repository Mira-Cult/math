import Z2DonorLedger93Exact

namespace Z2HeaderWave93Exact
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2DonorBody93Exact

/-- Rightward tape overlay with a finite right-open list. -/
def overlay (t : Int → Nat) (h : Int) (w : List Nat) (x : Int) : Nat :=
  if h≤x then w[(x-h).toNat]?.getD (t x) else t x

theorem overlayNil (t : Int → Nat) (h : Int) : overlay t h []=t := by
  funext x
  simp [overlay]

theorem overlayOutside (t : Int → Nat) (h x : Int) (w : List Nat)
    (ext : x<h ∨ h+(w.length:Int)≤x) : overlay t h w x=t x := by
  by_cases l:h≤x
  · have r : w.length≤(x-h).toNat := by omega
    simp [overlay,l,List.getElem?_eq_none_iff.mpr r]
  · simp [overlay,l]

theorem overlayAt (t : Int → Nat) (h : Int) (w : List Nat) {i : Nat}
    (hi : i<w.length) : overlay t h w (h+(i:Int))=w[i] := by
  have a : (h+(i:Int)-h).toNat=i := by omega
  simp [overlay,show h≤h+(i:Int) by omega,a, List.getElem?_eq_getElem hi]

theorem overlayCons (t : Int → Nat) (h : Int) (v : Nat) (w : List Nat) :
    overlay (patch t h v) (h+1) w = overlay t h (v::w) := by
  funext x
  by_cases before:x<h
  · rw [overlayOutside _ _ _ _ (Or.inl (by omega)),overlayOutside _ _ _ _ (Or.inl before)]
    simp [patch,show x≠h by omega]
  by_cases atHeadEq:x=h
  · subst x
    rw [overlayOutside _ _ _ _ (Or.inl (by omega))]
    simp [patch,overlay]
  · have lo : h+1≤x := by omega
    have eq : (x-h).toNat=(x-(h+1)).toNat+1 := by omega
    simp [overlay,patch,atHeadEq,lo,show h≤x by omega,eq]

inductive Mode where
  | first | off | on
  deriving DecidableEq, Repr

def Mode.q : Mode → Nat
  | .first => 37
  | .off => 39
  | .on => 40

def rule (m : Mode) (x : Nat) : Option (Nat × Mode) :=
  match m with
  | .first => if x=2 then some (3,.on) else if x=3 then some (3,.off) else none
  | .off => if x=1 then some (1,.first) else if x=2 then some (2,.off)
       else if x=3 then some (3,.off) else if x=14 then some (2,.on) else none
  | .on => if x=1 then some (1,.first) else if x=2 then some (14,.off)
       else if x=3 then some (3,.on) else none

theorem ruleArm {m m' : Mode} {x y : Nat} (eq : rule m x=some (y,m')) :
    raw m.q x=some ⟨y,.right,.work m'.q,none⟩ := by
  cases m <;> by_cases a:x=1 <;> by_cases b:x=2 <;> by_cases c:x=3 <;>
    by_cases d:x=14 <;> simp [rule,a,b,c,d] at eq <;>
      rcases eq with ⟨rfl,rfl⟩ <;> (try subst x) <;> decide

def pass (m : Mode) : List Nat → Option (Mode × List Nat)
  | [] => some (m,[])
  | x::xs => do
      let (y,n) ← rule m x
      let (z,ys) ← pass n xs
      some (z,y::ys)

def Reads (t : Int → Nat) (h : Int) (w : List Nat) : Prop :=
  ∀ i : Nat, ∀ p : i<w.length, t (h+(i:Int))=w[i]

theorem passExact (t : Int → Nat) (h : Int) (m m' : Mode) (inWord outWord : List Nat)
    (read : Reads t h inWord) (plan : pass m inWord=some (m',outWord)) :
    outWord.length=inWord.length ∧
    Leg raw (C m.q h t) inWord.length
      (C m'.q (h+(inWord.length:Int)) (overlay t h outWord)) [] := by
  induction inWord generalizing t h m m' outWord with
  | nil =>
    simp only [pass,Option.some.injEq,Prod.mk.injEq] at plan
    rcases plan with ⟨rfl,rfl⟩
    simp [overlayNil,Leg,WordEventSystem.advance,WordEventSystem.wordFrom]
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
        have first := one hx (ruleArm eval)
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

theorem illegalCredit : rule .on 14=none ∧ raw 40 14=none := by decide

#print axioms overlayCons
#print axioms passExact
end Z2HeaderWave93Exact

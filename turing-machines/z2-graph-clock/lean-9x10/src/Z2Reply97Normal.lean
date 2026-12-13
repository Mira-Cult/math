import Z2Reply97DonorBinding

namespace Z2Reply97Normal
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2Reply97Ownership Z2Reply97DonorBinding
open Z2DonorBody93Exact (Corridor rewriteRight rewriteRightOut)

def normalConfig (c : Config) : Z2Reply97Ownership.Lane :=
  (.ordinary,{c with tape := imageTape c.tape})

def Trace (c : Config) (n : Nat) (d : Config) (w : List Nat) : Prop :=
  Bound (normalConfig c) n (normalConfig d) ∧ tagged.wordFrom (normalConfig c) n=w

theorem Trace.comp {c d e : Config} {m n : Nat} {u v : List Nat}
    (x : Trace c m d u) (y : Trace d n e v) : Trace c (m+n) e (u++v) := by
  refine ⟨x.1.comp y.1,?_⟩
  rw [tagged.wordFrom_add,x.1.1,x.2,y.2]

theorem zero (c : Config) : Trace c 0 c [] :=
  ⟨⟨rfl,by intro n h; omega⟩,rfl⟩

def ordinaryKey (q a : Nat) : Prop :=
  (q,a)≠(1,27) ∧ (q,a)≠(0,27) ∧ (q,a)≠(25,0) ∧ a≠32

instance (q a : Nat) : Decidable (ordinaryKey q a) := by unfold ordinaryKey; infer_instance

theorem safeOne {q q' a b : Nat} {h : Int} {t : Int→Nat} {d : Direction} {mark : Option Nat}
    (read : t h=a) (row : raw q a=some ⟨b,d,.work q',mark⟩)
    (guard : ordinaryKey q a := by decide) :
    Trace (C q h t) 1 (C q' (d.move h) (patch t h b)) mark.toList := by
  have phi := Z2Prelude94Chart.mappedArm row
  have not27 : ¬ (q=1 ∧ a=27) := fun h=>guard.1 (Prod.ext h.1 h.2)
  simp only [Z2Prelude94Chart.expected,if_neg not27,Z2Prelude94Chart.project] at phi
  have rd : imageTape t h=Z2Prelude94Chart.ink a := by simp [imageTape,read]
  have own : Z2Reply97Local.ReplyMode.ordinary.owns q (Z2Prelude94Chart.ink a)=true := by
    unfold Z2Prelude94Chart.ink
    split
    · simp [Z2Reply97Local.ReplyMode.owns]
    · simp [Z2Reply97Local.ReplyMode.owns,guard.2.2.2]
  have advance : Z2Reply97Local.ReplyMode.ordinary.advance q (Z2Prelude94Chart.ink a)=.ordinary := by
    have e1 : ¬ (q=0 ∧ Z2Prelude94Chart.ink a=7) := by
      intro e
      unfold Z2Prelude94Chart.ink at e
      split at e
      · rename_i aa
        exact guard.2.1 (Prod.ext e.1 aa)
      · rename_i aa
        have conflict := e.2
        rw [e.1,conflict] at row
        have impossible : raw 0 7=none := by decide
        rw [impossible] at row
        contradiction
    have e2 : ¬ (q=25 ∧ Z2Prelude94Chart.ink a=0) := by
      intro e
      unfold Z2Prelude94Chart.ink at e
      split at e
      · exact (by decide : (7:Nat)≠0) e.2
      · exact guard.2.2.1 (Prod.ext e.1 e.2)
    simp [Z2Reply97Local.ReplyMode.advance,e1,e2]
  constructor
  · have one := Bound.one (m:=.ordinary) rd phi own
    rw [advance,←imagePatch] at one
    exact one
  · change (laneStep (.ordinary,C q h (imageTape t))).2=mark.toList
    simp [laneStep,step,rd,phi,applyArm]

private theorem only32 : ∀ e∈Z2Prelude93Ink13Canary.rows, e.read=32 → e.state=1 := by decide

private theorem state32 {q : Nat} {v : Arm} (r : raw q 32=some v) : q=1 := by
  change ((Z2Prelude93Ink13Canary.rows.find? fun e : Entry => e.state == q && e.read == 32).map Entry.arm)=some v at r
  cases eq : List.find? (fun e : Entry=>e.state == q && e.read == 32) Z2Prelude93Ink13Canary.rows with
  | none => simp [eq] at r
  | some e =>
    have a : e.state=q ∧ e.read=32 := by simpa using List.find?_some eq
    exact a.1.symm.trans (only32 _ (List.mem_of_find?_eq_some eq) a.2)

theorem selfKey {q a b : Nat} {d : Direction}
    (row : raw q a=some ⟨b,d,.work q,none⟩) : ordinaryKey q a := by
  refine ⟨?_,?_,?_,?_⟩
  · intro eq
    cases Prod.mk.inj eq with | intro qh ah =>
      subst q
      subst a
      rw [show raw 1 27=some ⟨6,.right,.work 23,none⟩ by decide] at row
      exact (by decide : Destination.work 23≠Destination.work 1) (congrArg Arm.next (Option.some.inj row))
  · intro eq
    cases Prod.mk.inj eq with | intro qh ah =>
      subst q
      subst a
      rw [show raw 0 27=some ⟨6,.right,.work 25,none⟩ by decide] at row
      exact (by decide : Destination.work 25≠Destination.work 0) (congrArg Arm.next (Option.some.inj row))
  · intro eq
    cases Prod.mk.inj eq with | intro qh ah =>
      subst q
      subst a
      rw [show raw 25 0=some ⟨3,.left,.work 1,none⟩ by decide] at row
      exact (by decide : Destination.work 1≠Destination.work 25) (congrArg Arm.next (Option.some.inj row))
  · intro eq
    subst a
    have h := state32 row
    subst q
    rw [show raw 1 32=some ⟨3,.right,.work 23,none⟩ by decide] at row
    exact (by decide : Destination.work 23≠Destination.work 1) (congrArg Arm.next (Option.some.inj row))

theorem scan (q : Nat) (h : Int) (t : Int→Nat) (d : Direction) (n : Nat)
    (rows : ∀ i<n, let a:=t (atHead d h i); raw q a=some ⟨a,d,.work q,none⟩) :
    Trace (C q h t) n (C q (atHead d h n) t) [] := by
  induction n with
  | zero => cases d <;> simpa [atHead] using zero (C q h t)
  | succ n ih =>
    have begin := ih (fun i hi=>rows i (by omega))
    have row := rows n (by omega)
    have one := safeOne (h:=atHead d h n) (t:=t) rfl row (selfKey row)
    rw [atHead_succ,patch_self] at one
    exact begin.comp one

theorem kick {q q' a b : Nat} {h h' : Int} {t : Int→Nat} {d : Direction}
    (rr : t h=a) (row : raw q a=some ⟨b,d,.work q',none⟩) (mv : d.move h=h')
    (guard : ordinaryKey q a := by decide) :
    Trace (C q h t) 1 (C q' h' (patch t h b)) [] := by
  rw [←mv]
  exact safeOne rr row guard


theorem regularState {q a b next : Nat} {d : Direction} {pre : Option Nat}
    (row : raw q a=some ⟨b,d,.work next,pre⟩) (nz : q≠0) (no : q≠1) (nw : q≠25) :
    ordinaryKey q a := by
  refine ⟨fun h=>no (Prod.mk.inj h).1,fun h=>nz (Prod.mk.inj h).1,
    fun h=>nw (Prod.mk.inj h).1,?_⟩
  intro eq
  subst a
  exact no (state32 row)

theorem mapScanRightSafe (q : Nat) (h : Int) (t : Int → Nat) (n : Nat)
    (f : Nat → Nat) (_other : q≠23)
    (arms : ∀ i<n, let a := t (h+(i:Int)); raw q a=some ⟨f a,.right,.work q,none⟩) :
    Trace (C q h t) n (C q (h+(n:Int)) (rewriteRight t h n f)) [] := by
  induction n with
  | zero =>
    have same : rewriteRight t h 0 f=t := by
      funext x
      exact rewriteRightOut (by omega)
    rw [same,show h+((0:Nat):Int)=h by omega]
    exact zero _
  | succ n ih =>
    have a := ih (fun i hi => arms i (by omega))
    have rd : rewriteRight t h n f (h+(n:Int)) = t (h+(n:Int)) :=
      rewriteRightOut (Or.inr (by omega))
    have b := safeOne rd (arms n (by omega)) (selfKey (arms n (by omega)))
    have tape : patch (rewriteRight t h n f) (h+(n:Int)) (f (t (h+(n:Int)))) =
          rewriteRight t h (n+1) f := by
      funext x
      by_cases here:x=h+(n:Int)
      · subst x
        have both : h≤h+(n:Int) ∧ h+(n:Int)<h+(n.succ:Int) := by omega
        rw [patch,if_pos (rfl : h+(n:Int)=h+(n:Int)),rewriteRight,if_pos both]
      · have same : (h≤x ∧ x<h+(n:Int)) ↔ (h≤x ∧ x<h+(n.succ:Int)) := by omega
        simp [patch,rewriteRight,here,same]
    rw [tape,show Direction.right.move (h+(n:Int))=h+(n.succ:Int) by simp [Direction.move]; omega] at b
    exact a.comp b

theorem finalCommit (t : Int → Nat) (h : Int) (n : Nat) (own : t h=5)
    (virgin : t (h+(n:Int)+1)=0)
    (safe : Corridor [1,2,3] t h (h+(n:Int)+1)) :
    ∃ b, Trace (C 23 h t) (n+1) (C 19 (h+(n:Int)+1) b) [] ∧
      b (h+(n:Int)+1)=0 ∧
      b h=6 ∧
      (∀ x, h<x → x<h+(n:Int)+1 → b x=if t x=1 then 6 else t x) ∧
      (∀ x, x<h ∨ h+(n:Int)+1≤x → b x=t x) := by
  let a := patch t h 6
  let f : Nat → Nat := fun v => if v=1 then 6 else v
  let b := rewriteRight a (h+1) n f
  have aRead (x : Int) (pos : h<x) : a x=t x := by
    simp [a,patch,show x≠h by omega]
  have s₀ : Trace (C 23 h t) 1 (C 19 (h+1) a) [] :=
    safeOne own (show raw 23 5=some ⟨6,.right,.work 19,none⟩ by decide)
  have s₁ := mapScanRightSafe 19 (h+1) a n f (by decide) (by
    intro i hi
    let x := h+1+(i:Int)
    have l : h<x := by dsimp [x]; omega
    have r : x<h+(n:Int)+1 := by dsimp [x]; omega
    change raw 19 (a x)=some ⟨f (a x),.right,.work 19,none⟩
    rw [aRead x l]
    have e := safe x l r
    simp only [List.mem_cons,List.not_mem_nil,or_false] at e
    rcases e with e|e|e <;> rw [e] <;> simp only [f] <;> decide)
  have whole := s₀.comp s₁
  rw [show (h+1+(n:Int))=h+(n:Int)+1 by omega,show 1+n=n+1 by omega] at whole
  refine ⟨b,whole,?_,?_,?_,?_⟩
  · change rewriteRight a (h+1) n f (h+(n:Int)+1)=0
    rw [rewriteRightOut (t:=a) (h:=h+1) (x:=h+(n:Int)+1) (n:=n) (f:=f) (Or.inr (by omega))]
    rw [aRead _ (by omega),virgin]
  · change rewriteRight a (h+1) n f h=6
    rw [rewriteRightOut (t:=a) (h:=h+1) (x:=h) (n:=n) (f:=f) (Or.inl (by omega))]
    simp [a,patch]
  · intro x l r
    have inRange : h+1≤x ∧ x<h+1+(n:Int) := by omega
    simp only [b,rewriteRight,if_pos inRange,aRead x l,f]
  · intro x out
    change rewriteRight a (h+1) n f x=t x
    rw [rewriteRightOut (t:=a) (h:=h+1) (x:=x) (n:=n) (f:=f) (by omega)]
    simp [a,patch,show x≠h by omega]

end Z2Reply97Normal
#print axioms Z2Reply97Normal.safeOne
#print axioms Z2Reply97Normal.scan

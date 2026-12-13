import Z2Reply97Local

namespace Z2Reply97Ownership
open TMLib.Sparse TMLib.Stream Z2WarmExact Z2Reply97Local

abbrev Lane := ReplyMode × Config

def laneStep (p : Lane) : Lane × List Nat :=
  let s := step raw94 p.2
  ((p.1.advance p.2.state (p.2.tape p.2.head), s.1), s.2)

def tagged : WordEventSystem Lane Nat where
  initial := (.ordinary, Config.blank 22)
  step := laneStep

def owned (p : Lane) : Prop := p.1.owns p.2.state (p.2.tape p.2.head)=true

def Bound (p : Lane) (n : Nat) (out : Lane) : Prop :=
  tagged.advance p n=out ∧ ∀ i<n, owned (tagged.advance p i)

theorem Bound.comp {a b c : Lane} {m n : Nat} (x : Bound a m b) (y : Bound b n c) :
    Bound a (m+n) c := by
  refine ⟨?_,?_⟩
  · rw [tagged.advance_add,x.1,y.1]
  · intro i hi
    by_cases atLeft : i<m
    · exact x.2 i atLeft
    · let j := i-m
      have hj : j<n := by dsimp [j]; omega
      rw [show i=m+j by dsimp [j]; omega,tagged.advance_add,x.1]
      exact y.2 j hj

theorem Bound.one {m : ReplyMode} {q a w next : Nat} {h : Int} {t : Int→Nat}
    {d : Direction} {pre : Option Nat} (read : t h=a)
    (arm : raw94 q a=some ⟨w,d,.work next,pre⟩) (own : m.owns q a=true) :
    Bound (m,C q h t) 1 (m.advance q a,C next (d.move h) (patch t h w)) := by
  refine ⟨?_,?_⟩
  · change (laneStep (m,C q h t)).1=_
    simp [laneStep,step,C,read,arm,applyArm]
    rfl
  · intro i hi
    have iz : i=0 := by omega
    subst i
    simpa [owned,C,read,WordEventSystem.advance] using own

theorem steadyScan (m : ReplyMode) (q : Nat) (h : Int) (t : Int→Nat)
    (d : Direction) (n : Nat)
    (profile : ∀ i<n, let a := t (atHead d h i)
      raw94 q a=some ⟨a,d,.work q,none⟩ ∧ m.owns q a=true ∧ m.advance q a=m) :
    Bound (m,C q h t) n (m,C q (atHead d h n) t) := by
  induction n with
  | zero =>
    refine ⟨?_,by intro i hi; omega⟩
    cases d <;> simp [WordEventSystem.advance,atHead]
  | succ n ih =>
    have begin := ih (fun i hi => profile i (by omega))
    have e := profile n (by omega)
    have tick := Bound.one (m:=m) (h:=atHead d h n) (t:=t) rfl e.1 e.2.1
    rw [e.2.2,patch_self,atHead_succ] at tick
    exact begin.comp tick

theorem ordinaryROwned (t : Int→Nat) (p : Int) (n : Nat)
    (atR : t p=3) (virgin : t (p+(n:Int)+1)=0)
    (corr : Corridor t p (p+(n:Int)+1)) :
    Bound (.ordinary,C 23 p t) (2*n+3)
      (.ordinary,C 23 (p+1) (patch t (p+(n:Int)+1) 3)) := by
  let e := p+(n:Int)+1
  let a := patch t p 32
  let b := patch a e 3
  have mid (x : Int) (lo : p<x) (hi : x<e) : a x=t x ∧ b x=t x := by
    simp [a,b,patch,show x≠p by omega,show x≠e by omega]
  have issue : Bound (.ordinary,C 23 p t) 1 (.ordinary,C 25 (p+1) a) := by
    exact Bound.one (m:=.ordinary) (q:=23) atR
      (show raw94 23 3=some ⟨32,.right,.work 25,none⟩ by decide) (by decide)
  have fwd : Bound (.ordinary,C 25 (p+1) a) n (.ordinary,C 25 e a) := by
    have z := steadyScan .ordinary 25 (p+1) a .right n (by
      intro i hi
      let x := atHead .right (p+1) i
      have lo : p<x := by dsimp [x,atHead]; omega
      have high : x<e := by dsimp [x,atHead,e]; omega
      dsimp only
      rw [(mid x lo high).1]
      rcases corr x lo high with u|u|u|u|u <;> rw [u] <;> decide)
    rwa [show atHead .right (p+1) n=e by dsimp [atHead,e]; omega] at z
  have ae : a e=0 := by simp [a,patch,show e≠p by dsimp [e]; omega,show t e=0 from virgin]
  have send : Bound (.ordinary,C 25 e a) 1 (.rReturn,C 1 (e-1) b) := by
    exact Bound.one (m:=.ordinary) (q:=25) ae
      (show raw94 25 0=some ⟨3,.left,.work 1,none⟩ by decide) (by decide)
  have refundRun : Bound (.rReturn,C 1 (e-1) b) n (.rReturn,C 1 p b) := by
    have z := steadyScan .rReturn 1 (e-1) b .left n (by
      intro i hi
      let x := atHead .left (e-1) i
      have lo : p<x := by dsimp [x,atHead,e]; omega
      have high : x<e := by dsimp [x,atHead]; omega
      dsimp only
      rw [(mid x lo high).2]
      rcases corr x lo high with u|u|u|u|u <;> rw [u] <;> decide)
    rwa [show atHead .left (e-1) n=p by dsimp [atHead,e]; omega] at z
  have loan : b p=32 := by simp [a,b,patch,show p≠e by dsimp [e]; omega]
  have paid : Bound (.rReturn,C 1 p b) 1 (.ordinary,C 23 (p+1) (patch b p 3)) := by
    exact Bound.one (m:=.rReturn) (q:=1) loan
      (show raw94 1 32=some ⟨3,.right,.work 23,none⟩ by decide) (by decide)
  have out : patch b p 3=patch t e 3 := by
    funext x
    by_cases xh : x=p
    · subst x
      simp [patch,show p≠e by dsimp [e]; omega,atR]
    · by_cases xe : x=e
      · simp [b,patch,xe]
      · simp [a,b,patch,xe,xh]
  rw [out] at paid
  have z := (((issue.comp fwd).comp send).comp refundRun).comp paid
  simpa [e,show 1+n+1+n+1=2*n+3 by omega] using z

theorem ordinaryXOwned (t : Int→Nat) (p : Int) (n : Nat)
    (atR : t p=2) (virgin : t (p+(n:Int)+1)=0)
    (corr : ∀ x, p<x → x<p+(n:Int)+1 → t x=1 ∨ t x=2 ∨ t x=3 ∨ t x=5 ∨ t x=14 ∨ t x=31) :
    Bound (.ordinary,C 23 p t) (2*n+3)
      (.ordinary,C 23 (p+1) (patch t (p+(n:Int)+1) 2)) := by
  let e := p+(n:Int)+1
  let a := patch t p 23
  let b := patch a e 2
  have mid (x : Int) (lo : p<x) (hi : x<e) : a x=t x ∧ b x=t x := by
    simp [a,b,patch,show x≠p by omega,show x≠e by omega]
  have issue : Bound (.ordinary,C 23 p t) 1 (.ordinary,C 28 (p+1) a) := by
    exact Bound.one (m:=.ordinary) (q:=23) atR
      (show raw94 23 2=some ⟨23,.right,.work 28,none⟩ by decide) (by decide)
  have fwd : Bound (.ordinary,C 28 (p+1) a) n (.ordinary,C 28 e a) := by
    have z := steadyScan .ordinary 28 (p+1) a .right n (by
      intro i hi
      let x := atHead .right (p+1) i
      have lo : p<x := by dsimp [x,atHead]; omega
      have high : x<e := by dsimp [x,atHead,e]; omega
      dsimp only
      rw [(mid x lo high).1]
      rcases corr x lo high with u|u|u|u|u|u <;> rw [u] <;> decide)
    rwa [show atHead .right (p+1) n=e by dsimp [atHead,e]; omega] at z
  have ae : a e=0 := by simp [a,patch,show e≠p by dsimp [e]; omega,show t e=0 from virgin]
  have send : Bound (.ordinary,C 28 e a) 1 (.ordinary,C 1 (e-1) b) := by
    exact Bound.one (m:=.ordinary) (q:=28) ae
      (show raw94 28 0=some ⟨2,.left,.work 1,none⟩ by decide) (by decide)
  have refundRun : Bound (.ordinary,C 1 (e-1) b) n (.ordinary,C 1 p b) := by
    have z := steadyScan .ordinary 1 (e-1) b .left n (by
      intro i hi
      let x := atHead .left (e-1) i
      have lo : p<x := by dsimp [x,atHead,e]; omega
      have high : x<e := by dsimp [x,atHead]; omega
      dsimp only
      rw [(mid x lo high).2]
      rcases corr x lo high with u|u|u|u|u|u <;> rw [u] <;> decide)
    rwa [show atHead .left (e-1) n=p by dsimp [atHead,e]; omega] at z
  have loan : b p=23 := by simp [a,b,patch,show p≠e by dsimp [e]; omega]
  have paid : Bound (.ordinary,C 1 p b) 1 (.ordinary,C 23 (p+1) (patch b p 2)) := by
    exact Bound.one (m:=.ordinary) (q:=1) loan
      (show raw94 1 23=some ⟨2,.right,.work 23,none⟩ by decide) (by decide)
  have out : patch b p 2=patch t e 2 := by
    funext x
    by_cases xh : x=p
    · subst x
      simp [patch,show p≠e by dsimp [e]; omega,atR]
    · by_cases xe : x=e
      · simp [b,patch,xe]
      · simp [a,b,patch,xe,xh]
  rw [out] at paid
  have z := (((issue.comp fwd).comp send).comp refundRun).comp paid
  simpa [e,show 1+n+1+n+1=2*n+3 by omega] using z

theorem warmAppendOwned (t : Int→Nat) (r : Nat)
    (loan : t 0=7) (lead : t 1=2)
    (rods : ∀ x, 2≤x → x<(r:Int)+2 → t x=3)
    (virgin : t ((r:Int)+2)=0) :
    Bound (.ordinary,C 0 0 t) (r+3)
      (.ordinary,C 1 ((r:Int)+1) (patch (patch t 0 6) ((r:Int)+2) 3)) := by
  let b := patch t 0 6
  have h1 : Bound (.ordinary,C 0 0 t) 1 (.warmFirst,C 25 1 b) :=
    Bound.one (m:=.ordinary) (q:=0) loan
      (show raw94 0 7=some ⟨6,.right,.work 25,none⟩ by decide) (by decide)
  have rx : b 1=2 := by simpa [b,patch] using lead
  have xPatch : patch b 1 2=b := by rw [←rx,patch_self]
  have h2 : Bound (.warmFirst,C 25 1 b) 1 (.warmTail,C 25 2 b) := by
    have a := Bound.one (m:=.warmFirst) (q:=25) (h:=1) (t:=b) rx
        (show raw94 25 2=some ⟨2,.right,.work 25,none⟩ by decide) (by decide)
    rw [xPatch] at a
    exact a
  have h3 : Bound (.warmTail,C 25 2 b) r (.warmTail,C 25 ((r:Int)+2) b) := by
    have z := steadyScan .warmTail 25 2 b .right r (by
      intro i hi
      have xi : 2≤atHead .right 2 i ∧ atHead .right 2 i<(r:Int)+2 := by dsimp [atHead]; omega
      have rb : b (atHead .right 2 i)=3 := by
        rw [show b (atHead .right 2 i)=t (atHead .right 2 i) by
          simp [b,patch,show atHead .right 2 i≠0 by omega]]
        exact rods _ xi.1 xi.2
      dsimp only
      rw [rb]
      decide)
    rwa [show atHead .right 2 r=(r:Int)+2 by dsimp [atHead]; omega] at z
  have rv : b ((r:Int)+2)=0 := by
    simpa [b,patch,show (r:Int)+2≠0 by omega] using virgin
  have h4 : Bound (.warmTail,C 25 ((r:Int)+2) b) 1
      (.ordinary,C 1 ((r:Int)+1) (patch b ((r:Int)+2) 3)) := by
    have z := Bound.one (m:=.warmTail) (q:=25) rv
        (show raw94 25 0=some ⟨3,.left,.work 1,none⟩ by decide) (by decide)
    simpa [ReplyMode.advance,Direction.move,show (r:Int)+2-1=(r:Int)+1 by omega] using z
  have all := ((h1.comp h2).comp h3).comp h4
  simpa [b,show 1+1+r+1=r+3 by omega] using all

theorem taggedRun (n : Nat) : tagged.run n=(phaseOn94 n,observation94.run n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tagged.run_succ,ih]
    rfl

theorem ownedOfCover
    (all : ∀ n, ∃ k>n, ∃ out, Bound tagged.initial k out) : OwnedOnBlank := by
  intro n
  obtain ⟨k,e,v,b⟩ := all n
  have h := b.2 n e
  change owned (tagged.run n) at h
  rw [taggedRun] at h
  exact h

end Z2Reply97Ownership
#print axioms Z2Reply97Ownership.Bound.comp
#print axioms Z2Reply97Ownership.ordinaryROwned
#print axioms Z2Reply97Ownership.warmAppendOwned

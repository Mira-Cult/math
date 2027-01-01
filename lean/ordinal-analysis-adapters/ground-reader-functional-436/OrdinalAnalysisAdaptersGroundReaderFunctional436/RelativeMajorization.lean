import OrdinalAnalysisAdaptersGroundReaderFunctional436.WKLApproximation
/-! Effective strong numerical majorants for ground relative primitive
recursive programs. An arbitrary program's finite oracle use and output
are bounded by an actual RPR program evaluated against a monotone
majorizing oracle. This is not a source proof interpretation. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false
namespace Ground.RelativeFrontend
open Aperture.Bridge Aperture.Batch Ground.Small Ground.Small.Op

def Increasing (g : Oracle) : Prop := ∀ a b : Nat,a≤b→g a≤g b

def termSum : (n : Nat)→(Fin n→RTerm)→RTerm
  | 0,_=>.zero
  | n+1,q=>plusR (q 0) (termSum n (fun i=>q i.succ))

theorem termSumLe (n : Nat) (q : Fin n→RTerm) (g : Oracle) (B : Nat) (i : Fin n) :
    val (q i) g B≤val (termSum n q) g B := by
  induction n with
  | zero=>exact Fin.elim0 i
  | succ n ih=>
    change val (q i) g B≤val (plusR (q 0) (termSum n (fun i=>q i.succ))) g B
    unfold val
    rw [plusREval]
    refine Fin.cases ?_ (fun j=>?_) i
    · omega
    · have h:=ih (fun i=>q i.succ) j
      unfold val at h
      omega

theorem termSumMono (n : Nat) (q : Fin n→RTerm) (g : Oracle) (a b : Nat)
    (h : ∀ i,val (q i) g a≤val (q i) g b) :
    val (termSum n q) g a≤val (termSum n q) g b := by
  induction n with
  | zero=>exact Nat.le_refl _
  | succ n ih=>
    have z:=h 0
    have s:=ih (fun i=>q i.succ) (fun i=>h i.succ)
    change val (plusR (q 0) (termSum n (fun i=>q i.succ))) g a≤
      val (plusR (q 0) (termSum n (fun i=>q i.succ))) g b
    unfold val at *
    rw [plusREval,plusREval]
    omega

def argMajor {n : Nat} (q : Fin n→RTerm) : RTerm :=
  plusR (.proj 0) (termSum n q)

theorem argMajorExact {n : Nat} (q : Fin n→RTerm) (g : Oracle) (B : Nat) :
    val (argMajor q) g B=B+val (termSum n q) g B := by
  unfold argMajor val
  rw [plusREval]
  rfl

def iterate (a : Oracle) (z : Nat) : Nat→Nat
  | 0=>z
  | n+1=>a (iterate a z n)

theorem iterateInflate (a : Oracle) (h : ∀ x,x≤a x) (z n : Nat) :
    z≤iterate a z n := by
  induction n with
  | zero=>exact Nat.le_refl _
  | succ n ih=>exact Nat.le_trans ih (h _)

theorem iterateCountMono (a : Oracle) (h : ∀ x,x≤a x) (z i j : Nat) (ij:i≤j) :
    iterate a z i≤iterate a z j := by
  induction j with
  | zero=>have e:i=0:=by omega
          subst i; exact Nat.le_refl _
  | succ j ih=>
    by_cases e : i=j+1
    · subst i; exact Nat.le_refl _
    · exact Nat.le_trans (ih (by omega)) (h _)

theorem iterateSeedMono (a : Oracle) (h : Increasing a) (z z' n : Nat) (le:z≤z') :
    iterate a z n≤iterate a z' n := by
  induction n with
  | zero=>exact le
  | succ n ih=>exact h _ _ ih

def majorLoop (b s : RTerm) : Block :=
  .recN b (app s (.proj 0))

theorem majorLoopExact (b s : RTerm) (g : Oracle) (N B : Nat) :
    run (majorLoop b s) g N B=iterate (val s g) (val b g B) N := by
  induction N with
  | zero=>rfl
  | succ N ih=>
    change (app s (.proj 0) : RPR 3).eval g (cons (run (majorLoop b s) g N B)
      (cons N (cons B Fin.elim0)))=_
    rw [evApp]
    change val s g (run (majorLoop b s) g N B)=_
    rw [ih]
    rfl

def majorize : {n : Nat}→RPR n→RTerm
  | _,.zero=>.proj 0
  | _,.succ=>.succ
  | _,.proj _=>.proj 0
  | _,.ask=>plusR (.proj 0) .ask
  | _,.comp a bs=>app (majorize a) (argMajor (fun i=>majorize (bs i)))
  | _,.recN b s=>app₂ (majorLoop (majorize b) (majorize s)) (.proj 0) (.proj 0)

theorem majorRecExact {n : Nat} (b : RPR n) (s : RPR (n+2)) (g : Oracle) (B : Nat) :
    val (majorize (.recN b s)) g B=
      iterate (val (majorize s) g) (val (majorize b) g B) B := by
  unfold val
  rw [majorize,evApp₂,majorLoopExact]
  rfl

theorem majorCompExact {n m : Nat} (a : RPR m) (bs : Fin m→RPR n) (g : Oracle) (B : Nat) :
    val (majorize (.comp a bs)) g B=
      val (majorize a) g (val (argMajor (fun i=>majorize (bs i))) g B) := by
  unfold val
  rw [majorize,evApp]
  rfl

theorem majorAskExact (g : Oracle) (B : Nat) :
    val (majorize .ask) g B=B+g B := by
  unfold val
  rw [majorize,plusREval]
  rfl

theorem majorInflate {n : Nat} (p : RPR n) (g : Oracle) (B : Nat) :
    B≤val (majorize p) g B := by
  induction p generalizing B with
  | zero | proj=>exact Nat.le_refl _
  | succ=>change B≤B+1; omega
  | ask=>rw [majorAskExact]; omega
  | comp a bs ih _=>
    rw [majorCompExact]
    have e:=ih (val (argMajor (fun i=>majorize (bs i))) g B)
    rw [argMajorExact] at e ⊢
    omega
  | recN b s ih jh=>
    rw [majorRecExact]
    exact Nat.le_trans (ih B) (iterateInflate _ jh _ _)

theorem majorMonotone {n : Nat} (p : RPR n) (g : Oracle) (hg : Increasing g) :
    Increasing (val (majorize p) g) := by
  induction p with
  | zero | proj=>intro a b le; exact le
  | succ=>intro a b le; change a+1≤b+1; omega
  | ask=>intro a b le; rw [majorAskExact,majorAskExact]; have := hg a b le; omega
  | comp a bs ih is=>
    intro x y xy
    rw [majorCompExact,majorCompExact]
    apply ih
    rw [argMajorExact,argMajorExact]
    have h:=termSumMono _ (fun i=>majorize (bs i)) g x y (fun i=>is i x y xy)
    omega
  | recN b s ih jh=>
    intro x y xy
    rw [majorRecExact,majorRecExact]
    exact Nat.le_trans (iterateSeedMono _ jh _ _ x (ih x y xy))
      (iterateCountMono _ (majorInflate s g) _ x y xy)

#print axioms majorInflate
#print axioms majorMonotone
end Ground.RelativeFrontend

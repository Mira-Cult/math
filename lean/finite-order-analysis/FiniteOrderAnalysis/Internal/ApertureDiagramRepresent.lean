import FiniteOrderAnalysis.Internal.ApertureScope

/-! Substitution into the *literal* PR representation. In particular
numerical arguments may contain free parameter names. -/
namespace Aperture.Names
open Bridge Formula Z3Source
variable {k n m i : Nat}

def slot (k : Nat) (w : NumTm) := NumTm.subst k w
def fill (k : Nat) (w : NumTm) := Fm.subst .nat k (.num w)
def assign (k i : Nat) := Fm.subst .real k (.setVar .nat i)

theorem raised (k : Nat) (w x : NumTm) :
    slot (k+1) (w.lift 0) (x.lift 0) = (slot k w x).lift 0 := by
  induction x with
  | var i =>
    simp only [slot,NumTm.lift,NumTm.subst,Nat.zero_le,ite_true]
    repeat' first | split | rfl | (congr 1 <;> omega)
  | _ => simp_all [slot,NumTm.lift,NumTm.subst]

theorem lifted (k : Nat) (w x : NumTm) (n : Nat) :
    slot (k+n) (shift n w) (shift n x) = shift n (slot k w x) := by
  induction n with
  | zero => rfl
  | succ n h => rw [shift,shift,shift,Nat.add_succ,raised,h]

theorem fillVec (k : Nat) (w : NumTm) (n : Nat) (a : Fm) :
    fill k w (exVec n a) = exVec n (fill (k+n) (shift n w) a) := by
  induction n generalizing a with
  | zero => rfl
  | succ n h =>
    rw [exVec,h,exVec]
    rfl

theorem fillAnd (k : Nat) (w : NumTm) (n : Nat) (a : Fin n → Fm) :
    fill k w (conjunction n a) = conjunction n (fun i => fill k w (a i)) := by
  induction n with
  | zero => rfl
  | succ n h =>
    rw [conjunction,conjunction,←h]
    rfl

theorem fixedVar (k : Nat) (w : NumTm) (i : Fin m) :
    slot (k+m) (shift m w) (.var i) = .var i := by
  simp only [slot,NumTm.subst]
  split <;> try split
  all_goals first | rfl | omega

theorem fillGraph (k : Nat) (w a b : NumTm) :
    fill k w (graph a b) = graph (slot k w a) (slot k w b) := rfl

theorem fillImp (k : Nat) (w : NumTm) (a b : Fm) :
    fill k w (.imp a b) = .imp (fill k w a) (fill k w b) := rfl

theorem fillBoth (k : Nat) (w : NumTm) (a b : Fm) :
    fill k w (.and a b) = .and (fill k w a) (fill k w b) := rfl

theorem fillReal (k : Nat) (w : NumTm) (a : Fm) :
    fill k w (.all .real a) = .all .real (fill k w a) := rfl

theorem fillNat (k : Nat) (w : NumTm) (a : Fm) :
    fill k w (.all .nat a) = .all .nat (fill (k+1) (w.lift 0) a) := rfl

theorem under1 (k : Nat) (w x : NumTm) :
    slot (k+1) (w.lift 0) (shift 1 x) = shift 1 (slot k w x) := raised _ _ _

theorem under3 (k : Nat) (w x : NumTm) :
    slot (k+1+1+1) (((w.lift 0).lift 0).lift 0) (shift 3 x) = shift 3 (slot k w x) :=
  lifted k w x 3

theorem first (k : Nat) (w : NumTm) :
    slot (k+1) w (.var 0) = .var 0 := by simp [slot,NumTm.subst]

theorem second (k : Nat) (w : NumTm) :
    slot (k+1+1) w (.var 1) = .var 1 := by simp [slot,NumTm.subst]

theorem third (k : Nat) (w : NumTm) :
    slot (k+1+1+1) w (.var 2) = .var 2 := by simp [slot,NumTm.subst]

theorem fixedSucc (k : Nat) (w : NumTm) :
    slot (k+1+1+1) w (.succ (.var 2)) = .succ (.var 2) :=
  congrArg NumTm.succ (third k w)

theorem termsMap (k : Nat) (w z : NumTm) (f : Terms m) :
    (fun i => slot k w (terms z f i)) = terms (slot k w z) (fun i => slot k w (f i)) := by
  funext i; cases i using Fin.cases <;> rfl

theorem fillRep (p : PR n) (xs : Terms n) (y w : NumTm) (k : Nat) :
    fill k w (represent p xs y) = represent p (fun i => slot k w (xs i)) (slot k w y) := by
  induction p generalizing y w k with
  | zero | succ | proj => rfl
  | comp f gs hf hg =>
    simp only [represent,fillVec,fillBoth,fillAnd,hf,hg,fixedVar,lifted]
  | recN b t hb ht =>
    simp only [represent,fillReal,fillNat,fillBoth,fillImp,fillGraph,hb,ht,termsMap,
      under1,under3,first,second,third,fixedSucc]
    rfl

theorem assignVec (k i n : Nat) (a : Fm) :
    assign k i (exVec n a) = exVec n (assign k i a) := by
  induction n generalizing a with
  | zero => rfl
  | succ n h => rw [exVec,h,exVec]; rfl

theorem assignAnd (k i n : Nat) (a : Fin n → Fm) :
    assign k i (conjunction n a) = conjunction n (fun j => assign k i (a j)) := by
  induction n with
  | zero => rfl
  | succ n h => rw [conjunction,conjunction,←h]; rfl

theorem assignGraph (k i : Nat) (a b : NumTm) : assign (k+1) i (graph a b) = graph a b := by
  simp [assign,graph,Fm.memN,Fm.subst,Tm.subst]

theorem assignImp (k i : Nat) (a b : Fm) :
    assign k i (.imp a b) = .imp (assign k i a) (assign k i b) := rfl

theorem assignBoth (k i : Nat) (a b : Fm) :
    assign k i (.and a b) = .and (assign k i a) (assign k i b) := rfl

theorem assignReal (k i : Nat) (a : Fm) :
    assign k i (.all .real a) = .all .real (assign (k+1) (i+1) a) := rfl

theorem assignNat (k i : Nat) (a : Fm) :
    assign k i (.all .nat a) = .all .nat (assign k i a) := rfl

theorem assignRep (p : PR n) (xs : Terms n) (y : NumTm) (k i : Nat) :
    assign k i (represent p xs y) = represent p xs y := by
  induction p generalizing y k i with
  | zero | succ | proj => rfl
  | comp f gs hf hg =>
    simp only [represent,assignVec,assignBoth,assignAnd,hf,hg]
  | recN b t hb ht =>
    simp only [represent,assignReal,assignNat,assignBoth,assignImp,assignGraph,hb,ht]

end Aperture.Names


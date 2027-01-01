import ClockWidthZero
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace NativeQuery.ClockNumericErase
open Aperture.Graded
abbrev V := Box Nat Nat
abbrev I := Op Nat Nat
abbrev S := State Nat Nat

def erase : V → V
 | .dot => .dot
 | .endMark => .endMark
 | .gate x => .gate (erase x)
 | .tag c i u => .tag c i (erase u)
 | .clos p l => .clos p (l.map erase)
 | .arr u v z r f => .arr u v z r (erase f)
 | .pair u z r f => .pair u z r (erase f)
 | .num _ b => .num 0 b
 | .iter _ f => .iter 0 (erase f)
 | .guard h m r f => .guard h m r (erase f)

def eraseOp : I → I
 | .launch => .launch
 | .build p l => .build p (l.map erase)
 | .second p l => .second p (l.map erase)
 | .call f => .call (erase f)
 | .opening => .opening
 | .unseal => .unseal
 | .transport h m r => .transport h m r
 | .wire w z r => .wire w z r
 | .loop _ f => .loop 0 (erase f)
 | .observe => .observe
 | .ask f => .ask (erase f)

def eraseState : S → S
 | .blocked => .blocked
 | .run x k => .run (erase x) (k.map eraseOp)

def eraseAtom : Option (Nat × Nat × V) → Option (Nat × Nat × V)
 | none => none
 | some (c,i,u) => some (c,i,erase u)

theorem atomErase (x : V) : atom (erase x)=eraseAtom (atom x) := by
  cases x with
  | guard h m r f =>
    rw [erase,atom,atomErase f,atom]
    cases a : atom f with
    | none => rfl
    | some z =>
      obtain ⟨c,i,u⟩:=z
      simp only [eraseAtom,Option.bind_eq_bind,Option.bind_some]
      cases h : m.get r c i with
      | none => rfl
      | some j => split <;> rfl
  | _ => simp [erase,atom,eraseAtom]

theorem eraseSaved (x : V) : saved (erase x)=saved x := by cases x <;> simp [erase,saved]

theorem erasePick (l : List V) (a : Nat) (k : List I) :
    eraseState (pick l a k) = pick (l.map erase) a (k.map eraseOp) := by
  unfold pick
  rw [List.getElem?_map]
  cases l[a]? <;> rfl

theorem eraseHit (d z : Nat) (r : Bool) (c : Nat) (x : V) (k : List I) :
    eraseState (hit d z r c x k)=hit d z r c (erase x) (k.map eraseOp) := by
  unfold hit
  split
  · rfl
  · cases r
    · simp only [Bool.false_eq_true,ite_false]
      rw [show atom (wrap d (erase x))=eraseAtom (atom (wrap d x)) from by simpa [wrap,erase] using atomErase (wrap d x)]
      cases a: atom (wrap d x) with
      | none => rfl
      | some t =>
        obtain ⟨b,i,u⟩:=t
        simp only [eraseAtom,eraseSaved]
        split
        · split <;> simp [eraseState,erase]
        · rfl
    · simp [eraseState,wrap,erase]

def nonloop : I → Prop
 | .loop .. => False
 | _ => True

def canonicalDigit (o : I) (a : Nat) : Nat :=
  match o with | .ask .. => 0 | _ => a

theorem stepErase (g d : Nat) (x : V) (k : List I) (o : I) (a : Nat)
    (h : nonloop o) :
    eraseState (step (clock g d) x k a o) =
      step (clock g d) (erase x) (k.map eraseOp) (canonicalDigit o a) (eraseOp o) := by
  cases o with
  | launch => simp [step,clock,eraseState,eraseOp,canonicalDigit,erase,wrap,List.map_map]
  | build p l =>
    have e : (l.map erase).length=l.length := by simp
    cases p with
    | zero => simpa [step,clock,canonicalDigit,eraseOp,e] using erasePick l (a%l.length) k
    | succ p =>
      simp only [step,clock,canonicalDigit,eraseOp,e]
      rcases show a%5=0 ∨ a%5=1 ∨ a%5=2 ∨ a%5=3 ∨ a%5=4 by omega with e|e|e|e|e <;> rw [e]
      · exact erasePick _ _ _
      · simp [step,clock,eraseState,eraseOp,canonicalDigit,erase,wrap,List.map_map]
      · simp [step,clock,eraseState,eraseOp,canonicalDigit,erase,wrap,List.map_map]
      · simp [step,clock,eraseState,eraseOp,canonicalDigit,erase,wrap,List.map_map]
      · simp [step,clock,eraseState,eraseOp,canonicalDigit,erase,wrap,List.map_map]
  | second => simp [step,clock,eraseState,eraseOp,canonicalDigit,erase,wrap,List.map_map]
  | call f =>
    cases f with
    | guard depth m r f => cases depth <;> simp [step,clock,eraseState,eraseOp,canonicalDigit,erase,wrap,List.map_map]
    | _ => simp [step,clock,eraseState,eraseOp,canonicalDigit,erase,wrap,List.map_map]
  | opening =>
    cases x with
    | guard depth m r f => cases depth <;> simp [step,clock,eraseState,eraseOp,canonicalDigit,erase,wrap,List.map_map]
    | num n b => cases b <;> simp [step,clock,eraseState,eraseOp,canonicalDigit,erase,wrap,List.map_map]
    | clos p l =>
      simp only [step,erase,eraseState,List.map_cons,eraseOp,canonicalDigit,List.map_map]
      simp [step,clock,eraseState,eraseOp,canonicalDigit,erase,wrap,List.map_map]
    | _ => simp [step,clock,eraseState,eraseOp,canonicalDigit,erase,wrap,List.map_map]
  | «unseal» => simp [step,clock,eraseState,eraseOp,canonicalDigit,erase,wrap,List.map_map]
  | transport => simp [step,clock,eraseState,eraseOp,canonicalDigit,erase,wrap,List.map_map]
  | wire w z r =>
    simp only [step,eraseOp,canonicalDigit]
    rcases menu g d w a with e|⟨c,e⟩|⟨n,rfl,e⟩
    · rw [e]; simp [step,clock,eraseState,eraseOp,canonicalDigit,erase,wrap,List.map_map]
    · rw [e]; exact eraseHit _ _ _ _ _ _
    · rcases e with e|e <;> rw [e] <;> simp [step,clock,eraseState,eraseOp,canonicalDigit,erase,wrap,List.map_map]
  | loop => exact False.elim h
  | observe =>
    simp only [step,eraseOp,canonicalDigit,clock]
    rw [show atom (wrap d (erase x))=eraseAtom (atom (wrap d x)) from by simpa [wrap,erase] using atomErase (wrap d x)]
    cases e: atom (wrap d x) with
    | none => simp [step,clock,eraseState,eraseOp,canonicalDigit,erase,wrap,List.map_map,eraseAtom]
    | some z =>
      obtain ⟨c,i,u⟩:=z
      cases c <;> cases i <;> cases u <;> simp [step,clock,eraseState,eraseOp,canonicalDigit,erase,wrap,List.map_map,eraseAtom]
  | ask => simp [step,clock,eraseState,eraseOp,canonicalDigit,erase,wrap,List.map_map]

#print axioms stepErase
end NativeQuery.ClockNumericErase

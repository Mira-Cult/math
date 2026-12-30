import SourceProofTransport.Sponsor.StockSponsorCases
import SourceProofTransport.Indexed.StockIndexedSourcePRScope

/-!
**Search terms** · packed syntax | direct numeric compilation |
structural PR constructor | exact payload | static data types
-/
set_option autoImplicit false
set_option warningAsError true

namespace StockSponsor.Static
open Aperture.Bridge (PR test)
open Aperture.Batch (encode decode decoded)
open Aperture.Code (unary one two left right pair inc pred constant consCode hd tl
  chooseZero eqIf ltIf add sub)
open StockIndexedUnifiedPRScaffold (vec nodeCode)

variable {X Y Z A B C : Type} {u v w : X → Nat} {r : X → Nat → Nat → Prop}


class Pack (A : Type) where
  code : A → Nat

export Pack (code)

instance : Pack Nat := ⟨id⟩
instance : Pack Bool := ⟨Bool.toNat⟩
instance [Pack A] [Pack B] : Pack (A × B) := ⟨fun x => encode (code x.1) (code x.2)⟩
instance [Pack A] : Pack (List A) := ⟨fun l => vec (l.map code)⟩
instance [Pack A] : Pack (Option A) := ⟨fun x => x.elim 0 (fun y => code y+1)⟩

structure Rep {X : Type} (u : X → Nat) {A : Type} [Pack A] (f : X → A) where
  out : Calc u (fun x => code (f x))

def fromCalc (p : Calc u v) : Rep u v := ⟨p⟩
def Rep.nat (p : Rep u v) : Calc u v := p.out

def Rep.K (n : Nat) : Rep u (fun _ => n) := fromCalc (Static.K n)

variable [Pack A] [Pack B] [Pack C] {a a' : X → A} {b : X → B}

def Rep.change (p : Rep u a) (e : ∀ x, a x = a' x) : Rep u a' :=
  ⟨p.out.change (fun x => congrArg code (e x))⟩

def Rep.via {t : Y → Nat} (p : Rep u a) (g : Y → X)
    (h : Calc t (fun y => u (g y))) : Rep t (fun y => a (g y)) :=
  ⟨p.out.before g h⟩

def Rep.ofInput (a : X → A) : Rep (fun x => code (a x)) a := ⟨input _⟩

def Rep.none : Rep u (fun _ => (Option.none : Option A)) := ⟨Static.K 0⟩
def Rep.some (f : Rep u a) : Rep u (fun x => Option.some (a x)) := ⟨f.out.succ⟩

def Rep.pair (p : Rep u a) (q : Rep u b) : Rep u (fun x => (a x,b x)) :=
  ⟨p.out.zip q.out⟩

def Rep.first {c : X → A × B} (p : Rep u c) : Rep u (fun x => (c x).1) :=
  ⟨⟨left p.out.pr,fun x => by rw [Aperture.Code.leftEq,p.out.run]; exact congrArg Prod.fst (decoded _ _)⟩⟩

def Rep.second {c : X → A × B} (p : Rep u c) : Rep u (fun x => (c x).2) :=
  ⟨⟨right p.out.pr,fun x => by rw [Aperture.Code.rightEq,p.out.run]; exact congrArg Prod.snd (decoded _ _)⟩⟩

def Rep.nil : Rep u (fun _ => ([] : List A)) := ⟨Static.K 0⟩

def Rep.cons {l : X → List A} (p : Rep u a) (q : Rep u l) : Rep u (fun x => a x :: l x) :=
  ⟨p.out.cons (l:=fun x => (l x).map code) q.out⟩

def Rep.length {l : X → List A} (p : Rep u l) : Rep u (fun x => (l x).length) :=
  fromCalc ((p.out.len (l:=fun x => (l x).map code)).change (fun _ => List.length_map _))

def Rep.get? {l : X → List A} (p : Rep u l) (i : Rep u v) :
    Rep u (fun x => (l x)[v x]?) := by
  refine ⟨i.nat.combine p.out StockIndexedUnifiedPRScaffold.lookupPR ?_⟩
  intro x
  show test StockIndexedUnifiedPRScaffold.lookupPR (v x) (vec ((l x).map code)) = _
  rw [StockIndexedUnifiedPRScaffold.lookupVec,List.getElem?_map]
  cases (l x)[v x]? <;> rfl

def Rep.sum (f : Rep u v) (g : Rep u w) : Rep u (fun x => v x + w x) :=
  fromCalc (f.nat.plus g.nat)

def Rep.diff (f : Rep u v) (g : Rep u w) : Rep u (fun x => v x - w x) :=
  fromCalc (f.nat.minus g.nat)

def Rep.pick {c : X → B} [DecidableEq A] (inj : Function.Injective (code : A → Nat))
    (p : Rep u a) (q : Rep u a') (yes : Rep u b) (no : Rep u c) :
    Rep u (fun x => if a x = a' x then b x else c x) := by
  refine ⟨(p.out.pick q.out yes.out no.out).change ?_⟩
  intro x
  by_cases h : a x = a' x
  · simp only [h,ite_true]
  · simp only [h,mt (@inj _ _) h,ite_false]

def Rep.into (f : Rep u a) : Clause u r (fun x => code (a x)) := f.out.pure

def Rep.here (f : Rep u a) (h : ∀ x, r x (code (a x)) (code (b x))) :
    Clause u r (fun x => code (b x)) := f.out.invoke h

theorem pair_code (a : A) (b : B) : code (a,b) = encode (code a) (code b) := rfl

theorem list_code (l : List A) : code l = vec (l.map code) := rfl

theorem code_cons (a : A) (l : List A) : code (a::l) = encode (code a) (code l)+1 := rfl

theorem nat_code (n : Nat) : code n = n := rfl

theorem word_child (i : Nat) (xs : List Nat) (t : Nat) (h : i ∈ xs) :
    i < nodeCode t xs := StockIndexedUnifiedPRTable.inNodeStrict _ _ _ h

#print axioms Rep.get?

end StockSponsor.Static

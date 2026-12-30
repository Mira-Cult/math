import PrimitiveDescent.Internal.PRDescentUniform

/-! Local certificates for the no-question compiler. Views have no
    machine state or termination semantics. In particular a calling
    relation only selects a domain/codomain, and an opening relation
    only selects a body. A practical elaborator may present these
    relations by first-order rules on finite view syntax. -/
namespace Aperture.Graded.PrimitiveDescent.Types
open Aperture.Graded.Raw (Body Value Config Stencil Instr)
variable {g d : Nat}

inductive Head (T : Type) where
  | empty
  | token
  | tagged (colour age : Nat) (payload : T)
  | arrow
  | universal

structure Shapes (d : Nat) where
  T : Type
  head : T → Head T
  depth : T → Nat
  bound : ∀ t, depth t ≤ d
  call : T → T → T → Prop
  openAt : T → T → Prop
  arrow : ∀ {t a b}, call t a b → head t = .arrow
  universal : ∀ {t b}, openAt t b → head t = .universal
  positiveArrow : ∀ {t}, head t = .arrow → 0 < depth t
  positiveUniversal : ∀ {t}, head t = .universal → 0 < depth t
  smaller : ∀ {t a b}, call t a b → depth a < depth t ∧ depth b < depth t
  body : ∀ {t b}, openAt t b → depth b < depth t

variable (S : Shapes d)

/- A guard may change both the ages and the surrounding lexical
    environment. At a hit the *payload type* (not merely its grade)
    must be unchanged. A positive atom must still see its argument. -/
mutual
inductive Move : Nat → Link → Bool → S.T → S.T → Prop where
  | empty {h m r t u} : S.head t = .empty → S.head u = .empty → Move h m r t u
  | token {h m r t u} : S.head t = .token → S.head u = .token → Move h m r t u
  | tagged {h m r t u c i j a} :
      S.head t = .tagged c i a → S.head u = .tagged c j a →
      Link.get r c m i = some j → (c ≠ 0 → Link.get r (c-1) m 0 = some 0) →
      Move h m r t u
  | arrow {h m r t u} :
      S.head t = .arrow → S.head u = .arrow →
      (∀ {a b}, S.call u a b → ArrowMove h m r t a b) → Move (h+1) m r t u
  | universal {h m r t u} :
      S.head t = .universal → S.head u = .universal →
      (∀ {a}, S.openAt u a → OpenMove h m r t a) → Move (h+1) m r t u

inductive ArrowMove : Nat → Link → Bool → S.T → S.T → S.T → Prop where
  | mk {h m r t a b a' b'} : S.call t a' b' → Move h m (!r) a a' →
      Move h m r b' b → ArrowMove h m r t a b
inductive OpenMove : Nat → Link → Bool → S.T → S.T → Prop where
  | mk {h m r t a b} : S.openAt t b → Move h (.lift none m) r b a → OpenMove h m r t a
end

def Ident (m : Link) := ∀ r c i, m.get r c i = some i

theorem identLift {m : Link} (e : Ident m) : Ident (.lift none m) := by
  intro r c i
  cases i <;> simp [Link.get,e r c]

theorem identical (t : S.T) (h : Nat) (l : S.depth t ≤ h) (m : Link) (r : Bool)
    (e : Ident m) : Move S h m r t t := by
  induction h generalizing m r t with
  | zero =>
    cases p : S.head t with
    | empty => exact .empty p p
    | token => exact .token p p
    | tagged => exact .tagged p p (e _ _ _) (fun _ => e _ _ _)
    | arrow => exact False.elim (by have := S.positiveArrow p; omega)
    | universal => exact False.elim (by have := S.positiveUniversal p; omega)
  | succ h ih =>
    cases p : S.head t with
    | empty => exact .empty p p
    | token => exact .token p p
    | tagged => exact .tagged p p (e _ _ _) (fun _ => e _ _ _)
    | arrow =>
      refine .arrow p p ?_
      intro a b k
      obtain ⟨u,v⟩ := S.smaller k
      exact ⟨k,ih a (by omega) m (!r) e,ih b (by omega) m r e⟩
    | universal =>
      refine .universal p p ?_
      intro a k
      have u := S.body k
      exact ⟨k,ih a (by omega) _ r (identLift e)⟩

theorem same (t : S.T) : Move S d (.shift 0) false t t :=
  identical S t d (S.bound t) _ _ (by intro r c i; cases r <;> simp [Link.get])

/-- A positive hit keeps the newest argument and shifts the remainder. -/
def pin (c z : Nat) : Link :=
  if c != 0 then .lift (some (c-1)) (.shift (z-1)) else .shift z

mutual
inductive Card : Stencil g → Nat → Bool → S.T → S.T → Prop where
  | blank {w z r t u} :
      Raw.decide w = .blank → Move S d (gap z) (!r) t u → Card w z r t u
  | store {w z t u c a} :
      Raw.decide w = .hit c → (c ≠ 0 → z ≠ 0) →
      S.head u = .tagged c z a → Move S d (pin c z) true t a →
      Card w z true t u
  | load {w z t u c a} :
      Raw.decide w = .hit c → (c ≠ 0 → z ≠ 0) →
      S.head t = .tagged c z a → Move S d (pin c z) false a u →
      Card w z false t u
  | arrow {w z r t u p q} :
      Raw.decide w = .arrow p q → S.head t = .arrow → S.head u = .arrow →
      (∀ {a b}, S.call u a b → ArrowCard p q z r t a b) → Card w z r t u
  | universal {w z r t u p} :
      Raw.decide w = .paired p → S.head t = .universal → S.head u = .universal →
      (∀ {a}, S.openAt u a → OpenCard p z r t a) → Card w z r t u

inductive ArrowCard : Stencil g → Stencil g → Nat → Bool → S.T → S.T → S.T → Prop where
  | mk {p q z r t a b a' b'} : S.call t a' b' → Card p z (!r) a a' →
      Card q z r b' b → ArrowCard p q z r t a b
inductive OpenCard : Stencil g → Nat → Bool → S.T → S.T → Prop where
  | mk {p z r t a b} : S.openAt t b → Card p (z+1) r b a → OpenCard p z r t a
end

inductive Shift : List S.T → List S.T → Prop where
  | nil : Shift [] []
  | cons {t u l k} : Move S d (.shift 1) false t u → Shift l k → Shift (t::l) (u::k)

mutual
/-- Certificates on *static subprograms*, not execution traces. Variables
    carry genuine lookup evidence even though Raw.select clips. -/
inductive Typed : Body g d → List S.T → S.T → Prop where
  | var {p} {l : List S.T} {t} {i : Nat} : Raw.select p l.length = .pick i → l[i]? = some t → Typed p l t
  | bind {p} {l : List S.T} {t q} : Raw.select p l.length = .bind q → Abstraction q l t → Typed p l t
  | feed {p} {l : List S.T} {t a f q r} :
      Raw.select p l.length = .feed q r → Typed q l f → Typed r l a →
      S.call f a t → Typed p l t
  | seal {p} {l : List S.T} {t f a q w} :
      Raw.select p l.length = .seal q w → Typed q l f → S.openAt f a →
      Card S w 0 false a t → Typed p l t
  | replay {p} {l : List S.T} {t f a q} :
      Raw.select p l.length = .replay q → Typed q l f → S.openAt f a →
      Move S d (gap 1) true a t → Typed p l t
  | absurd {p} {l : List S.T} {t a} {i : Nat} : l[i]? = some a → S.head a = .empty → Typed p l t

inductive Abstraction : Body g d → List S.T → S.T → Prop where
  | ordinary {p} {l : List S.T} {t} : S.head t = .arrow →
      (∀ {a b}, S.call t a b → Typed p (a::l) b) → Abstraction p l t
  | polymorphic {p} {l : List S.T} {t} : S.head t = .universal →
      (∀ {b}, S.openAt t b → Raised p l b) → Abstraction p l t
inductive Raised : Body g d → List S.T → S.T → Prop where
  | mk {p l b k} : Shift S l k → Typed p k b → Raised p l b
end

end Aperture.Graded.PrimitiveDescent.Types

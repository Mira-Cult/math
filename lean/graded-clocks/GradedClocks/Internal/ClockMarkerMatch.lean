import GradedClocks.Internal.ClockOpaque
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace Aperture.Graded.RoleContext

def DeadAtom (x : V) : Prop :=
 ∀ b i u, atom x=some (b,i,u) → saved u=false

def RawMarker (x : V) : Prop :=
 (Barrier 0 x ∨ TagCore x) ∧ DeadAtom x

theorem opaqueRaw {G : Ctx} {c : Nat} {x : V}
 (hx : Typed G c x) (hm : Opaque G x) : RawMarker x := by
 refine ⟨hm.1,?_⟩
 intro b i u e
 obtain ⟨_,hp⟩:=atomTyped hx b i u e
 rw [(hm.2 b i u e).2] at hp
 exact outsidePayloadUnsaved hp

theorem markerSaved {x : V} (h : RawMarker x) : saved x=true := by
 cases x <;> first | rfl | exact False.elim (h.1.elim id id)

theorem guardDeadAtom {x : V} (hx : DeadAtom x) (h : Nat) (m : Link) (r : Bool) :
 DeadAtom (.guard h m r x) := by
 intro b i u e
 simp only [atom] at e
 cases ha:atom x with
 | none => simp [ha] at e
 | some z =>
   obtain ⟨bb,j,w⟩:=z
   cases hm:m.get r bb j with
   | none => simp [ha,hm] at e
   | some q =>
     simp [ha,hm] at e
     obtain ⟨_,rfl,rfl,rfl⟩:=e
     exact hx _ _ _ ha

theorem guardRawMarker {x : V} (hx : RawMarker x) (h : Nat) (m : Link) (r : Bool) :
 RawMarker (.guard h m r x) :=
 ⟨hx.1.elim (fun p=>.inl (.inr p)) Or.inr,guardDeadAtom hx.2 h m r⟩

/- A context-free relation on visible structural boxes. Marker atoms are
only related observationally for non-observing operations: their possible
ground payloads need not have equal values. All numeral counts here are
literal; positive-to-one normalization is a separate relation. -/
mutual
inductive BoxMatch (R : Nat → Nat → Prop) : V → V → Prop
 | marker {x y : V} (hx : RawMarker x) (hy : RawMarker y) : BoxMatch R x y
 | dot : BoxMatch R .dot .dot
 | endMark : BoxMatch R .endMark .endMark
 | gate {f g : V} (h : BoxMatch R f g) : BoxMatch R (.gate f) (.gate g)
 | tag {c i : Nat} {f g : V} (h : BoxMatch R f g) : BoxMatch R (.tag c i f) (.tag c i g)
 | clos {p : Nat} {l k : List V} (h : PoolMatch R l k) : BoxMatch R (.clos p l) (.clos p k)
 | arr {u v z : Nat} {r : Bool} {f g : V} (h : BoxMatch R f g) : BoxMatch R (.arr u v z r f) (.arr u v z r g)
 | pair {u z : Nat} {r : Bool} {f g : V} (h : BoxMatch R f g) : BoxMatch R (.pair u z r f) (.pair u z r g)
 | num {n m : Nat} (h : R n m) (b : Bool) : BoxMatch R (.num n b) (.num m b)
 | iter {n m : Nat} {f g : V} (hr : R n m) (h : BoxMatch R f g) : BoxMatch R (.iter n f) (.iter m g)
 | guard {h : Nat} {m : Link} {r : Bool} {f g : V} (he : BoxMatch R f g) : BoxMatch R (.guard h m r f) (.guard h m r g)

inductive PoolMatch (R : Nat → Nat → Prop) : List V → List V → Prop
 | nil : PoolMatch R [] []
 | cons {x y : V} {l k : List V} (h : BoxMatch R x y) (t : PoolMatch R l k) :
    PoolMatch R (x::l) (y::k)
end

variable {R : Nat → Nat → Prop}

theorem BoxMatch.savedEq {x y : V} (h : BoxMatch R x y) : saved x=saved y := by
 cases h <;> first | rfl | rename_i hx hy; rw [markerSaved hx,markerSaved hy]

inductive AtomMatch (R : Nat → Nat → Prop) : Option (Nat×Nat×V) → Option (Nat×Nat×V) → Prop
 | dead {a b : Option (Nat×Nat×V)}
    (ha : ∀ c i u, a=some (c,i,u) → saved u=false)
    (hb : ∀ c i u, b=some (c,i,u) → saved u=false) : AtomMatch R a b
 | some {c i : Nat} {f g : V} (h : BoxMatch R f g) : AtomMatch R (some (c,i,f)) (some (c,i,g))

def atomGuard (m : Link) (r : Bool) (a : Option (Nat×Nat×V)) : Option (Nat×Nat×V) := do
 let (c,i,u) ← a
 let j ← m.get r c i
 if c != 0 && m.get r (c-1) 0 != some 0 then none else some (c,j,u)

theorem atomGuardDead (m : Link) (r : Bool) (a : Option (Nat×Nat×V))
 (ha : ∀ c i u, a=some (c,i,u) → saved u=false) :
 ∀ c i u, atomGuard m r a=some (c,i,u) → saved u=false := by
 intro c i u e
 cases a with
 | none => contradiction
 | some z =>
   obtain ⟨bb,j,w⟩:=z
   unfold atomGuard at e
   simp only [Option.bind_some] at e
   cases hm:m.get r bb j with
   | none => simp [hm] at e
   | some q =>
     simp [hm] at e
     obtain ⟨_,rfl,rfl,rfl⟩:=e
     exact ha _ _ _ rfl

theorem AtomMatch.guard {a b : Option (Nat×Nat×V)} (h : AtomMatch R a b) (m : Link) (r : Bool) :
 AtomMatch R (atomGuard m r a) (atomGuard m r b) := by
 cases h with
 | dead ha hb => exact .dead (atomGuardDead m r _ ha) (atomGuardDead m r _ hb)
 | @some c i f g h =>
   unfold atomGuard
   simp only [Option.bind_some]
   cases hm:m.get r c i with
   | none => exact .dead (by simp [hm]) (by simp [hm])
   | some q =>
     simp [hm]
     split
     · exact .dead (by simp) (by simp)
     · exact .some h

theorem BoxMatch.atomMatch {x y : V} (h : BoxMatch R x y) : AtomMatch R (atom x) (atom y) := by
 cases h with
 | marker hx hy => exact .dead hx.2 hy.2
 | dot => exact .some .endMark
 | tag he => exact .some he
 | guard he => exact he.atomMatch.guard _ _
 | _ => exact .dead (by simp [atom]) (by simp [atom])
 termination_by sizeOf x

#print axioms opaqueRaw
#print axioms guardRawMarker
#print axioms BoxMatch.savedEq
#print axioms BoxMatch.atomMatch
end Aperture.Graded.RoleContext

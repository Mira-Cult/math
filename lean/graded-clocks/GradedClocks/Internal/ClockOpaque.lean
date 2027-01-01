import GradedClocks.Internal.ClockEarlyRoles
set_option autoImplicit false
namespace Aperture.Graded.RoleContext

def TagCore : V → Prop
 | .tag .. => True
 | .guard _ _ _ x => TagCore x
 | _ => False

def GroundAtoms (G : Ctx) (x : V) : Prop :=
  ∀ b i u, atom x=some (b,i,u) → b=0 ∧ row G i=.ground

/-- Boxes that cannot supply an active continuation or a return payload.
The boundary deliberately retains neither the atom's presence nor its
ground payload. Observing the boundary is not part of this abstraction. -/
def Opaque (G : Ctx) (x : V) : Prop :=
  (Barrier 0 x ∨ TagCore x) ∧ GroundAtoms G x

theorem outsideGroundAtoms {c : Nat} {x : V} (hx : Typed outside c x) :
 GroundAtoms outside x := by
 intro b i u e
 obtain ⟨rfl,rfl,_⟩:=outsideAtom hx b i u e
 exact ⟨rfl,rfl⟩

theorem outsideOpaque {c : Nat} {x : V} (hx : Typed outside c x) (h : Barrier 0 x) :
 Opaque outside x := ⟨.inl h,outsideGroundAtoms hx⟩

theorem guardGroundAtoms {G D : Ctx} {x : V} {h : Nat} {m : Link} {r : Bool}
 (hc : Compat G D m r) (hx : GroundAtoms G x) : GroundAtoms D (.guard h m r x) := by
 intro b i u e
 simp only [atom] at e
 cases ha : atom x with
 | none => simp [ha] at e
 | some z =>
   obtain ⟨bb,j,w⟩:=z
   obtain ⟨rfl,hg⟩:=hx _ _ _ ha
   cases hm:m.get r 0 j with
   | none => simp [ha,hm] at e
   | some q =>
     simp [ha,hm] at e
     obtain ⟨rfl,rfl,rfl⟩:=e
     exact ⟨rfl,(hc.fw j q hm).symm.trans hg⟩

theorem guardOpaque {G D : Ctx} {x : V} {h : Nat} {m : Link} {r : Bool}
 (hc : Compat G D m r) (hx : Opaque G x) : Opaque D (.guard h m r x) := by
 constructor
 · rcases hx.1 with h|h
   · exact .inl (.inr h)
   · exact .inr h
 · exact guardGroundAtoms hc hx.2

theorem wrapOpaque {G : Ctx} {x : V} (hx : Opaque G x) : Opaque G (wrap 4 x) :=
 guardOpaque (shiftCompat 0 fun _=>rfl) hx

theorem groundHitBlocked {G : Ctx} {c : Nat} {x : V}
 (hx : Typed G c x) (hg : GroundAtoms G x) (z b : Nat) (k : List I) :
 hit 4 z false b x k=.blocked := by
 unfold hit
 split
 · rfl
 · simp only [Bool.false_eq_true,ite_false]
   cases e:atom (wrap 4 x) with
   | none => rfl
   | some y =>
     obtain ⟨bb,i,u⟩:=y
     have ht : Typed G c (wrap 4 x) :=
       .guard _ (by decide) (shiftCompat 0 fun _=>rfl) (weaken hx (Nat.min_le_left _ _))
     obtain ⟨rfl,hp⟩:=atomTyped ht bb i u e
     have ha := guardGroundAtoms (h:=4) (shiftCompat 0 fun _=>rfl) hg 0 i u e
     rw [ha.2] at hp
     simp [outsidePayloadUnsaved hp]

theorem opaqueHitBlocked {G : Ctx} {c : Nat} {x : V}
 (hx : Typed G c x) (hg : Opaque G x) (z b : Nat) (k : List I) :
 hit 4 z false b x k=.blocked := groundHitBlocked hx hg.2 z b k

/-- Only a call of a guarded/tag box or an opening can occur along
this rejection trace. In particular these traces cannot create a gate,
ask for a numeral, observe a payload, or discharge the outer frame. -/
def GuardOnly (o : I) : Prop :=
 match o with
 | .call f => Barrier 0 f ∨ TagCore f
 | .opening => True
 | _ => False

inductive BlocksByGuards : State Nat Nat → Prop
 | blocked : BlocksByGuards .blocked
 | next {x : V} {k : List I} {o : I}
     (hg : GuardOnly o)
     (h : ∀ a, BlocksByGuards (step (clock 0 4) x k a o)) :
     BlocksByGuards (.run x (o::k))

theorem BlocksByGuards.noAsk {x f : V} {k : List I}
 (h : BlocksByGuards (.run x (.ask f::k))) : False := by
 cases h with
 | next hg _ => exact hg

theorem BlocksByGuards.noObserve {x : V} {k : List I}
 (h : BlocksByGuards (.run x (.observe::k))) : False := by
 cases h with
 | next hg _ => exact hg

theorem BlocksByGuards.noDot {x : V} {k : List I}
 (h : BlocksByGuards (.run x (.call .dot::k))) : False := by
 cases h with
 | next hg _ => exact hg.elim id id

theorem BlocksByGuards.earlyNext {x : V} {k : List I} {o : I}
 (h : BlocksByGuards (.run x (o::k))) (a : Nat) :
 BlocksByGuards (Early.step (clock 0 4) x k a o) := by
 cases h with
 | next hg hn =>
   cases o with
   | call f =>
     cases f <;> try exact hn a
     exact False.elim (hg.elim id id)
   | _ => exact hn a

theorem opaqueCallBlocks (f x : V) (k : List I)
 (hb : Barrier 0 f ∨ TagCore f) :
 BlocksByGuards (.run x (.call f::k)) := by
 cases f with
 | guard h m r y =>
   cases h with
   | zero => exact .next hb fun _=>.blocked
   | succ h =>
     refine BlocksByGuards.next ?_ ?_
     · exact hb
     intro a
     have hy : Barrier 0 y ∨ TagCore y := by
       rcases hb with hb|hb
       · rcases hb with h0|hy
         · omega
         · exact .inl hy
       · exact .inr hb
     exact opaqueCallBlocks y (.guard h m (!r) x) (.transport h m r::k) hy
 | tag => exact .next hb fun _=>.blocked
 | _ => exact False.elim (hb.elim id id)

theorem opaqueOpenBlocks (x : V) (k : List I)
 (hb : Barrier 0 x ∨ TagCore x) :
 BlocksByGuards (.run x (.opening::k)) := by
 cases x with
 | guard h m r y =>
   cases h with
   | zero => exact .next trivial fun _=>.blocked
   | succ h =>
     refine BlocksByGuards.next ?_ ?_
     · trivial
     intro a
     have hy : Barrier 0 y ∨ TagCore y := by
       rcases hb with hb|hb
       · rcases hb with h0|hy
         · omega
         · exact .inl hy
       · exact .inr hb
     exact opaqueOpenBlocks y (.transport h (.lift none m) r::k) hy
 | tag => exact .next trivial fun _=>.blocked
 | _ => exact False.elim (hb.elim id id)

#print axioms guardOpaque
#print axioms opaqueHitBlocked
#print axioms opaqueCallBlocks
#print axioms opaqueOpenBlocks
end Aperture.Graded.RoleContext

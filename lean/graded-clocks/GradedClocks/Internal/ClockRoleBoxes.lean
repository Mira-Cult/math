import GradedClocks.Internal.ClockRoleContext
set_option autoImplicit false
namespace Aperture.Graded.RoleContext

def Barrier (n : Nat) : V → Prop
 | .guard h _ _ x => h≤n ∨ Barrier n x
 | _ => False

theorem barrierMono {m n : Nat} (x : V) (h : Barrier m x) (hm : m≤n) : Barrier n x := by
  cases x with
  | guard k _ _ x =>
    rcases h with h|h
    · exact .inl (by omega)
    · exact .inr (barrierMono x h hm)
  | _ => exact False.elim h

/-- The exact width-four guard resource, with finite role codes.
An immediately callable iterator (credit 1) has the literal outside
home context. Opened numerals have credit at most 1; unopened
numerals have credit at most 2 and originate outside. -/
inductive Typed : Ctx → Nat → V → Prop
 | dot (c : Nat) : Typed outside c .dot
 | endMark (G : Ctx) (c : Nat) : Typed G c .endMark
 | gate (G : Ctx) (c : Nat) {h : Nat} {m : Link} {r : Bool} {x : V}
     (hh : h<4) (hx : Typed outside 5 (.guard h m r x)) :
     Typed G c (.gate (.guard h m r x))
 | tagEnd (G : Ctx) (c i : Nat) (hr : row G i=.ground) :
     Typed G c (.tag 0 i .endMark)
 | tagGate (G : Ctx) (c i : Nat) {h : Nat} {m : Link} {r : Bool} {x : V}
     (hr : row G i=.ground) (hh : h<4) (hx : Typed outside 5 (.guard h m r x)) :
     Typed G c (.tag 0 i (.gate (.guard h m r x)))
 | tagBox (G T : Ctx) (c i : Nat) {x : V}
     (hr : row G i=.safe T) (hx : Typed T 5 x) : Typed G c (.tag 0 i x)
 | clos (G : Ctx) (c : Nat) {p : Nat} {l : List V}
     (hl : ∀ y∈l,Typed G 5 y) : Typed G c (.clos p l)
 | arr {T G D : Ctx} (c : Nat) {u v z : Nat} {r : Bool} {x : V}
     (p : Scope T z G D) (hx : Typed (side r G D) 5 x) :
     Typed (side r D G) c (.arr u v z r x)
 | pair {T G D : Ctx} (c : Nat) {u z : Nat} {r : Bool} {x : V}
     (p : Scope T z G D) (hx : Typed (side r G D) 5 x) :
     Typed (side r D G) c (.pair u z r x)
 | numTrue (c n : Nat) (hc : c≤2) : Typed outside c (.num n true)
 | numFalse (G : Ctx) (c n : Nat) (hc : c≤1) : Typed G c (.num n false)
 | iter (G : Ctx) (c n : Nat) {f : V} (hc : c≤1) (home : c=0 ∨ G=outside)
     (hf : Typed G 5 f) (stepBarrier : Barrier 1 f) : Typed G c (.iter n f)
 | guard {G D : Ctx} (c : Nat) {h : Nat} {m : Link} {r : Bool} {x : V}
     (hh : h≤4) (hc : Compat G D m r) (hx : Typed G (min c h) x) :
     Typed D c (.guard h m r x)

abbrev Full (G : Ctx) (x : V) := Typed G 5 x

theorem weaken {G : Ctx} {c k : Nat} {x : V}
    (h : Typed G c x) (he : k≤c) : Typed G k x := by
  induction h generalizing k with
  | dot => exact .dot _
  | endMark => exact .endMark _ _
  | gate G c hh hx _ => exact .gate _ _ hh hx
  | tagEnd G c i hr => exact .tagEnd G _ i hr
  | tagGate G c i hr hh hx _ => exact .tagGate _ _ _ hr hh hx
  | tagBox G T c i hr hx _ => exact .tagBox _ _ _ _ hr hx
  | clos G c hl _ => exact .clos _ _ hl
  | arr c p hx _ => exact .arr _ p hx
  | pair c p hx _ => exact .pair _ p hx
  | numTrue c n hc => exact .numTrue _ _ (by omega)
  | numFalse G c n hc => exact .numFalse _ _ _ (by omega)
  | iter G c n hc home hf hb _ =>
    exact .iter _ _ _ (by omega) (home.elim (fun h => .inl (by omega)) Or.inr) hf hb
  | guard c hh hc hx ih => exact .guard _ hh hc (ih (by omega))

theorem goodGuard {G D : Ctx} {h : Nat} {m : Link} {r : Bool} {x : V}
    (hh : h≤4) (hc : Compat G D m r) (hx : Full G x) : Full D (.guard h m r x) :=
  .guard _ hh hc (weaken hx (Nat.min_le_left _ _))

theorem goodWrap {G : Ctx} {x : V} (hx : Full G x) : Full G (wrap 4 x) :=
  goodGuard (by decide) (shiftCompat 0 fun _=>rfl) hx

def GateReady (f : V) : Prop := ∃ h m r x, f=.guard h m r x ∧ h<4 ∧ Full outside f

def Payload (R : RoleCode) (u : V) : Prop :=
  match R with
  | .empty => False
  | .ground => u=.endMark ∨ ∃ f, u=.gate f ∧ GateReady f
  | .safe G => Full G u

theorem atomTyped {G : Ctx} {c : Nat} {x : V} (h : Typed G c x)
    (b i : Nat) (u : V) (e : atom x=some (b,i,u)) : b=0 ∧ Payload (row G i) u := by
  induction h generalizing b i u with
  | dot =>
    simp [atom] at e
    obtain ⟨rfl,rfl,rfl⟩:=e
    exact ⟨rfl,.inl rfl⟩
  | tagEnd G c i hr =>
    simp [atom] at e
    obtain ⟨rfl,rfl,rfl⟩:=e
    rw [hr]; exact ⟨rfl,.inl rfl⟩
  | @tagGate G c i h m r x hr hh hx ih =>
    simp [atom] at e
    obtain ⟨rfl,rfl,rfl⟩:=e
    rw [hr]
    exact ⟨rfl,.inr ⟨_,rfl,h,m,r,x,rfl,hh,hx⟩⟩
  | tagBox G T c i hr hx _ =>
    simp [atom] at e
    obtain ⟨rfl,rfl,rfl⟩:=e
    rw [hr]; exact ⟨rfl,hx⟩
  | @guard G D c h m r x hh hc hx ih =>
    simp only [atom] at e
    cases ha : atom x with
    | none => simp [ha] at e
    | some z =>
      obtain ⟨bb,j,w⟩:=z
      obtain ⟨rfl,hp⟩:=ih _ _ _ ha
      cases hg:m.get r 0 j with
      | none => simp [ha,hg] at e
      | some q =>
        simp [ha,hg] at e
        obtain ⟨rfl,rfl,rfl⟩:=e
        rw [←hc.fw j q hg]
        exact ⟨rfl,hp⟩
  | _ => contradiction

theorem outsideAtom {c : Nat} {x : V} (hx : Typed outside c x)
    (b i : Nat) (u : V) (e : atom x=some (b,i,u)) :
    b=0 ∧ i=0 ∧ Payload .ground u := by
  obtain ⟨rfl,hp⟩:=atomTyped hx b i u e
  cases i with
  | zero => exact ⟨rfl,rfl,hp⟩
  | succ i => cases i <;> exact False.elim hp

theorem outsidePayloadUnsaved {u : V} (h : Payload .ground u) : saved u=false := by
  rcases h with rfl|⟨f,rfl,_⟩ <;> rfl

#print axioms weaken
#print axioms atomTyped
#print axioms outsideAtom
end Aperture.Graded.RoleContext

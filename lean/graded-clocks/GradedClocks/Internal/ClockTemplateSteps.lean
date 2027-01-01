import GradedClocks.Internal.ClockMarkerMatch
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace Aperture.Graded.RoleContext

variable {R : Nat → Nat → Prop}

theorem PoolMatch.length {l k : List V} (h : PoolMatch R l k) : l.length=k.length := by
 cases h with
 | nil => rfl
 | cons _ t => simp [t.length]
 termination_by l.length

theorem PoolMatch.mapGuard {l k : List V} (he : PoolMatch R l k) (h : Nat) (m : Link) (r : Bool) :
 PoolMatch R (l.map (.guard h m r)) (k.map (.guard h m r)) := by
 cases he with
 | nil => exact .nil
 | cons he t => exact .cons (.guard he) (t.mapGuard h m r)
 termination_by l.length

inductive StackMatch (R : Nat → Nat → Prop) : List I → List I → Prop
 | nil : StackMatch R [] []
 | launch {k l : List I} (h : StackMatch R k l) : StackMatch R (.launch::k) (.launch::l)
 | build {p : Nat} {u v : List V} {k l : List I} (hu : PoolMatch R u v) (h : StackMatch R k l) :
    StackMatch R (.build p u::k) (.build p v::l)
 | second {p : Nat} {u v : List V} {k l : List I} (hu : PoolMatch R u v) (h : StackMatch R k l) :
    StackMatch R (.second p u::k) (.second p v::l)
 | transport {d : Nat} {m : Link} {r : Bool} {k l : List I} (h : StackMatch R k l) :
    StackMatch R (.transport d m r::k) (.transport d m r::l)
 | call {f g : V} {k l : List I} (hf : BoxMatch R f g) (h : StackMatch R k l) :
    StackMatch R (.call f::k) (.call g::l)
 | unseal {k l : List I} (h : StackMatch R k l) : StackMatch R (.unseal::k) (.unseal::l)
 | opening {k l : List I} (h : StackMatch R k l) : StackMatch R (.opening::k) (.opening::l)
 | wire {w z : Nat} {r : Bool} {k l : List I} (h : StackMatch R k l) :
    StackMatch R (.wire w z r::k) (.wire w z r::l)
 | loop {n m : Nat} {f g : V} {k l : List I} (hr : R n m) (hf : BoxMatch R f g) (h : StackMatch R k l) :
    StackMatch R (.loop n f::k) (.loop m g::l)
 | observe {k l : List I} (h : StackMatch R k l) : StackMatch R (.observe::k) (.observe::l)
 | ask {f g : V} {k l : List I} (hf : BoxMatch R f g) (h : StackMatch R k l) :
    StackMatch R (.ask f::k) (.ask g::l)

inductive StateMatch (R : Nat → Nat → Prop) : State Nat Nat → State Nat Nat → Prop
 | blocked : StateMatch R .blocked .blocked
 | run {x y : V} {k l : List I} (hx : BoxMatch R x y) (hk : StackMatch R k l) : StateMatch R (.run x k) (.run y l)

theorem pickMatch {u v : List V} (h : PoolMatch R u v) (a : Nat) {k l : List I} (hk : StackMatch R k l) :
 StateMatch R (pick u a k) (pick v a l) := by
 cases h with
 | nil => exact .blocked
 | cons h t => cases a with
   | zero => exact .run h hk
   | succ a => exact pickMatch t a hk
 termination_by a

theorem deadHit (x : V) (k : List I) (d z c : Nat) (hx : DeadAtom (wrap d x)) :
 hit d z false c x k=.blocked := by
 unfold hit
 split
 · rfl
 · simp only [Bool.false_eq_true,ite_false]
   cases e:atom (wrap d x) with
   | none => rfl
   | some t =>
      obtain ⟨b,i,u⟩:=t
      simp [hx _ _ _ e]

def forwardResult (d z c : Nat) (m : Link) (a : Option (Nat×Nat×V)) (k : List I) : State Nat Nat :=
 match a with
 | some (b,i,u) => if b==c && i==z then
       if saved u then .run (.guard d m false u) k else .blocked
     else .blocked
 | none => .blocked

theorem deadResult (d z c : Nat) (m : Link) (a : Option (Nat×Nat×V)) (k : List I)
 (ha : ∀ b i u, a=some (b,i,u) → saved u=false) :
 forwardResult d z c m a k=.blocked := by
 cases a with
 | none => rfl
 | some t =>
   obtain ⟨b,i,u⟩:=t
   simp [forwardResult,ha b i u rfl]

theorem forwardMatch {a b : Option (Nat×Nat×V)} (ha : AtomMatch R a b)
 {k l : List I} (hk : StackMatch R k l) (d z c : Nat) (m : Link) :
 StateMatch R (forwardResult d z c m a k) (forwardResult d z c m b l) := by
 cases ha with
 | dead h1 h2 => rw [deadResult _ _ _ _ _ _ h1,deadResult _ _ _ _ _ _ h2]; exact .blocked
 | @some bb i u v hu =>
   by_cases hbi : (bb==c && i==z)=true
   · by_cases hs : saved u=true
     · have hv : saved v=true := hu.savedEq.symm.trans hs
       simpa [forwardResult,hbi,hs,hv] using StateMatch.run (BoxMatch.guard (h:=d) (m:=m) (r:=false) hu) hk
     · have hv : saved v≠true := fun hv=>hs (hu.savedEq.trans hv)
       simpa [forwardResult,hbi,hs,hv] using StateMatch.blocked
   · simpa [forwardResult,hbi] using StateMatch.blocked

theorem hitMatch {x y : V} (hx : BoxMatch R x y) {k l : List I} (hk : StackMatch R k l)
 (d z c : Nat) (r : Bool) :
 StateMatch R (hit d z r c x k) (hit d z r c y l) := by
 by_cases hb : (c != 0 && z == 0)=true
 · simp [hit,hb]; exact .blocked
 · cases r with
   | true =>
     simp [hit,hb]
     split <;> exact .run (.guard (.tag (.guard hx))) hk
   | false =>
     have ha := (BoxMatch.guard (h:=d) (m:=.shift 0) (r:=false) hx).atomMatch
     change AtomMatch R (atom (wrap d x)) (atom (wrap d y)) at ha
     unfold hit
     simp only [hb,ite_false,Bool.false_eq_true]
     have h := forwardMatch ha hk d z c (if c != 0 then .lift (some (c-1)) (.shift (z-1)) else .shift z)
     cases e:atom (wrap d x) <;> cases f:atom (wrap d y) <;> simpa [e,f,forwardResult] using h


/-- A marker can stop the two executions after different finite lengths
of private guard reductions. Other local transitions match literally. -/
def StepMatch (R : Nat → Nat → Prop) (x y : V) (k l : List I) (a : Nat) (o q : I) : Prop :=
 StateMatch R (Early.step (clock 0 4) x k a o) (Early.step (clock 0 4) y l a q) ∨
 (BlocksByGuards (.run x (o::k)) ∧ BlocksByGuards (.run y (q::l)))

theorem callMatch {x y f g : V} (hx : BoxMatch R x y) (hf : BoxMatch R f g)
 {k l : List I} (hk : StackMatch R k l) (a : Nat) :
 StepMatch R x y k l a (.call f) (.call g) := by
 cases hf with
 | marker h1 h2 => exact .inr ⟨opaqueCallBlocks _ _ _ h1.1,opaqueCallBlocks _ _ _ h2.1⟩
 | dot =>
    left
    simp only [Early.step]
    split
    · exact .run (.guard (.tag (.gate hx))) hk
    · exact .run (.guard (.tag (.gate hx))) (.observe .nil)
 | clos hp => exact .inl (.run hx (.build (.cons hx hp) hk))
 | arr hf => exact .inl (.run hx (.wire (.call (.guard hf) (.wire hk))))
 | num hr => exact .inl (.run (.guard (.iter hr hx)) hk)
 | iter hr hf => exact .inl (.run hx (.loop hr hf hk))
 | @guard h m r f g hf =>
    cases h with
    | zero => exact .inl .blocked
    | succ h => exact .inl (.run (.guard hx) (.call hf (.transport hk)))
 | _ => exact .inl .blocked

theorem openingMatch {x y : V} (hx : BoxMatch R x y) {k l : List I}
 (hk : StackMatch R k l) (a : Nat) : StepMatch R x y k l a .opening .opening := by
 cases hx with
 | marker h1 h2 => exact .inr ⟨opaqueOpenBlocks _ _ h1.1,opaqueOpenBlocks _ _ h2.1⟩
 | clos hp => exact .inl (.run (.clos hp) (.build (hp.mapGuard _ _ _) hk))
 | pair hf => exact .inl (.run (.guard hf) (.opening (.wire hk)))
 | num hr b => cases b with
   | true => exact .inl (.run (.guard (.num hr false)) hk)
   | false => exact .inl .blocked
 | @guard h m r f g hf =>
    cases h with
    | zero => exact .inl .blocked
    | succ h => exact .inl (.run hf (.opening (.transport hk)))
 | _ => exact .inl .blocked

theorem templateStepMatch {x y : V} (hx : BoxMatch R x y) {k l : List I} {o q : I}
 (hs : StackMatch R (o::k) (q::l)) (a : Nat) (hn : o≠.observe)
 (hnum : ∀ f, o=.ask f → R a a)
 (hloop : ∀ n m f g, o=.loop n f → q=.loop m g → R n m →
    (n=0 ∧ m=0) ∨ ∃ i j, n=i+1 ∧ m=j+1 ∧ R i j) :
 StepMatch R x y k l a o q := by
 cases hs with
 | launch hk => exact .inl (.run hx (.build (.cons (.guard .dot) .nil) (.observe hk)))
 | @build p u v k l hu hk =>
   left
   simp only [Early.step,step]
   rw [hu.length]
   cases e:(clock 0 4).select p v.length a <;> simp only [e]
   · exact pickMatch hu _ hk
   · exact .run (.guard (.clos hu)) hk
   · exact .run hx (.build hu (.second hu hk))
   · exact .run hx (.build hu (.unseal (.wire hk)))
   · exact .run hx (.build hu (.unseal (.transport hk)))
 | second hu hk => exact .inl (.run hx (.build hu (.call (.guard hx) hk)))
 | transport hk => exact .inl (.run (.guard hx) hk)
 | call hf hk => exact callMatch hx hf hk a
 | «unseal» hk => exact .inl (.run (.guard hx) (.opening hk))
 | opening hk => exact openingMatch hx hk a
 | wire hk =>
   left
   simp only [Early.step,step]
   split
   · exact .run (.guard hx) hk
   · exact hitMatch hx hk _ _ _ _
   · exact .run (.guard (.arr hx)) hk
   · exact .run (.guard (.pair hx)) hk
 | @loop n m f g k l hr hf hk =>
   rcases hloop n m f g rfl rfl hr with ⟨rfl,rfl⟩|⟨i,j,rfl,rfl,hij⟩
   · exact .inl (.run hx hk)
   · exact .inl (.run hx (.call (.guard hf) (.loop hij hf hk)))
 | observe _ => exact False.elim (hn rfl)
 | ask hf hk => exact .inl (.run (.guard (.num (hnum _ rfl) true)) (.call (.guard hf) (.observe hk)))
theorem literalTemplateStepMatch {x y : V} (hx : BoxMatch Eq x y) {k l : List I} {o q : I}
 (hs : StackMatch Eq (o::k) (q::l)) (a : Nat) (hn : o≠.observe) :
 StepMatch Eq x y k l a o q := by
 apply templateStepMatch hx hs a hn (fun _ _=>rfl)
 intro n m f g h1 h2 e
 subst m
 cases n with
 | zero => exact .inl ⟨rfl,rfl⟩
 | succ n => exact .inr ⟨n,n,rfl,rfl,rfl⟩

#print axioms hitMatch
#print axioms callMatch
#print axioms openingMatch
#print axioms templateStepMatch
end Aperture.Graded.RoleContext

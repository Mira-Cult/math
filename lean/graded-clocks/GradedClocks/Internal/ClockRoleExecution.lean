import GradedClocks.Internal.ClockRoleBoxes
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace Aperture.Graded.RoleContext

def retCredit : List I → Nat
 | .transport h _ _::k => min h (retCredit k)
 | _ => 5
def callCredit : List I → Nat
 | .transport h _ _::k => min (h+1) (callCredit k)
 | _ => 5

theorem retLe (k : List I) : retCredit k≤5 := by
  induction k with
  | nil => decide
  | cons o k ih => cases o <;> simp [retCredit]; omega
theorem callLe (k : List I) : callCredit k≤5 := by
  induction k with
  | nil => decide
  | cons o k ih => cases o <;> simp [callCredit]; omega
theorem callPos (k : List I) : 0<callCredit k := by
  induction k with
  | nil => decide
  | cons o k ih => cases o <;> simp [callCredit]; omega
theorem retSmall (k : List I) (n : Nat) (hn : n<4)
    (h : callCredit k≤n+1) : retCredit k≤n := by
  induction k with
  | nil => simp [callCredit] at h; omega
  | cons o k ih => cases o <;> simp [callCredit,retCredit] at * <;> omega

inductive Stack : Ctx → List I → Prop
 | nil (G : Ctx) : Stack G []
 | build {G : Ctx} {p : Nat} {l : List V} {k : List I}
     (hl : ∀ y∈l,Full G y) (hk : Stack G k) : Stack G (.build p l::k)
 | second {G : Ctx} {p : Nat} {l : List V} {k : List I}
     (hl : ∀ y∈l,Full G y) (hk : Stack G k) : Stack G (.second p l::k)
 | call {G : Ctx} {f : V} {k : List I} (hf : Full G f) (nd : f≠.dot)
     (hk : Stack G k) : Stack G (.call f::k)
 | opening {G : Ctx} {k : List I} (X : RoleCode)
     (hk : Stack (X::G) k) : Stack G (.opening::k)
 | unseal {G : Ctx} {k : List I} (X : RoleCode)
     (hk : Stack (X::G) k) : Stack G (.unseal::k)
 | transport {G D : Ctx} {h : Nat} {m : Link} {r : Bool} {k : List I}
     (hh : h≤4) (hc : Compat G D m r) (hk : Stack D k) : Stack G (.transport h m r::k)
 | wire {T G D : Ctx} {w z : Nat} {r : Bool} {k : List I}
     (p : Scope T z G D) (hk : Stack (side r D G) k) : Stack (side r G D) (.wire w z r::k)
 | loop {n : Nat} {f : V} {k : List I} (hf : Full outside f) (hb : Barrier 1 f) (hk : Stack outside k) :
     Stack outside (.loop n f::k)
 | observe {k : List I} (hk : Stack outside k) : Stack outside (.observe::k)
 | ask {f : V} {k : List I} (hf : GateReady f) (hk : Stack outside k) :
     Stack outside (.ask f::k)

def DotReady (x f : V) : Prop :=
  f=.dot → ∃ h m r y, x=.guard h m r y ∧ h<4

/-- Every loop entry is preceded by a depth-zero return in its
contiguous transport prefix, or by a root that already has a zero guard. -/
def LoopProtected (P : Prop) : List I → Prop
 | [] => True
 | .transport h _ _::k => LoopProtected (P ∨ h=0) k
 | .loop ..::k => P ∧ LoopProtected False k
 | _::k => LoopProtected False k

theorem loopMono {P Q : Prop} (k : List I) (h : LoopProtected P k)
    (imp : P→Q) : LoopProtected Q k := by
  induction k generalizing P Q with
  | nil => trivial
  | cons o k ih =>
    cases o with
    | transport => exact ih h (fun hp=>hp.elim (fun hp=>.inl (imp hp)) Or.inr)
    | loop => exact ⟨imp h.1,h.2⟩
    | _ => exact h

inductive StateGood : State Nat Nat → Prop
 | blocked : StateGood .blocked
 | run {G : Ctx} {x : V} {k : List I} (hx : Typed G (retCredit k) x) (hk : Stack G k)
     (hp : LoopProtected (Barrier 0 x) k) : StateGood (.run x k)
 | buildPending {G : Ctx} {x : V} {p : Nat} {l : List V} {k : List I}
     (hl : ∀ y∈l,Full G y) (hk : Stack G k) (hp : LoopProtected False k) :
     StateGood (.run x (.build p l::k))
 | call {G : Ctx} {x f : V} {k : List I} (c : Nat) (hx : Full G x)
     (hf : Typed G c f) (cp : 0<c) (cl : callCredit k≤c)
     (arg : c<5→Barrier (c-1) x) (dot : DotReady x f) (hk : Stack G k)
     (hp : LoopProtected (Barrier 1 f) k) : StateGood (.run x (.call f::k))
 | openTop {G : Ctx} {x : V} {k : List I} (X : RoleCode)
     (hx : Typed G (callCredit k) x) (hk : Stack (X::G) k)
     (hp : LoopProtected (Barrier 1 x) k) : StateGood (.run x (.opening::k))
 | askFirst {f : V} {k : List I} (n : Nat) (hf : GateReady f) (hk : Stack outside k)
     (hp : LoopProtected False k) :
     StateGood (.run (wrap 4 (.num n true)) (.call (wrap 4 f)::.observe::k))
 | askSecond {f : V} {k : List I} (n : Nat) (hf : GateReady f) (hk : Stack outside k)
     (hp : LoopProtected False k) :
     StateGood (.run (.guard 3 (.shift 0) true (wrap 4 (.num n true)))
       (.call f::.transport 3 (.shift 0) false::.observe::k))

theorem normal {G : Ctx} {x : V} {k : List I} (hx : Full G x) (hk : Stack G k)
    (hp : LoopProtected (Barrier 0 x) k) : StateGood (.run x k) :=
  .run (weaken hx (retLe k)) hk hp

theorem normalFree {G : Ctx} {x : V} {k : List I} (hx : Full G x) (hk : Stack G k)
    (hp : LoopProtected False k) : StateGood (.run x k) :=
  normal hx hk (loopMono k hp False.elim)

theorem pickGood {G : Ctx} {l : List V} (hl : ∀ y∈l,Full G y) (i : Nat) (k : List I)
    (hk : Stack G k) (hp : LoopProtected False k) : StateGood (pick l i k) := by
  unfold pick
  cases e:l[i]? with
  | none => exact .blocked
  | some y => exact normalFree (hl y (List.mem_of_getElem? e)) hk hp

theorem hitGood {T G D : Ctx} {z : Nat} (p : Scope T z G D) (r : Bool)
    (x : V) (k : List I) (hx : Full (side r G D) x) (hk : Stack (side r D G) k) (hp : LoopProtected False k) :
    StateGood (hit 4 z r 0 x k) := by
  cases r
  · simp only [hit,side,Bool.false_eq_true,ite_false,ne_eq,not_true_eq_false,Bool.false_and]
    change Full G x at hx
    change Stack D k at hk
    cases e:atom (wrap 4 x) with
    | none => exact .blocked
    | some y =>
      obtain ⟨b,i,u⟩:=y
      obtain ⟨rfl,hp'⟩:=atomTyped (goodWrap hx) b i u e
      by_cases hi:i=z
      · subst i
        rw [p.atPivot] at hp'
        change Full T u at hp'
        cases he:saved u
        · simp [he]; exact .blocked
        · simp [he]; exact normalFree (goodGuard (by decide) p.insert hp') hk hp
      · simp [hi]; exact .blocked
  · simp only [hit,side,ne_eq,not_true_eq_false,Bool.false_and,ite_false]
    exact normalFree (goodWrap (.tagBox _ _ _ _ p.atPivot (goodGuard (by decide) p.insert.flip hx))) hk hp

theorem decideHitZero (w a c : Nat) (h : (clock 0 4).decide w a=.hit c) : c=0 := by
  cases w <;> cases a
  · contradiction
  · simp [clock] at h; simpa [Nat.mod_one] using h.symm
  · contradiction
  · rename_i w a
    cases a
    · contradiction
    · rename_i a
      cases a
      · contradiction
      · simp [clock] at h; simpa [Nat.mod_one] using h.symm

theorem wireGood {T G D : Ctx} {z : Nat} (p : Scope T z G D) (w a : Nat) (r : Bool)
    (x : V) (k : List I) (hx : Full (side r G D) x) (hk : Stack (side r D G) k) (hp : LoopProtected False k) :
    StateGood (step (clock 0 4) x k a (.wire w z r)) := by
  simp only [step]
  rcases menu 0 4 w a with e|⟨c,e⟩|⟨n,rfl,e⟩
  · rw [e]
    cases r
    · exact normalFree (goodGuard (by decide) p.blank.flip hx) hk hp
    · exact normalFree (goodGuard (by decide) p.blank hx) hk hp
  · rw [e]; have ec:=decideHitZero w a c e; subst c
    exact hitGood p r x k hx hk hp
  · rcases e with e|e <;> rw [e]
    · exact normalFree (goodWrap (.arr _ p hx)) hk hp
    · exact normalFree (goodWrap (.pair _ p hx)) hk hp

theorem callStep {G : Ctx} (x f : V) (k : List I) (a c : Nat)
    (hx : Full G x) (hf : Typed G c f) (cp : 0<c) (cl : callCredit k≤c)
    (arg : c<5→Barrier (c-1) x) (dot : DotReady x f)
    (hk : Stack G k) (hp : LoopProtected (Barrier 1 f) k) :
    StateGood (step (clock 0 4) x k a (.call f)) := by
  cases hf with
  | dot =>
    obtain ⟨h,m,r,y,rfl,hh⟩:=dot rfl
    exact normalFree (goodWrap (.tagGate _ _ _ rfl hh hx)) hk hp
  | clos G _ hl =>
    exact .buildPending (by intro y hy; rcases List.mem_cons.mp hy with rfl|hy; exact hx; exact hl _ hy) hk hp
  | @arr T G D c u v z r f p hf =>
    cases r
    · exact normalFree hx (.wire (r:=true) p (.call (goodWrap hf) (by intro e; cases e) (.wire (r:=false) p hk))) hp
    · exact normalFree hx (.wire (r:=false) p (.call (goodWrap hf) (by intro e; cases e) (.wire (r:=true) p hk))) hp
  | @guard G D c h m r f hh hc hf =>
    cases h with
    | zero => exact .blocked
    | succ h =>
      apply StateGood.call (min c (h+1)) (goodGuard (by omega) hc.flip hx) hf
      · omega
      · simp [callCredit]; omega
      · intro _
        by_cases e : c≤h+1
        · exact .inr (by simpa [Nat.min_eq_left e] using arg (by omega))
        · exact .inl (by omega)
      · intro _; exact ⟨h,m,!r,x,rfl,by omega⟩
      · exact .transport (by omega) hc hk
      · apply loopMono k hp
        intro e
        exact e.elim (fun e=>.inr (by omega)) Or.inl
  | numTrue c n hc =>
    have hr : retCredit k≤1 := retSmall k 1 (by decide) (by omega)
    refine StateGood.run ?_ hk ?_
    · apply Typed.guard _ (by decide) (shiftCompat 0 fun _=>rfl)
      exact .iter _ _ _ (by omega) (.inr rfl) hx (barrierMono x (arg (by omega)) (by omega))
    · exact loopMono k hp False.elim
  | numFalse G c n hc =>
    have hr : retCredit k≤0 := retSmall k 0 (by decide) (by omega)
    refine StateGood.run ?_ hk ?_
    · apply Typed.guard _ (by decide) (shiftCompat 0 fun _=>rfl)
      exact .iter _ _ _ (by omega) (.inl (by omega)) hx (barrierMono x (arg (by omega)) (by omega))
    · exact loopMono k hp False.elim
  | iter G c n hc home hf hb =>
    have he : G=outside := home.resolve_left (by omega)
    subst G
    exact normal hx (.loop hf hb hk) ⟨barrierMono x (arg (by omega)) (by omega),hp⟩
  | _ => exact .blocked

theorem openStep {G : Ctx} (X : RoleCode) (x : V) (k : List I) (a : Nat)
    (hx : Typed G (callCredit k) x) (hk : Stack (X::G) k) (hp : LoopProtected (Barrier 1 x) k) :
    StateGood (step (clock 0 4) x k a .opening) := by
  cases hx with
  | @clos G c p l hl =>
    apply StateGood.buildPending _ hk hp
    intro y hy
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hy
    exact goodGuard (by decide) (shiftCompat 1 fun _=>rfl) (hl _ hz)
  | @pair T G D c u z r f p hf =>
    cases r
    · exact normalFree (goodWrap hf) (.opening X (.wire (r:=false) (p.ext X) hk)) hp
    · exact normalFree (goodWrap hf) (.opening X (.wire (r:=true) (p.ext X) hk)) hp
  | @guard G D c h m r f hh hc hf =>
    cases h with
    | zero => exact .blocked
    | succ h =>
      refine StateGood.openTop X ?_ (.transport (by omega) (hc.lift X) hk) ?_
      · simpa only [callCredit,Nat.min_comm] using hf
      · apply loopMono k hp
        intro e; exact e.elim (fun e=>.inr (by omega)) Or.inl
  | numTrue c n hc =>
    have hr : retCredit k≤1 := retSmall k 1 (by decide) hc
    refine StateGood.run ?_ hk ?_
    · apply Typed.guard _ (by decide) (shiftCompat 0 fun _=>rfl)
      exact .numFalse _ _ _ (by omega)
    · exact loopMono k hp False.elim
  | _ => exact .blocked

theorem buildStep {G : Ctx} (p : Nat) (x : V) (l : List V) (k : List I) (a : Nat)
    (hl : ∀ y∈l,Full G y) (hk : Stack G k) (hp : LoopProtected False k) :
    StateGood (step (clock 0 4) x k a (.build p l)) := by
  cases p with
  | zero => exact pickGood hl _ _ hk hp
  | succ p =>
    simp only [step,clock]
    rcases show a%5=0 ∨ a%5=1 ∨ a%5=2 ∨ a%5=3 ∨ a%5=4 by omega with e|e|e|e|e <;> rw [e]
    · exact pickGood hl _ _ hk hp
    · exact normalFree (goodWrap (.clos _ _ hl)) hk hp
    · exact .buildPending hl (.second hl hk) hp
    · exact .buildPending hl (.unseal (.safe G) (.wire (r:=false) (Scope.base (T:=G)) hk)) hp
    · exact .buildPending hl (.unseal (row G 0) (.transport (by decide) (replayCompat G).flip hk)) (loopMono k hp (fun h=>.inl h))

theorem normalStep {G : Ctx} (x : V) (k : List I) (o : I) (a : Nat)
    (hx : Typed G (retCredit (o::k)) x) (hk : Stack G (o::k))
    (hp : LoopProtected (Barrier 0 x) (o::k)) :
    StateGood (step (clock 0 4) x k a o) := by
  cases hk with
  | build hl hk => exact buildStep _ _ _ _ _ hl hk hp
  | second hl hk => exact .buildPending hl (.call (goodWrap hx) (by intro e; cases e) hk) hp
  | call hf nd hk => exact callStep _ _ _ _ 5 hx hf (by decide) (callLe _) (fun e=>False.elim (by omega)) (fun e=>False.elim (nd e)) hk (loopMono _ hp False.elim)
  | opening X hk => exact openStep X x k a (weaken hx (callLe k)) hk (loopMono k hp False.elim)
  | «unseal» X hk => exact normalFree (goodWrap hx) (.opening X hk) hp
  | transport hh hc hk =>
    refine StateGood.run ?_ hk ?_
    · apply Typed.guard _ hh hc
      simpa only [retCredit,Nat.min_comm] using hx
    · apply loopMono k hp
      intro e; exact e.elim Or.inr (fun he=>.inl (by omega))
  | wire p hk => exact wireGood p _ _ _ _ _ hx hk hp
  | @loop n f k hf hb hk =>
    cases n with
    | zero => exact normal hx hk (loopMono k hp.2 False.elim)
    | succ n =>
      apply StateGood.call 5 hx (goodWrap hf) (by decide) (callLe _)
      · intro e; omega
      · intro e; cases e
      · exact .loop hf hb hk
      · exact ⟨.inr hb,hp.2⟩
  | observe hk =>
    simp only [step,clock]
    cases e:atom (wrap 4 x) with
    | none=>exact .blocked
    | some v =>
      obtain ⟨b,i,u⟩:=v
      obtain ⟨rfl,rfl,hq⟩:=outsideAtom (goodWrap hx) b i u e
      rcases hq with rfl|⟨f,rfl,hf⟩
      · exact normalFree hx (.nil _) trivial
      · exact normalFree hx (.ask hf hk) hp
  | ask hf hk => exact .askFirst a hf hk hp

theorem guardInvert {D : Ctx} {c h : Nat} {m : Link} {r : Bool} {x : V}
    (hx : Typed D c (.guard h m r x)) :
    ∃ G, Compat G D m r ∧ Typed G (min c h) x := by
  cases hx with
  | guard _ _ hc hf => exact ⟨_,hc,hf⟩

theorem stepGood (x : V) (k : List I) (o : I) (a : Nat)
    (hs : StateGood (.run x (o::k))) : StateGood (step (clock 0 4) x k a o) := by
  cases hs with
  | run hx hk hp => exact normalStep _ _ _ _ hx hk hp
  | buildPending hl hk hp => exact buildStep _ _ _ _ _ hl hk hp
  | call c hx hf cp cl arg hdot hk hp => exact callStep _ _ _ _ c hx hf cp cl arg hdot hk hp
  | openTop X hx hk hp => exact openStep X _ _ _ hx hk hp
  | askFirst n hf hk hp => exact .askSecond n hf hk hp
  | askSecond n hf hk hp =>
    obtain ⟨h,m,r,y,rfl,hh,hf⟩:=hf
    cases h with
    | zero => exact .blocked
    | succ h =>
      obtain ⟨G,hc,hy⟩:=guardInvert hf
      apply StateGood.call (h+1)
      · apply Typed.guard _ (by omega) hc.flip
        apply Typed.guard _ (by decide) ((shiftCompat 0 fun _=>rfl).flip)
        apply Typed.guard _ (by decide) (shiftCompat 0 fun _=>rfl)
        exact .numTrue _ _ (by omega)
      · simpa [Nat.min_eq_right (by omega : h+1≤5)] using hy
      · omega
      · simp [callCredit]; omega
      · intro _; exact .inl (by omega)
      · intro _; exact ⟨h,m,!r,_,rfl,by omega⟩
      · exact .transport (by omega) hc (.transport (by decide) (shiftCompat 0 fun _=>rfl) (.observe hk))
      · exact hp

inductive Reach : State Nat Nat → State Nat Nat → Prop
 | refl (s) : Reach s s
 | next {s t : State Nat Nat} {x : V} {k : List I} {o : I}
     (p : Reach s (.run x (o::k))) (a : Nat)
     (e : step (clock 0 4) x k a o=t) : Reach s t

theorem Reach.good {s t : State Nat Nat} (p : Reach s t) (h : StateGood s) : StateGood t := by
  induction p with
  | refl => exact h
  | next p a e ih => exact e ▸ stepGood _ _ _ _ ih

theorem launchGood (p : Nat) :
    StateGood (step (clock 0 4) .dot [] p .launch) := by
  apply StateGood.buildPending
  · intro y hy
    obtain rfl:=List.mem_singleton.mp hy
    exact goodWrap (.dot _)
  · exact .observe (.nil _)
  · trivial

theorem loopOutside {p n : Nat} {x f : V} {k : List I}
    (h : Reach (step (clock 0 4) .dot [] p .launch) (.run x (.loop n f::k))) :
    Full outside x ∧ Full outside f := by
  have hg := h.good (launchGood p)
  cases hg with
  | run hx hk hp => cases hk with
    | loop hf hb hk => exact ⟨hx,hf⟩

theorem loopBarriers {p n : Nat} {x f : V} {k : List I}
    (h : Reach (step (clock 0 4) .dot [] p .launch) (.run x (.loop n f::k))) :
    Barrier 0 x ∧ Barrier 1 f := by
  have hg := h.good (launchGood p)
  cases hg with
  | run hx hk hp => cases hk with
    | loop hf hb hk => exact ⟨hp.1,hb⟩

theorem outsideHitBlocked {x : V} (hx : Full outside x) (z c : Nat) (k : List I) :
    hit 4 z false c x k=.blocked := by
  unfold hit
  split
  · rfl
  · simp only [Bool.false_eq_true,ite_false]
    cases e:atom (wrap 4 x) with
    | none => rfl
    | some y =>
      obtain ⟨b,i,u⟩:=y
      obtain ⟨rfl,rfl,hp⟩:=outsideAtom (goodWrap hx) b i u e
      simp [outsidePayloadUnsaved hp]

#print axioms stepGood
#print axioms loopOutside
#print axioms loopBarriers
#print axioms outsideHitBlocked
end Aperture.Graded.RoleContext

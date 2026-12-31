import ArrowFloorUpper.PhysicalCPS
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
namespace Aperture.Graded.ArrowFloor.Infinitary
open Aperture.InfinitaryTyped
open Aperture.Tree

theorem AtTree.askIrrel {d:Nat}{v w f:V}{k:List I}{t:Tree Nat}
    (h:AtTree d (.run v (.ask f::k)) t):
    AtTree d (.run w (.ask f::k)) t:=by
  cases h with
  | node h=>exact .node h

theorem AtTree.doneIrrel {d:Nat}{v w:V}{t:Tree Nat}
    (h:AtTree d (.run v []) t):AtTree d (.run w []) t:=by cases h;exact .done w

theorem AtTree.observeCongr {d:Nat}{v w:V}{k:List I}{t:Tree Nat}
    (he:atom v=atom w)(ht:AtTree d (.run v (.observe::k)) t):
    AtTree d (.run w (.observe::k)) t:=by
  cases ht with
  | node hs=>
    apply AtTree.node
    intro a
    have z:=hs a
    simp only [step,show (arrowClock d).d=d from rfl,wrap,atomIdentity] at z ⊢
    rw [←he]
    cases e:atom v with
    | none=>rw [e] at z;exact z
    | some p=>
      obtain ⟨c,i,u⟩:=p
      rw [e] at z
      cases c <;> cases i <;> try exact z
      cases u <;> try exact z
      · exact AtTree.doneIrrel z
      · exact AtTree.askIrrel z

theorem groundOnlyGround (h:Nat)(g:Tree Nat):ground (groundOnly h g)=g:=by cases h <;>rfl

theorem castGround (h s t:Nat)(v:View s):ground (castView h s t v)=ground v:=by
  cases h <;> cases s <;> cases t <;>rfl

theorem groundOnlyRel {d:Nat}{v:V}{g:Tree Nat}(h:Nat)(r:groundRel d v g)
    (block:∀ x k a,step (arrowClock d) x k a (.call v)=.blocked):
    Views d h v (groundOnly h g):=by
  cases h with
  | zero=>exact r
  | succ h=>
    refine ⟨r,?_⟩
    intro x p _ k c _
    exact AtTree.tick (block x k) AtTree.blocked

theorem guardViews {d:Nat}{h s t:Nat}{v:V}{q:View s}
    (hs:h≤s)(ht:h≤t)(r:Bool)(p:Views d s v q):
    Views d t (.guard h (.shift 0) r v) (castView h s t q):=by
  induction h generalizing s t v r with
  | zero=>
    apply groundOnlyRel
    · intro k
      exact AtTree.observeCongr (atomIdentity 0 r v).symm (p.observe k)
    · intro x k a;rfl
  | succ h ih=>
    cases s with
    | zero=>omega
    | succ s=>
      cases t with
      | zero=>omega
      | succ t=>
        refine ⟨?_,?_⟩
        · intro k
          exact AtTree.observeCongr (atomIdentity (h+1) r v).symm (p.observe k)
        · intro x u hx k c after
          apply AtTree.tick (s:=.run (.guard h (.shift 0) (!r) x) (.call v::.transport h (.shift 0) r::k))
          · intro a;rfl
          · apply p.2 _ _ (ih (by omega) (by omega) (!r) hx) _ _
            intro y w hw
            apply AtTree.tick (s:=.run (.guard h (.shift 0) r y) k)
            · intro a;rfl
            · exact after _ _ (ih (by omega) (by omega) r hw)

theorem installViews {d:Nat}{v:V}{q:View (d+1)}(h:Views d (d+1) v q):
    Views d d (wrap d v) (install d q):=guardViews (by omega) (by omega) false h

theorem inspectViews {d:Nat}{v:V}{q:View d}(h:Views d d v q):
    Views d (d+1) (wrap d v) (inspect d q):=guardViews (by omega) (by omega) false h

theorem noAtomGround {d:Nat}{v:V}(h:atom v=none):groundRel d v dead:=by
  intro k
  apply AtTree.tick (s:=.blocked)
  · intro a;simp [step,show (arrowClock d).d=d from rfl,wrap,atomIdentity,h]
  · exact .blocked

theorem dotGround (d:Nat):groundRel d .dot dead:=by
  intro k
  apply AtTree.tick (s:=.run .dot [])
  · intro a;simp [step,show (arrowClock d).d=d from rfl,wrap,atomIdentity,atom]
  · exact .done _

def Pool (d:Nat)(l:List V)(p:List (View d)):Prop:=List.Forall₂ (Views d d) l p

theorem Pool.len {d:Nat}{l:List V}{p:List (View d)}(h:Pool d l p):l.length=p.length:=
  List.Forall₂.length_eq h

theorem Pool.lookup {d:Nat}{l:List V}{p:List (View d)}(h:Pool d l p)(i:Nat):
    match l[i]?,p[i]? with
    | some v,some q=>Views d d v q
    | none,none=>True
    | _,_=>False:=by
  induction h generalizing i with
  | nil=>simp
  | cons h e ih=>cases i with
                  | zero=>exact h
                  | succ i=>exact ih i

theorem pickTree {d:Nat}{l:List V}{p:List (View d)}(h:Pool d l p)(i:Nat){k:List I}{c:K d}
    (after:∀ y q,Views d d y q→AtTree d (.run y k) (c q)):
    AtTree d (pick l i k) (match p[i]? with | none=>.leaf | some x=>c x):=by
  have hq:=h.lookup i
  cases e:l[i]? <;> cases f:p[i]? <;> simp only [e,f] at hq <;> simp only [pick,e,f]
  · exact .blocked
  · exact after _ _ hq

theorem builds {d:Nat}(n:Nat){l:List V}{p:List (View d)}(h:Pool d l p)(x:V)(k:List I)(c:K d)
    (after:∀ y q,Views d d y q→AtTree d (.run y k) (c q)):
    AtTree d (.run x (.build n l::k)) (build d n p c):=by
  induction n generalizing l p x k c with
  | zero=>
    apply AtTree.node
    intro a
    change AtTree d (pick l (a%l.length) k) _
    rw [h.len]
    exact pickTree h _ after
  | succ n ih=>
    apply AtTree.node
    intro a
    have z : a%5=0∨a%5=1∨a%5=2∨3≤a%5:=by omega
    rcases z with e|e|e|e
    · simp [step,arrowClock,clock,e]
      rw [h.len]
      exact pickTree h _ after
    · simp [step,arrowClock,clock,e]
      apply after
      apply installViews
      refine ⟨noAtomGround rfl,?_⟩
      intro x q hx j f fin
      apply AtTree.tick (s:=.run x (.build n (x::l)::j))
      · intro a;rfl
      · exact ih (List.Forall₂.cons hx h) x j f fin
    · simp [step,arrowClock,clock,e]
      apply ih h x (.second n l::k) _
      intro f q hf
      apply AtTree.tick (s:=.run f (.build n l::.call (wrap d f)::k))
      · intro a;rfl
      · apply ih h f _ _
        intro y u hy
        exact (inspectViews hf).2 y u hy k c after
    · simp [step,arrowClock,clock,e]
      have q : a%5≠0∧a%5≠1∧a%5≠2 := by omega
      simp [q,pick,List.getElem?_eq_none_iff]
      exact .blocked

theorem loops {d:Nat}(n:Nat){f x:V}{q u:View d}(hf:Views d d f q)(hx:Views d d x u)
    (k:List I)(c:K d)(after:∀ y r,Views d d y r→AtTree d (.run y k) (c r)):
    AtTree d (.run x (.loop n f::k)) (loop d n q u c):=by
  induction n generalizing x u with
  | zero=>exact AtTree.tick (fun _=>rfl) (after x u hx)
  | succ n ih=>
    apply AtTree.tick (s:=.run x (.call (wrap d f)::.loop n f::k))
    · intro a;rfl
    · exact (inspectViews hf).2 x u hx _ _ (fun y r hy=>ih hy)

theorem numeralViews (d n:Nat):Views d d (wrap d (.num n true)) (numeral d n):=by
  apply installViews
  refine ⟨noAtomGround rfl,?_⟩
  intro f q hf k c after
  apply AtTree.tick (s:=.run (wrap d (.iter n f)) k)
  · intro a;rfl
  · apply after
    apply installViews
    refine ⟨noAtomGround rfl,?_⟩
    intro x u hx j b fin
    apply AtTree.tick (s:=.run x (.loop n f::j))
    · intro a;rfl
    · exact loops n hf hx _ _ fin

theorem tagViews {d:Nat}{f:V}{q:View d}(h:Views d d f q):
    Views d d (wrap d (.tag 0 0 (.gate f))) (tagView d q):=by
  apply installViews
  apply groundOnlyRel
  · intro k
    apply AtTree.tick (s:=.run (.tag 0 0 (.gate f)) (.ask f::k))
    · intro a;simp [step,show (arrowClock d).d=d from rfl,wrap,atomIdentity,atom]
    · apply AtTree.node
      intro n
      exact (inspectViews h).2 _ _ (numeralViews d n) _ _ (fun y _ hy=>hy.observe k)
  · intro x k a;rfl

theorem dotViews (d:Nat):Views d d (wrap d .dot) (dot d):=by
  apply installViews
  refine ⟨dotGround d,?_⟩
  intro f p hf k c after
  exact AtTree.tick (fun _=>rfl) (after _ _ (tagViews hf))

theorem initialExact (d:Nat):AtTree d Graded.start (initialTree d):=by
  apply AtTree.node
  intro n
  exact builds n (List.Forall₂.cons (dotViews d) .nil) .dot [.observe] ground
    (fun y q h=>h.observe [])

theorem capFullExact (d:Nat):cap d true=initialTree d:=by
  have e:=(initialExact d).exact (accessible (stopsFrom (clockStops 0 d)))
  exact e.symm

#print axioms capFullExact
end Aperture.Graded.ArrowFloor.Infinitary

import InfinitaryTyped.Syntax
import GradedClocks.ArrowFloor.Invariant
import GradedClocks.ArrowFloor.Semantics
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 4000000
namespace Aperture.Graded.ArrowFloor.Infinitary
open Aperture.InfinitaryTyped
open Aperture.Tree

abbrev V:=Box Nat Nat
abbrev I:=Op Nat Nat
abbrev S:=State Nat Nat

@[reducible] def viewTy:Nat→Ty
 | 0=>.o
 | h+1=>.prod .o (.arr (viewTy h) (.arr (.arr (viewTy h) .o) .o))
abbrev View (h:Nat):Type:=Aperture.InfinitaryTyped.Denote (viewTy h)
abbrev K (h:Nat):Type:=View h→Tree Nat
abbrev Action (h:Nat):Type:=View h→K h→Tree Nat

def ground {h:Nat}:View h→Tree Nat:=
  match h with
  | 0=>id
  | _+1=>Prod.fst

def call {h:Nat}(v:View (h+1)):Action h:=v.2

def tick (t:Tree Nat):Tree Nat:=.node (fun _=>t)
def dead:Tree Nat:=tick .leaf

def groundOnly (h:Nat)(g:Tree Nat):View h:=
  match h with
  | 0=>g
  | _+1=>(g,fun _ _=>dead)

def castView : (h s t:Nat)→View s→View t
 | 0,_s,t,v=>groundOnly t (ground v)
 | h+1,s+1,t+1,v=>(ground v,fun x k=>tick
    (call v (castView h t s x) (fun y=>tick (k (castView h s t y)))))
 | _+1,0,t,v=>groundOnly t (ground v)
 | _+1,_s+1,0,v=>ground v

def install (d:Nat):View (d+1)→View d:=castView d (d+1) d
def inspect (d:Nat):View d→View (d+1):=castView d d (d+1)

def build (d:Nat):Nat→List (View d)→K d→Tree Nat
 | 0,l,k=>.node fun a=>match l[a%l.length]? with
   | none=>.leaf
   | some x=>k x
 | n+1,l,k=>.node fun a=>match a%5 with
   | 0=>match l[a/5%l.length]? with
     | none=>.leaf
     | some x=>k x
   | 1=>k (install d (dead,fun x j=>tick (build d n (x::l) j)))
   | 2=>build d n l (fun f=>tick (build d n l (fun x=>call (inspect d f) x k)))
   | _=>.leaf

def loop (d:Nat):Nat→View d→View d→K d→Tree Nat
 | 0,_,x,k=>tick (k x)
 | n+1,f,x,k=>tick (call (inspect d f) x (fun y=>loop d n f y k))

def numeral (d n:Nat):View d:=
  install d (dead,fun f k=>tick (k (install d (dead,fun x j=>tick (loop d n f x j)))))

def tagView (d:Nat)(f:View d):View d:=
  install d (groundOnly (d+1) (tick (.node fun n=>call (inspect d f) (numeral d n) ground)))

def dot (d:Nat):View d:=
  install d (dead,fun f k=>tick (k (tagView d f)))

def initialTree (d:Nat):Tree Nat:=.node fun n=>build d n [dot d] ground

inductive AtTree (d:Nat):S→Tree Nat→Prop where
 | blocked:AtTree d .blocked .leaf
 | done (x:V):AtTree d (.run x []) .leaf
 | node {x:V}{k:List I}{op:I}{f:Nat→Tree Nat}:
    (∀ a,AtTree d (step (arrowClock d) x k a op) (f a))→
    AtTree d (.run x (op::k)) (.node f)

theorem AtTree.tick {d:Nat}{x:V}{op:I}{k:List I}{s:S}{t:Tree Nat}
    (h:∀ a,step (arrowClock d) x k a op=s)(ht:AtTree d s t):
    AtTree d (.run x (op::k)) (tick t):=.node (fun a=>(h a).symm ▸ ht)

theorem AtTree.exact {d:Nat}{s:S}{t:Tree Nat}(h:AtTree d s t)(a:Acc (Edge (arrowClock d)) s):
    t=branch (fun _=>true) s a:=by
  induction h with
  | blocked=>cases a;rfl
  | done x=>cases a;rfl
  | @node x k op f h ih=>
    rw [unfoldBranch]
    congr 1
    funext i
    apply ih

def Views (d:Nat): (h:Nat)→V→View h→Prop
 | 0,v,q=>∀ k,AtTree d (.run v (.observe::k)) q
 | h+1,v,q=>(∀ k,AtTree d (.run v (.observe::k)) (ground q)) ∧
    ∀ x p,Views d h x p→∀ k (c:K h),
      (∀ y r,Views d h y r→AtTree d (.run y k) (c r))→
      AtTree d (.run x (.call v::k)) (call q p c)

theorem Views.observe {d h:Nat}{v:V}{q:View h}(r:Views d h v q)(k:List I):
    AtTree d (.run v (.observe::k)) (ground q):=by
  cases h with
  | zero=>exact r k
  | succ h=>exact r.1 k

def groundRel (d:Nat)(v:V)(t:Tree Nat):Prop:=∀ k,AtTree d (.run v (.observe::k)) t

#print axioms AtTree.exact
end Aperture.Graded.ArrowFloor.Infinitary

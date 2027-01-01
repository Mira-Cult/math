import ArithmeticCPS
import ApertureReader
set_option autoImplicit false
set_option warningAsError true
set_option maxHeartbeats 6000000
namespace SelectedArithmetic
open Aperture Aperture.Tree
open Aperture.Pure.Oracle (Data Dialogue Has Eval Job join result)
open Aperture.InfinitaryTyped
abbrev Tree := Aperture.Tree Nat

def replay (e : Nat→Nat→Nat) : Dialogue→List Nat→(Data→List Nat→Tree)→Tree
 | .leaf x,p,k=>k x p
 | .read i f,p,k=>Cache.fill e (i+1-p.length) p (fun q=>replay e (f (Cache.lookup q i)) q k)

theorem fillCong (e : Nat→Nat→Nat)(n:Nat)(p:List Nat){k h:List Nat→Tree}
 (eq:∀ q,k q=h q):Cache.fill e n p k=Cache.fill e n p h := by
 induction n generalizing p with
 | zero=>exact eq p
 | succ n ih=>simp only [Cache.fill]; congr 1;funext y;split <;> simp_all

theorem replayJoin (e : Nat→Nat→Nat)(t:Dialogue)(p:List Nat)(f:Data→Dialogue)(k:Data→List Nat→Tree):
 replay e (Aperture.Pure.Oracle.join t f) p k = replay e t p (fun x q=>replay e (f x) q k) := by
 induction t generalizing p with
 | leaf=>rfl
 | read i h ih=>
   simp only [Aperture.Pure.Oracle.join,replay]
   apply fillCong
   intro q
   exact ih _ q

theorem replayBound {e : Nat→Nat→Nat}{t:Dialogue}{k h:Data→List Nat→Tree}
 (p:List Nat)(b:∀ x,Has x t→∀ q,k x q≼h x q):
 replay e t p k≼replay e t p h := by
 induction t generalizing p with
 | leaf x=>exact b x .here p
 | read i f ih=>
   simp only [replay]
   generalize n : i+1-p.length = n
   clear n
   induction n generalizing p with
   | zero=>exact ih _ _ (fun x hx=>b x (.next hx))
   | succ n nh=>
     simp only [Cache.fill]
     intro y
     refine ⟨y,?_⟩
     dsimp only; split
     · exact nh _
     · trivial

def waitTree : Nat→Tree→Tree
 | 0,t=>t
 | n+1,t=>.node fun _=>waitTree n t

theorem fillBound {e : Nat→Nat→Nat}{k:List Nat→Tree}{t:Tree}
 (n:Nat)(p:List Nat)(h:∀ q,k q≼t):
 Cache.fill e n p k≼waitTree n t := by
 induction n generalizing p with
 | zero=>exact h p
 | succ n ih=>
   simp only [Cache.fill,waitTree]
   intro y; refine ⟨y,?_⟩; dsimp only; split
   · exact ih _
   · trivial

theorem waitEval {Γ:List Ty}(n:Nat)(t:Term Γ .o)(ρ:Env Γ):
 (waitT n t).eval ρ=waitTree n (t.eval ρ) := by
 induction n with
 | zero=>rfl
 | succ n ih=>simp only [waitT,waitTree,Term.eval,ih]

theorem replayChoice {e:Nat→Nat→Nat}{t:Dialogue}{k:Data→List Nat→Tree}
 {f:Nat→Tree}(p:List Nat)(n:Nat)(h:replay e t p k≼f n):
 replay e t p k≼.node f :=
 Tree.trans h (Tree.child f n)

theorem queryReplay (e : Nat→Nat→Nat)(i:Nat)(f:Nat→Dialogue)(p:List Nat)(k:Data→List Nat→Tree) :
 replay e (.read i f) p k = Cache.fill e (i+1-p.length) p
  (fun q=>replay e (f (Cache.lookup q i)) q k):=rfl

theorem replayResult (e : Nat→Nat→Nat)(q:Addressed.Query)(p:List Nat):
 replay e (result q) p (fun x s=>match x with
  | .num m=>Cache.fill e (m+2-s.length) s (fun _=>.leaf)
  | _=>.leaf)=Cache.reader e q p := by
 induction q generalizing p with
 | answer n=>rfl
 | read i f ih=>
   simp only [result,replay,Cache.reader]
   apply fillCong
   intro q
   exact ih _ _

#print axioms replayJoin
#print axioms replayBound
#print axioms replayResult
end SelectedArithmetic

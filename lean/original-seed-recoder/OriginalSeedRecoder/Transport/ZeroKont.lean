import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.ZeroRule

/-! Primitive recursive certificates for both physical continuation stacks.
A stack certificate is zero for the final observation, or one tagged node
whose left child certifies the tails. The wire's public operand is the
private stencil height, not the ambient width. No untyped fallback.
-/

namespace Aperture.PRA.Finite.Expr
open Bridge Code Rows
open Exec (put eqv)
open BoolCode (both either test)
variable {M : Type} [Ops M] [Model M]

/-- The value and environment checks are supplied separately. -/
structure Runtime where
  hold : PR 1
  entries : PR 1
  bodyGate : PR 1
  wireGate : PR 1

def Runtime.holdN (H : Runtime) (γ d x y t c : M) :=
  at1 H.hold (pairN γ (pairN d (pairN x (pairN y (pairN t c)))))
def Runtime.entriesN (H : Runtime) (γ d l m g c : M) :=
  at1 H.entries (pairN γ (pairN d (pairN l (pairN m (pairN g c)))))
def Runtime.Holds (H : Runtime) (γ d x y t c : M) := H.holdN γ d x y t c = O
def Runtime.Entries (H : Runtime) (γ d l m g c : M) := H.entriesN γ d l m g c = O

def Runtime.wellBodyN (H : Runtime) (γ p : M) := at1 H.bodyGate (pairN γ p)
def Runtime.wellWireN (H : Runtime) (γ w : M) := at1 H.wireGate (pairN γ w)
def Runtime.WellBody (H : Runtime) (γ p : M) := H.wellBodyN γ p = O
def Runtime.WellWire (H : Runtime) (γ w : M) := H.wellWireN γ w = O

@[omega_quote] theorem qKontHold (H : Runtime) (g a b c d e : PR 1) (u : M) :
    at1 (H.holdN g a b c d e) u =
      H.holdN (at1 g u) (at1 a u) (at1 b u) (at1 c u) (at1 d u) (at1 e u) := by
  simp only [Runtime.holdN,omega_quote]
@[omega_quote] theorem qKontEntries (H : Runtime) (g a b c d e : PR 1) (u : M) :
    at1 (H.entriesN g a b c d e) u =
      H.entriesN (at1 g u) (at1 a u) (at1 b u) (at1 c u) (at1 d u) (at1 e u) := by
  simp only [Runtime.entriesN,omega_quote]
declare_model_quote qKontPut for put static [n] [x, k] unfolding [put]

namespace Stack

def observe (k j t : M) :=
  both (test k (put 9 Z Z)) (both (test j (put 9 Z Z)) (test t bot))

def after (o a b i : M) :=
  eqv o (lit 2) (opened b i)
    (eqv o (lit 3) (opened b i) (eqv o (lit 4) (opened a i) (eqv o (lit 5) (opened a i) b)))

def shape (n : Nat) (o k j x y : M) :=
  both (test o (lit n)) (both (test k (put n x (tail k))) (test j (put n y (tail j))))

def data (k : M) := G (head k)

def right (K : Channels) (H : Runtime) (γ d k j t o a b i g z : M) :=
  let x := data k
  let y := data j
  let p := F x
  let l := G x
  let m := G y
  let h := F x
  let v := F (G x)
  let r := G (G x)
  either
    (both (shape 2 o k j (pairN p l) (pairN (F p) m))
      (both (test t (arrow a b)) (both (numericN Z i)
        (both (typedN K d Z g p (opened a i) (F z)) (both (H.entriesN γ d l m g (G z)) (H.wellBodyN γ p))))))
    (either
      (both (shape 3 o k j x y)
        (both (test t (opened a i)) (both (numericN Z i) (H.holdN γ d x y (arrow a b) z))))
      (either
        (both (shape 4 o k j Z Z) (both (test t (uni a)) (normalN i)))
        (either
          (both (shape 5 o k j Z Z) (both (test t (uni a)) (normalN i)))
          (either
            (both (shape 6 o k j (pairN h (pairN v r)) (pairN h (pairN v r)))
              (both (BoolCode.le h d) (K.mvN h v r t b)))
            (both (shape 7 o k j (pairN h (pairN v r)) (pairN (F h) (pairN v r)))
              (both (K.wrN d h v r t b) (H.wellWireN γ h)))))))

def atEnd (u : M) :=
  let e := G u
  observe (namesOf e) (typesOf e) (outOf e)
def goDown (u : M) :=
  let e := G u
  let h := head (F u)
  scope (dOf e) (tail (namesOf e)) (tail (typesOf e)) (ticketOf e)
    (after (kOf h) (aOf h) (bOf h) (iOf h))
def finish (K : Channels) (H : Runtime) (u : M) :=
  let e := G (F u)
  let h := head (F (F u))
  both (F (G u)) (right K H (ticketOf e) (dOf e) (namesOf e) (typesOf e) (outOf e)
    (kOf h) (aOf h) (bOf h) (iOf h) (qOf h) (rOf h))
def check (K : Channels) (H : Runtime) : Recursor :=
  ⟨atEnd sym,goDown sym,Z,finish K H sym⟩

declare_model_quote qAfter for after [a, b, c, d]

declare_model_quote qShape for shape static [n] [a, b, c, d, e] unfolding [shape]

@[omega_quote] theorem qRight (K : Channels) (H : Runtime) (γ d k j t o a b i g z : PR 1) (u : M) :
    at1 (right K H γ d k j t o a b i g z) u =
      right K H (at1 γ u) (at1 d u) (at1 k u) (at1 j u) (at1 t u)
        (at1 o u) (at1 a u) (at1 b u) (at1 i u) (at1 g u) (at1 z u) := by
  simp only [right,data,BoolCode.le,Runtime.wellBodyN,Runtime.wellWireN,omega_quote]

end Stack

def kontN (K : Channels) (H : Runtime) (γ d k j t c : M) :=
  (Stack.check K H).go c (scope d k j γ t)
def Kont (K : Channels) (H : Runtime) (γ d k j t c : M) :=
  kontN K H γ d k j t c = O

@[omega_quote] theorem qKont (K : Channels) (H : Runtime) (γ d k j t c : PR 1) (u : M) :
    at1 (kontN K H γ d k j t c) u =
      kontN K H (at1 γ u) (at1 d u) (at1 k u) (at1 j u) (at1 t u) (at1 c u) := by
  simp only [kontN,omega_quote]

namespace Kont
open Stack
variable {K : Channels} {H : Runtime} {γ d k j t a b i g c l m s p x y v r : M}

theorem final : Kont K H γ d k j t Z ↔ k = put 9 Z Z ∧ j = put 9 Z Z ∧ t = bot := by
  rw [Kont,kontN,Recursor.leaf]
  simp only [Stack.check,atEnd,observe,omega_quote,sym,namesOf,typesOf,outOf,scope,
    fstPair,sndPair,BoolCode.both_iff,BoolCode.test_iff]

theorem push {o z e : M} :
    Kont K H γ d k j t (tree (mark o a b i g z) s e) ↔
      Kont K H γ d (tail k) (tail j) (after o a b i) s ∧
        Stack.right K H γ d k j t o a b i g z = O := by
  rw [Kont,kontN,Recursor.fork]
  dsimp only [Stack.check]
  simp only [finish,goDown,omega_quote,sym,kOf,aOf,bOf,iOf,qOf,rOf,dOf,namesOf,typesOf,
    outOf,ticketOf,scope,mark,fstPair,sndPair,tagTree,BoolCode.both_iff]
  rfl

def secondCert (a b i g u w s : M) := tree (mark (lit 2) a b i g (pairN u w)) s Z
def callCert (a b i z s : M) := tree (mark (lit 3) a b i Z z) s Z
def openingCert (a i s : M) := tree (mark (lit 4) a Z i Z Z) s Z
def unsealCert (a i s : M) := tree (mark (lit 5) a Z i Z Z) s Z
def moveCert (b s : M) := tree (mark (lit 6) Z b Z Z Z) s Z
def wireCert (b s : M) := tree (mark (lit 7) Z b Z Z Z) s Z

private theorem shape' (n : Nat) (o k j x y : M) :
    shape n o k j x y = O ↔ o = lit n ∧ k = put n x (tail k) ∧ j = put n y (tail j) := by
  simp only [shape,BoolCode.both_iff,BoolCode.test_iff]

theorem done : Kont K H γ d (put 9 Z Z) (put 9 Z Z) bot Z := final.mpr ⟨rfl,rfl,rfl⟩

theorem second {u w : M} (num : Numeric Z i) (body : Typed K d Z g p (opened a i) u)
    (env : H.Entries γ d l m g w) (wb : H.WellBody γ p) (next : Kont K H γ d k j (opened b i) s) :
    Kont K H γ d (put 2 (pairN p l) k) (put 2 (pairN (F p) m) j)
      (arrow a b) (secondCert a b i g u w s) := by
  apply push.mpr
  constructor
  · simpa (config := { decide := true }) only [after,put,tailCons,Exec.eqvLit,ite_true] using next
  · unfold Stack.right
    dsimp only
    rw [BoolCode.either_iff]
    left
    simp only [BoolCode.both_iff,BoolCode.test_iff,shape',numericN_iff,Stack.data,put,
      headCons,tailCons,fstPair,sndPair]
    exact ⟨⟨trivial,trivial,trivial⟩,trivial,num,body,env,wb⟩

theorem call (num : Numeric Z i) (arg : H.Holds γ d x y (arrow a b) c)
    (next : Kont K H γ d k j (opened b i) s) :
    Kont K H γ d (put 3 x k) (put 3 y j) (opened a i) (callCert a b i c s) := by
  apply push.mpr
  constructor
  · simpa (config := { decide := true }) only [after,put,tailCons,Exec.eqvLit,ite_true,ite_false] using next
  · simp only [Stack.right,BoolCode.either_iff]
    right;left
    simp only [BoolCode.both_iff,BoolCode.test_iff,shape',numericN_iff,Stack.data,put,
      headCons,tailCons,sndPair]
    exact ⟨⟨trivial,trivial,trivial⟩,trivial,num,arg⟩

theorem opening (norm : machine.normal i) (next : Kont K H γ d k j (opened a i) s) :
    Kont K H γ d (put 4 Z k) (put 4 Z j) (uni a) (openingCert a i s) := by
  apply push.mpr
  constructor
  · simpa (config := { decide := true }) only [after,put,tailCons,Exec.eqvLit,ite_true,ite_false] using next
  · simp only [Stack.right,BoolCode.either_iff]
    right;right;left
    simp only [BoolCode.both_iff,BoolCode.test_iff,shape',normalN_iff,put,tailCons]
    exact ⟨⟨trivial,trivial,trivial⟩,trivial,norm⟩

theorem «unseal» (norm : machine.normal i) (next : Kont K H γ d k j (opened a i) s) :
    Kont K H γ d (put 5 Z k) (put 5 Z j) (uni a) (unsealCert a i s) := by
  apply push.mpr
  constructor
  · simpa (config := { decide := true }) only [after,put,tailCons,Exec.eqvLit,ite_true,ite_false] using next
  · simp only [Stack.right,BoolCode.either_iff]
    right;right;right;left
    simp only [BoolCode.both_iff,BoolCode.test_iff,shape',normalN_iff,put,tailCons]
    exact ⟨⟨trivial,trivial,trivial⟩,trivial,norm⟩

theorem transport {h : M} (bound : h ≤ₚ d) (mv : K.Moves h v r a b)
    (next : Kont K H γ d k j b s) :
    Kont K H γ d (put 6 (pairN h (pairN v r)) k)
      (put 6 (pairN h (pairN v r)) j) a (moveCert b s) := by
  apply push.mpr
  constructor
  · simpa (config := { decide := true }) only [after,put,tailCons,Exec.eqvLit,ite_false] using next
  · simp only [Stack.right,BoolCode.either_iff]
    right;right;right;right;left
    simp only [BoolCode.both_iff,BoolCode.le_iff,shape',Stack.data,put,
      headCons,tailCons,fstPair,sndPair]
    exact ⟨⟨trivial,trivial,trivial⟩,bound,mv⟩

theorem wire {w : M} (wr : K.Wires d w v r a b) (ww : H.WellWire γ w)
    (next : Kont K H γ d k j b s) :
    Kont K H γ d (put 7 (pairN w (pairN v r)) k)
      (put 7 (pairN (F w) (pairN v r)) j) a (wireCert b s) := by
  apply push.mpr
  constructor
  · simpa (config := { decide := true }) only [after,put,tailCons,Exec.eqvLit,ite_false] using next
  · simp only [Stack.right,BoolCode.either_iff]
    right;right;right;right;right
    simp only [BoolCode.both_iff,shape',Stack.data,put,headCons,tailCons,fstPair,sndPair]
    exact ⟨⟨trivial,trivial,trivial⟩,wr,ww⟩

/-- Inversion keeps the physical stacks and the actual annotation fields.
Irrelevant fields are not assumed zero, so that the result also applies to
malformed or nonstandard inputs which the checker happens to admit. -/
inductive View (K : Channels) (H : Runtime) (γ d : M) : M → M → M → M → Prop where
  | done : View K H γ d (put 9 Z Z) (put 9 Z Z) bot Z
  | second {a b i g p l m k j z s e : M} :
      Numeric Z i → Typed K d Z g p (opened a i) (F z) → H.Entries γ d l m g (G z) →
      H.WellBody γ p → Kont K H γ d k j (opened b i) s →
      View K H γ d (put 2 (pairN p l) k) (put 2 (pairN (F p) m) j)
        (arrow a b) (tree (mark (lit 2) a b i g z) s e)
  | call {a b i g x y k j z s e : M} :
      Numeric Z i → H.Holds γ d x y (arrow a b) z → Kont K H γ d k j (opened b i) s →
      View K H γ d (put 3 x k) (put 3 y j) (opened a i) (tree (mark (lit 3) a b i g z) s e)
  | opening {a b i g k j z s e : M} :
      machine.normal i → Kont K H γ d k j (opened a i) s →
      View K H γ d (put 4 Z k) (put 4 Z j) (uni a) (tree (mark (lit 4) a b i g z) s e)
  | unseal {a b i g k j z s e : M} :
      machine.normal i → Kont K H γ d k j (opened a i) s →
      View K H γ d (put 5 Z k) (put 5 Z j) (uni a) (tree (mark (lit 5) a b i g z) s e)
  | transport {a b i g h v r k j z s e o : M} :
      h ≤ₚ d → K.Moves h v r a b → Kont K H γ d k j b s →
      View K H γ d (put 6 (pairN h (pairN v r)) k)
        (put 6 (pairN h (pairN v r)) j) a (tree (mark (lit 6) o b i g z) s e)
  | wire {a b i g w v r k j z s e o : M} :
      K.Wires d w v r a b → H.WellWire γ w → Kont K H γ d k j b s →
      View K H γ d (put 7 (pairN w (pairN v r)) k)
        (put 7 (pairN (F w) (pairN v r)) j) a (tree (mark (lit 7) o b i g z) s e)

private theorem viewPush {o z e : M} (h : Kont K H γ d k j t (tree (mark o a b i g z) s e)) :
    View K H γ d k j t (tree (mark o a b i g z) s e) := by
  obtain ⟨next,chk⟩ := push.mp h
  simp only [Stack.right,BoolCode.either_iff,BoolCode.both_iff,shape',BoolCode.test_iff,
    numericN_iff,normalN_iff,BoolCode.le_iff] at chk
  rcases chk with ⟨⟨rfl,hk,hj⟩,rfl,num,body,env,wb⟩ | ⟨⟨rfl,hk,hj⟩,rfl,num,hx⟩ |
    ⟨⟨rfl,hk,hj⟩,rfl,norm⟩ | ⟨⟨rfl,hk,hj⟩,rfl,norm⟩ | ⟨⟨rfl,hk,hj⟩,le,mv⟩ | ⟨⟨rfl,hk,hj⟩,wr,ww⟩
  · simp (config := { decide := true }) only [after,Exec.eqvLit,ite_true] at next
    exact hk.symm ▸ hj.symm ▸ View.second num body env wb next
  · simp (config := { decide := true }) only [after,Exec.eqvLit,ite_true,ite_false] at next
    exact hk.symm ▸ hj.symm ▸ View.call num hx next
  · simp (config := { decide := true }) only [after,Exec.eqvLit,ite_true,ite_false] at next
    exact hk.symm ▸ hj.symm ▸ View.opening norm next
  · simp (config := { decide := true }) only [after,Exec.eqvLit,ite_true,ite_false] at next
    exact hk.symm ▸ hj.symm ▸ View.unseal norm next
  · simp (config := { decide := true }) only [after,Exec.eqvLit,ite_false] at next
    exact hk.symm ▸ hj.symm ▸ View.transport le mv next
  · simp (config := { decide := true }) only [after,Exec.eqvLit,ite_false] at next
    exact hk.symm ▸ hj.symm ▸ View.wire wr ww next

theorem view (h : Kont K H γ d k j t c) : View K H γ d k j t c := by
  rcases splitTree c with rfl | ⟨o,s,e,rfl⟩
  · obtain ⟨rfl,rfl,rfl⟩ := final.mp h
    exact .done
  · rw [← showMark o] at h ⊢
    exact viewPush h

theorem active (h : Kont K H γ d k j t c) : k ≠ Z ∧ j ≠ Z := by
  cases view h <;> exact ⟨Equations.nz _,Equations.nz _⟩

declare_model_quote qKsecondCert for secondCert [a, b, i, g, u, w, s] at r

declare_model_quote qKcallCert for callCert [a, b, i, z, s] at r

declare_model_quote qKopeningCert for openingCert [a, i, s] at r

declare_model_quote qKunsealCert for unsealCert [a, i, s] at r

declare_model_quote qKmoveCert for moveCert [b, s] at r

declare_model_quote qKwireCert for wireCert [b, s] at r

#print axioms view
#print axioms active
#print axioms second
#print axioms wire
end Kont
end Aperture.PRA.Finite.Expr

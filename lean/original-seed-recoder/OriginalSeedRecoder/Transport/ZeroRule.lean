import OriginalSeedRecoder.Transport.ZeroFields

/-! One fixed arithmetic row test. The only named parameters are the
two PR wire tests. There is no function argument at a binder. -/
namespace Aperture.PRA.Finite.Expr
open Bridge Code Rows
open BoolCode (both either lt)
variable {M : Type} [Ops M] [Model M]

def accepts (K : Channels) (d D g p t k a b i q r l z : M) :=
  (either (both (BoolCode.test k (lit 0))
        (both (selectedN d (width g) p (Exec.Action.pick i)) (atSlot i g t)))
    (either (both (BoolCode.test k (lit 1)) (both l
        (both (selectedN d (width g) p (Exec.Action.bind q (F q))) (both (BoolCode.test t (arrow a b)) (both (neatN g) (both (mobileN O a) (both (mobileN O b) (both (lt (height a) d) (lt (height b) d)))))))))
    (either (both (BoolCode.test k (lit 2)) (both l
        (both (selectedN d (width g) p (Exec.Action.bind q (F q))) (both (BoolCode.test t (uni a)) (both (neatN g) (both (movableN g) (both (mobileN O a) (lt (height a) d))))))))
    (either (both (BoolCode.test k (lit 3)) (both l (both z
        (both (selectedN d (width g) p (Exec.Action.feed q (F q) r (F q))) (both (BoolCode.test t (opened b i)) (numericN D i))))))
    (either (both (BoolCode.test k (lit 4)) (both l
        (both (selectedN d (width g) p (Exec.Action.seal q (F q) r d)) (both (normalN i) (K.wrN d r Z Z (opened a i) t)))))
    (either (both (BoolCode.test k (lit 5)) (both l
        (both (selectedN d (width g) p (Exec.Action.replay q (F q))) (both (normalN i) (K.mvN d (Exec.gapAt O) O (opened a i) t)))))
    (either (both (BoolCode.test k (lit 6)) (both l (castN D g a t i))) (both (BoolCode.test k (lit 7)) (atSlot i g bot)))))))))

def Claims (K : Channels) (d D g p t k a b i q r : M) (L R : Prop) :=
  (k = lit 0 ∧ Exec.Select d (width g) p (F p) (Exec.Action.pick i) ∧ At i g t) ∨
  (k = lit 1 ∧ L ∧ Exec.Select d (width g) p (F p) (Exec.Action.bind q (F q)) ∧ t = arrow a b ∧ Neat g ∧ valid a ∧ valid b ∧ height a <ₚ d ∧ height b <ₚ d) ∨
  (k = lit 2 ∧ L ∧ Exec.Select d (width g) p (F p) (Exec.Action.bind q (F q)) ∧ t = uni a ∧ Neat g ∧ Movable g ∧ valid a ∧ height a <ₚ d) ∨
  (k = lit 3 ∧ L ∧ R ∧ Exec.Select d (width g) p (F p) (Exec.Action.feed q (F q) r (F q)) ∧ t = opened b i ∧ Numeric D i) ∨
  (k = lit 4 ∧ L ∧ Exec.Select d (width g) p (F p) (Exec.Action.seal q (F q) r d) ∧ machine.normal i ∧ K.Wires d r Z Z (opened a i) t) ∨
  (k = lit 5 ∧ L ∧ Exec.Select d (width g) p (F p) (Exec.Action.replay q (F q)) ∧ machine.normal i ∧ K.Moves d (Exec.gapAt O) O (opened a i) t) ∨
  (k = lit 6 ∧ L ∧ Cast D g a t i) ∨
  (k = lit 7 ∧ At i g bot)

theorem accepts_iff (K : Channels) (d D g p t k a b i q r l z : M) :
    accepts K d D g p t k a b i q r l z = O ↔ Claims K d D g p t k a b i q r (l = O) (z = O) := by
  simp only [accepts,Claims,BoolCode.both_iff,BoolCode.either_iff,BoolCode.test_iff,
    BoolCode.lt_iff,atSlot_iff,selectedN_iff,neatN_iff,valid,mobile,Movable,numericN_iff,
    normalN_iff,Channels.Moves,Channels.Wires,castN_iff]

@[omega_quote] theorem qMoveK (K : Channels) (a b c d e : PR 1) (u : M) :
    at1 (K.mvN a b c d e) u = K.mvN (at1 a u) (at1 b u) (at1 c u) (at1 d u) (at1 e u) := by
  simp only [Channels.mvN,omega_quote]

@[omega_quote] theorem qWireK (K : Channels) (a b c d e f : PR 1) (u : M) :
    at1 (K.wrN a b c d e f) u =
      K.wrN (at1 a u) (at1 b u) (at1 c u) (at1 d u) (at1 e u) (at1 f u) := by
  simp only [Channels.wrN,omega_quote]

@[omega_quote] theorem qAccept (K : Channels) (d D g p t k a b i q r l z : PR 1) (u : M) :
    at1 (accepts K d D g p t k a b i q r l z) u =
      accepts K (at1 d u) (at1 D u) (at1 g u) (at1 p u) (at1 t u)
        (at1 k u) (at1 a u) (at1 b u) (at1 i u) (at1 q u) (at1 r u) (at1 l u) (at1 z u) := by
  simp only [accepts,omega_quote]

def checkLast (K : Channels) (u : M) :=
  let e := G (F u)
  let h := head (F (F u))
  accepts K (dOf e) (namesOf e) (typesOf e) (ticketOf e) (outOf e)
    (kOf h) (aOf h) (bOf h) (iOf h) (qOf h) (rOf h) (F (G u)) (G (G u))

def staticCheck (K : Channels) : Recursor := ⟨Z,leftEnv sym,rightEnv sym,checkLast K sym⟩
def judged (K : Channels) (e c : M) := (staticCheck K).go c e
def typedN (K : Channels) (d D g p t c : M) := judged K (scope d D g p t) c
def Typed (K : Channels) (d D g p t c : M) := typedN K d D g p t c = O

theorem typeAt (K : Channels) (d D g p t k a b i q r l z : M) :
    Typed K d D g p t (tree (mark k a b i q r) l z) ↔
    Claims K d D g p t k a b i q r
      (judged K (leftField d D g p k a b q) l = O)
      (judged K (rightField d D g a i r) z = O) := by
  rw [Typed,typedN,judged,Recursor.fork]
  dsimp only [staticCheck]
  rw [leftE,rightE]
  simp only [checkLast,omega_quote,sym,fstPair,sndPair,tagTree,
    kOf,aOf,bOf,iOf,qOf,rOf,dOf,namesOf,typesOf,ticketOf,outOf,mark,scope]
  rw [accepts_iff];rfl

theorem noEmpty (K : Channels) (d D g p t : M) : ¬ Typed K d D g p t Z := by
  rw [Typed,typedN,judged,Recursor.leaf]
  simp only [staticCheck,omega_quote]
  exact Ne.symm (Equations.nz _)

@[omega_quote] theorem qZjudged (K : Channels) (e c : PR 1) (u : M) :
    at1 (judged K e c) u = judged K (at1 e u) (at1 c u) := by
  simp only [judged,omega_quote]

@[omega_quote] theorem qZtyped (K : Channels) (d D g p t c : PR 1) (u : M) :
    at1 (typedN K d D g p t c) u =
      typedN K (at1 d u) (at1 D u) (at1 g u) (at1 p u) (at1 t u) (at1 c u) := by
  simp only [typedN,omega_quote]

#print axioms typeAt
end Aperture.PRA.Finite.Expr

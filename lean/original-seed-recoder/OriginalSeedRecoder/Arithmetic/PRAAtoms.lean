import OriginalSeedRecoder.Arithmetic.PRAStart

/-!
A cached tagged value is a colour, a physical age, and a saved payload.
The end marker and the signal gate can also appear as cached payloads,
but neither is a usable atom. A guard acts on age, not on the payload.
-/
namespace Aperture.PRA.Exec
open Bridge

variable {M : Type} [Ops M] [Model M] {x y t u c b i j d h m r z : M}

def Saved (u : M) := tag u ≠ lit 1 ∧ tag u ≠ lit 2
def summary (c z t : M) := consN c (pairN z t)
def tagged (c z t : M) := frame 3 (summary c z t) (summary c z t)
def Atom (x c z t : M) := G x = summary c z t ∧ Saved t
def Linked (m r c i j : M) :=
  linkAt r c m i = S j ∧ (c = Z ∨ linkAt r (P c) m Z = O)

theorem Saved.guard (d m r x : M) : Saved (guardBox d m r x) := by
  simp (config := {decide := true}) only [Saved,guardBox,tag,frame,fstPair,ne_eq,
    litEq,not_false_eq_true,and_self]

theorem Atom.tagged (c z : M) (ok : Saved t) : Atom (Exec.tagged c z t) c z t := by
  refine ⟨?_,ok⟩;rw [Exec.tagged,frame,sndPair]

theorem Atom.unique (h : Atom x c i t) (e : Atom x b j u) : c = b ∧ i = j ∧ t = u := by
  have k := Equations.inj _ _ (h.1.symm.trans e.1)
  exact ⟨(pairEq.mp k).1,pairEq.mp (pairEq.mp k).2⟩

theorem Atom.payload (a : Atom x c i t) : G (tail (G x)) = t := by
  rw [a.1,summary,tailCons,sndPair]

theorem Atom.age (a : Atom x c i t) : F (tail (G x)) = i := by
  rw [a.1,summary,tailCons,fstPair]

theorem Atom.colour (a : Atom x c i t) : head (G x) = c := by
  rw [a.1,summary,headCons]

theorem Atom.notDot : ¬ Atom dot c i t := by
  intro a
  have p := a.payload
  rw [dotEq,frame,sndPair,tailCons,sndPair] at p
  apply a.2.1
  rw [← p,tag,frame,fstPair,fstPair]

theorem Atom.notSignal : ¬ Atom (signal x) c i t := by
  intro a
  have p := a.payload
  simp only [signal,frame,sndPair,tailCons] at p
  apply a.2.2
  rw [← p,tag,fstPair,fstPair]

theorem Atom.guard (a : Atom x c i t) (h : M) (e : Linked m r c i j) :
    Atom (guardBox h m r x) c j t := by
  refine ⟨?_,a.2⟩
  simp only [guardBox,frame,sndPair,summaryAt,a.1,summary,headCons,tailCons,fstPair,e.1,
    predS,condS]
  unfold consN
  rw [condS]
  rcases e.2 with q|q
  · rw [q,condZ]
  · rw [eqvHit _ _ q];rcases casesZS c with p|⟨p,q⟩
    · rw [p,condZ]
    · rw [q,condS]

theorem shiftZero (c i : M) : linkAt Z c (shift Z) i = S i := by
  unfold linkAt shift
  simp only [fstPair,sndPair,large (leZ i),condZ,addZ]

theorem Atom.install (a : Atom x c i t) (d : M) : Atom (protect d x) c i t := by
  rw [protectEq];exact a.guard d ⟨shiftZero _ _,Or.inr (shiftZero _ _)⟩

theorem Atom.receive (a : Atom x c i t) (d k : M) :
    Exec.receive d c x k i = out (guardBox d (pin c i) Z t) k := by
  have f := a.install d
  simp only [Exec.receive,f.1,summary,tailCons,headCons,sndPair,fstPair,eqvHit _ _ rfl,
    keep,eqvMiss _ _ a.2.1,eqvMiss _ _ a.2.2]
  rw [consN,condS];rfl

theorem hitAllowed (d x k r : M) (ok : c = Z ∨ z ≠ Z) :
    hit d c x k z r = cond r (receive d c x k z) (send d c x k z) := by
  unfold hit
  dsimp only
  rcases ok with e|e
  · rw [e,condZ]
  · rw [condNZ e];rcases casesZS c with h|⟨y,h⟩
    · rw [h,condZ]
    · rw [h,condS]

theorem Atom.hit (a : Atom x c i t) (d k : M) (ok : c = Z ∨ i ≠ Z) :
    Exec.hit d c x k i Z = out (guardBox d (pin c i) Z t) k := by
  rw [hitAllowed _ _ _ _ ok,condZ,a.receive]

theorem sendHit (d x k : M) (ok : c = Z ∨ z ≠ Z) :
    hit d c x k z O = out (protect d (tagged c z (guardBox d (pin c z) O x))) k := by
  rw [hitAllowed _ _ _ _ ok,O,condS];rfl

theorem sent (d c z x : M) :
    Atom (protect d (tagged c z (guardBox d (pin c z) O x))) c z
      (guardBox d (pin c z) O x) :=
  (Atom.tagged _ _ (Saved.guard _ _ _ _)).install _

theorem Atom.receiveRule {g : M} (a : Atom x c i t) (b : Atom y c i u)
    (ok : c = Z ∨ i ≠ Z) (cg : c ≤ₚ g) (d root k j h : M) :
    Rule d g root x k y j 7 (pairN (ticket h 1 c) (pairN i Z)) (pairN h (pairN i Z))
      (out (guardBox d (pin c i) Z t) k) (out (guardBox d (pin c i) Z u) j)
      (wireDigit (ticket h 1 c)) := by
  have v := wireRule d g root x k y j (ticket h 1 c) h i Z
  have e : ticketWire d x k (ticket h 1 c) i Z = Exec.hit d c x k i Z := by
    simp (config := {decide := true}) only
      [ticketWire,ticket,fstPair,sndPair,condLit,eqvLit,ite_false,ite_true]
  rw [e,hitChoice _ _ _ _ _ _ _ _ cg,a.hit _ _ ok,b.hit _ _ ok] at v
  exact v

theorem sendRule {g : M} (ok : c = Z ∨ z ≠ Z) (cg : c ≤ₚ g) (d root x k y j h : M) :
    Rule d g root x k y j 7 (pairN (ticket h 1 c) (pairN z O)) (pairN h (pairN z O))
      (out (protect d (tagged c z (guardBox d (pin c z) O x))) k)
      (out (protect d (tagged c z (guardBox d (pin c z) O y))) j)
      (wireDigit (ticket h 1 c)) := by
  have v := wireRule d g root x k y j (ticket h 1 c) h z O
  have e : ticketWire d x k (ticket h 1 c) z O = hit d c x k z O := by
    simp (config := {decide := true}) only
      [ticketWire,ticket,fstPair,sndPair,condLit,eqvLit,ite_false,ite_true]
  rw [e,hitChoice _ _ _ _ _ _ _ _ cg,sendHit _ _ _ ok,sendHit _ _ _ ok] at v
  exact v

variable {k : Nat}

def Saved.test (t : PR k) : PR k :=
  let mode := Code.one Code.first (Code.one Code.first t)
  Code.eqIf mode (Code.constant 1) .zero
    (Code.eqIf mode (Code.constant 2) .zero (Code.constant 1))

theorem Saved.testIff (t : PR k) (s : Fin k → M) :
    eval (Saved.test t) s = O ↔ Saved (eval t s) := by
  simp only [Saved.test,pra_eval,eqvE]
  let a := tag (eval t s)
  change eqv a (lit 1) Z (eqv a (lit 2) Z O) = O ↔ a ≠ lit 1 ∧ a ≠ lit 2
  have bad : (Z:M) ≠ O := fun e => Equations.nz _ e.symm
  by_cases u : a = lit 1
  · rw [eqvHit _ _ u]; exact iff_of_false bad (fun e => e.1 u)
  rw [eqvMiss _ _ u]
  by_cases v : a = lit 2
  · rw [eqvHit _ _ v];exact iff_of_false bad (fun e => e.2 v)
  rw [eqvMiss _ _ v]; exact iff_of_true rfl ⟨u,v⟩

def Atom.test (x c z t : PR k) : PR k :=
  Test.both (Test.eq (Code.one Code.second x) (Code.inc (Code.pair c (Code.pair z t)))) (Saved.test t)

theorem Atom.testIff (x c z t : PR k) (s : Fin k → M) :
    eval (Atom.test x c z t) s = O ↔ Atom (eval x s) (eval c s) (eval z s) (eval t s) := by
  simp only [Atom.test,Test.bothIff,Test.eqIff,Saved.testIff,pra_eval];rfl

#print axioms Atom.testIff
#print axioms Atom.receiveRule
#print axioms sendRule
#print axioms Atom.guard
end Aperture.PRA.Exec

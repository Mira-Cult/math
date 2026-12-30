import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.ZeroData
import OriginalSeedRecoder.Transport.OmegaMoveRules
import OriginalSeedRecoder.Arithmetic.PRAWire

/-! Direct positional access and movement of an encoded closure environment.
The carrier may be nonstandard. A lookup visits the certificate spine exactly
as often as the physical stacks. Increasing all ages is computed on the
certificate itself, never by searching for a typing witness. -/
namespace Aperture.PRA.Finite.Expr.Data
open Bridge Rows
open Exec (movePool prepend guardBox)
open BoolCode (both either no test lt)
variable {M : Type} [Ops M] [Model M]

theorem moveNil (d : M) : movePool d Z = Z := by
  have l := Pool.moveLength d (Z:M)
  have w := Pool.moveWidth d (Z:M)
  rw [fstZ] at l w
  have z : G (movePool d Z) = Z := by
    apply sameRows
    · rw [w,widthNil]
    · intro i h;rw [w] at h;exact False.elim (noSuccZ _ h)
  rw [← pair_decode (movePool d Z),l,z,pairN,addZ,addZ,triZ]

theorem moveCons (d x p : M) :
    movePool d (prepend x p) = prepend (guardBox d (Exec.gapAt Z) Z x) (movePool d p) := by
  have e : G (movePool d (prepend x p)) =
      consN (Pool.transfer d x) (G (movePool d p)) := by
    apply sameRows
    · rw [Pool.moveWidth,widthCons,Pool.moveWidth,prepend,fstPair]
    · intro i h
      rw [Pool.moveWidth] at h
      rw [Pool.moveSlot d h]
      simp only [prepend,fstPair,sndPair] at h ⊢
      rcases casesZS i with rfl|⟨n,rfl⟩
      · rw [slotZ,slotZ]
      · rw [slotS,slotS,Pool.moveSlot d (lePred h)]
  rw [← pair_decode (movePool d (prepend x p)),Pool.moveLength,e,Exec.transferEq,Exec.gapZ]
  simp only [prepend,fstPair,Pool.moveLength]

def fetch (c i : M) := lo (run (hiP sym) i c)
theorem fetchZ (c : M) : fetch c Z = lo c := by rw [fetch,runZ]
theorem fetchS (c i : M) : fetch c (S i) = fetch (hi c) i := by
  rw [fetch,History.runFirst,fetch]
  have h : at1 (hiP sym) c = hi c := by unfold at1; rw [hiE,sym,Equations.proj];rfl
  rw [h]

declare_model_quote qFetch for fetch [c, i] at x unfolding [fetch, run]

def bumpCert (d l : M) := guardCert d (Exec.gapAt Z) Z (ageShift Z (ty l)) l
def raisedBody (u : M) :=
  let c := F (F u)
  let d := G (F u)
  Exec.eqv (ty c) Z nilCert (consCert (bumpCert d (lo c)) (G (G u)))
def raiseRec : Recursor := ⟨nilCert,Z,G sym,raisedBody sym⟩
def raised (d c : M) := raiseRec.go c d
theorem raisedZ (d : M) : raised d Z = nilCert := by
  rw [raised,Recursor.leaf];simp only [raiseRec,omega_quote]
theorem raisedNode (d t l r : M) :
    raised d (tree t l r) = Exec.eqv (ty (tree t l r)) Z nilCert
      (consCert (bumpCert d l) (raised d r)) := by
  rw [raised,Recursor.fork]
  dsimp only [raiseRec]
  simp only [raisedBody,bumpCert,omega_quote,sym,fstPair,sndPair,loTree]
  rfl

declare_model_quote qRaised for raised [a, b]

declare_model_quote qMovePool for movePool [a, b] unfolding [movePool, run]

/-- These are local, one-node implications. In particular no property
about arbitrary depths or all entries is folded into this interface. -/
structure Spine (H : Runtime) (M : Type) [Ops M] : Prop where
  view : ∀ {γ d c : M}, H.Entries γ d (px c) (py c) (ty c) c →
    (px c = Z ∧ py c = Z ∧ ty c = Z) ∨
    (px c = prepend (px (lo c)) (px (hi c)) ∧ py c = prepend (py (lo c)) (py (hi c)) ∧
      ty c = consN (ty (lo c)) (ty (hi c)) ∧
      H.Holds γ d (px (lo c)) (py (lo c)) (ty (lo c)) (lo c) ∧
      H.Entries γ d (px (hi c)) (py (hi c)) (ty (hi c)) (hi c))

def depthOK (x y t : M) :=
  both (test (F x) (width t)) (both (test (F y) (width t))
    (both (test (width (G x)) (width t)) (test (width (G y)) (width t))))
def atDepth (H : Runtime) (γ d i c : M) :=
  either (no (H.entriesN γ d (px c) (py c) (ty c) c))
    (both (depthOK (px c) (py c) (ty c))
      (either (no (lt i (width (ty c))))
        (H.holdN γ d (slot i (G (px c))) (slot i (G (py c))) (slot i (ty c)) (fetch c i))))

structure Lengths (x y t : M) : Prop where
  first : F x = width t
  second : F y = width t
  privateWidth : width (G x) = width t
  publicWidth : width (G y) = width t

theorem depthIff (x y t : M) : depthOK x y t = O ↔ Lengths x y t := by
  simp only [depthOK,BoolCode.both_iff,BoolCode.test_iff]
  exact ⟨fun ⟨a,b,c,d⟩ => ⟨a,b,c,d⟩,fun h => ⟨h.first,h.second,h.privateWidth,h.publicWidth⟩⟩

theorem lengthNil : Lengths (Z:M) Z Z := by
  constructor <;> simp only [fstZ,sndZ,widthNil]

private theorem implies (p q : Prop) : (¬ p ∨ q) ↔ (p → q) := by
  classical
  exact ⟨fun e a => e.resolve_left (fun u => u a),fun h => if e : p then .inr (h e) else .inl e⟩

theorem atDepthIff (H : Runtime) (γ d i c : M) :
    atDepth H γ d i c = O ↔
      (H.Entries γ d (px c) (py c) (ty c) c →
        Lengths (px c) (py c) (ty c) ∧
        (i <ₚ width (ty c) → H.Holds γ d (slot i (G (px c))) (slot i (G (py c)))
          (slot i (ty c)) (fetch c i))) := by
  simp only [atDepth,BoolCode.either_iff,BoolCode.no_iff,BoolCode.both_iff,BoolCode.lt_iff,
    Runtime.Entries,Runtime.Holds,depthIff,Ne,implies]

def beforeIndex (e : M) := pairN (F e) (pairN (F (G e)) (P (G (G e))))

theorem allDepths {H : Runtime} (v : Spine H M) (c γ d i : M) :
    atDepth H γ d i c = O := by
  let chk := fun (x e : M) => atDepth H (F e) (F (G e)) (G (G e)) x = O
  have target : ∀ x e, chk x e := by
    refine byNodes chk
      ⟨atDepth H (F (G sym)) (F (G (G sym))) (G (G (G sym))) (F sym),?_⟩
      (fun _ e => e) (fun _ e => beforeIndex e)
      ⟨G sym,?_⟩ ⟨beforeIndex (G sym),?_⟩ ?_ ?_
    · intro u;simp only [chk,atDepth,depthOK,sym,omega_quote]
    · intro u;simp only [sym,omega_quote]
    · intro u;simp only [beforeIndex,sym,omega_quote]
    · intro e
      apply (atDepthIff ..).mpr
      intro _
      have a : head (Z:M) = Z := by rw [head,predZ,fstZ]
      simp only [px,py,ty,namesOf,typesOf,ticketOf,a,sndZ,fstZ,widthNil]
      exact ⟨lengthNil,fun h => False.elim (noSuccZ _ h)⟩
    · intro u l r e _ ih
      apply (atDepthIff ..).mpr
      intro entry
      have split := v.view entry
      simp only [loTree,hiTree] at split
      rcases split with ⟨a,b,z⟩|⟨a,b,z,xs,tail⟩
      · rw [a,b,z,widthNil]
        exact ⟨lengthNil,fun h => False.elim (noSuccZ _ h)⟩
      · simp only [chk,beforeIndex,fstPair,sndPair,atDepthIff] at ih
        obtain ⟨w,f⟩ := ih tail
        rw [a,b,z]
        constructor
        · constructor <;> simp only [prepend,fstPair,sndPair,widthCons,w.first,w.second,w.privateWidth,w.publicWidth]
        · intro h
          rw [widthCons] at h
          simp only [prepend,sndPair]
          rcases casesZS (G (G e)) with t|⟨j,t⟩
          · rw [t,slotZ,slotZ,slotZ,fetchZ,loTree]
            exact xs
          · rw [t,predS] at f
            rw [t] at h
            rw [t,slotS,slotS,slotS,fetchS,hiTree]
            exact f (lePred h)
  have q := target c (pairN γ (pairN d i))
  simp only [chk,fstPair,sndPair] at q
  exact q

structure Shiftable (H : Runtime) (M : Type) [Ops M] : Prop extends Spine H M where
  nil : ∀ (γ d : M), H.Entries γ d Z Z Z nilCert
  cons : ∀ {γ d x y t l p q g r : M}, H.Holds γ d x y t l → H.Entries γ d p q g r →
    H.Entries γ d (prepend x p) (prepend y q) (consN t g) (consCert l r)
  raise : ∀ {γ d c : M}, mobile Z (ty c) → H.Holds γ d (px c) (py c) (ty c) c →
    H.Holds γ d (guardBox d (Exec.gapAt Z) Z (px c)) (guardBox d (Exec.gapAt Z) Z (py c))
      (ageShift Z (ty c)) (bumpCert d c)

def shiftOK (H : Runtime) (γ d c : M) :=
  either (no (H.entriesN γ d (px c) (py c) (ty c) c))
    (either (no (movableN (ty c)))
      (H.entriesN γ d (movePool d (px c)) (movePool d (py c)) (lift (ty c)) (raised d c)))

theorem shiftIff (H : Runtime) (γ d c : M) :
    shiftOK H γ d c = O ↔
      (H.Entries γ d (px c) (py c) (ty c) c → Movable (ty c) →
        H.Entries γ d (movePool d (px c)) (movePool d (py c)) (lift (ty c)) (raised d c)) := by
  simp only [shiftOK,BoolCode.either_iff,BoolCode.no_iff,Runtime.Entries,Movable,Ne,implies]

theorem raiseAll {H : Runtime} (v : Shiftable H M) (c γ d : M) :
    shiftOK H γ d c = O := by
  let chk := fun (x e : M) => shiftOK H (F e) (G e) x = O
  have target : ∀ x e, chk x e := by
    refine byNodes chk ⟨shiftOK H (F (G sym)) (G (G sym)) (F sym),?_⟩
      (fun _ e => e) (fun _ e => e) ⟨G sym,?_⟩ ⟨G sym,?_⟩ ?_ ?_
    · intro u;simp only [chk,shiftOK,sym,omega_quote]
    · intro u;simp only [sym,omega_quote]
    · intro u;simp only [sym,omega_quote]
    · intro e
      apply (shiftIff ..).mpr
      intro _ _
      have a : head (Z:M) = Z := by rw [head,predZ,fstZ]
      simp only [px,py,ty,namesOf,typesOf,ticketOf,a,sndZ,fstZ,moveNil,liftNil,raisedZ]
      exact v.nil _ _
    · intro u l r e _ ih
      apply (shiftIff ..).mpr
      intro entry mov
      have split := v.view entry
      simp only [loTree,hiTree] at split
      rcases split with ⟨a,b,z⟩|⟨a,b,z,xs,tail⟩
      · rw [raisedNode,a,b,z,moveNil,liftNil,Exec.eqvHit _ _ rfl]
        exact v.nil _ _
      · rw [z] at mov
        have act := movableIff.mp mov
        have front : mobile Z (ty l) := by
          have q := act Z (by rw [widthCons];exact leSucc (leZ _))
          rw [slotZ] at q; exact q
        have rest : Movable (ty r) := by
          apply movableIff.mpr
          intro i hi
          have q := act (S i) (by rw [widthCons];exact leSucc hi)
          rw [slotS] at q;exact q
        have e' := (shiftIff ..).mp ih tail rest
        rw [raisedNode,a,b,z,moveCons,moveCons,liftCons,Exec.eqvMiss _ _ (show consN (ty l) (ty r) ≠ Z from Equations.nz _)]
        exact v.cons (v.raise front xs) e'
  have a := target c (pairN γ d)
  simp only [chk,fstPair,sndPair] at a
  exact a

#print axioms allDepths
#print axioms raiseAll

theorem spine (K : Channels) (W : PR 1) : Spine (instanceOf K W) M where
  view := fun h => Entries.view h

theorem shiftable (W : PR 1) : Shiftable (instanceOf actual W) M where
  toSpine := spine _ _
  nil := fun γ d => Entries.nil actual W γ d
  cons := fun v e => Entries.cons v e
  raise := by
    intro γ d c h hold
    have w : Holds actual W γ d (px c) (py c) (ty c) c := hold
    exact Holds.guard (leR _) (movingGap h w.bound) w

variable {K : Channels} {W : PR 1} {γ d x y t c i a : M}

theorem Entries.lengths (e : Entries K W γ d x y t c) : Lengths x y t := by
  obtain ⟨rfl,rfl,rfl⟩ := e.proj
  exact ((atDepthIff ..).mp (allDepths (spine K W) c γ d Z) e).1

theorem Entries.lookup (e : Entries K W γ d x y t c) (atI : At i t a) :
    Holds K W γ d (slot i (G x)) (slot i (G y)) a (fetch c i) := by
  obtain ⟨rfl,rfl,rfl⟩ := e.proj
  rw [← atI.2]
  exact ((atDepthIff ..).mp (allDepths (spine K W) c γ d i) e).2 atI.1

theorem Entries.noBot (e : Entries K W γ d x y t c) : NoBot t := by
  intro i h
  exact (e.lookup h).nonBot rfl

theorem Entries.raise (e : Entries actual W γ d x y t c) (m : Movable t) :
    Entries actual W γ d (movePool d x) (movePool d y) (lift t) (raised d c) := by
  obtain ⟨rfl,rfl,rfl⟩ := e.proj
  exact (shiftIff ..).mp (raiseAll (shiftable W) c γ d) e m

#print axioms Entries.lookup
#print axioms Entries.noBot
#print axioms Entries.raise
end Aperture.PRA.Finite.Expr.Data

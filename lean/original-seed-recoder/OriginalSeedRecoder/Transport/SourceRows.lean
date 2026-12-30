import OriginalSeedRecoder.Transport.SourceGate

/-! Unpadded typing carries the grade through the context in a
    dedicated pair, preserving the inherited parameter at each node. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select)
variable {M : Type} [Ops M] [Model M]

def checkN (B : Backend) (u : M) :=
  let e := G (F u)
  let h := head (F (F u))
  gate B (F (dOf e)) (G (dOf e)) (namesOf e) (typesOf e) (ticketOf e) (outOf e)
    (kOf h) (aOf h) (bOf h) (iOf h) (qOf h) (rOf h) (F (G u)) (G (G u))

def validator (B : Backend) : Recursor := ⟨Z,leftEnv sym,rightEnv sym,checkN B sym⟩
def judge (B : Backend) (e c : M) := (validator B).go c e
def hasN (B : Backend) (v d D g p t c : M) := judge B (scope (pairN v d) D g p t) c
def Has (B : Backend) (v d D g p t c : M) := hasN B v d D g p t c = O

theorem caseIff (B : Backend) (v d D g p t k a b i q r l z : M) :
    Has B v d D g p t (tree (mark k a b i q r) l z) ↔
    Cases B v d D g p t k a b i q r
      (judge B (leftField (pairN v d) D g p k a b q) l = O)
      (judge B (rightField (pairN v d) D g a i r) z = O) := by
  rw [Has,hasN,judge,Recursor.fork]
  dsimp only [validator]
  rw [leftE,rightE]
  simp only [checkN,omega_quote,sym,fstPair,sndPair,tagTree,
    kOf,aOf,bOf,iOf,qOf,rOf,dOf,namesOf,typesOf,ticketOf,outOf,mark,scope]
  rw [gateIff];rfl

theorem noHas (B : Backend) (v d D g p t : M) : ¬ Has B v d D g p t Z := by
  rw [Has,hasN,judge,Recursor.leaf]
  simp only [validator,omega_quote]
  exact Ne.symm (Equations.nz _)

@[omega_quote] theorem qJudge (B : Backend) (e c : PR 1) (u : M) :
    at1 (judge B e c) u = judge B (at1 e u) (at1 c u) := by
  simp only [judge,omega_quote]

@[omega_quote] theorem qHas (B : Backend) (v d D g p t c : PR 1) (u : M) :
    at1 (hasN B v d D g p t c) u =
      hasN B (at1 v u) (at1 d u) (at1 D u) (at1 g u) (at1 p u) (at1 t u) (at1 c u) := by
  simp only [hasN,omega_quote]

variable {B : Backend} {v d D g p t k a b i q r l z : M}

theorem here (e : At i g t) : Has B v d D g (varN i) t (varCert i) := by
  rw [varCert,caseIff]
  exact .inl ⟨rfl,rfl,e⟩

theorem bindA (n : Neat g) (x : valid a) (y : valid b) (ha : height a <ₚ d) (hb : height b <ₚ d)
    (c : Has B v d (consN O D) (consN a (weak g)) q b l) :
    Has B v d D g (bindN q) (arrow a b) (bindACert a b q l) := by
  rw [bindACert,caseIff]
  refine .inr (.inl ⟨rfl,?_,rfl,rfl,n,x,y,ha,hb⟩)
  rw [leftField,Exec.eqvHit _ _ rfl];exact c

theorem bindU (n : Neat g) (m : Movable g) (x : valid a) (ha : height a <ₚ d)
    (c : Has B v d (consN Z D) (lift (weak g)) q a l) :
    Has B v d D g (bindN q) (uni a) (bindUCert a q l) := by
  rw [bindUCert,caseIff]
  refine .inr (.inr (.inl ⟨rfl,?_,rfl,rfl,n,m,x,ha⟩))
  simp (config := {decide := true}) only [leftField,eqvLit,ite_true,ite_false];exact c

theorem applyAt (n : Numeric D i)
    (f : Has B v d D g q (arrow a b) l) (x : Has B v d D g r (opened a i) z) :
    Has B v d D g (feedN q r) (opened b i) (feedCert a b i q r l z) := by
  rw [feedCert,caseIff]
  refine .inr (.inr (.inr (.inl ⟨rfl,?_,x,rfl,rfl,n⟩)))
  simp (config := {decide := true}) only [leftField,eqvLit,ite_true,ite_false];exact f

theorem useWire (n : machine.normal i) (x : Has B v d D g q (uni a) l)
    (w : Wired B v d r (opened a i) t) :
    Has B v d D g (sealN q r) t (sealCert a i q r l) := by
  rw [sealCert,caseIff]
  refine .inr (.inr (.inr (.inr (.inl ⟨rfl,?_,rfl,n,w⟩))))
  simp (config := {decide := true}) only [leftField,eqvLit,ite_false];exact x

theorem moveAt (n : machine.normal i) (x : Has B v d D g q (uni a) l)
    (w : B.k.Moves d (Exec.gapAt O) O (opened a i) t) :
    Has B v d D g (replayN q) t (replayCert a i q l) := by
  rw [replayCert,caseIff]
  refine .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl,?_,rfl,n,w⟩)))))
  simp (config := {decide := true}) only [leftField,eqvLit,ite_false];exact x

theorem convert (h : Cast D g a t i) (x : Has B v d D g p a l) :
    Has B v d D g p t (castCert i a l) := by
  rw [castCert,caseIff]
  refine .inr (.inr (.inr (.inr (.inr (.inr ⟨rfl,?_,h⟩)))))
  simp (config := {decide := true}) only [leftField,eqvLit,ite_true,ite_false];exact x

#print axioms caseIff
#print axioms useWire
end Aperture.PRA.Finite.Expr.Plain

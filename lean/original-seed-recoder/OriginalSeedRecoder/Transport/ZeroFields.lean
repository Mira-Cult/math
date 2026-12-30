import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.ZeroEnvironment

/-! Certificate format. No proof object occurs in a packed row.
A row is an instruction-family tag, two type fields, one operand,
and two actual private ticket/wire fields. Unused fields are ignored.
The two subtrees carry the child checks. -/
namespace Aperture.PRA.Finite.Expr
open Bridge Code Rows
open Exec (eqv eqvLit)
variable {M : Type} [Ops M] [Model M]

structure Channels where
  move : PR 1
  wire : PR 1

def Channels.mvN (k : Channels) (d m r a b : M) :=
  at1 k.move (pairN d (pairN m (pairN r (pairN a b))))
def Channels.wrN (k : Channels) (d w z r a b : M) :=
  at1 k.wire (pairN d (pairN w (pairN z (pairN r (pairN a b)))))
def Channels.Moves (k : Channels) (d m r a b : M) := k.mvN d m r a b = O
def Channels.Wires (k : Channels) (d w z r a b : M) := k.wrN d w z r a b = O

structure Preserves (k : Channels) (M : Type) [Ops M] : Prop where
  move : ∀ {d m r x y : M}, k.Moves d m r x y → ∀ i a, k.Moves d m r
    (machine.plug x i a) (machine.plug y i a)
  wire : ∀ {d w z r x y : M}, k.Wires d w z r x y → ∀ i a, k.Wires d w z r
    (machine.plug x i a) (machine.plug y i a)

def scope (d D G' p t : M) := pairN d (pairN D (pairN G' (pairN p t)))
def mark (k a b i q r : M) := pairN k (pairN a (pairN b (pairN i (pairN q r))))

def varCert (i : M) := tree (mark (lit 0) Z Z i Z Z) Z Z
def bindACert (a b q c : M) := tree (mark (lit 1) a b Z q Z) c Z
def bindUCert (a q c : M) := tree (mark (lit 2) a Z Z q Z) c Z
def feedCert (a b i q r c e : M) := tree (mark (lit 3) a b i q r) c e
def sealCert (a n q w c : M) := tree (mark (lit 4) a Z n q w) c Z
def replayCert (a n q c : M) := tree (mark (lit 5) a Z n q Z) c Z
def castCert (u t c : M) := tree (mark (lit 6) t Z u Z Z) c Z
def absurdCert (i : M) := tree (mark (lit 7) Z Z i Z Z) Z Z

def kOf (h : M) := F h
def aOf (h : M) := F (G h)
def bOf (h : M) := F (G (G h))
def iOf (h : M) := F (G (G (G h)))
def qOf (h : M) := F (G (G (G (G h))))
def rOf (h : M) := G (G (G (G (G h))))

def dOf (e : M) := F e
def namesOf (e : M) := F (G e)
def typesOf (e : M) := F (G (G e))
def ticketOf (e : M) := F (G (G (G e)))
def outOf (e : M) := G (G (G (G e)))

theorem showMark (h : M) : mark (kOf h) (aOf h) (bOf h) (iOf h) (qOf h) (rOf h) = h := by
  simp only [mark,kOf,aOf,bOf,iOf,qOf,rOf,pair_decode]
theorem showScope (e : M) : scope (dOf e) (namesOf e) (typesOf e) (ticketOf e) (outOf e) = e := by
  simp only [scope,dOf,namesOf,typesOf,ticketOf,outOf,pair_decode]

def leftField (d D g p k a b q : M) :=
  eqv k (lit 1) (scope d (consN O D) (consN a (weak g)) q b)
    (eqv k (lit 2) (scope d (consN Z D) (lift (weak g)) q a)
    (eqv k (lit 3) (scope d D g q (arrow a b))
    (eqv k (lit 6) (scope d D g p a) (scope d D g q (uni a)))))
def rightField (d D g a i r : M) := scope d D g r (opened a i)

def leftScope (h e : M) := leftField (dOf e) (namesOf e) (typesOf e) (ticketOf e)
    (kOf h) (aOf h) (bOf h) (qOf h)
def rightScope (h e : M) := rightField (dOf e) (namesOf e) (typesOf e) (aOf h) (iOf h) (rOf h)
def leftEnv (u : M) := leftScope (head (F u)) (G u)
def rightEnv (u : M) := rightScope (head (F u)) (G u)

theorem leftE (d D g p t k a b i q r l y : M) :
    at1 (leftEnv sym) (pairN (tree (mark k a b i q r) l y) (scope d D g p t)) =
    leftField d D g p k a b q := by
  simp only [leftEnv,leftScope,dOf,namesOf,typesOf,ticketOf,kOf,aOf,bOf,qOf,leftField,
    scope,sym,omega_quote,tagTree,mark,fstPair,sndPair]

theorem rightE (d D g p t k a b i q r l y : M) :
    at1 (rightEnv sym) (pairN (tree (mark k a b i q r) l y) (scope d D g p t)) =
    rightField d D g a i r := by
  simp only [rightEnv,rightScope,dOf,namesOf,typesOf,aOf,iOf,rOf,rightField,
    scope,sym,omega_quote,tagTree,mark,fstPair,sndPair]


declare_model_quote qZscope for scope [a, b, c, d, e]

declare_model_quote qZtagRow for mark [a, b, c, d, e, f]

declare_model_quote qZvarCert for varCert [a]

declare_model_quote qZbindACert for bindACert [a, b, c, d]

declare_model_quote qZbindUCert for bindUCert [a, b, c]

declare_model_quote qZfeedCert for feedCert [a, b, c, d, e, f, g]

declare_model_quote qZsealCert for sealCert [a, b, c, d, e]

declare_model_quote qZreplayCert for replayCert [a, b, c, d]

declare_model_quote qZcastCert for castCert [a, b, c]

declare_model_quote qZabsurdCert for absurdCert [a]

declare_model_quote qZkOf for kOf [a]

declare_model_quote qZaOf for aOf [a]

declare_model_quote qZbOf for bOf [a]

declare_model_quote qZiOf for iOf [a]

declare_model_quote qZqOf for qOf [a]

declare_model_quote qZrOf for rOf [a]

declare_model_quote qZdOf for dOf [a]

declare_model_quote qZnamesOf for namesOf [a]

declare_model_quote qZtypesOf for typesOf [a]

declare_model_quote qZticketOf for ticketOf [a]

declare_model_quote qZoutOf for outOf [a]

declare_model_quote qZleftScope for leftScope [a, b] unfolding [leftScope, leftField]

declare_model_quote qZrightScope for rightScope [a, b] unfolding [rightScope, rightField]

#print axioms leftE
end Aperture.PRA.Finite.Expr

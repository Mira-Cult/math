import OriginalSeedRecoder.Transport.SourceRequest

/-! A local operation is three closed PR expressions: two inherited
    requests and one synthesized packet. The context is transported by
    the kit wrapper itself, not by a caller-provided proof. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]

open Graded.PrimitiveDescent
open Graded.PrimitiveDescent.Walk (Kit)
open Checker (infer childCtx nextCtx)

structure Slice where
  fst : PR 1 := Z
  snd : PR 1 := Z
  glue : PR 1

def premise (t : Nat) (c h p q x : M) := taskN (lit t) h p q (pairN c x)

def Step (M : Type) [Ops M] [Model M] (t : Nat) (s : Slice) : Prop :=
  ∀ (c h p q v d e D g n a b u w : M),
    let x := requestN v d e D g n a b
    let l := premise t c h p q x
    Checker.Good c (nodeN (lit t) h p q) →
    (3 ≤ t ∧ t < 24 → Job (childCtx t c h) p (at1 s.fst l) u) →
    (Walk.Binary t → Job c q (at1 s.snd l) w) →
    Posted c (nodeN (lit t) h p q) (at1 s.glue (pairN l (pairN u w))) v d e D g n a b



def programKit (φ : Nat → Slice) : Kit where
  first := fun t => pairN (nextCtx (F sym) (F (G sym))) (φ t).fst
  second := fun t => pairN (F (G sym)) (φ t).snd
  finish := fun t => (φ t).glue

def compiled (φ : Nat → Slice) (c p x : M) := visit (programKit φ) p (pairN c x)

def dispatch (f : Nat → E) (c p x : M) := at1 (transfer f) (pairN p (pairN c x))
def dispatchTerm (f : Nat → E) :
    Num (M:=M) fun u => dispatch f (F (G u)) (F u) (G (G u)) :=
  ⟨transfer f,by intro u;rw [dispatch,pair_decode,pair_decode]⟩

theorem dispatched (f : Nat → E) {t : Nat} (h : t ≤ 29) (c b p q x : M) :
    dispatch f c (nodeN (lit t) b p q) x = at1 (f t) (premise t c b p q x) :=
  transferEq (taskTag ..) h f

theorem fstJob (φ : Nat → Slice) (t : Nat) (c h p q x : M) :
    at1 ((programKit φ).first t) (premise t c h p q x) =
      pairN (childCtx t c h) (at1 (φ t).fst (premise t c h p q x)) := by
  rw [programKit]
  simp only [omega_quote,Checker.nextCtx,Checker.pushM,Checker.depth,Checker.updateM,result]
  simp only [premise,taskN,fstPair,sndPair]
  exact congrArg (fun a => pairN a _) (Checker.nextCtx_eq t h p q c)

theorem sndJob (φ : Nat → Slice) (t : Nat) (c h p q x : M) :
    at1 ((programKit φ).second t) (premise t c h p q x) =
      pairN c (at1 (φ t).snd (premise t c h p q x)) := by
  simp only [programKit,premise,taskN,omega_quote,fstPair,sndPair]

def postedTest (φ : Nat → Slice) :
    Test (M:=M) fun u => Job (F (G u)) (F u) (G (G u))
      (compiled φ (F (G u)) (F u) (G (G u))) :=
  ⟨readReq (postedN (F (G sym)) (F sym) (compiled φ (F (G sym)) (F sym) (G (G sym)))) (G (G sym)),by
    intro u;simp only [Job,readReq,postedIff,compiled,visit,result,omega_quote]⟩

theorem unpackRequest (x : M) :
    ∃ v d e D g n a b : M, x = requestN v d e D g n a b := by
  refine ⟨(F x),(F (G x)),(F (G (G x))),(F (G (G (G x)))),(F (G (G (G (G x))))),(F (G (G (G (G (G x)))))),(F (G (G (G (G (G (G x))))))),(G (G (G (G (G (G (G x))))))),?_⟩
  simp only [requestN,pair_decode]

#print axioms postedTest
#print axioms fstJob
end Aperture.PRA.Finite.Expr.Plain

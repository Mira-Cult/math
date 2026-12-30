import OriginalSeedRecoder.Transport.SourceCompile

/-! The entire proof-to-certificate interface, reduced to 29 local
    packet obligations. Starting the arithmetic proof needs a single
    token at slot zero, with no inhabitant of the target type. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]


open Graded.PrimitiveDescent
open Checker (initEnv)

def Laws (φ : Nat → Slice) :=
  ∀ (M : Type) [Ops M] [Model M], ∀ t : Nat, 1 ≤ t → t ≤ 29 → Step M t (φ t)

def rootPayload (v p : M) := requestN v (widthN v p) Z Z (consN token Z) Z Z Z
def initialPacket (φ : Nat → Slice) (x : M) :=
  compiled φ (initEnv (S (S (F x)))) (G x) (rootPayload (F x) (G x))
def certificate (φ : Nat → Slice) : PR 1 := deriv (initialPacket φ sym)

theorem certificateEq (φ : Nat → Slice) (x : M) :
    at1 (certificate φ) x = deriv (initialPacket φ x) := by
  simp only [certificate,initialPacket,compiled,initEnv,visit,result,rootPayload,omega_quote]

theorem cleanNil : Clean (Z:M) := by
  refine ⟨neatIff.mpr ?_,movableIff.mpr ?_⟩
  all_goals intro i h;rw [widthNil] at h;exact (noSuccZ _ h).elim

theorem startScope : View.Normal (Z:M) := by
  unfold View.Normal View.chScope
  rw [fstZ,sndZ,View.nsNil,View.xsNil]
  exact (by simpa only [fstZ,sndZ] using (pair_decode (Z:M)))

theorem readyRoot {x : M} (ok : at1 DescentReview.Q.uniform x = O) :
    Ready (initEnv (S (S (F x)))) (G x) (F x) (widthN (F x) (G x)) Z Z (consN token Z) Z Z Z := by
  refine ⟨Checker.initOK _,Checker.initWidth _,maxLeft ..,cleanNil.cons tokenGood,startScope,
    ?_,Nums.empty ..,?_,?_⟩
  · have q := Var.here (Z:M) token;rw [widthNil] at q;exact q
  · rw [((Checker.uniform x).mp ok).2,Checker.L,O,predS,fstZ];exact Ports.nil
  · rw [((Checker.uniform x).mp ok).2,Checker.R,O,predS,sndZ];exact Ports.nil

theorem buildsBy {φ : Nat → Slice} (h : Laws φ) : Builds (certificate φ) := by
  intro U _ _ x hx
  have job := compileBy (h U) (Checker.rootGood hx) (rootPayload (F x) (G x))
  unfold rootPayload at job
  rw [jobEq] at job
  have done := job (readyRoot hx)
  unfold Done at done
  rw [widthCons,widthNil] at done
  unfold Admissible
  rw [certificateEq]
  exact done.2.2

#print axioms certificateEq
#print axioms readyRoot
#print axioms buildsBy
end Aperture.PRA.Finite.Expr.Plain

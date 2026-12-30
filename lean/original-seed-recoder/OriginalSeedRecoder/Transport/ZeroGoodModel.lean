import OriginalSeedRecoder.Transport.ModelQuotePlan
import OriginalSeedRecoder.Transport.ZeroData
import OriginalSeedRecoder.Arithmetic.PRAWire

/-! A single row proves that both literal stacks are live. An initial
row does not assert any fact about the source checker; construction of
the closed source certificate is only needed at the launch edge. -/
namespace Aperture.PRA.Finite.Expr.Data
open Bridge Code Rows
open BoolCode (both either lt test no)
variable {M : Type} [Ops M] [Model M]

open Exec (put dot out)
abbrev runTime := instanceOf actual W

def building (t g u e s : M) := consN Z (scope t g u e s)
def ready (t c s : M) := consN O (scope t Z c Z s)
def ip (k : M) := F (G (head k))
def pool (k : M) := G (G (head k))

def goodN (γ d _root x k y j r : M) :=
  let f := tail r
  let t := dOf f
  let g := namesOf f
  let u := typesOf f
  let e := ticketOf f
  let s := outOf f
  either
    (both (test r Z)
      (both (test x dot) (both (test k (put 0 Z Z)) (both (test y dot) (test j (put 0 Z Z))))))
    (either
      (both (test r (building t g u e s))
        (both (test k (put 1 (pairN (ip k) (pool k)) (tail k)))
          (both (test j (put 1 (pairN (F (ip k)) (pool j)) (tail j)))
            (both (typedN actual d Z g (ip k) t u)
              (both (at1 (bodyGate W) (pairN γ (ip k)))
                (both (runTime.entriesN γ d (pool k) (pool j) g e)
                  (kontN actual runTime γ d (tail k) (tail j) t s)))))))
      (both (test r (ready t u s))
        (both (runTime.holdN γ d x y t u) (kontN actual runTime γ d k j t s))))

def Good (γ d root x k y j r : M) := goodN γ d root x k y j r = O


declare_model_quote qZBuilding for building [a, b, c, d, e]

declare_model_quote qZReady for ready [a, b, c]

declare_model_quote qZIp for ip [a]

declare_model_quote qZPool for pool [a]

@[omega_quote] theorem qGoodN (a b c d e f g h : PR 1) (u : M) :
    at1 (goodN a b c d e f g h) u = goodN (at1 a u) (at1 b u) (at1 c u)
      (at1 d u) (at1 e u) (at1 f u) (at1 g u) (at1 h u) := by
  simp only [goodN,omega_quote]

inductive View (γ d : M) : M → M → M → M → M → Prop where
  | initial : View γ d dot (put 0 Z Z) dot (put 0 Z Z) Z
  | build {x k y j t g u e s p l m : M} :
      Typed actual d Z g p t u → BodyOK W γ p →
      Entries actual W γ d l m g e → Kont actual runTime γ d k j t s →
      View γ d x (put 1 (pairN p l) k) y (put 1 (pairN (F p) m) j) (building t g u e s)
  | value {x k y j t c s : M} :
      Holds actual W γ d x y t c → Kont actual runTime γ d k j t s →
      View γ d x k y j (ready t c s)

variable {γ d root x k y j r t g u e s p l m c : M}
theorem Good.view (v : Good γ d root x k y j r) : View γ d x k y j r := by
  simp only [Good,goodN,BoolCode.either_iff,BoolCode.both_iff,BoolCode.test_iff] at v
  rcases v with ⟨rfl,rfl,rfl,rfl,rfl⟩ | ⟨dr,dk,dj,b,w,h,z⟩ | ⟨dr,v,z⟩
  · exact .initial
  · rw [dr,dk,dj]
    exact .build b w h z
  · rw [dr];exact .value v z

theorem Good.start (γ d root : M) : Good γ d root dot (put 0 Z Z) dot (put 0 Z Z) Z := by
  simp only [Good,goodN,BoolCode.either_iff,BoolCode.both_iff,BoolCode.test_iff]
  exact .inl ⟨trivial,trivial,trivial,trivial,trivial⟩

theorem Good.build (x y root : M)
    (a : Typed actual d Z g p t u) (b : BodyOK W γ p)
    (h : Entries actual W γ d l m g e) (f : Kont actual runTime γ d k j t s) :
    Good γ d root x (put 1 (pairN p l) k) y (put 1 (pairN (F p) m) j) (building t g u e s) := by
  simp only [Good,goodN,BoolCode.either_iff,BoolCode.both_iff,BoolCode.test_iff]
  apply Or.inr;apply Or.inl
  simp only [building,put,ip,pool,scope,dOf,namesOf,typesOf,ticketOf,outOf,
    headCons,tailCons,fstPair,sndPair]
  exact ⟨trivial,trivial,trivial,a,b,h,f⟩

theorem Good.ready (root : M) (a : Holds actual W γ d x y t c)
    (f : Kont actual runTime γ d k j t s) : Good γ d root x k y j (Data.ready t c s) := by
  simp only [Good,goodN,BoolCode.either_iff,BoolCode.both_iff,BoolCode.test_iff]
  apply Or.inr;apply Or.inr
  simp only [Data.ready,scope,dOf,typesOf,outOf,tailCons,fstPair,sndPair]
  exact ⟨trivial,a,f⟩

theorem Good.active (v : Good γ d root x k y j r) : k ≠ Z ∧ j ≠ Z := by
  cases v.view with
  | initial | build => exact ⟨Equations.nz _,Equations.nz _⟩
  | value _ s => exact s.active

def Adv (γ d root x k y j rows : M) :=
  let digit := Exec.emit root (head k)
  let p := P (Exec.ticketDispatch d root x (tail k) (head k))
  let q := P (Exec.dispatch γ d y (tail j) (head j) digit)
  Good γ d root (F p) (G p) (F q) (G q) rows

theorem advances {b x' k' y' j' digit : M} {op : Nat}
    (v : Exec.Rule d γ root x k y j op u b (out x' k') (out y' j') digit)
    (a : Good γ d root x' k' y' j' r) :
    Adv γ d root x (put op u k) y (put op b j) r := by
  simp only [Adv,put,headCons,tailCons,v.output,v.privateStep,v.publicStep,out,predS,fstPair,sndPair]
  exact a

#print axioms Good.active
#print axioms advances
end Aperture.PRA.Finite.Expr.Data

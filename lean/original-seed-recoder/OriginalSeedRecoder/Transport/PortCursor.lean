import OriginalSeedRecoder.Transport.PortDelayLift

/-! Only eight inherited requests are needed to prove weakening-invariance of transport. Even the request under the implication consequent is a PR expression in the parent. -/
namespace Aperture.PRA.Finite.Expr.Plain
open Bridge Code Rows
open Aperture.PRA.Finite.Printer
open Exec (eqv eqvLit litEq Select eqvHit eqvMiss)
open BoolCode (both either)
variable {M : Type} [Ops M] [Model M]
open Checker (underM)
namespace Cursor

def put (v s a i n f r l u : M) := pairN a (frameN v s i n f r l u)

def unpack {α : Type} (q : M → M → M → M → M → M → M → M → M → α) (z : M) :=
  let e := G z
  let tail := G (G (G (G e)))
  q (F e) (F (G e)) (F z) (F (G (G e))) (F (G (G (G e))))
    (F tail) (F (G tail)) (F (G (G tail))) (G (G (G tail)))

theorem unpackPut {α : Type} (q : M → M → M → M → M → M → M → M → M → α)
    (v s a i n f r l u : M) :
    unpack q (put v s a i n f r l u) = q v s a i n f r l u := by
  simp only [unpack,put,frameN,fstPair,sndPair]

theorem putAll (z : M) : ∃ v s a i n f r l u, z = put v s a i n f r l u := by
  let e := G z
  let t := G (G (G (G e)))
  exact ⟨F e,F (G e),F z,F (G (G e)),F (G (G (G e))),F t,F (G t),F (G (G t)),
    G (G (G t)), by simp only [put,frameN,t,e,pair_decode]⟩

inductive Side | neg | impL | impR | andL | orL | second | all | ex

def request (b : Side) (v s a i n f r l u : M) :=
  let d := G a
  let t := F d
  let y := G d
  let k := S l ⊕ₚ delayN (S s) i y
  let m := S (S (S l))
  let j := underM (S s) i t
  let w := newLN t (S l)
  match b with
  | .neg => put v s d i n r f (S l) (useN (S l ⊕ₚ delayN (S s) i d) l)
  | .impL => put v s t i n r f k (useN (k ⊕ₚ delayN (S s) i t) l)
  | .impR => put v s y i n f r (S l) (feedN u (congrN v s t i n r f k (useN (k ⊕ₚ delayN (S s) i t) l)))
  | .andL => put v s t i n f r m (useN (m ⊕ₚ delayN (S s) i t) (S l))
  | .orL => put v s t i n f r m (useN (m ⊕ₚ delayN (S s) i t) (S (S l)))
  | .second => put v s y i n f r m (useN (m ⊕ₚ delayN (S s) i y) (S (S l)))
  | .all => put v s y j (newNN t (S l) n) f r w (inputUN t l (w ⊕ₚ delayN (S s) j y))
  | .ex => put v s y j (newNN t (S l) n) f r (S w) (useN (S w ⊕ₚ delayN (S s) j y) w)

def same (v s a i n f r l u : M) :=
  congrN v s (Checker.liftM (S s) (S i) a) i n f r l u = congrN v s a i n f r l u
def requests (b : Side) : Num (M:=M) (unpack (request b)) :=
  ⟨unpack (request b) sym, by
    intro z;cases b <;> simp only [unpack,request,put,underM,sym,omega_quote]⟩

def sameTest : Test (M:=M) (unpack same) := by
  refine Test.eq ⟨unpack (fun v s a i n f r l u =>
      congrN v s (Checker.liftM (S s) (S i) a) i n f r l u) sym,?_⟩
    ⟨unpack congrN sym,?_⟩
  · intro z;simp only [unpack,Checker.liftM,readN,result,sym,omega_quote]
  · intro z;simp only [unpack,sym,omega_quote]

theorem splitting (localStep : ∀ v s a i n f r l u : M,
      (∀ b, F (request b v s a i n f r l u) <ₚ a → unpack same (request b v s a i n f r l u)) →
      same v s a i n f r l u) (v s a i n f r l u : M) : same v s a i n f r l u := by
  let test := sameTest (M:=M)
  let cases := [Side.neg,.impL,.impR,.andL,.orL,.second,.all,.ex]
  let code := fun b => (requests (M:=M) b).code
  have all : ∀ z : M, at1 test.code z = O := by
    apply treeInduction first _ (cases.map code)
    intro z ih
    obtain ⟨v,s,a,i,n,f,r,l,u,rfl⟩ := putAll z
    rw [test.eval,unpackPut]
    apply localStep
    intro b
    have j := ih (code b) (List.mem_map.mpr ⟨b,by cases b <;> simp [cases],rfl⟩)
    unfold code at j
    rw [(requests b).eval,unpackPut,fE,fE,put,fstPair,test.eval] at j
    exact j
  have r := (test.eval _).mp (all (put v s a i n f r l u))
  rw [unpackPut] at r
  exact r

#print axioms splitting
end Cursor
end Aperture.PRA.Finite.Expr.Plain

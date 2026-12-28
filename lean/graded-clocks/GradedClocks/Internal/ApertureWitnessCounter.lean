import GradedClocks.Internal.ApertureWitnessPR
import GradedClocks.Internal.ApertureBridge

/-! The failure extractor from an actual negative oracle term.
No bit law is assumed on the submitted PR checker. A branch is delayed,
so the purported refutation is not run at a rejected edge. -/
namespace Aperture.Bridge.Counter
open Pure.Oracle Descent
open Aperture.Pure (extend)
open Arith (N method)
abbrev Op := Syntax.Proper.arr N N
abbrev J := Syntax.Proper.arr Op N
abbrev Bad := Syntax.Proper.arr J N
abbrev Guard := Syntax.Proper.arr N (.arr Bad N)
abbrev Pre := Syntax.Proper.arr Guard N
abbrev Locals := [Bad,N,Pre,Op]

def mask (p : PR 2) := Code.eqIf p (Code.inc .zero) (Code.inc .zero) .zero

theorem runMask (p : PR 2) (y x : Nat) :
    test (mask p) y x = if test p y x = 1 then 1 else 0 := by
  rw [mask,test,Code.runEq]
  rfl

-- Entry: alleged refutation, edge index, negative proof, oracle.
def probe (p : PR 2) : E := .bind (.succ 1)
  (.bind (.call 4 2) (.bind (.call 5 1) (Arith.emit (mask p) Fin.val)))

def probeTyped (p : PR 2) : Check Locals (probe p) N :=
  .bind (.succ rfl) (.bind (a := N) (.call (a := N) rfl rfl)
    (.bind (a := N) (.call (a := N) rfl rfl)
      (Arith.checked (mask p) _ Fin.val (by
        intro i; exact Fin.cases rfl (fun j =>
          Fin.cases rfl (fun k => Fin.elim0 k) j) i))))

def localEnv (h : Data) (n : Nat) (u : Data) :=
  extend h (extend (.num n) (extend u initial))

theorem probeRun (g : Stream) (p : PR 2) (h : Data) (n : Nat) (u : Data) :
    Run g (.run (probe p) (localEnv h n u))
      (.num (if test p (g (n+1)) (g n) = 1 then 1 else 0)) := by
  rw [← runMask]
  refine .bind (.succ (n := n) rfl) ?_
  apply Run.bind (Run.call (Run.read (i := n)))
  apply Run.bind (Run.call (Run.read (i := n+1)))
  exact Arith.run g _ _ Fin.val (cons (g (n+1)) (cons (g n) Fin.elim0)) (by
    intro i; exact Fin.cases rfl (fun j => Fin.cases rfl (fun k => Fin.elim0 k) j) i)

-- The once-only branch applies h to λk.k 0. In its body the four
-- newest slots are the previous result, iteration index, mask and h.
def tru : E := .bind .zero (.call 1 0)
def once : E := .bind (.lam tru) (.call 4 0)
def respond (p : PR 2) : E :=
  .bind (probe p) (.bind (.lam (.lam once)) (.recN 3 0 1))

def respondTyped (p : PR 2) : Check Locals (respond p) N :=
  .bind (probeTyped p)
    (.bind (a := method)
      (.lam (.lam (.bind (a := J) (.lam (.bind .zero (.call (a := N) rfl rfl)))
        (.call (a := J) rfl rfl)))) (.recN rfl rfl rfl))

def answer (p : PR 2) (u : E) : E :=
  .bind u (.bind (.lam (.lam (respond p))) (.call 1 0))

def answerTyped (p : PR 2) {u} (hu : Check [Op] u Pre) :
    Check [Op] (answer p u) N :=
  .bind hu (.bind (a := Guard) (.lam (.lam (respondTyped p)))
    (.call (a := Guard) rfl rfl))

abbrev Pred := Data → Prop
def Comp (g : Stream) (R : Pred) (j : Job) := ∃ x, Run g j x ∧ R x
def Arr (g : Stream) (A B : Pred) : Pred :=
  fun f => ∀ x, A x → Comp g B (.invoke f x)

variable (p : PR 2) (g : Stream)

def R : Pred := fun x => ∃ i, x = .num i ∧ test p (g (i+1)) (g i) ≠ 1
def Elem (n : Nat) : Pred :=
  fun v => v = .num 0 ∧ test p (g (n+1)) (g n) = 1
def TrueAt (n : Nat) := Arr g (Arr g (Elem p g n) (R p g)) (R p g)
def FalseAt (n : Nat) := Arr g (TrueAt p g n) (R p g)
def Protect : Pred := fun k => ∀ n, Comp g (Arr g (FalseAt p g n) (R p g))
    (.invoke k (.num n))

theorem trueIntro (n : Nat) (he : test p (g (n+1)) (g n) = 1) (ρ) :
    TrueAt p g n (.clos tru ρ) := by
  intro k hk
  obtain ⟨y,hy,ok⟩ := hk (.num 0) ⟨rfl,he⟩
  exact ⟨y,.beta (.bind .zero (.call hy)),ok⟩

theorem rejected (n : Nat) (h u : Data) (e : test p (g (n+1)) (g n) ≠ 1) :
    Run g (.run (respond p) (localEnv h n u)) (.num n) := by
  have read := probeRun g p h n u
  rw [ite_eq_right e] at read
  exact .bind read (.bind .lam (.recN (n := 0) rfl .base))

theorem accepted (n : Nat) (h u : Data) (e : test p (g (n+1)) (g n) = 1)
    (hh : FalseAt p g n h) : Comp g (R p g) (.run (respond p) (localEnv h n u)) := by
  have read := probeRun g p h n u
  rw [ite_eq_left e] at read
  let atOnce := extend (.num n) (extend (.num 0) (extend (.num 1) (localEnv h n u)))
  obtain ⟨y,call,ok⟩ := hh _ (trueIntro p g n e atOnce)
  exact ⟨y,.bind read (.bind .lam (.recN (n := 1) rfl
    (.step .base (.advance (.beta .lam) (.beta (.bind .lam (.call call))))))),ok⟩

theorem protects (u : Data) :
    Protect p g (.clos (.lam (respond p)) (extend u initial)) := by
  intro n
  refine ⟨_,.beta .lam,?_⟩
  intro h hh
  by_cases e : test p (g (n+1)) (g n) = 1
  · obtain ⟨y,hy,ok⟩ := accepted p g n h u e hh
    exact ⟨y,.beta hy,ok⟩
  · exact ⟨_,.beta (rejected p g n h u e),n,rfl,e⟩

structure Negative where
  term : E
  typed : Check [Op] term Pre
  sound : ∀ g, Comp g (Arr g (Protect p g) (R p g)) (.run term initial)

def discharge (w : Negative p) : Source := ⟨answer p w.term,answerTyped p w.typed⟩

theorem computes (w : Negative p) :
    ∃ i, Run g (.run (discharge p w).term initial) (.num i) ∧
      test p (g (i+1)) (g i) ≠ 1 := by
  obtain ⟨u,hu,ok⟩ := w.sound g
  obtain ⟨_,ha,i,rfl,bad⟩ := ok _ (protects p g u)
  exact ⟨i,.bind hu (.bind .lam (.call ha)),bad⟩

theorem adequate (w : Negative p) (i : Nat)
    (h : Run g (.run (discharge p w).term initial) (.num i)) :
    test p (g (i+1)) (g i) ≠ 1 := by
  obtain ⟨j,hj,bad⟩ := computes p g w
  exact Data.num.inj (hj.unique h) ▸ bad

theorem maskNodes :
    Arith.budget (mask p) = 2 * Arith.budget p + 65 := by
  simp only [mask,Code.eqIf,Code.chooseZero,Code.add,Code.sub,Code.two,Code.one,
    Code.plus,Code.minus,Code.inc,Code.pred,Arith.budget,Arith.total,Fin.cases_zero,Fin.cases_succ]
  omega

theorem answerNodes (u : E) :
    Arith.nodes (answer p u) = Arith.nodes u + 2 * Arith.budget p + 87 := by
  simp only [answer,respond,probe,once,tru,Arith.nodes,Arith.count,maskNodes]
  omega

end Aperture.Bridge.Counter

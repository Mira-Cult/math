import GradedClocks.Internal.ApertureReflectRec

/-! The literal Total and Unique conjuncts of Bridge.WO at the graph
    of the actual external function. Both witnesses are programs in
    Oracle.Check, not proofs chosen from the truth value of a test. -/
namespace Aperture.Bridge.Track
open Pure.Oracle Descent
open Aperture.Pure (extend)
open Syntax (Proper)
open Arith (N)
open Counter (Comp Arr)
open Positive (fn jt andT exT PRel Real Reals J All Both Atom Ex ty)
open Z3Source (Fm NumTm)

def DGraph (g : Stream) (t : Nat) : PRel :=
  fun v => v = .num 0 ∧ ∃ i, t = Formula.pair i (g i)
def relation (g : Stream) (R : PRel) : Real :=
  fun t => J g R (DGraph g t)

def total : Fm := .all .nat (.ex .nat (graph (.var 1) (.var 0)))
def unique : Fm := .all .nat (.all .nat (.all .nat
  (.imp (.and (graph (.var 2) (.var 1)) (graph (.var 2) (.var 0)))
    (.eqN (.var 1) (.var 0)))))
def pack : Fm := .and total unique

abbrev typ := Syntax.insert (jt N) 0 0 (ty pack)
abbrev totalTy := fn N (exT (jt N))
abbrev uniqueTy := fn N (fn N (fn N (fn (andT (jt N) (jt N)) (jt N))))
theorem shape : typ = andT totalTy uniqueTy := rfl

variable {g : Stream} {ρ : Pure.Oracle.Env} {Γ : List Proper} {R : PRel}
  {q i x y : Nat} {u w : Data}

theorem atPairIff : DGraph g (Formula.pair i x) u ↔ u = .num 0 ∧ x = g i := by
  constructor
  · rintro ⟨hu,j,e⟩
    obtain ⟨rfl,hx⟩ := Reflect.separate e
    exact ⟨hu,hx⟩
  · rintro ⟨hu,rfl⟩
    exact ⟨hu,i,rfl⟩

theorem atPair (g : Stream) (i x : Nat) {d : Data} (h : DGraph g (Formula.pair i x) d) :
    x = g i := (atPairIff.mp h).2

theorem atUnique (a : DGraph g (Formula.pair i x) u)
    (b : DGraph g (Formula.pair i y) w) : x = y :=
  (atPairIff.mp a).2.trans (atPairIff.mp b).2.symm

abbrev At (g : Stream) (R : PRel) (i x : Nat) :=
  relation g R (Formula.pair i x)
abbrev InhabitedAt (g : Stream) (R : PRel) :=
  All g fun i => Ex g R (At g R i)
abbrev UniqueAt (g : Stream) (R : PRel) :=
  All g fun i => All g fun x => All g fun y =>
    Arr g (Both g R (At g R i x) (At g R i y)) (Atom g R x y)

theorem exactMeaning (g R v σ) :
    Positive.sem g R v (Formula.push (relation g R) σ) pack =
      Both g R (InhabitedAt g R) (UniqueAt g R) := rfl

-- λi. let y = oracle i; ⟨y, λk.k 0⟩
def totalTerm (q : Nat) : E :=
  .lam (.bind (.call (q+1) 0) (Positive.offer 0 (.lam Counter.tru)))

def totalTyped (hq : Γ[q]? = some Counter.Op) : Check Γ (totalTerm q) totalTy :=
  .lam (.bind (a := N) (.call (a := N) hq rfl)
    (Positive.offerTyped rfl (.lam (.bind .zero (.call (a := N) rfl rfl)))))

theorem trueAt (g R i ρ) : At g R i (g i) (.clos Counter.tru ρ) := by
  intro k hk
  obtain ⟨y,hy,ok⟩ := hk (.num 0) (atPairIff.mpr ⟨rfl,rfl⟩)
  exact ⟨y,.beta (.bind .zero (.call hy)),ok⟩

theorem totalSound (g R) (hq : ρ q = .oracle) :
    Comp g (InhabitedAt g R) (.run (totalTerm q) ρ) := by
  refine ⟨_,.lam,?_⟩
  intro i
  have call : Run g (.invoke (ρ q) (.num i)) (.num (g i)) := by rw [hq]; exact .read
  let σ := extend (.num (g i)) (extend (.num i) ρ)
  obtain ⟨r,hr,ok⟩ := Positive.offerSound (ρ := σ) (P := At g R i) (i := 0)
    (n := g i) (R := R) (a := .lam Counter.tru) rfl ⟨_,.lam,trueAt g R i σ⟩
  exact ⟨r,.beta (.bind (.call call) hr),ok⟩

-- λi x y c k. c (λu w. u (λa. w (λb. k a)))
-- At the innermost call, a is the actual left payload. Its value
-- must be 0; its graph evidence alone is not enough for equality.
def weave : E := .bind (.lam (.bind (.lam (.call 4 1)) (.call 2 0))) (.call 2 0)
def uniqueBody : E := .bind (.lam (.lam weave)) (.call 2 0)
def uniqueTerm : E := .lam (.lam (.lam (.lam (.lam uniqueBody))))

def uniqueTyped (Γ) : Check Γ uniqueTerm uniqueTy :=
  .lam (.lam (.lam (.lam (.lam
    (.bind (a := fn (jt N) (fn (jt N) N))
      (.lam (.lam (.bind (a := fn N N)
        (.lam (.bind (a := fn N N) (.lam (.call (a := N) rfl rfl))
          (.call (a := fn N N) rfl rfl))) (.call (a := fn N N) rfl rfl))))
      (.call (a := fn (jt N) (fn (jt N) N)) rfl rfl))))))

theorem uniqueness (g R i x y ρ) :
    Arr g (Both g R (At g R i x) (At g R i y)) (Atom g R x y)
      (.clos (.lam uniqueBody) ρ) := by
  intro c hc
  refine ⟨_,.beta .lam,?_⟩
  intro k hk
  let σ := extend k (extend c ρ)
  have takeBoth : Arr g (At g R i x) (Arr g (At g R i y) R) (.clos (.lam weave) σ) := by
    intro u hu
    refine ⟨_,.beta .lam,?_⟩
    intro w hw
    let δ := extend w (extend u σ)
    have left : Arr g (DGraph g (Formula.pair i x)) R
        (.clos (.bind (.lam (.call 4 1)) (.call 2 0)) δ) := by
      intro a ha
      have right : Arr g (DGraph g (Formula.pair i y)) R
          (.clos (.call 4 1) (extend a δ)) := by
        intro b hb
        obtain ⟨r,hr,ok⟩ := hk a ⟨ha.1,atUnique ha hb⟩
        exact ⟨r,.beta (.call hr),ok⟩
      obtain ⟨r,hr,ok⟩ := hw _ right
      exact ⟨r,.beta (.bind .lam (.call hr)),ok⟩
    obtain ⟨r,hr,ok⟩ := hu _ left
    exact ⟨r,.beta (.bind .lam (.call hr)),ok⟩
  obtain ⟨r,hr,ok⟩ := hc _ takeBoth
  exact ⟨r,.beta (.bind .lam (.call hr)),ok⟩

theorem uniqueSound (g R ρ) : Comp g (UniqueAt g R) (.run uniqueTerm ρ) :=
  ⟨_,.lam,fun i => ⟨_,.beta .lam,fun x => ⟨_,.beta .lam,fun y =>
    ⟨_,.beta .lam,uniqueness g R i x y _⟩⟩⟩⟩

def proof (q : Nat) := Positive.join (totalTerm q) uniqueTerm

def checked (hq : Γ[q]? = some Counter.Op) : Check Γ (proof q) typ :=
  Positive.joinTyped (totalTyped hq) (uniqueTyped _)

theorem sound (g R v σ) (hq : ρ q = .oracle) :
    Comp g (Positive.sem g R v (Formula.push (relation g R) σ) pack)
      (.run (proof q) ρ) :=
  Positive.joinSound (totalSound g R hq) (fun _ _ => uniqueSound g R _)

theorem size (q : Nat) : Arith.nodes (proof q) = 34 := by
  simp only [proof,Positive.join,Positive.pairBody,totalTerm,Positive.offer,
    Counter.tru,uniqueTerm,uniqueBody,weave,Arith.nodes]

end Aperture.Bridge.Track

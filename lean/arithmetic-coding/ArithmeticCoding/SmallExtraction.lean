import ArithmeticCoding.RegisterCompiler
import ArithmeticCoding.PrimitiveOps

/-!
# Witness extraction after reduction to small sequents

Search terms · existential block | Σ₁ induction | relative primitive recursion |
two-sided candidate extraction | proof to program | first failed edge

This is the candidate pass of the bounded-loop argument §2. Every formula
is a relative primitive recursive test on a witness tuple and an assignment,
each packed by the published diagonal pairing. Conjunction packs input
contexts and disjunction packs output contexts. In particular success of
the output test means that *some* output slot has a valid candidate.
Projection, injection and structural transformations are actual programs.

The input is a proof in the small fragment below. Removing cuts on other
formulas and translating an arbitrary second-order proof into this fragment
are separate obligations.
-/
set_option autoImplicit false

namespace Ground.Small
open Aperture.Bridge Aperture.Batch
abbrev Block := RPR 2
abbrev Term := RPR 1
abbrev Stream := Nat → Nat

namespace Op
variable {n : Nat}

def app (a : Term) (u : RPR n) : RPR n := .comp a (Fin.cases u Fin.elim0)
def app₂ (a : Block) (u v : RPR n) : RPR n :=
  .comp a (Fin.cases u (Fin.cases v Fin.elim0))
def val (a : Term) (f : Stream) (x : Nat) := a.eval f (cons x Fin.elim0)
def run (a : Block) (f : Stream) (u v : Nat) := a.eval f (cons u (cons v Fin.elim0))

theorem evApp (a : Term) (u : RPR n) (f : Stream) (s) :
    (app a u).eval f s = val a f (u.eval f s) := by
  unfold app val
  rw [RPR.eval]
  congr 1
  funext i
  exact Fin.cases rfl (fun j => Fin.elim0 j) i

theorem evApp₂ (a : Block) (u v : RPR n) (f : Stream) (s) :
    (app₂ a u v).eval f s = run a f (u.eval f s) (v.eval f s) := by
  unfold app₂ run
  rw [RPR.eval]
  congr 1
  funext i
  refine Fin.cases rfl (fun j => ?_) i
  exact Fin.cases rfl (fun k => Fin.elim0 k) j

def pair (a b : RPR n) : RPR n :=
  app₂ (.embed (Aperture.Code.pair (.proj 0) (.proj 1))) a b
def left (a : RPR n) := app (.embed Aperture.Code.first) a
def right (a : RPR n) := app (.embed Aperture.Code.second) a
def pick (a b c : RPR n) : RPR n :=
  .comp (.embed (Aperture.Code.chooseZero (.proj 0) (.proj 1) (.proj (2 : Fin 3))))
    (Fin.cases a (Fin.cases b (fun _ => c)))
def one : RPR n := app .succ .zero

theorem evPair (a b : RPR n) (f : Stream) (s) :
    (pair a b).eval f s = encode (a.eval f s) (b.eval f s) := by
  rw [pair, evApp₂, run, RPR.embed_eval, Aperture.Code.runPair]
  rfl

theorem evLeft (a : RPR n) (f : Stream) (s) :
    (left a).eval f s = (decode (a.eval f s)).1 := by
  rw [left, evApp, val, RPR.embed_eval]
  exact Aperture.Code.runFirst _

theorem evRight (a : RPR n) (f : Stream) (s) :
    (right a).eval f s = (decode (a.eval f s)).2 := by
  rw [right, evApp, val, RPR.embed_eval]
  exact Aperture.Code.runSecond _

theorem evPick (a b c : RPR n) (f : Stream) (s) :
    (pick a b c).eval f s = if a.eval f s = 0 then b.eval f s else c.eval f s := by
  rw [pick, RPR.eval, RPR.embed_eval, Aperture.Code.runChoose]
  rfl
end Op
open Op

def Sat (a : Block) (f : Stream) (w x : Nat) := run a f w x = 0

/-- A quantifier-free matrix ignores the witness coordinate. -/
def atom (a : Term) : Block := app a (.proj 1)
def top : Block := .zero
def bot : Block := one
def join (a b : Block) : Block :=
  pick (app₂ a (left (.proj 0)) (.proj 1)) .zero (app₂ b (right (.proj 0)) (.proj 1))
def meet (a b : Block) : Block :=
  pick (app₂ a (left (.proj 0)) (.proj 1)) (app₂ b (right (.proj 0)) (.proj 1)) one
def neg (a : Term) : Block := pick (atom a) one .zero
def inst (a : Block) (t : Term) : Block :=
  app₂ a (.proj 0) (pair (app t (.proj 1)) (.proj 1))
def up (a : Block) : Block := app₂ a (.proj 0) (right (.proj 1))
def ex (a : Block) : Block :=
  app₂ a (right (.proj 0)) (pair (left (.proj 0)) (.proj 1))
def next (a : Block) : Block :=
  app₂ a (.proj 0) (pair (app .succ (left (.proj 1))) (right (.proj 1)))

section
variable (a b : Block) (t : Term) (f : Stream) (w x : Nat)
theorem satAtom : Sat (atom t) f w x ↔ val t f x = 0 := by
  unfold Sat run atom
  rw [evApp]
  rfl

theorem satNeg : Sat (neg t) f w x ↔ val t f x ≠ 0 := by
  unfold Sat run neg
  rw [evPick]
  change (if run (atom t) f w x = 0 then 1 else 0) = 0 ↔ _
  rw [show run (atom t) f w x = val t f x from evApp t (.proj 1) f (cons w (cons x Fin.elim0))]
  simp

theorem satJoin : Sat (join a b) f w x ↔
    Sat a f (decode w).1 x ∨ Sat b f (decode w).2 x := by
  unfold Sat run join
  rw [evPick, evApp₂, evLeft, evApp₂, evRight]
  change (if run a f (decode w).1 x = 0 then 0 else run b f (decode w).2 x) = 0 ↔ _
  split <;> simp_all [run]

theorem satMeet : Sat (meet a b) f w x ↔
    Sat a f (decode w).1 x ∧ Sat b f (decode w).2 x := by
  unfold Sat run meet
  rw [evPick, evApp₂, evLeft, evApp₂, evRight]
  change (if run a f (decode w).1 x = 0 then run b f (decode w).2 x else 1) = 0 ↔ _
  split <;> simp_all [run]

theorem satInst : Sat (inst a t) f w x ↔ Sat a f w (encode (val t f x) x) := by
  unfold Sat run inst
  rw [evApp₂, evPair, evApp]
  rfl

theorem satUp (i : Nat) : Sat (up a) f w (encode i x) ↔ Sat a f w x := by
  unfold Sat run up
  rw [evApp₂, evRight]
  change Sat a f w (decode (encode i x)).2 ↔ _
  rw [decoded]
  rfl

theorem satEx : Sat (ex a) f w x ↔ Sat a f (decode w).2 (encode (decode w).1 x) := by
  unfold Sat run ex
  rw [evApp₂, evRight, evPair, evLeft]
  rfl

theorem satNext (i : Nat) : Sat (next a) f w (encode i x) ↔ Sat a f w (encode (i+1) x) := by
  unfold Sat run next
  rw [evApp₂, evPair, evApp, evLeft, evRight]
  change Sat a f w (encode ((decode (encode i x)).1 + 1) (decode (encode i x)).2) ↔ _
  rw [decoded]
  rfl
end

/-- The test for a failed adjacent comparison reads the leading variable. -/
def binder (p : PR 2) : Term :=
  let i : Term := left (.proj 0)
  let b := app₂ (.embed p) (app .ask (app .succ i)) (app .ask i)
  pick b .zero (pick (app (.embed Aperture.Code.pred) b) one .zero)

def failure (p : PR 2) := ex (atom (binder p))

theorem valBinder (p : PR 2) (f : Stream) (i x : Nat) :
    val (binder p) f (encode i x) = 0 ↔ test p (f (i+1)) (f i) ≠ 1 := by
  unfold binder val
  simp only [evPick, evApp₂, evApp, evLeft]
  simp only [val, run, RPR.eval, cons, Fin.cases_zero, decoded, RPR.embed_eval]
  change (if test p (f (i+1)) (f i) = 0 then 0
          else if Aperture.Code.unary Aperture.Code.pred (test p (f (i+1)) (f i)) = 0
          then 1 else 0) = 0 ↔ _
  rw [Aperture.Code.runPred]
  split
  · omega
  · split <;> omega

/-- Partial evaluation with unknown variables and unknown oracle. It can
still certify a ground arithmetic initial, even under unused parameters. -/
def known {n : Nat} (p : RPR n) (s : Fin n → Option Nat) : Option Nat :=
  match p with
  | .zero => some 0
  | .succ => (s 0).map Nat.succ
  | .proj i => s i
  | .ask => none
  | .comp a xs => known a fun i => known (xs i) s
  | .recN b step =>
    let t := fun i => s i.succ
    (s 0).bind fun j =>
      Nat.rec (known b t)
        (fun i z => known step (Fin.cases z (Fin.cases (some i) t))) j

def Fits (u : Option Nat) (x : Nat) := ∀ y, u = some y → y = x

theorem known_sound {n : Nat} (p : RPR n) (f : Stream) (s : Fin n → Option Nat)
    (v : Fin n → Nat) (h : ∀ i, Fits (s i) (v i)) : Fits (known p s) (p.eval f v) := by
  induction p with
  | zero => intro y e; exact (Option.some.inj e).symm
  | proj i => exact h i
  | ask => intro y e; cases e
  | succ =>
    rw [known, RPR.eval]
    cases e : s 0 with
    | none => intro y a; cases a
    | some k =>
      rw [h _ k e]
      intro y a
      exact (Option.some.inj a).symm
  | comp a xs ih ihs =>
    rw [known, RPR.eval]
    exact ih _ _ (fun i => ihs i _ _ h)
  | recN b step ih ihs =>
    rw [known, RPR.eval]
    cases e : s 0 with
    | none => intro y a; cases a
    | some k =>
      rw [h _ k e]
      simp only [Option.bind_some]
      generalize v 0 = j
      induction j with
      | zero => exact ih _ _ (fun i => h i.succ)
      | succ j hstep =>
        refine ihs _ _ ?_
        intro i
        refine Fin.cases hstep (fun k => ?_) i
        refine Fin.cases ?_ (fun k' => h k'.succ) k
        intro y a
        exact (Option.some.inj a).symm

/-- Instantiate a quantified formula from the outer scope with a term
in the scope of one more eigenvariable. -/
def outer (a : Block) (t : Term) : Block :=
  app₂ a (.proj 0) (pair (app t (.proj 1)) (right (.proj 1)))

theorem satOuter (a : Block) (t : Term) (f : Stream) (w x : Nat) :
    Sat (outer a t) f w x ↔ Sat a f w (encode (val t f x) (decode x).2) := by
  unfold Sat run outer
  rw [evApp₂, evPair, evApp, evRight]
  rfl

/-- A uniform family of strict comparisons, using any published unary
primitive recursive measure. No monotonicity or injectivity is assumed. -/
def below (m : PR 1) : PR 2 :=
  Aperture.Code.ltIf (Aperture.Code.one m (.proj 0)) (Aperture.Code.one m (.proj 1))
    (Aperture.Code.inc .zero) .zero

theorem below_iff (m : PR 1) (y x : Nat) :
    test (below m) y x = 1 ↔ Aperture.Code.unary m y < Aperture.Code.unary m x := by
  rw [test, below, Aperture.Code.runLt, Aperture.Code.runOne, Aperture.Code.runOne]
  change (if Aperture.Code.unary m y < Aperture.Code.unary m x then 1 else 0) = 1 ↔ _
  simp

def index : Term := left (.proj 0)
def reading (m : PR 1) (t : Term) : Term := app (.embed m) (app .ask t)
def stopAt (m : PR 1) : Term := app .succ (reading m .zero)
def estimate (m : PR 1) : Block :=
  atom (app₂ (.embed Aperture.Code.minus) (reading m .zero)
          (app₂ (.embed Aperture.Code.plus) index (reading m index)))

theorem atStop (m : PR 1) (f : Stream) (x : Nat) :
    val (stopAt m) f x = Aperture.Code.unary m (f 0) + 1 := by
  unfold val stopAt reading
  rw [evApp, evApp, evApp]
  change ((RPR.embed m).eval f (cons (f 0) Fin.elim0)) + 1 = _
  rw [RPR.embed_eval]
  rfl

theorem atIndex (i x : Nat) (f : Stream) : val index f (encode i x) = i := by
  unfold val index
  rw [evLeft]
  change (decode (encode i x)).1 = i
  rw [decoded]

theorem atEstimate (m : PR 1) (f : Stream) (w i x : Nat) :
    Sat (estimate m) f w (encode i x) ↔
      Aperture.Code.unary m (f i) + i ≤ Aperture.Code.unary m (f 0) := by
  rw [estimate, satAtom, val]
  unfold reading
  simp only [evApp₂, evApp, run, RPR.embed_eval, val]
  change test Aperture.Code.minus (m.eval (cons (f 0) Fin.elim0))
    (test Aperture.Code.plus (val index f (encode i x))
     (m.eval (cons (f (val index f (encode i x))) Fin.elim0))) = 0 ↔ _
  rw [Aperture.Code.runMinus, Aperture.Code.runPlus, atIndex]
  exact Nat.sub_eq_zero_iff_le

/-- Three fixed quantifier-free arithmetic initial schemata for the
single-coordinate instance of §4. Their validity is checked below.
There is no field for a proposed output tuple or a well-foundedness proof. -/
inductive Arithmetic : Block → Block → Type where
  | closed (t : Term) (ok : known t (fun _ => none) = some 0) : Arithmetic top (atom t)
  | zero (m : PR 1) : Arithmetic top (inst (estimate m) .zero)
  | lower (m : PR 1) : Arithmetic (estimate m)
      (join (outer (atom (binder (below m))) index) (next (estimate m)))
  | exhausted (m : PR 1) : Arithmetic (inst (estimate m) (stopAt m)) bot

theorem Arithmetic.sound {g d} (h : Arithmetic g d) (f : Stream) (w v x : Nat)
    (a : Sat g f w x) : Sat d f v x := by
  cases h with
  | closed t ok =>
    rw [satAtom]
    exact (known_sound t f (fun _ => none) (cons x Fin.elim0)
      (fun _ _ e => nomatch e) _ ok).symm
  | zero m =>
    rw [satInst, atEstimate]
    exact Nat.le_refl _
  | lower m =>
    obtain ⟨i,y, rfl⟩ : ∃ i y, x = encode i y := ⟨_,_,(encoded x).symm⟩
    rw [atEstimate] at a
    rw [satJoin, satOuter, satAtom, valBinder, atIndex, Ne, below_iff, satNext, atEstimate]
    omega
  | exhausted m =>
    rw [satInst, atEstimate, atStop] at a
    omega

/-- Proof syntax of the reduced fragment. A fresh induction or existential
variable is the leading coordinate of a new assignment. The arithmetic
initials use the fixed partial evaluator or a fixed arithmetic schema.
The matrix connective rules operate on arbitrary subtrees of packed contexts
by composing with the structural projections and injections. -/
inductive Proof : Block → Block → Type where
  | ax (a : Block) : Proof a a
  | truth (a : Block) : Proof a top
  | absurd (a : Block) : Proof bot a
  | arithmetic {g d} : Arithmetic g d → Proof g d
  | trans {a b c} : Proof a b → Proof b c → Proof a c
  | both {a b c} : Proof a b → Proof a c → Proof a (meet b c)
  | first (a b) : Proof (meet a b) a
  | second (a b) : Proof (meet a b) b
  | leftIn (a b) : Proof a (join a b)
  | rightIn (a b) : Proof b (join a b)
  | casesOf {a b c} : Proof a c → Proof b c → Proof (join a b) c
  | distribute (g a b) : Proof (meet g (join a b)) (join (meet g a) (meet g b))
  | excluded (t : Term) : Proof top (join (atom t) (neg t))
  | clash (t : Term) : Proof (meet (atom t) (neg t)) bot
  | subst {g d} (t : Term) : Proof g d → Proof (inst g t) (inst d t)
  | exR {g d a} (t : Term) : Proof g (join d (inst a t)) → Proof g (join d (ex a))
  | exOuter {g a} (t : Term) : Proof g (outer a t) → Proof g (up (ex a))
  | exL {g d a} : Proof (meet (up g) a) (up d) → Proof (meet g (ex a)) d
  | cut {g d a} : Proof g (join d a) → Proof (meet g a) d → Proof g d
  | induction {g d a} (t : Term) :
      Proof g (join d (inst a .zero)) →
      Proof (meet (up g) a) (join (up d) (next a)) →
      Proof g (join d (inst a t))

/-- Compiler correctness for a single sequent. -/
def Computes (g d p : Block) : Prop :=
  ∀ (f : Stream) (w x : Nat), Sat g f w x → Sat d f (run p f w x) x

abbrev Output (g d : Block) := { p : Block // Computes g d p }

/-- The loop holds one candidate for each side conclusion and one for
the induction formula. Preserve the whole tuple once the side part wins.
Otherwise feed the induction slot to the proof of the step. -/
def advance (d q : Block) : RPR 4 :=
  pick (app₂ d (left (.proj 0)) (.proj 3))
    (.proj 0) (app₂ q (pair (.proj 2) (right (.proj 0))) (pair (.proj 1) (.proj 3)))

def loop (d p q : Block) (t : Term) : Block :=
  .comp (.recN p (advance d q)) (Fin.cases (app t (.proj 1)) RPR.proj)

theorem evAdvance (d q : Block) (f : Stream) (z i w x : Nat) :
    (advance d q).eval f (cons z (cons i (cons w (cons x Fin.elim0)))) =
      if run d f (decode z).1 x = 0 then z
      else run q f (encode w (decode z).2) (encode i x) := by
  rw [advance, evPick, evApp₂, evLeft, evApp₂, evPair, evRight, evPair]
  rfl

theorem evLoop (d p q : Block) (t : Term) (f : Stream) (w x : Nat) :
    run (loop d p q t) f w x =
      Nat.rec (motive := fun _ => Nat) (run p f w x)
        (fun i z => if run d f (decode z).1 x = 0 then z
          else run q f (encode w (decode z).2) (encode i x))
        (val t f x) := by
  rw [run, loop, RPR.eval, RPR.eval]
  simp only [Fin.cases_zero, Fin.cases_succ, evApp, RPR.eval]
  change Nat.rec (motive := fun _ => Nat) (run p f w x)
    (fun i z => (advance d q).eval f (cons z (cons i (cons w (cons x Fin.elim0)))))
    (val t f x) = _
  simp only [evAdvance]

theorem loopCorrect {g d a p q : Block} (t : Term)
    (base : Computes g (join d (inst a .zero)) p)
    (step : Computes (meet (up g) a) (join (up d) (next a)) q) :
    Computes g (join d (inst a t)) (loop d p q t) := by
  intro f w x h
  rw [satJoin, satInst, evLoop]
  generalize val t f x = n
  induction n with
  | zero =>
    have b := base f w x h
    rw [satJoin, satInst] at b
    exact b
  | succ i ih =>
    dsimp only
    split
    · exact .inl ‹_›
    · rename_i bad
      have ha := ih.resolve_left bad
      have hs := step f (encode w _) (encode i x) (by
        rw [satMeet, decoded, satUp]
        exact ⟨h, ha⟩)
      rw [satJoin, satUp, satNext] at hs
      exact hs

section
variable (a b c : Block) (t : Term) (f : Stream) (w x : Nat)
theorem rPair :
    run (pair a b) f w x = encode (run a f w x) (run b f w x) := evPair _ _ _ _
theorem rLeft : run (left a) f w x = (decode (run a f w x)).1 := evLeft _ _ _
theorem rRight : run (right a) f w x = (decode (run a f w x)).2 := evRight _ _ _
theorem rApp : run (app t a) f w x = val t f (run a f w x) := evApp _ _ _ _
theorem rApp₂ : run (app₂ a b c) f w x = run a f (run b f w x) (run c f w x) := evApp₂ _ _ _ _ _
theorem rPick :
    run (pick a b c) f w x = if run a f w x = 0 then run b f w x else run c f w x :=
  evPick _ _ _ _ _
theorem r₀ : run (.proj 0) f w x = w := rfl
theorem r₁ : run (.proj 1) f w x = x := rfl
end

def Proof.compile {g d : Block} (π : Proof g d) : Output g d :=
  match π with
  | .ax _ => ⟨.proj 0, fun _ _ _ h => h⟩
  | .truth _ => ⟨.zero, fun _ _ _ _ => rfl⟩
  | .absurd _ => ⟨.zero, fun _ _ _ h => False.elim (Nat.noConfusion (show 1 = 0 from h))⟩
  | .arithmetic law => ⟨.zero, fun f w x h => law.sound f w _ x h⟩
  | .trans π σ =>
    let p := π.compile
    let q := σ.compile
    ⟨app₂ q.val p.val (.proj 1), by
      intro f w x h
      rw [rApp₂, r₁]
      exact q.property f _ _ (p.property f _ _ h)⟩
  | .both π σ =>
    let p := π.compile
    let q := σ.compile
    ⟨pair p.val q.val, by
      intro f w x h
      rw [satMeet, rPair, decoded]
      exact ⟨p.property f _ _ h, q.property f _ _ h⟩⟩
  | .first _ _ => ⟨left (.proj 0), by
      intro f w x h
      rw [rLeft, r₀]
      exact ((satMeet ..).mp h).1⟩
  | .second _ _ => ⟨right (.proj 0), by
      intro f w x h
      rw [rRight, r₀]
      exact ((satMeet ..).mp h).2⟩
  | .leftIn _ _ => ⟨pair (.proj 0) .zero, by
      intro f w x h
      rw [satJoin, rPair, decoded]
      exact .inl h⟩
  | .rightIn _ _ => ⟨pair .zero (.proj 0), by
      intro f w x h
      rw [satJoin, rPair, decoded]
      exact .inr h⟩
  | @Proof.casesOf a _ _ π σ =>
    let p := π.compile
    let q := σ.compile
    ⟨pick (app₂ a (left (.proj 0)) (.proj 1))
        (app₂ p.val (left (.proj 0)) (.proj 1)) (app₂ q.val (right (.proj 0)) (.proj 1)), by
      intro f w x h
      rw [satJoin] at h
      simp only [rPick, rApp₂, rLeft, rRight, r₀, r₁]
      split
      · exact p.property f _ _ ‹_›
      · exact q.property f _ _ (h.resolve_left ‹_›)⟩
  | .distribute _ _ _ =>
    let l : Block := left (.proj 0)
    let r : Block := right (.proj 0)
    ⟨pair (pair l (left r)) (pair l (right r)), by
      intro f w x h
      rw [satMeet, satJoin] at h
      simp only [satJoin, satMeet, rPair, decoded, l, r, rLeft, rRight, r₀]
      exact h.2.imp (fun a => ⟨h.1,a⟩) (fun b => ⟨h.1,b⟩)⟩
  | .excluded _ => ⟨.zero, by
      intro f w x _
      rw [satJoin, satAtom, satNeg]
      exact Classical.em _⟩
  | .clash _ => ⟨.zero, by
      intro f w x h
      rw [satMeet, satAtom, satNeg] at h
      exact False.elim (h.2 h.1)⟩
  | .subst t π =>
    let p := π.compile
    ⟨app₂ p.val (.proj 0) (pair (app t (.proj 1)) (.proj 1)), by
      intro f w x h
      rw [satInst] at h ⊢
      rw [rApp₂, rPair, rApp, r₀, r₁]
      exact p.property f _ _ h⟩
  | .exR t π =>
    let p := π.compile
    ⟨pair (left p.val) (pair (app t (.proj 1)) (right p.val)), by
      intro f w x h
      have hh := p.property f w x h
      rw [satJoin, satInst] at hh
      simp only [satJoin, satEx, rPair, decoded, rLeft, rRight, rApp, r₁]
      exact hh⟩
  | .exOuter t π =>
    let p := π.compile
    ⟨pair (app t (.proj 1)) p.val, by
      intro f w x h
      have hh := p.property f w x h
      obtain ⟨i,y,rfl⟩ : ∃ i y, x = encode i y := ⟨_,_,(encoded x).symm⟩
      rw [satOuter, decoded] at hh
      rw [satUp, satEx, rPair, rApp, r₁, decoded]
      exact hh⟩
  | .exL π =>
    let p := π.compile
    let r : Block := right (.proj 0)
    ⟨app₂ p.val (pair (left (.proj 0)) (right r)) (pair (left r) (.proj 1)), by
      intro f w x h
      rw [satMeet, satEx] at h
      simp only [r, rApp₂, rPair, rLeft, rRight, r₀, r₁]
      apply (satUp _ _ _ _ (decode (decode w).2).1).mp
      apply p.property
      rw [satMeet, decoded, satUp]
      exact h⟩
  | @Proof.cut _ d _ π σ =>
    let p := π.compile
    let q := σ.compile
    ⟨pick (app₂ d (left p.val) (.proj 1)) (left p.val)
        (app₂ q.val (pair (.proj 0) (right p.val)) (.proj 1)), by
      intro f w x h
      have hh := p.property f w x h
      rw [satJoin] at hh
      simp only [rPick, rApp₂, rPair, rLeft, rRight, r₀, r₁]
      split
      · assumption
      · apply q.property
        rw [satMeet, decoded]
        exact ⟨h, hh.resolve_left ‹_›⟩⟩
  | @Proof.induction _ d _ t π σ =>
    let p := π.compile
    let q := σ.compile
    ⟨loop d p.val q.val t, loopCorrect t p.property q.property⟩

/-- Single-conclusion right introduction, with the empty side packed as ⊥. -/
def Proof.witness {g a : Block} (t : Term) (π : Proof g (inst a t)) : Proof g (ex a) :=
  .trans (.exR t (.trans π (.rightIn bot (inst a t))))
    (.casesOf (.absurd _) (.ax _))

abbrev Closed (p : PR 2) := Proof top (failure p)

/-- No search or evaluation at hypothetical streams in the producer. -/
def extract {p : PR 2} (d : Closed p) : RPR 0 :=
  left (app₂ d.compile.val .zero .zero)

theorem correct {p : PR 2} (d : Closed p) (f : Stream) :
    test p (f ((extract d).eval f Fin.elim0 + 1)) (f ((extract d).eval f Fin.elim0)) ≠ 1 := by
  have h : Sat (ex (atom (binder p))) f (run d.compile.val f 0 0) 0 := d.compile.property f 0 0 rfl
  rw [satEx, satAtom, valBinder] at h
  rw [extract, evLeft, evApp₂]
  exact h

theorem compile_correct {p : PR 2} (d : Closed p) (f : Stream) :
    test p (f ((extract d).compile.eval f Fin.elim0 + 1))
      (f ((extract d).compile.eval f Fin.elim0)) ≠ 1 := by
  rw [RPR.compile_eval]
  exact correct d f

/-- A genuine induction use for every unary PR measure m. At stage i
the running sequent says that a failure was witnessed or
m(f(i)) + i ≤ m(f(0)). At the final stage the second option is absurd.
The output term comes entirely from the proof compiler. -/
def descent (m : PR 1) : Closed (below m) :=
  let d := failure (below m)
  let a := estimate m
  let base : Proof top (join d (inst a .zero)) :=
    .trans (.arithmetic (.zero m)) (.rightIn _ _)
  let introStep : Proof (outer (atom (binder (below m))) index) (up d) :=
    .exOuter index (.ax _)
  let step : Proof (meet (up top) a) (join (up d) (next a)) :=
    .trans (.second _ _) (.trans (.arithmetic (.lower m))
      (.casesOf (.trans introStep (.leftIn _ _)) (.rightIn _ _)))
  .trans (.induction (stopAt m) base step)
    (.casesOf (.ax _) (.trans (.arithmetic (.exhausted m)) (.absurd _)))

theorem descent_correct (m : PR 1) (f : Stream) :
    let i := (extract (descent m)).compile.eval f Fin.elim0
    Aperture.Code.unary m (f i) ≤ Aperture.Code.unary m (f (i+1)) := by
  have h := compile_correct (descent m) f
  rw [Ne, below_iff] at h
  exact Nat.le_of_not_lt h

end Ground.Small

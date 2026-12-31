import GradedClocks.ArrowFloor.Rule

/-! Actual finite stack deliveries and a simple-type logical relation
in the all-legal arrow-only clock. No independent machine semantics
or abstract proof-search transition relation is used. -/
set_option autoImplicit false
set_option warningAsError true
namespace Aperture.Graded.ArrowFloor
open Aperture.Tree

abbrev V := Box Nat Nat
abbrev I := Op Nat Nat
abbrev S := State Nat Nat

inductive Moves (d : Nat) : S→S→Prop where
  | refl (s : S) : Moves d s s
  | step {x : V} {k : List I} {op : I} (a : Nat) {t : S} :
      Moves d (step (arrowClock d) x k a op) t → Moves d (.run x (op::k)) t

theorem Moves.trans {d : Nat} {s t u : S} (h : Moves d s t) (e : Moves d t u) : Moves d s u := by
  induction h with
  | refl=>exact e
  | step a h ih=>exact .step a (ih e)

def Delivers (d : Nat) (op : I) (x y : V) : Prop :=
  ∀ k,Moves d (.run x (op::k)) (.run y k)

theorem Delivers.one {d : Nat} {op : I} {x y : V}
    (a : Nat) (h : ∀ k,step (arrowClock d) x k a op=.run y k) : Delivers d op x y :=
  fun k=>.step a (h k ▸ .refl _)

theorem atomIdentity (h : Nat) (r : Bool) (v : V) :
    atom (.guard h (.shift 0) r v)=atom v := by
  cases e:atom v with
  | none=>simp [atom,e]
  | some z=>
    obtain ⟨c,i,u⟩:=z
    cases r <;> simp [atom,e,Link.get]

/-- A semantic query tree is realized by the actual observation/gate
operation. Each child has an actual call delivery on the literal
numerical reply, not a freely nominated continuation. -/
def Ground (d : Nat) : Tree Nat→V→Prop
  | .leaf,_=>True
  | .node f,v=>∃ g : V,atom (wrap d v)=some (0,0,.gate g) ∧
      ∀ n,∃ y : V,Delivers d (.call (wrap d g)) (wrap d (.num n true)) y ∧ Ground d (f n) y

theorem groundGuard {d : Nat} {T : Tree Nat} {v : V} (h : Ground d T v) (n : Nat) (r : Bool) :
    Ground d T (.guard n (.shift 0) r v) := by
  cases T with
  | leaf=>trivial
  | node f=>
    obtain ⟨g,hg,hn⟩:=h
    refine ⟨g,?_,hn⟩
    unfold wrap
    rwa [atomIdentity,atomIdentity,← atomIdentity d false]

inductive STy where
  | o
  | arr (A B : STy)
  deriving DecidableEq

def depth : STy→Nat
  | .o=>0
  | .arr A B=>max (depth A) (depth B)+1

@[reducible] def Denote : STy→Type
  | .o=>Tree Nat
  | .arr A B=>Denote A→Denote B

def Real (d : Nat) : (A : STy)→V→Denote A→Prop
  | .o,v,t=>Ground d t v
  | .arr A B,v,f=>∀ x a,Real d A x a→∃ y,Delivers d (.call v) x y ∧ Real d B y (f a)

theorem guardReal (d : Nat) (A : STy) {v : V} {a : Denote A} (h : Real d A v a)
    (n : Nat) (r : Bool) (bound : depth A≤n) :
    Real d A (.guard n (.shift 0) r v) a := by
  induction A generalizing v n r with
  | o=>exact groundGuard h n r
  | arr A B ihA ihB =>
    cases n with
    | zero=>simp [depth] at bound
    | succ n=>
      have ha : depth A≤n:=by simp [depth] at bound; omega
      have hb : depth B≤n:=by simp [depth] at bound; omega
      intro x a' hx
      obtain ⟨y,hy,ry⟩ := h _ _ (ihA hx n (!r) ha)
      refine ⟨.guard n (.shift 0) r y,?_,ihB ry n r hb⟩
      intro k
      apply Moves.step 0
      exact (hy (.transport n (.shift 0) r::k)).trans (.step 0 (.refl _))

theorem wrapReal {d : Nat} {A : STy} {v : V} {a : Denote A} (h : Real d A v a)
    (bound : depth A≤d) : Real d A (wrap d v) a := guardReal d A h d false bound

def iterate {α : Type} (f : α→α) : Nat→α→α
  | 0,x=>x
  | n+1,x=>iterate f n (f x)

theorem loopReal (d : Nat) (A : STy) (bound : depth (.arr A A)≤d)
    {f x : V} {g : Denote A→Denote A} {a : Denote A}
    (hf : Real d (.arr A A) f g) (hx : Real d A x a) (n : Nat) :
    ∃ y,Delivers d (.loop n f) x y ∧ Real d A y (iterate g n a) := by
  induction n generalizing x a with
  | zero=>exact ⟨x,Delivers.one 0 (fun _=>rfl),hx⟩
  | succ n ih=>
    obtain ⟨y,hy,ry⟩ := (wrapReal hf bound) x a hx
    obtain ⟨z,hz,rz⟩ := ih ry
    refine ⟨z,?_,rz⟩
    intro k
    apply Moves.step 0
    exact (hy (.loop n f::k)).trans (hz k)

def Num (A : STy) : STy := .arr (.arr A A) (.arr A A)
def numeralSem (A : STy) (n : Nat) : Denote (Num A) :=
  fun f x=>iterate f n x

theorem numeralReal (d : Nat) (A : STy) (n : Nat) (bound : depth (Num A)≤d) :
    Real d (Num A) (.num n true) (numeralSem A n) := by
  intro f g hf
  refine ⟨wrap d (.iter n f),Delivers.one 0 (fun _=>rfl),?_⟩
  have h : depth (.arr A A)≤d:=by simp [Num,depth] at bound ⊢; omega
  apply wrapReal _ h
  intro x a hx
  obtain ⟨y,hy,ry⟩:=loopReal d A h hf hx n
  exact ⟨y,fun k=>.step 0 (hy k),ry⟩

def Q (A : STy) : STy := .arr (.arr (Num A) .o) .o
def querySem (A : STy) : Denote (Q A) :=
  fun k=>.node (fun n=>k (numeralSem A n))

theorem dotQueryReal (d : Nat) (A : STy) (bound : depth (Q A)≤d) :
    Real d (Q A) .dot (querySem A) := by
  intro f k hf
  refine ⟨wrap d (.tag 0 0 (.gate f)),Delivers.one 0 (fun _=>rfl),?_⟩
  have numBound : depth (Num A)≤d:=by simp [Q,depth] at bound ⊢; omega
  have fBound : depth (.arr (Num A) .o)≤d:=by simp [Q,depth] at bound ⊢; omega
  refine ⟨f,?_,?_⟩
  · simp [wrap,atomIdentity,atom,Link.get]
  · intro n
    exact (wrapReal hf fBound) _ _ (wrapReal (numeralReal d A n numBound) numBound)

theorem dotEndReal (d : Nat) : Real d .o .dot .leaf := True.intro

#print axioms atomIdentity
#print axioms guardReal
#print axioms loopReal
#print axioms numeralReal
#print axioms dotQueryReal
end Aperture.Graded.ArrowFloor

import GradedClocks.Realization.CPS.Source
namespace Aperture.Pure.LazyCPS
set_option autoImplicit false
local infixl:70 " @s " => S.app
local notation "v[" i "]" => S.var i
local notation "λs " t => S.lam t

def numeralBody : Nat → S
  | 0 => v[0]
  | n+1 => v[1] @s numeralBody n

def numeral (n : Nat) : S := .gen (λs λs numeralBody n)

def succTerm : S := λs .gen (λs λs (v[1] @s (.spec v[2] @s v[1] @s v[0])))

/-- The opening and the first argument are silent. Iteration itself
may make queries, and its exact reply index is preserved. -/
def BNum (g : Nat→Nat) (n : Nat) (v : BValue) : Prop :=
  ∃ b, ∀ q, BOpen g v q b q ∧
    ∀ f, ∃ c, BApply g b f q c q ∧
      ∀ x r y s, BIterate g f n x r y s → BApply g c x r y s

theorem bNumRaw (g : Nat→Nat) (n : Nat) : BNum g n (.num n) :=
  ⟨.numBody n, fun _q => ⟨.num _ _, fun f => ⟨.iter n f,.numBody _ _ _,fun _ _ _ _ h => .iter h⟩⟩⟩

theorem numeralBodyEval {g : Nat→Nat} {f x y : BValue} {q r n : Nat}
    (h : BIterate g f n x q y r) (ρ : Nat→BValue) :
    BEval g (numeralBody n) (bExtend x (bExtend f ρ)) q y r := by
  induction n generalizing q r y with
  | zero => cases h; exact .var _ _ _
  | succ n ih =>
    have split : ∀ {x y} {q r}, BIterate g f (n+1) x q y r →
        ∃ z s, BIterate g f n x q z s ∧ BApply g f z s y r := by
      clear h ih
      induction n with
      | zero =>
        intro x y q r hh
        cases hh with
        | succ ha hi => cases hi; exact ⟨_,_,.zero _ _ _,ha⟩
      | succ n ih =>
        intro x y q r hh
        cases hh with
        | succ ha hi =>
          obtain ⟨z,s,hz,hy⟩ := ih hi
          exact ⟨z,s,.succ ha hz,hy⟩
    obtain ⟨z,s,hz,hy⟩ := split h
    exact .app (.var _ _ _) (ih hz) hy

theorem numeralRep (g : Nat→Nat) (n : Nat) (ρ : Nat→BValue) :
    BNum g n (.poly (λs λs numeralBody n) ρ) :=
  ⟨.clos (λs numeralBody n) ρ, fun _q =>
    ⟨.poly (.lam _ _ _), fun f =>
      ⟨.clos (numeralBody n) (bExtend f ρ), .beta (.lam _ _ _),
       fun _ _ _ _ h => .beta (numeralBodyEval h ρ)⟩⟩⟩

theorem succRep {g : Nat→Nat} {n : Nat} {v : BValue} (h : BNum g n v)
    (ρ : Nat→BValue) (q : Nat) :
    ∃ w, BApply g (.clos (.gen (λs λs (v[1] @s (.spec v[2] @s v[1] @s v[0])))) ρ) v q w q ∧
      BNum g (n+1) w := by
  refine ⟨_,.beta (.gen _ _ _),?_⟩
  refine ⟨_,fun _q => ⟨.poly (.lam _ _ _),fun f => ⟨_,.beta (.lam _ _ _),?_⟩⟩⟩
  intro x r y s hiter
  have split : ∀ {k x y q r}, BIterate g f (k+1) x q y r →
      ∃ z s, BIterate g f k x q z s ∧ BApply g f z s y r := by
    intro k
    induction k with
    | zero => intro x y q r hh; cases hh with | succ ha hi => cases hi; exact ⟨_,_,.zero _ _ _,ha⟩
    | succ k ih => intro x y q r hh; cases hh with | succ ha hi =>
        obtain ⟨z,s,hz,hy⟩:=ih hi; exact ⟨z,s,.succ ha hz,hy⟩
  obtain ⟨z,j,hz,hy⟩ := split hiter
  obtain ⟨b,hb⟩ := h
  obtain ⟨ho,hf⟩ := hb r
  obtain ⟨c,hc,hx⟩ := hf f
  exact .beta (.app (.var _ _ _) (.app (.app (.spec (.var _ _ _) ho) (.var _ _ _) hc) (.var _ _ _) (hx _ _ _ _ hz)) hy)

#print axioms numeralRep
#print axioms succRep
end Aperture.Pure.LazyCPS

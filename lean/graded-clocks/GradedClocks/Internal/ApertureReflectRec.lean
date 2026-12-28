import GradedClocks.Internal.ApertureReflectBundle
import GradedClocks.Internal.AperturePositiveStable

/-! Decode an impredicative recN graph under a continuation. Specialize
the supplied polymorphic value to the actual numerical graph encoded
at the proper type J(N). Rule closures use no external valuation. -/
namespace Aperture.Bridge.Reflect
open Pure.Oracle Descent
open Aperture.Pure (extend)
open Arith (N Slots)
open Counter (Comp Arr)
open Syntax (Proper)
open Positive (fn jt exT andT bundleT packedT imageTy baseT stepT stT gdT PRel Real
  Atom J Both Ex Bundle Packed St Gd image)
variable {n m : Nat} {g : Stream} {R P Q : PRel} {ρ : Pure.Oracle.Env}
  {u v : E} {Γ : List Proper} {a b : Proper} {i : Nat} {p q r : Prop}

open Positive (recT X0 BaseRel StepRel)

theorem insertPacked (m : Nat) (a x : Proper) (l : Nat) :
    Syntax.insert x l 0 (packedT m a) = packedT m (Syntax.insert x l 0 a) := by
  induction m generalizing a with
  | zero => rfl
  | succ m ih => rw [packedT,packedT,ih]; rfl

theorem insertBundle (m : Nat) (f : Fin m → Proper) (x : Proper) (l : Nat)
    (e : ∀ i, Syntax.insert x l 0 (f i) = f i) :
    Syntax.insert x l 0 (bundleT m f) = bundleT m f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    simp only [bundleT,andT,fn,Syntax.insert,e,ih (fun i => f i.succ) (fun i => e i.succ)]

theorem closed (t : PR n) (x : Proper) (l : Nat) :
    Syntax.insert x l 0 (imageTy t) = imageTy t := by
  induction t generalizing l with
  | zero | succ | proj => rfl
  | @comp n m f ps hf h =>
    have hb := insertBundle m (fun i => imageTy (ps i)) x l (fun i => h i l)
    simp only [imageTy,insertPacked,andT,fn,Syntax.insert,hb,hf]
  | recN b f hb hf =>
    simp only [imageTy,recT,Positive.realT,baseT,stepT,stT,gdT,jt,andT,fn,Syntax.insert,hb,hf]
    rfl

abbrev T := jt N
abbrev BT (a : Proper) := fn N (fn a T)
abbrev ST (a : Proper) := fn N (fn N (fn N (fn (andT T a) T)))
abbrev Method (a b : Proper) := fn (andT (BT a) (ST b)) T

variable {t : PR n} {f : PR (n+2)}
def opened (t : PR n) (f : PR (n+2)) (h : Γ[i]? = some (imageTy (.recN t f))) :
    Check Γ (.ret i) (fn (stT T) (fn (gdT T) (Method (imageTy t) (imageTy f)))) := by
  rw [imageTy] at h
  have d := Check.spec (.proper T) (by trivial : IsValue (.ret i)) (Check.ret h)
  change Check Γ (.ret i) (Syntax.insert T 0 0
    (fn (stT X0) (fn (gdT X0) (fn (andT (baseT (imageTy t)) (stepT (imageTy f))) X0)))) at d
  simp only [Syntax.insert,closed] at d
  exact d

-- The graph relation indexes a continuation. It is not passed to
-- the runtime as an oracle or decision procedure.
def Own (t : PR n) (f : PR (n+2)) (xs : Slots n) (w : Nat) :=
  ∃ i, w = Formula.pair i ((PR.recN t f).eval (cons i xs))
def X (g : Stream) (R : PRel) (t : PR n) (f : PR (n+2)) (xs : Slots n) : Real :=
  fun w => J g R (D (Own t f xs w))

-- The same pairing function as Formula.pairInj. Use elementary
-- cancellation to keep this proof independent of classical choice.
theorem later {x y i j : Nat} (h : x+y < i+j) : Formula.pair x y < Formula.pair i j := by
  let a := x+y
  have first : a*a+x ≤ a*a+a := Nat.add_le_add_left (Nat.le_add_right x y) _
  have gap : a*a+a < (a+1)*(a+1) := by
    rw [Nat.succ_mul,Nat.mul_succ]
    exact Nat.lt_add_of_pos_right (Nat.succ_pos _)
  exact Nat.lt_of_le_of_lt first (Nat.lt_of_lt_of_le gap
    (Nat.le_trans (Nat.mul_le_mul h h) (Nat.le_add_right _ _)))

theorem separate {x y i j : Nat} (h : Formula.pair x y = Formula.pair i j) :
    x = i ∧ y = j := by
  rcases Nat.lt_trichotomy (x+y) (i+j) with l|e|r
  · exact False.elim ((Nat.ne_of_lt (later l)) h)
  · unfold Formula.pair at h
    rw [e] at h
    have h' := Nat.add_left_cancel h
    subst i
    exact ⟨rfl,Nat.add_left_cancel e⟩
  · exact False.elim ((Nat.ne_of_lt (later r)) h.symm)

theorem identifies (t : PR n) (f : PR (n+2)) (xs : Slots n) (i y : Nat) :
    Own t f xs (Formula.pair i y) ↔ y = (PR.recN t f).eval (cons i xs) := by
  constructor
  · rintro ⟨j,h⟩
    obtain ⟨rfl,ok⟩ := separate h
    exact ok
  · intro e
    exact ⟨i,congrArg (Formula.pair i) e⟩

def base (u : E) := E.lam (.lam (.lam (demand u 1 (pass 1))))
def baseTyped (tu : Typed u a) (Γ) : Check Γ (base u) (BT a) :=
  .lam (.lam (.lam (demandTyped tu rfl (passTyped rfl))))

theorem baseSound (f : PR (n+2)) (B : Decoder t) (xs : Slots n)
    (g R ρ) : Comp g (BaseRel g R t xs (X g R t f xs)) (.run (base B.term) ρ) := by
  refine ⟨_,.lam,?_⟩
  intro z
  refine ⟨_,.beta .lam,?_⟩
  intro h ht
  refine ⟨_,.beta .lam,?_⟩
  intro k hk
  obtain ⟨y,hy,ok⟩ := demandSound (B.sound g R xs z)
    (ρ := extend k (extend h (extend (.num z) ρ))) (i := 1) (v := pass 1) ht
    (fun e => passSound hk ((identifies t f xs 0 z).2 e))
  exact ⟨y,.beta hy,ok⟩

def advance (u : E) := E.bind (.lam (demand u 1 (pass 4))) (.call 2 0)
def step (u : E) := E.lam (.lam (.lam (.lam (.lam (openBoth 1 (advance u))))))
def stepTyped (tu : Typed u a) (Γ) : Check Γ (step u) (ST a) :=
  .lam (.lam (.lam (.lam (.lam (openTyped (a := T) (b := a) rfl
    (.bind (a := fn N N) (.lam (demandTyped tu rfl (passTyped rfl)))
      (.call (a := fn N N) rfl rfl)))))))

theorem advanceSound (t : PR n) (F : Decoder f) (xs : Slots n)
    (i r z : Nat) (hf : image g R f (cons r (cons i xs)) z (ρ 0))
    (hp : X g R t f xs (Formula.pair i r) (ρ 1))
    (hk : Arr g (D (Own t f xs (Formula.pair (i+1) z))) R (ρ 2)) :
    Comp g R (.run (advance F.term) ρ) := by
  have next : Arr g (D (Own t f xs (Formula.pair i r))) R
      (.clos (demand F.term 1 (pass 4)) ρ) := by
    rintro d ⟨rfl,old⟩
    obtain ⟨y,hy,ok⟩ := demandSound (F.sound g R (cons r (cons i xs)) z)
      (ρ := extend (.num 0) ρ) (i := 1) (v := pass 4) hf (by
        intro e
        refine passSound (i := 4) (ρ := extend (.num 0) (extend (.num 0) ρ)) hk ?_
        apply (identifies t f xs (i+1) z).2
        rw [(identifies t f xs i r).1 old] at e
        exact e)
    exact ⟨y,.beta hy,ok⟩
  obtain ⟨y,hy,ok⟩ := hp _ next
  exact ⟨y,.bind .lam (.call hy),ok⟩

theorem stepSound (t : PR n) (F : Decoder f) (xs : Slots n)
    (g R ρ) : Comp g (StepRel g R f xs (X g R t f xs)) (.run (step F.term) ρ) := by
  refine ⟨_,.lam,?_⟩
  intro i
  refine ⟨_,.beta .lam,?_⟩
  intro r
  refine ⟨_,.beta .lam,?_⟩
  intro z
  refine ⟨_,.beta .lam,?_⟩
  intro w hw
  refine ⟨_,.beta .lam,?_⟩
  intro k hk
  let σ := extend k (extend w (extend (.num z) (extend (.num r) (extend (.num i) ρ))))
  obtain ⟨y,hy,ok⟩ := openSound (ρ := σ) (i := 1) (u := advance F.term) hw
    (fun a b ha hb => advanceSound (ρ := extend b (extend a σ))
      (g := g) (R := R) t F xs i r z hb ha hk)
  exact ⟨y,.beta hy,ok⟩

def methods (u v : E) := Positive.join (base u) (step v)
def methodsTyped (tu : Typed u a) (tv : Typed v b) (Γ) :
    Check Γ (methods u v) (andT (BT a) (ST b)) :=
  Positive.joinTyped (baseTyped tu Γ) (stepTyped tv _)

theorem methodsSound (B : Decoder t) (F : Decoder f) (xs : Slots n)
    (g R ρ) : Comp g (Positive.Rules g R t f xs (X g R t f xs))
      (.run (methods B.term F.term) ρ) :=
  Positive.joinSound (baseSound f B xs g R ρ) (fun a _ => stepSound t F xs g R (extend a ρ))

-- Entry: k, graph evidence, ... . The first ret authenticates an
-- actual type application to J(N). Supply stabilizer, guard and rules.
def body (u v : E) := E.bind (.ret 1)
  (.bind (.lam Stable.join) (.bind Stable.guard (.bind (.call 0 1)
    (.bind (.call 3 2) (.bind (.call 0 1) (.bind (methods u v)
      (.bind (.call 1 0) (.call 0 8))))))))

def bodyTyped (B : Decoder t) (F : Decoder f) {Γ : List Proper}
    (hk : Γ[0]? = some (fn N N)) (hp : Γ[1]? = some (imageTy (.recN t f))) :
    Check Γ (body B.term F.term) N :=
  let M := Method (imageTy t) (imageTy f)
  .bind (opened t f hp) (.bind (.lam (Stable.joinTyped _ N))
    (.bind (Stable.guardTyped _ T) (.bind (a := gdT T) (.call (a := stT T) rfl rfl)
      (.bind (a := fn (gdT T) M) (.call (a := stT T) rfl rfl)
        (.bind (a := M) (.call (a := gdT T) rfl rfl)
          (.bind (methodsTyped B.typed F.typed _)
            (.bind (a := T) (.call (a := andT (BT (imageTy t)) (ST (imageTy f))) rfl rfl)
              (.call (a := fn N N) rfl hk))))))))

theorem bodySound (B : Decoder t) (F : Decoder f) (xs : Slots (n+1)) (y : Nat)
    (hk : Arr g (D (y = (PR.recN t f).eval xs)) R (ρ 0))
    (hp : image g R (.recN t f) xs y (ρ 1)) :
    Comp g R (.run (body B.term F.term) ρ) := by
  let zs := Arith.params xs
  let A := X g R t f zs
  let σ := extend (ρ 1) ρ
  obtain ⟨s,hs,st⟩ := Stable.realIntroSound (g := g) (R := R) (X := A) (ρ := σ)
    (child := Stable.join) (fun l => Stable.joinSound g R (D (Own t f zs l)) _)
  obtain ⟨c,hc,mk⟩ := Stable.guardSound g R A (extend s σ)
  obtain ⟨d,hd,gd⟩ := mk _ st
  obtain ⟨a,ha,fa⟩ := hp A _ st
  obtain ⟨b,hb,fb⟩ := fa _ gd
  let τ := extend b (extend a (extend d (extend c (extend s σ))))
  obtain ⟨r,hr,rules⟩ := methodsSound B F zs g R τ
  obtain ⟨w,hw,good⟩ := fb _ rules
  have ha' : Arr g (D (Own t f zs (Formula.pair (xs 0) y))) R (ρ 0) := by
    rintro e ⟨h,equ⟩
    apply hk e
    refine ⟨h,?_⟩
    have h' := (identifies t f zs (xs 0) y).1 equ
    unfold zs at h'
    rw [Positive.eta] at h'
    exact h'
  obtain ⟨z,hz,ok⟩ := good _ ha'
  exact ⟨z,.bind .ret (.bind hs (.bind hc (.bind (.call hd)
    (.bind (.call ha) (.bind (.call hb) (.bind hr (.bind (.call hw) (.call hz)))))))),ok⟩

def recursion (t : PR n) (f : PR (n+2)) (B : Decoder t) (F : Decoder f) :
    Decoder (.recN t f) where
  term := .lam (.lam (body B.term F.term))
  typed := fun _ => .lam (.lam (bodyTyped B F rfl rfl))
  sound := by
    intro g R xs y σ
    refine ⟨_,.lam,?_⟩
    intro h hp
    refine ⟨_,.beta .lam,?_⟩
    intro k hk
    obtain ⟨z,hz,ok⟩ := bodySound (ρ := extend k (extend h σ)) (g := g) (R := R)
      B F xs y hk hp
    exact ⟨z,.beta hz,ok⟩

def compile : {n : Nat} → (p : PR n) → Decoder p
  | _, .zero => atom .zero rfl (fun _ _ _ _ => rfl)
  | _, .succ => atom .succ rfl (fun _ _ _ _ => rfl)
  | _, .proj i => atom (.proj i) rfl (fun _ _ _ _ => rfl)
  | _, .comp f ps => combine f ps (compile f) (fun i => compile (ps i))
  | _, .recN b f => recursion b f (compile b) (compile f)

def checked (p : PR n) (xs : Formula.Terms n) (y : Z3Source.NumTm) :
    Typed (compile p).term (Positive.ty (Formula.represent p xs y)) := by
  rw [Positive.matchesTy]
  exact (compile p).typed

theorem realize (p : PR n) (xs : Formula.Terms n) (y : Z3Source.NumTm)
    (val : Formula.Val) (σ : Positive.Reals) :
    Valid g R (compile p).term (Positive.sem g R val σ (Formula.represent p xs y))
      (Formula.num val y = p.eval (Formula.vals val xs)) := by
  rw [Positive.matchesSem]
  exact (compile p).sound _ _ _ _

theorem edge (p : PR 2) (val : Formula.Val) (σ : Positive.Reals) :
    Valid g R (compile p).term (Positive.sem g R val σ (Formula.formula p))
      (test p (val 0) (val 1) = 1) := by
  have empty : Formula.vals val (n := 0) Fin.elim0 = Fin.elim0 := funext fun i => Fin.elim0 i
  have h := realize (g := g) (R := R) p
    (Formula.terms (.var 0) (Formula.terms (.var 1) Fin.elim0)) (.succ .zero) val σ
  rw [Formula.valsTerms,Formula.valsTerms,empty] at h
  rw [eq_comm]
  exact h

end Aperture.Bridge.Reflect

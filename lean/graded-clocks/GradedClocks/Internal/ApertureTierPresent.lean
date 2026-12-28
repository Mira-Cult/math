import GradedClocks.Internal.ApertureTierAxioms
import GradedClocks.Internal.ApertureTierOpening
import GradedClocks.Internal.ApertureTierNumRules

/-! A real's coherence is generated directly from stability. At a
higher grade it is a genuine transport problem. The answer type is
arbitrary here; equality is evidence under a continuation, not decidable
truth. -/
namespace Aperture.Tier.Source
open Z3Source Pure.Oracle Descent
open Aperture.Pure (extend)
open Tame (Check)
local infixr:67 " +: " => Frame.push
namespace Comprehension
namespace Zero
abbrev st (a : Ty) := fn N (sty a)
abbrev gd (a : Ty) := fn N (fn N (fn (jt N) (biT a a)))

variable {Γ : List Ty} {r s h i : Nat} {a : Ty}
  {ρ : Pure.Oracle.Env} {g : Stream} {R P Q D : PRel} {X : Family 0}

def carryBody (s h i : Nat) : E := .bind (.call (s+1) (i+1))
  (.bind (.lam (.bind (.lam (.call 1 3)) (.call (h+4) 0))) (.call 1 0))

def carryTyped (hs : Γ[s]? = some (st a)) (hh : Γ[h]? = some (jt N))
    (hi : Γ[i]? = some N) : Check r Γ (.lam (carryBody s h i)) (fn a a) :=
  .lam (.bind (a := sty a) (.call (a := N) hs hi)
    (.bind (a := jt a) (.lam (.bind (a := fn N N) (.lam (.call (a := a) rfl rfl))
      (.call (a := fn N N) hh rfl))) (.call (a := jt a) rfl rfl)))

theorem carrySound (dest : Comp g (Stab g R Q) (.invoke (ρ s) (ρ i)))
    (eq : J g R D (ρ h)) (transfer : ∀ e, D e → P = Q) :
    Arr g P Q (.clos (carryBody s h i) ρ) := by
  intro x hx
  obtain ⟨t,runT,okT⟩ := dest
  let σ := extend t (extend x ρ)
  have converted : J g R Q (.clos (.bind (.lam (.call 1 3)) (.call (h+4) 0)) σ) := by
    intro k hk
    have cont : Arr g D R (.clos (.call 1 3) (extend k σ)) := by
      intro e he
      obtain ⟨r,runR,okR⟩ := hk x (transfer e he ▸ hx)
      exact ⟨r,.beta (.call runR),okR⟩
    obtain ⟨r,runR,okR⟩ := eq _ cont
    exact ⟨r,.beta (.bind .lam (.call runR)),okR⟩
  obtain ⟨y,runY,okY⟩ := okT _ converted
  exact ⟨y,.beta (.bind (.call runT) (.bind .lam (.call runY))),okY⟩

-- Entry to the pair: k, equality, j, i, stabilizer.
def guardPair : E := .bind (.lam (carryBody 4 1 2))
  (.bind (.lam (carryBody 5 2 4)) (.bind (.call 2 1) (.call 0 1)))
def guardBody : E := .lam (.lam (.lam guardPair))
def guard : E := .lam (.lam guardBody)

def guardTyped (Γ a) : Check r Γ guard (fn (st a) (gd a)) :=
  .lam (.lam (.lam (.lam (.lam
    (.bind (carryTyped (a := a) rfl rfl rfl)
      (.bind (carryTyped (a := a) rfl rfl rfl)
        (.bind (a := fn (fn a a) N) (.call (a := fn a a) rfl rfl)
          (.call (a := fn a a) rfl rfl))))))))

theorem guardReady {v} (hs : St g R 0 X v) (ρ) : Gd g R 0 X (.clos guardBody (extend v ρ)) := by
  intro i
  refine ⟨_,.beta .lam,?_⟩
  intro j
  refine ⟨_,.beta .lam,?_⟩
  intro e he
  refine ⟨_,.beta .lam,?_⟩
  intro k hk
  let σ := extend k (extend e (extend (.num j) (extend (.num i) (extend v ρ))))
  have pos := carrySound (s := 4) (i := 2) (h := 1) (ρ := σ)
    (P := X i) (Q := X j) (hs j) he (fun _ a => congrArg X a.2)
  let τ := extend (.clos (carryBody 4 1 2) σ) σ
  have neg := carrySound (s := 5) (i := 4) (h := 2) (ρ := τ)
    (P := X j) (Q := X i) (hs i) he (fun _ a => congrArg X a.2.symm)
  obtain ⟨f,hf,ok⟩ := hk _ pos
  obtain ⟨r,hr,done⟩ := ok _ neg
  exact ⟨r,.beta (.bind .lam (.bind .lam (.bind (.call hf) (.call hr)))),done⟩

theorem guardSound (g R X ρ) :
    Comp g (Arr g (St g R 0 X) (Gd g R 0 X)) (.run guard ρ) :=
  ⟨_,.lam,fun _ hs => ⟨_,.beta .lam,guardReady hs ρ⟩⟩


def make := E.bind guard (.call 0 1)

def typed (b Γ) : Check r (st b :: Γ) make (gd b) :=
  .bind (guardTyped _ _) (.call (a := st b) rfl rfl)

theorem sound {s} (hs : St g R 0 X s) (ρ : Pure.Oracle.Env) :
    Comp g (Gd g R 0 X) (.run make (extend s ρ)) := by
  obtain ⟨f,hf,ok⟩ := guardSound g R X (extend s ρ)
  obtain ⟨d,hd,p⟩ := ok s hs
  exact ⟨d,.bind hf (.call hd),p⟩
end Zero

def family (g : Stream) (R : PRel) (v : Assignment) (a : Fm) : (t : SortTy) → Family t.level
  | .nat => fun i => sem g R a (v.num i)
  | .set t => fun X => sem g R a (v.set t.level X)

theorem commute (v : Assignment) (j : Nat) (X : Family j) (F : Family (j+1)) :
    (v.set (j+1) F).set j X = (v.set j X).set (j+1) F := by
  unfold Assignment.set
  congr 1
  funext k
  by_cases e : j = k
  · subst k
    simp only [dite_true,dite_eq_right (Nat.succ_ne_self j)]
  · simp only [dite_eq_right e]

theorem law (a : Fm) (g : Stream) (R : PRel) (v : Assignment) (t : SortTy) :
    let X := family g R v a t
    sem g R (specFormula t a) (v.set t.level X) = EqSet g R t.level X X := by
  cases t with
  | nat =>
    intro X
    apply congrArg (All g)
    funext i
    change Bi g R (X i) (sem g R (a.lift .real 0) ((v.num i).set 0 X)) = _
    erw [liftSem g R (v.num i) .nat a X]
    rfl
  | set t =>
    intro F
    apply congrArg (Every g R t.level)
    funext X
    change Bi g R (sem g R (member t 0 0) ((v.set (t.level+1) F).set t.level X))
      (sem g R (a.lift (.set (.set t)) 0) ((v.set (t.level+1) F).set t.level X)) = _
    erw [commute, liftSem g R (v.set t.level X) (.set t) a F, memberSem]
    simp only [Assignment.set,extend,dite_true,dite_eq_right (Nat.succ_ne_self t.level)]
    rfl

def attests : SortTy → E
  | .nat => .lam twins
  | .set _ => .lam (.lam twins)

def attestsTyped (a : Fm) (t : SortTy) (Γ) {r : Nat} :
    Check r Γ (attests t) (evidenceAt t a) := by
  cases t with
  | nat => exact .lam (twinsTyped _ _)
  | set => exact .gen trivial (.lam (.lam (twinsTyped _ _)))

theorem attestsSound (a : Fm) (t : SortTy) (g : Stream) (R : PRel) (v : Assignment) (ρ) :
    Comp g (sem g R (specFormula t a) (v.set t.level (family g R v a t)))
      (.run (attests t) ρ) := by
  rw [law]
  cases t with
  | nat =>
    refine ⟨_,.lam,?_⟩
    intro i
    obtain ⟨x,h,ok⟩ := twinsSound g R (family g R v a .nat i) (extend (.num i) ρ)
    exact ⟨x,.beta h,ok⟩
  | set t =>
    refine ⟨_,.lam,?_⟩
    intro X s hs
    refine ⟨_,.beta .lam,?_⟩
    intro d hd
    obtain ⟨x,h,ok⟩ := twinsSound g R (family g R v a (.set t) X) (extend d (extend s ρ))
    exact ⟨x,.beta h,ok⟩

end Comprehension
end Aperture.Tier.Source

import GradedClocks.Internal.AperturePositiveShape

/-! Choice-free stabilizers for the positive witness calculus.  These
    are compositional clauses over actual Oracle.Check and Oracle.Run.
    No interpretation of a full source sequent is asserted here. -/
namespace Aperture.Bridge.Stable
open Pure.Oracle Descent
open Aperture.Pure (extend bump)
open Syntax (Proper)
open Arith (N)
open Counter (Arr Comp)
open Positive (fn jt stT gdT andT realT PRel Real J St Gd All Every Both Atom)

abbrev Family := Real → PRel
abbrev sty (a : Proper) := fn (jt a) a
abbrev Stab (g : Stream) (R A : PRel) := Arr g (J g R A) A
abbrev clTy (F : Nat) := realT (sty (.app F (.var 0)))
abbrev Cl (g : Stream) (R : PRel) (C : Family) := Every g R fun X => Stab g R (C X)

variable {Γ : List Proper} {a b : Proper} {g : Stream} {ρ : Pure.Oracle.Env}
  {R P Q D : PRel} {s h i : Nat} {X : Real}

/- The equality realizer is used only under the destination stabilizer.
   D may be empty: no comparison, default answer or eager correction. -/
def carryBody (s h i : Nat) : E := .bind (.call (s+1) (i+1))
  (.bind (.lam (.bind (.lam (.call 1 3)) (.call (h+4) 0))) (.call 1 0))

def carryTyped (hs : Γ[s]? = some (stT a)) (hh : Γ[h]? = some (jt N))
    (hi : Γ[i]? = some N) : Check Γ (.lam (carryBody s h i)) (fn a a) :=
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

def guardTyped (Γ a) : Check Γ guard (fn (stT a) (gdT a)) :=
  .lam (.lam (.lam (.lam (.lam
    (.bind (carryTyped (a := a) rfl rfl rfl)
      (.bind (carryTyped (a := a) rfl rfl rfl)
        (.bind (a := fn (fn a a) N) (.call (a := fn a a) rfl rfl)
          (.call (a := fn a a) rfl rfl))))))))

theorem guardAt {v} (hs : St g R X v) (ρ) : Gd g R X (.clos guardBody (extend v ρ)) := by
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
    Comp g (Arr g (St g R X) (Gd g R X)) (.run guard ρ) :=
  ⟨_,.lam,fun _ hs => ⟨_,.beta .lam,guardAt hs ρ⟩⟩

/- Re-specializing a generalized value to the actual fresh variable.
   The other grade and all local binders keep their original indices. -/
open Syntax (normalize weaken instantiate lower shift)

theorem properFresh (u : Proper) (p o : Nat) :
    Syntax.insert (.var 0) p o (weaken 1 0 (p+1) o u) = u := by
  induction u generalizing p o with
  | var i =>
    rcases Nat.lt_trichotomy i p with hi|hi|hi
    · simp [Syntax.insert,weaken,lower,shift,show i < p+1 by omega,
        show ¬p = i by omega,show ¬p < i by omega]
    · subst i; simp [Syntax.insert,weaken,shift]
    · simp [Syntax.insert,weaken,lower,shift,show ¬i < p+1 by omega,
        show ¬p = i+1 by omega,show p < i+1 by omega]
  | app F v ih => simp [Syntax.insert,weaken,shift,ih]
  | all op v ih => cases op <;> simp [Syntax.insert,weaken,ih]
  | _ => simp_all [Syntax.insert,weaken]

theorem operatorFresh (u : Proper) (p o : Nat) :
    instantiate (.app 0 (.var 0)) p o (weaken 0 1 p (o+1) u) = u := by
  induction u generalizing p o with
  | var i => simp [instantiate,weaken,shift]
  | app f v ih =>
    rcases Nat.lt_trichotomy f o with hf|hf|hf
    · simp [instantiate,weaken,lower,shift,ih,show f < o+1 by omega,
        show ¬o = f by omega,show ¬o < f by omega]
    · subst f; simp [instantiate,weaken,shift,ih,Syntax.insert,noShift]
    · simp [instantiate,weaken,lower,shift,ih,show ¬f < o+1 by omega,
        show ¬o = f+1 by omega,show o < f+1 by omega]
  | all op v ih => cases op <;> simp [instantiate,weaken,ih]
  | _ => simp_all [instantiate,weaken]

def openFresh {op : Bool} {u : Proper} {m : E} (val : IsValue m)
    (F : Check Γ m (bump op (.all op u))) : Check Γ m u := by
  cases op with
  | false =>
    rw [← properFresh u 0 0]
    exact .spec (a := weaken 1 0 1 0 u) (.proper (.var 0)) val F
  | true =>
    rw [← operatorFresh u 0 0]
    exact .spec (a := weaken 0 1 0 1 u) (.bare 0) val F

/- At a function type, h : J(F) is in slot 1 and the actual input
   in slot 0. The child stabilizes its result in this extended context.
   Only the treatment of the function's type binder differs. -/
def applyBody (child get : E) : E :=
  .bind child (.bind (.lam (.bind (.lam (.bind get (.call 2 0))) (.call 4 0)))
    (.call 1 0))

def step (child : E) : E := .lam (.lam (applyBody child (.call 0 3)))
def freshGet : E := .bind (.ret 0) (.call 0 4)
def familyStep (child : E) : E := .lam (.lam (applyBody child freshGet))

variable {u : Proper} {child get : E}

def applyTyped (hc : Check (a :: jt u :: Γ) child (sty b))
    (hget : Check (u :: fn b N :: sty b :: a :: jt u :: Γ) get b) :
    Check (a :: jt u :: Γ) (applyBody child get) b :=
  .bind hc (.bind (a := jt b)
    (.lam (.bind (a := fn u N) (.lam (.bind hget (.call (a := b) rfl rfl)))
      (.call (a := fn u N) rfl rfl))) (.call (a := jt b) rfl rfl))

def stepTyped (hc : Check (a :: jt (fn a b) :: Γ) child (sty b)) :
    Check Γ (step child) (sty (fn a b)) :=
  .lam (.lam (applyTyped hc (.call (a := a) rfl rfl)))

def familyTyped {op : Bool}
    (hc : Check (a :: jt (bump op (.all op (fn a b))) :: Γ.map (bump op))
      child (sty b)) :
    Check Γ (familyStep child) (sty (.all op (fn a b))) :=
  .lam (.gen trivial (.lam (applyTyped hc
    (.bind (a := fn a b) (openFresh (op := op) trivial (.ret rfl))
      (.call (a := a) rfl rfl)))))

theorem applySound (hh : J g R P (ρ 1))
    (hc : Comp g (Stab g R Q) (.run child ρ))
    (hget : ∀ t k f, P f → Comp g Q (.run get (extend f (extend k (extend t ρ))))) :
    Comp g Q (.run (applyBody child get) ρ) := by
  obtain ⟨t,rt,ht⟩ := hc
  have converted : J g R Q (.clos
      (.bind (.lam (.bind get (.call 2 0))) (.call 4 0)) (extend t ρ)) := by
    intro k hk
    have cont : Arr g P R (.clos (.bind get (.call 2 0)) (extend k (extend t ρ))) := by
      intro f hf
      obtain ⟨y,ry,hy⟩ := hget t k f hf
      obtain ⟨r,rr,ok⟩ := hk y hy
      exact ⟨r,.beta (.bind ry (.call rr)),ok⟩
    obtain ⟨r,rr,ok⟩ := hh _ cont
    exact ⟨r,.beta (.bind .lam (.call rr)),ok⟩
  obtain ⟨y,ry,hy⟩ := ht _ converted
  exact ⟨y,.bind rt (.bind .lam (.call ry)),hy⟩

theorem arrowSound
    (hc : ∀ h x, J g R (Arr g P Q) h → P x →
      Comp g (Stab g R Q) (.run child (extend x (extend h ρ)))) :
    Comp g (Stab g R (Arr g P Q)) (.run (step child) ρ) := by
  refine ⟨_,.lam,?_⟩
  intro h hh
  refine ⟨_,.beta .lam,?_⟩
  intro x hx
  obtain ⟨y,ry,hy⟩ := applySound (ρ := extend x (extend h ρ)) (get := .call 0 3)
    hh (hc h x hh hx) (by
      intro _ _ f hf
      obtain ⟨z,rz,hz⟩ := hf x hx
      exact ⟨z,.call rz,hz⟩)
  exact ⟨y,.beta ry,hy⟩

theorem allSound {A : Nat → PRel}
    (hc : ∀ h n, J g R (All g A) h →
      Comp g (Stab g R (A n)) (.run child (extend (.num n) (extend h ρ)))) :
    Comp g (Stab g R (All g A)) (.run (step child) ρ) := by
  refine ⟨_,.lam,?_⟩
  intro h hh
  refine ⟨_,.beta .lam,?_⟩
  intro n
  obtain ⟨y,ry,hy⟩ := applySound (ρ := extend (.num n) (extend h ρ)) (get := .call 0 3)
    hh (hc h n hh) (by
      intro _ _ f hf
      obtain ⟨z,rz,hz⟩ := hf n
      exact ⟨z,.call rz,hz⟩)
  exact ⟨y,.beta ry,hy⟩

def Quant {I : Type} (g : Stream) (A B : I → PRel) : PRel :=
  fun f => ∀ i, Arr g (A i) (B i) f

theorem familySound {I : Type} {A B : I → PRel}
    (hc : ∀ h i x, J g R (Quant g A B) h → A i x →
      Comp g (Stab g R (B i)) (.run child (extend x (extend h ρ)))) :
    Comp g (Stab g R (Quant g A B)) (.run (familyStep child) ρ) := by
  refine ⟨_,.lam,?_⟩
  intro h hh
  refine ⟨_,.beta .lam,?_⟩
  intro i x hx
  obtain ⟨y,ry,hy⟩ := applySound (ρ := extend x (extend h ρ)) (get := freshGet)
    hh (hc h i x hh hx) (by
      intro _ _ f hf
      obtain ⟨z,rz,hz⟩ := hf i x hx
      exact ⟨z,.bind .ret (.call rz),hz⟩)
  exact ⟨y,.beta ry,hy⟩

def every (child : E) := familyStep (step child)

def everyTyped (hc : Check (gdT (.var 0) ::
      jt (fn (gdT (.var 0)) b) :: stT (.var 0) ::
      jt (bump false (realT b)) :: Γ.map (bump false)) child (sty b)) :
    Check Γ (every child) (sty (realT b)) :=
  familyTyped (op := false) (stepTyped hc)

theorem everySound {C : Family}
    (hc : ∀ h X s t d, J g R (Every g R C) h → St g R X s →
      J g R (Arr g (Gd g R X) (C X)) t → Gd g R X d →
      Comp g (Stab g R (C X))
        (.run child (extend d (extend t (extend s (extend h ρ)))))) :
    Comp g (Stab g R (Every g R C)) (.run (every child) ρ) :=
  familySound (A := St g R) (B := fun X => Arr g (Gd g R X) (C X))
    (fun h X s hh hs => arrowSound (fun t d ht hd => hc h X s t d hh hs ht hd))

def bottom : E := .lam (.bind (.lam (.ret 0)) (.call 1 0))
def bottomTyped (Γ) : Check Γ bottom (sty N) :=
  .lam (.bind (a := fn N N) (.lam (.ret rfl)) (.call (a := fn N N) rfl rfl))

theorem bottomSound (g R ρ) : Comp g (Stab g R R) (.run bottom ρ) := by
  refine ⟨_,.lam,?_⟩
  intro h hh
  have id : Arr g R R (.clos (.ret 0) (extend h ρ)) := fun x hx => ⟨x,.beta .ret,hx⟩
  obtain ⟨r,hr,ok⟩ := hh _ id
  exact ⟨r,.beta (.bind .lam (.call hr)),ok⟩

def join : E := .lam (.lam (.bind (.lam (.call 0 1)) (.call 2 0)))
def joinTyped (Γ a) : Check Γ join (sty (jt a)) :=
  .lam (.lam (.bind (a := fn (jt a) N) (.lam (.call (a := fn a N) rfl rfl))
    (.call (a := fn (jt a) N) rfl rfl)))

theorem joinSound (g R P ρ) : Comp g (Stab g R (J g R P)) (.run join ρ) := by
  refine ⟨_,.lam,?_⟩
  intro h hh
  refine ⟨_,.beta .lam,?_⟩
  intro k hk
  have eval : Arr g (J g R P) R (.clos (.call 0 1) (extend k (extend h ρ))) := by
    intro p hp
    obtain ⟨r,hr,ok⟩ := hp _ hk
    exact ⟨r,.beta (.call hr),ok⟩
  obtain ⟨r,hr,ok⟩ := hh _ eval
  exact ⟨r,.beta (.bind .lam (.call hr)),ok⟩

-- Atom, Both and Ex all reuse these negative shapes.
theorem atomSound (g R i j ρ) : Comp g (Stab g R (Atom g R i j)) (.run join ρ) :=
  joinSound g R _ ρ

theorem negativeSound (g R P ρ) :
    Comp g (Stab g R (Arr g P R)) (.run (step bottom) ρ) :=
  arrowSound fun _ _ _ _ => bottomSound _ _ _

/- Comprehension takes the actual argument. In the class case the
   guard is a separate proof, not the stabilizer. -/
def realIntroTyped (hc : Check (N :: Γ) child (sty b)) : Check Γ (.lam child) (stT b) :=
  .lam hc

theorem realIntroSound
    (hc : ∀ n, Comp g (Stab g R (X n)) (.run child (extend (.num n) ρ))) :
    Comp g (St g R X) (.run (.lam child) ρ) := by
  refine ⟨_,.lam,?_⟩
  intro n
  obtain ⟨u,hu,ok⟩ := hc n
  exact ⟨u,.beta hu,ok⟩

def classIntro (child : E) : E := .lam (.lam child)
def classIntroTyped (hc : Check (gdT (.var 0) :: stT (.var 0) ::
      Γ.map (bump false)) child (sty b)) :
    Check Γ (classIntro child) (realT (sty b)) :=
  .gen trivial (.lam (.lam hc))

theorem classIntroSound {C : Family}
    (hc : ∀ X s d, St g R X s → Gd g R X d →
      Comp g (Stab g R (C X)) (.run child (extend d (extend s ρ)))) :
    Comp g (Cl g R C) (.run (classIntro child) ρ) := by
  refine ⟨_,.lam,?_⟩
  intro X s hs
  refine ⟨_,.beta .lam,?_⟩
  intro d hd
  obtain ⟨u,hu,ok⟩ := hc X s d hs hd
  exact ⟨u,.beta hu,ok⟩

def realMemTyped (hs : Γ[s]? = some (stT a)) (hi : Γ[i]? = some N) :
    Check Γ (.call s i) (sty a) := .call (a := N) hs hi

theorem realMemSound {n : Nat} (hs : St g R X (ρ s)) (hi : ρ i = .num n) :
    Comp g (Stab g R (X n)) (.run (.call s i) ρ) := by
  obtain ⟨v,hv,ok⟩ := hs n
  rw [← hi] at hv
  exact ⟨v,.call hv,ok⟩

def classAt (a : Proper) {m} (v : IsValue m) (ht : Check Γ m (realT (sty b))) :
    Check Γ m (fn (stT a) (fn (gdT a) (sty (Syntax.insert a 0 0 b)))) := by
  have typed := Check.spec (.proper a) v ht
  simp only [normalize,Syntax.Argument.operator,Syntax.Argument.body,Syntax.insert,Bool.false_eq_true,↓reduceIte,noShift] at typed
  exact typed

variable {f d : Nat} {C : Family}

def member (f s d : Nat) : E := .bind (.ret f) (.bind (.call 0 (s+1)) (.call 0 (d+2)))

def memberTyped (hf : Γ[f]? = some (realT (sty b)))
    (hs : Γ[s]? = some (stT a)) (hd : Γ[d]? = some (gdT a)) :
    Check Γ (member f s d) (sty (Syntax.insert a 0 0 b)) :=
  .bind (classAt a trivial (.ret hf))
    (.bind (a := fn (gdT a) (sty (Syntax.insert a 0 0 b))) (.call (a := stT a) rfl hs)
      (.call (a := gdT a) rfl hd))

theorem memberSound (hf : Cl g R C (ρ f)) (hs : St g R X (ρ s)) (hd : Gd g R X (ρ d)) :
    Comp g (Stab g R (C X)) (.run (member f s d) ρ) := by
  obtain ⟨t,ht,ok⟩ := hf X _ hs
  obtain ⟨u,hu,done⟩ := ok _ hd
  exact ⟨u,.bind .ret (.bind (.call ht) (.call hu)),done⟩

def autoMember (f s : Nat) : E :=
  .bind guard (.bind (.call 0 (s+1)) (member (f+2) (s+2) 0))

def autoTyped (hf : Γ[f]? = some (realT (sty b))) (hs : Γ[s]? = some (stT a)) :
    Check Γ (autoMember f s) (sty (Syntax.insert a 0 0 b)) :=
  .bind (guardTyped Γ a) (.bind (a := gdT a) (.call (a := stT a) rfl hs)
    (memberTyped (a := a) (b := b) hf hs rfl))

theorem autoSound (hf : Cl g R C (ρ f)) (hs : St g R X (ρ s)) :
    Comp g (Stab g R (C X)) (.run (autoMember f s) ρ) := by
  obtain ⟨k,hk,ok⟩ := guardSound g R X ρ
  obtain ⟨d,hd,gd⟩ := ok _ hs
  obtain ⟨y,hy,done⟩ := memberSound (ρ := extend d (extend k ρ)) (f := f+2) (s := s+2)
    (d := 0) hf hs gd
  exact ⟨y,.bind hk (.bind (.call hd) hy),done⟩

end Aperture.Bridge.Stable

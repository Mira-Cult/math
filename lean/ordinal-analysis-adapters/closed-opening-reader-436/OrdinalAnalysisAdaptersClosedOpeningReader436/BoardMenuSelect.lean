import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardMenuQuiet
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open ParameterFreeReaders ReturnTree Checked

def predRaw (t : Term) : Term := .recur t (.num 0) (.lam (.lam (.var 1)))

theorem predRawExact {Γ : List Ty} (n : Checked Γ .nat) : (predecessor n).term=predRaw n.term := rfl

theorem predLoopStep (op : ParameterFreeReaders.Op) (e : List Value) (q : Value) (i n : Nat) :
    QuietPath op (.loop i (n+1) q (.lam (.lam (.var 1)) e) .done)
      (.loop (i+1) n (.num i) (.lam (.lam (.var 1)) e) .done) := by
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  exact .refl _

theorem predLoop (op : ParameterFreeReaders.Op) (e : List Value) (q : Value) (i n : Nat) :
    QuietPath op (.loop i n q (.lam (.lam (.var 1)) e) .done)
      (.ret (if n=0 then q else .num (i+n-1)) .done) := by
  induction n generalizing i q with
  | zero => exact .step rfl (.refl _)
  | succ n ih =>
    have h := (predLoopStep op e q i n).trans (ih (.num i) (i+1))
    cases n with
    | zero => simpa using h
    | succ n =>
      have eq : i+1+(n+1)-1=i+(n+1+1)-1 := by omega
      simpa [eq] using h

theorem quietPred {op : ParameterFreeReaders.Op} {t : Term} {e : List Value} {n : Nat}
    (h : QuietPath op (.eval t e .done) (.ret (.num n) .done)) :
    QuietPath op (.eval (predRaw t) e .done) (.ret (.num (n-1)) .done) := by
  apply QuietPath.step rfl
  have h' := h.append (.recN (.num 0) (.lam (.lam (.var 1))) e .done)
  apply h'.trans
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  have hp := predLoop op e (.num 0) 0 n
  cases n <;> simpa using hp

theorem QuietPath.follow {op a b c} (h : QuietPath op a b) (m : ConfigMatch a c) :
    ∃ d,QuietPath op c d ∧ ConfigMatch b d := by
  induction h generalizing c with
  | refl => exact ⟨c,.refl _,m⟩
  | step hs _ ih =>
    obtain ⟨c',hc,hm⟩:=m.nextHead hs
    obtain ⟨d,hd,hmd⟩:=ih hm
    exact ⟨d,.step hc hd,hmd⟩

/-- A finite composition of environment renamings. This is purely
a relation on actual configurations, not a new operational rule. -/
inductive MatchSteps : Config→Config→Prop
 | refl (c) : MatchSteps c c
 | next {a b c} : MatchSteps a b → ConfigMatch b c → MatchSteps a c

theorem QuietPath.followMany {op a b c} (h : QuietPath op a b) (m : MatchSteps a c) :
    ∃ d,QuietPath op c d ∧ MatchSteps b d := by
  induction m with
  | refl => exact ⟨b,h,.refl _⟩
  | next _ hm ih =>
    obtain ⟨d,hd,hmd⟩:=ih
    obtain ⟨e,he,hme⟩:=hd.follow hm
    exact ⟨e,he,.next hmd hme⟩

def selectRaw (n : Term) (xs : List Term) (fallback : Term) : Term :=
  match xs with
  | [] => fallback
  | x::xs => lazyIfRaw n x (selectRaw (predRaw n) xs fallback)

theorem selectRawExact {Γ : List Ty} {A : Ty} (n : Checked Γ .nat)
    (xs : List (Checked Γ A)) (fallback : Checked Γ A) :
    (selectList n xs fallback).term=selectRaw n.term (xs.map Checked.term) fallback.term := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    change (ifZero n x (selectList (predecessor n) xs fallback)).term=_
    rw [ifZeroRaw]
    simp only [selectRaw,List.map_cons,ih,predRawExact]

/-- Actual selector reaches the selected list member (or fallback)
without executing any other member, after finite private steps.
All returned closure environments are related by actual renamings. -/
theorem selectRawSelect {op : ParameterFreeReaders.Op} {t : Term} {e : List Value} {n : Nat}
    (h : QuietPath op (.eval t e .done) (.ret (.num n) .done)) (xs : List Term) (fallback : Term) :
    ∃ c,QuietPath op (.eval (selectRaw t xs fallback) e .done) c ∧
      MatchSteps (.eval (xs[n]?.getD fallback) e .done) c := by
  induction xs generalizing n t with
  | nil => exact ⟨_,.refl _, .refl _⟩
  | cons x xs ih =>
    obtain ⟨c,hc,hm⟩:=lazyIfSelect (z:=x) (s:=selectRaw (predRaw t) xs fallback) h
    cases n with
    | zero => exact ⟨c,hc,.next (.refl _) hm⟩
    | succ n =>
      have hp : QuietPath op (.eval (predRaw t) e .done) (.ret (.num n) .done) := by
        simpa using quietPred h
      obtain ⟨d,hd,hmd⟩:=ih hp
      simp only [Nat.succ_ne_zero,ite_false] at hm
      obtain ⟨q,hq,hmq⟩:=hd.follow hm
      exact ⟨q,hc.trans hq,.next hmd hmq⟩

#print axioms selectRawSelect
end Aperture.Graded.Port.DirectReader

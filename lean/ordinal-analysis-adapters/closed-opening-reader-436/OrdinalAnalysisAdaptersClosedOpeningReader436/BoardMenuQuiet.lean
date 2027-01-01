import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardTargetRecursion
import OrdinalAnalysisAdaptersClosedOpeningReader436.BoardReaderActions
set_option autoImplicit false
namespace Aperture.Graded.Port.DirectReader
open ParameterFreeReaders ReturnTree Checked

/-- Finite genuinely silent CBV prefix. Its endpoint can still make
arbitrarily many subsequent queries. -/
inductive QuietPath (op : ParameterFreeReaders.Op) : Config→Config→Prop
 | refl (c) : QuietPath op c c
 | step {c d e} : head op c=.next d → QuietPath op d e → QuietPath op c e

theorem QuietPath.trans {op c d e} (h : QuietPath op c d) (k : QuietPath op d e) : QuietPath op c e := by
 induction h with
 | refl => exact k
 | step h _ ih => exact .step h (ih k)

theorem QuietPath.acc {op c d} (h : QuietPath op c d) (ha : Acc (Step op) c) : Acc (Step op) d := by
 induction h with
 | refl => exact ha
 | step hs _ ih => exact ih (ha.inv (headNext op _ _ hs))

theorem QuietPath.treeEq {op c d} (h : QuietPath op c d) (ha : Acc (Step op) c) :
    readerTree op c ha=readerTree op d (h.acc ha) := by
 induction h with
 | refl => rfl
 | step hs _ ih => rw [readerTreeNext _ hs]; exact ih _

theorem QuietPath.simFrom {op a b c} (h : QuietPath op b c)
    (m : ConfigMatch a c) (aa : Acc (Step op) a) (ab : Acc (Step op) b) :
    Sim ValMatch (readerTree op a aa) (readerTree op b ab) := by
 rw [h.treeEq ab]
 exact ConfigMatch.readerSimulation m aa (h.acc ab)

def lazyBranchStep (s : Term) : Term := .lam (.lam ((Term.lam s.weaken).weaken.weaken))

def lazyIfRaw (n z s : Term) : Term :=
  .app (.recur n (.lam z.weaken) (lazyBranchStep s)) (.num 0)

theorem ifZeroRaw {Γ : List Ty} {A : Ty} (n : Checked Γ .nat) (z s : Checked Γ A) :
    (Checked.ifZero n z s).term=lazyIfRaw n.term z.term s.term := rfl

/-- The actual opened successor-selection thunk; it ignores both
numeric index and the previous branch value. -/
def selectedBody (s : Term) : Term := (s.weaken.rename (Ty.liftRen Nat.succ)).rename (Ty.liftRen Nat.succ)

def selectedThunk (s : Term) (e : List Value) (i : Nat) (q : Value) : Value :=
 .lam (selectedBody s) (q::.num i::e)

theorem loopSelectStep (op : ParameterFreeReaders.Op) (s : Term) (e : List Value)
    (q : Value) (i n : Nat) (k : Stack) :
    QuietPath op (.loop i (n+1) q (.lam (.lam ((Term.lam s.weaken).weaken.weaken)) e) k)
      (.loop (i+1) n (selectedThunk s e i q) (.lam (.lam ((Term.lam s.weaken).weaken.weaken)) e) k) := by
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  exact .refl _

/-- This branch test always pays zero queries; it returns a thunk
after a finite number of literal Rec loop steps, no branch evaluated. -/
theorem loopSelect (op : ParameterFreeReaders.Op) (s : Term) (e : List Value)
    (q : Value) (i n : Nat) (k : Stack) :
    ∃ v,QuietPath op (.loop i n q (.lam (.lam ((Term.lam s.weaken).weaken.weaken)) e) k) (.ret v k) ∧
      (n=0→v=q) ∧ (0<n→∃ j w,v=selectedThunk s e j w) := by
  induction n generalizing i q with
  | zero => exact ⟨q,.step rfl (.refl _),fun _=>rfl,by omega⟩
  | succ n ih =>
    obtain ⟨v,h,hz,hs⟩:=ih (selectedThunk s e i q) (i+1)
    refine ⟨v,(loopSelectStep op s e q i n k).trans h,by omega,fun _=>?_⟩
    cases n with
    | zero => exact ⟨i,q,hz rfl⟩
    | succ n => exact hs (by omega)

end Aperture.Graded.Port.DirectReader
namespace Aperture.Graded.Port.DirectReader
open ParameterFreeReaders ReturnTree Checked

theorem renameComp (t : Term) (r s : Nat→Nat) :
    (t.rename r).rename s = t.rename (s∘r) := by
  induction t generalizing r s with
  | lam t ih =>
    simp only [Term.rename]
    rw [ih]
    have e : Ty.liftRen s ∘ Ty.liftRen r = Ty.liftRen (s ∘ r) := by
      funext i
      cases i <;> rfl
    rw [e]
  | _ => simp_all [Term.rename]

theorem selectedBodyExact (t : Term) : selectedBody t=t.rename (fun i=>i+3) := by
  unfold selectedBody Term.weaken
  rw [renameComp,renameComp]
  congr 1

theorem QuietPath.append {op c d} (h : QuietPath op c d) (k : Stack) :
    QuietPath op (appendConfig c k) (appendConfig d k) := by
  induction h with
  | refl => exact .refl _
  | step he _ ih => exact .step (headAppendNext he k) ih

theorem lazyIfStart {op : ParameterFreeReaders.Op} {t z s : Term} {e : List Value} {n : Nat}
    (h : QuietPath op (.eval t e .done) (.ret (.num n) .done)) :
    QuietPath op (.eval (lazyIfRaw t z s) e .done)
      (.loop 0 n (.lam z.weaken e) (.lam (.lam (Term.lam s.weaken).weaken.weaken) e)
        (.arg (.num 0) e .done)) := by
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  have h' := h.append (.recN (.lam z.weaken) (lazyBranchStep s) e (.arg (.num 0) e .done))
  change QuietPath op (.eval t e _) (.ret (.num n) _) at h'
  apply h'.trans
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  exact .refl _

theorem thunkForce (op : ParameterFreeReaders.Op) (t : Term) (e e' : List Value) :
    QuietPath op (.ret (.lam t e') (.arg (.num 0) e .done))
        (.eval t (.num 0::e') .done) := by
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  apply QuietPath.step rfl
  exact .refl _

theorem threeEnv (e : List Value) (v w u : Value) :
    EnvMatch (fun i=>i+3) e (v::w::u::e) := by
  exact ⟨fun _ h=>h,fun _ a h=>⟨a,h,.same a⟩⟩

/-- If a numerical condition has no queries, the actual lazy
conditional reaches a configuration matching exactly the selected
branch, and executes no queries in the unselected branch. -/
theorem lazyIfSelect {op : ParameterFreeReaders.Op} {t z s : Term} {e : List Value} {n : Nat}
    (h : QuietPath op (.eval t e .done) (.ret (.num n) .done)) :
    ∃ c,QuietPath op (.eval (lazyIfRaw t z s) e .done) c ∧
        ConfigMatch (.eval (if n=0 then z else s) e .done) c := by
  have hs := lazyIfStart (s:=s) (z:=z) h
  obtain ⟨v,hv,hz,hn⟩:=loopSelect op s e (.lam z.weaken e) 0 n (.arg (.num 0) e .done)
  cases n with
  | zero =>
    have e := hz rfl
    subst v
    refine ⟨_,hs.trans (hv.trans (thunkForce op _ _ _)),?_⟩
    exact .eval Nat.succ (EnvMatch.weaken _ _) .done
  | succ n =>
    obtain ⟨j,w,rfl⟩:=hn (by omega)
    refine ⟨_,hs.trans (hv.trans (thunkForce op _ _ _)),?_⟩
    simp only [Nat.succ_ne_zero,ite_false]
    rw [selectedBodyExact]
    exact .eval (fun i=>i+3) (threeEnv _ _ _ _) .done

#print axioms lazyIfSelect
end Aperture.Graded.Port.DirectReader

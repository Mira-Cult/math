import ParameterFreeReadersCoding.ChronologicalExecution
import ParameterFreeReaders.RowRealizability

namespace ParameterFreeReaders
namespace Term

theorem rename_comp (t : Term) (r s : Nat → Nat) :
    (t.rename r).rename s=t.rename (s ∘ r) := by
  induction t generalizing r s with
  | var | num | draw => rfl
  | lam t ih =>
    simp only [rename,ih]
    congr 2
    funext i
    cases i <;> rfl
  | app f x ihf ihx => simp [rename,ihf,ihx]
  | gen t ih => simp [rename,ih]
  | spec t ih => simp [rename,ih]
  | recur n z t ihn ihz iht => simp [rename,ihn,ihz,iht]
  | prim c t u iht ihu => simp [rename,iht,ihu]

end Term
namespace CPS

def bindCont (y : Term) (e : List Value) (store : Nat) (k : Value) (r : Nat → Nat) : Value :=
  .lam (.lam (.app (.app (y.rename (fun i => match i with
      | 0 => 1 | j+1 => r j+4)) (.var 0)) (.var 2))) (k::.num store::e)

theorem bindRename (x y : Term) (r : Nat → Nat) :
    (bind x y).rename r =
      .lam (.lam (.app (.app (x.rename (fun i => r i+2)) (.var 1))
        (.lam (.lam (.app (.app (y.rename (fun i => match i with
          | 0 => 1 | j+1 => r j+4)) (.var 0)) (.var 2)))))) := by
  simp only [bind,Term.rename,Term.rename_comp,Ty.liftRen,Function.comp_def]
  congr 9
  funext i
  cases i <;> rfl

/-- Actual continuation produced by the CBV bind translation. -/
theorem runBind {op g} (x y : Term) (e : List Value) (s : Nat) (k : Value)
    (ρ : Nat → Nat) (q : Nat) {v r}
    (h : RunComp op g (x.rename (fun i => ρ i+2)) (k::.num s::e)
      s (bindCont y e s k ρ) q v r) :
    RunComp op g ((bind x y).rename ρ) e s k q v r := by
  rw [bindRename]
  obtain ⟨c,f,hc,hf,hg⟩ := h
  exact ⟨_,_,.lam,.beta .lam,.beta (.app (.app hc (.var rfl) hf) .lam hg)⟩

/-- Enter the body of an actual bind continuation with a returned
value and updated state, retaining the original destination. -/
theorem runBindCont {op g} (y : Term) (e : List Value) (s s' : Nat)
    (k a : Value) (ρ : Nat → Nat) (q : Nat) {v r}
    (h : RunComp op g (y.rename (fun i => match i with
      | 0 => 1 | j+1 => ρ j+4)) (.num s'::a::k::.num s::e) s' k q v r) :
    ∃ f, Stream.Apply op g (bindCont y e s k ρ) a q f q ∧
      Stream.Apply op g f (.num s') q v r := by
  obtain ⟨c,f,hc,hf,hg⟩ := h
  exact ⟨_,.beta .lam,.beta (.app (.app hc (.var rfl) hf) (.var rfl) hg)⟩

theorem retRename (v : Term) (ρ : Nat → Nat) :
    (ret v).rename ρ =
      .lam (.lam (.app (.app (.var 0) (v.rename (fun i => ρ i+2))) (.var 1))) := by
  simp only [ret,Term.rename,Term.rename_comp,Ty.liftRen,Function.comp_def]

theorem runRet {op g} (v : Term) (e : List Value) (s : Nat) (k : Value)
    (ρ : Nat → Nat) (q : Nat) (a f w : Value) (r z : Nat)
    (hv : Stream.Eval op g (v.rename (fun i => ρ i+2)) (k::.num s::e) q a q)
    (hk : Stream.Apply op g k a q f r)
    (hk' : Stream.Apply op g f (.num s) r w z) :
    RunComp op g ((ret v).rename ρ) e s k q w z := by
  rw [retRename]
  exact ⟨_,_,.lam,.beta .lam,.beta (.app (.app (.var rfl) hv hk) (.var rfl) hk')⟩

#print axioms runBind
#print axioms runBindCont
#print axioms runRet

end CPS
end ParameterFreeReaders

namespace ParameterFreeReaders.CPS
open Aperture.Bridge

/-- A finite addressed computation either rejects at the first
adjacent failure or returns a related value with a still-good prefix.
The latter branch states precisely what running any actual supplied
continuation will do. -/
def CompHandles (op : Op) (p : PR 2) (g : Nat → Nat) (t : Term) (e : List Value)
    (q : Nat) (k : Value) (R : Value → Prop) : Prop :=
  (∃ i r, FirstFailure p g i r ∧
    RunComp op g t e (storeCode (streamPrefix g q)) k q (.num i) r) ∨
  (∃ a r, R a ∧ GoodPrefix p g r ∧ q≤r ∧
    ∀ f v s z, Stream.Apply op g k a r f s →
      Stream.Apply op g f (.num (storeCode (streamPrefix g r))) s v z →
      RunComp op g t e (storeCode (streamPrefix g q)) k q v z)

/-- Compositional correctness of the literal CPS bind: compare each
stage against its actual syntax under the precise lifted index map,
rather than postulate a monadic semantics for the compiled program. -/
theorem bindHandles {op p g} (x y : Term) (e : List Value) (ρ : Nat → Nat)
    (q : Nat) (k : Value) (R S : Value → Prop)
    (hx : CompHandles op p g (x.rename (fun i => ρ i+2))
      (k::.num (storeCode (streamPrefix g q))::e) q
      (bindCont y e (storeCode (streamPrefix g q)) k ρ) R)
    (hy : ∀ a r, R a → GoodPrefix p g r →
      CompHandles op p g (y.rename (fun i => match i with | 0 => 1 | j+1 => ρ j+4))
        (.num (storeCode (streamPrefix g r))::a::k::.num (storeCode (streamPrefix g q))::e) r k S) :
    CompHandles op p g ((bind x y).rename ρ) e q k S := by
  rcases hx with h|⟨a,r,ha,hr,hqr,hx⟩
  · obtain ⟨i,r,hf,hr⟩ := h
    exact Or.inl ⟨i,r,hf,runBind x y e _ k ρ q hr⟩
  · rcases hy a r ha hr with h|⟨b,s,hb,hs,hrs,hy⟩
    · obtain ⟨i,z,hf,hy⟩ := h
      obtain ⟨f,hf1,hf2⟩ := runBindCont y e _ _ k a ρ r hy
      exact Or.inl ⟨i,z,hf,runBind x y e _ k ρ q (hx _ _ _ _ hf1 hf2)⟩
    · refine Or.inr ⟨b,s,hb,hs,Nat.le_trans hqr hrs,?_⟩
      intro f v u z hf hg
      obtain ⟨f',hf1,hf2⟩ := runBindCont y e _ _ k a ρ r (hy _ _ _ _ hf hg)
      exact runBind x y e _ k ρ q (hx _ _ _ _ hf1 hf2)

theorem retHandles {op p g} (v : Term) (e : List Value) (ρ : Nat → Nat)
    (q : Nat) (k a : Value) (R : Value → Prop) (hgood : GoodPrefix p g q)
    (ha : R a)
    (hv : Stream.Eval op g (v.rename (fun i => ρ i+2))
      (k::.num (storeCode (streamPrefix g q))::e) q a q) :
    CompHandles op p g ((ret v).rename ρ) e q k R :=
  Or.inr ⟨a,q,ha,hgood,Nat.le_refl _,fun f w r z hf hg =>
    runRet v e _ k ρ q a f w r z hv hf hg⟩

#print axioms bindHandles
#print axioms retHandles

end ParameterFreeReaders.CPS

namespace ParameterFreeReaders.CPS
open Aperture.Bridge Aperture.Code

theorem readServiceRename (C : ServiceCodes) (r : Nat → Nat) :
    (readService C).rename r=readService C := rfl

theorem runCompReplaceArg {op g C j e q s k v z arg}
    (harg : Stream.Eval op g arg e q (.num j) q)
    (h : RunComp op g (.app (readService C) (.num j)) e s k q v z) :
    RunComp op g (.app (readService C) arg) e s k q v z := by
  obtain ⟨c,w,hc,hw,hv⟩ := h
  cases hc with
  | app hf hx ha =>
    cases hf
    cases hx
    exact ⟨c,w,.app .lam harg ha,hw,hv⟩

theorem readHandles (source : List (PR 2)) (p : PR 2) (g : Nat → Nat)
    (E : List Value) (q j : Nat) (k : Value) (arg : Term)
    (hgood : GoodPrefix p g q)
    (harg : Stream.Eval (Numeric.dispatch (combinedDispatcher source p)) g arg E q (.num j) q) :
    CompHandles (Numeric.dispatch (combinedDispatcher source p)) p g
      (.app (readService (codesAt source.length)) arg) E q k (fun v => v=.num (g j)) := by
  rcases readServiceCorrectIn E source p g j q k hgood with h|h
  · obtain ⟨i,r,hf,hr⟩ := h
    exact Or.inl ⟨i,r,hf,runCompReplaceArg harg hr⟩
  · obtain ⟨r,hgood',hj,hqr,hr⟩ := h
    exact Or.inr ⟨.num (g j),r,rfl,hgood',hqr,
      fun f v s z hf hg => runCompReplaceArg harg (hr f v s z hf hg)⟩

theorem successorDispatch (source : List (PR 2)) (p : PR 2) (i a : Nat) :
    Numeric.dispatch (combinedDispatcher source p) (codesAt source.length).successor i a=i+1 := by
  change Numeric.dispatch (combinedDispatcher source p) (source.length+5) i a=_
  rw [dispatcherService]
  rfl

/-- If the addressed computation identifies any rejected adjacent
pair, the actual chronological finalizer necessarily aborts on the
first rejected pair, using the verified retained prefix. -/
theorem finalizeCorrect (source : List (PR 2)) (p : PR 2) (g : Nat → Nat)
    (q i : Nat) (hgood : GoodPrefix p g q)
    (hbad : test p (g (i+1)) (g i)≠1) :
    let op := Numeric.dispatch (combinedDispatcher source p)
    let C := codesAt source.length
    ∃ f j r, FirstFailure p g j r ∧
      Stream.Apply op g (lambdaValue (finalizeContinuation C) []) (.num i) q f q ∧
      Stream.Apply op g f (.num (storeCode (streamPrefix g q))) q (.num j) r := by
  let op := Numeric.dispatch (combinedDispatcher source p)
  let C := codesAt source.length
  let E := [Value.num (storeCode (streamPrefix g q)),.num i]
  let cb : Term := .lam (.lam (.var 3))
  let k := lambdaValue cb E
  let arg := Term.prim C.successor (.var 1) (.num 0)
  have harg : Stream.Eval op g arg E q (.num (i+1)) q := by
    rw [←successorDispatch source p i 0]
    exact .prim (.var rfl) .num
  rcases readServiceCorrectIn E source p g (i+1) q k hgood with h|h
  · obtain ⟨j,r,hf,hr⟩ := h
    obtain ⟨c,f,hc,ha,hk⟩ := runCompReplaceArg harg hr
    exact ⟨_,j,r,hf,.beta .lam,.beta (.app (.app hc (.var rfl) ha) .lam hk)⟩
  · obtain ⟨r,hg,hi,_,_⟩ := h
    exfalso
    exact hbad (hg i hi)

#print axioms finalizeCorrect

end ParameterFreeReaders.CPS

